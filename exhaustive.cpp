// Independent maximum search for bases 3 through 10.
// Compile with c++ -O3 -std=c++17 exhaustive.cpp -o exhaustive
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::uint64_t;

class Words {
    unsigned base;
    unsigned divisor;
    std::vector<std::uint32_t> words;

    // Check exactly b digits, including any leading zero.
    bool valid(Integer scaled) const {
        if (scaled < words.front() || scaled > words.back()) return false;
        Integer value = scaled * divisor;
        unsigned used = 0;
        for (unsigned i = 0; i < base; ++i) {
            unsigned bit = 1u << (value % base);
            if (used & bit) return false;
            used |= bit;
            value /= base;
        }
        return value == 0;
    }

public:
    explicit Words(unsigned b)
        : base(b), divisor(std::gcd(b - 1, b * (b - 1) / 2)) {
        if (b < 3 || b > 10) throw std::invalid_argument("base outside 3..10");
        std::array<unsigned, 10> digits{};
        std::iota(digits.begin(), digits.end(), 0);
        // Lexicographic order gives increasing values in a fixed base.
        do {
            Integer value = 0;
            for (unsigned i = 0; i < b; ++i) value = value * b + digits[i];
            if (value % divisor || value / divisor > UINT32_MAX)
                throw std::runtime_error("invalid scaling");
            words.push_back(value / divisor);
        } while (std::next_permutation(digits.begin(), digits.begin() + b));
    }

    void report() const {
        unsigned best = 1;
        std::vector<std::string> winners;
        // A reduced ratio a/c requires a to divide the scaled output.
        // Keep equality in the bound so all possible ties are counted.
        for (unsigned a = 2; a <= words.back() / best; ++a) {
            std::vector<unsigned> quotients;
            for (unsigned y : words)
                if (y % a == 0) quotients.push_back(y / a);
            if (quotients.size() < best) continue;
            for (unsigned c = 1; c < a; ++c) {
                if (a >= Integer(c) * base || std::gcd(a, c) != 1) continue;
                unsigned count = 0;
                for (unsigned q : quotients)
                    if (valid(Integer(q) * c)) ++count;
                if (count > best) {
                    best = count;
                    winners.clear();
                }
                if (count == best)
                    winners.push_back(std::to_string(a) + "/" + std::to_string(c));
            }
        }
        std::cout << base << " " << best;
        for (const auto& ratio : winners) std::cout << " " << ratio;
        std::cout << "\n";
    }
};

int main() {
    for (unsigned b = 3; b <= 10; ++b) Words(b).report();
}
