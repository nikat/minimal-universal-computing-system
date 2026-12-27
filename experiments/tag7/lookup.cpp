// Enumerate programs for the Tag7 internal parity read. C++17, no dependencies.
// The two passes use different word representations and iteration orders.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using I = std::int64_t;
using std::string;
constexpr int capacity = 320;
constexpr I limit = 1'000'000'000'000;

void require(bool ok) {
    if (!ok) throw std::runtime_error("invalid certificate or bound exceeded");
}

string cells(int n, int index, int zeros) {
    string u = "aa";
    const string code[] = {string(24, 'a')+"D", string(9, 'a')+"DCaaa"};
    for (int i = n-1; i >= 0; --i) u += code[(index >> i) & 1];
    for (int i = 0; i < zeros; ++i) u += code[0];
    return u + code[1];
}

// Search by positions. A marker is 2*x for C, 2*x+1 for D, where x
// counts preceding standalone a's. Pruning can only lose witnesses.
struct Positions {
    I loc[capacity], a;
    int size;
    bool safe;

    void clear() { a = size = 0; safe = false; }
    bool push(bool d) {
        if (size >= capacity) return false;
        loc[size++] = 2*a+d;
        if (!d || !(a&1)) safe = true;
        return true;
    }
    void start(const string& w) {
        clear();
        for (char c : w) {
            if (c == 'a') ++a;
            else require(push(c == 'D'));
        }
        ++a; // first odd seed
    }
    bool next(Positions& v) const {
        const int p = a%2, r = 1+2*p;
        int erased = 0;
        v.clear();
        for (int j = 0; j < size; ++j) {
            I x = loc[j]/2;
            bool d = loc[j]%2;
            v.a = r*((x+1)/2 + 2*erased) - p;
            if (x%2) {
                if (d) ++erased;
                else if (!v.push(true)) return false;
            } else {
                if (d && !v.push(true)) return false;
                if (!v.push(false)) return false;
            }
        }
        v.a = r*((a+1)/2 + 2*erased) - p;
        return true;
    }
};

template<int rows>
struct Search {
    using Words = std::array<Positions, rows>;
    using Weights = std::array<I, rows>;
    int depth;
    std::vector<int> seed;

    explicit Search(int t) : depth(t), seed(1 << rows, 0) {}

    void visit(const Words& u, const Weights& w, int d, int h) {
        int mask = 0;
        for (const auto& s : u) {
            if (s.a < 2 || s.a > limit || (!s.safe && s.size)) return;
            mask = 2*mask + int(s.a%2);
        }
        if (d == depth) {
            if (!seed[mask]) seed[mask] = h;
            return;
        }
        Words v;
        Weights next;
        for (int i = 0; i < rows; ++i) {
            if (!u[i].next(v[i])) return;
            next[i] = w[i]*(1+2*(u[i].a%2));
        }
        visit(v, next, d+1, h);
        // Switching on seed bit d+1 only extends the final a run here.
        for (int i = 0; i < rows; ++i) v[i].a += next[i];
        visit(v, next, d+1, h+(1 << (d+1)));
    }
};

// Independent check from scratch for each seed. Stream alternating a gaps
// and markers using the two-sweep table. No shared prefix or seed lifting.
struct Gaps {
    I gap[capacity+1];
    char mark[capacity];
    int n;

    void reset() { n = 0; gap[0] = 0; }
    void emit(char c) {
        require(n < capacity);
        mark[n++] = c;
        gap[n] = 0;
    }
    void parse(const string& u, int h) {
        reset();
        for (char c : u) {
            if (c == 'a') ++gap[n];
            else emit(c);
        }
        gap[n] += h;
    }
    int parity() const {
        I sum = 0;
        bool reject = n == 0;
        for (int j = 0; j < n; ++j) {
            sum += gap[j];
            if (mark[j] == 'C' || sum%2 == 0) reject = true;
        }
        sum += gap[n];
        require(reject && gap[0] > 0 && sum >= 2 && sum <= limit);
        return int(sum%2);
    }
    void apply(Gaps& v, int p) const {
        int q = 0, r = 1+2*p;
        v.reset();
        for (int j = 0; j <= n; ++j) {
            v.gap[v.n] += r*((gap[j]+1-q)/2);
            q ^= int(gap[j]%2);
            if (j == n) break;
            if (mark[j] == 'C') v.emit(q ? 'D' : 'C');
            else if (q) v.gap[v.n] += 2*r;
            else { v.emit('D'); v.emit('C'); }
        }
        v.gap[0] -= p;
    }
};

int check(const string& input, int h, int depth) {
    Gaps g[2];
    g[0].parse(input, h);
    for (int d = 0; d < depth; ++d)
        g[d%2].apply(g[1-d%2], g[d%2].parity());
    return g[depth%2].parity();
}

template<int n>
void survey(int zeros, int depth, bool dump) {
    constexpr int rows = 1 << n;
    Search<rows> search(depth);
    typename Search<rows>::Words words;
    typename Search<rows>::Weights weights;
    std::array<string, rows> input;
    for (int i = 0; i < rows; ++i) {
        input[i] = cells(n, i, zeros);
        words[i].start(input[i]);
        weights[i] = 1;
    }
    search.visit(words, weights, 0, 1);
    const int tables = 1 << rows;
    for (int mask = 0; mask < tables; ++mask) {
        int h = search.seed[mask];
        require(h > 0 && h%2 == 1 && h < (1 << (depth+1)));
        for (int i = 0; i < rows; ++i)
            require(check(input[i], h, depth) == ((mask >> (rows-1-i)) & 1));
        if (dump) std::cout << n << ' ' << mask << ' ' << h << '\n';
    }
    if (!dump) std::cout << n << " bits, " << zeros << " zeros then 1, depth "
                         << depth << ", verified " << tables << " tables, NAND seed "
                         << search.seed[tables-2] << '\n';
}

int main(int argc, char** argv) {
    bool dump = argc == 2 && string(argv[1]) == "--dump";
    survey<3>(6, 13, dump);
    survey<4>(13, 23, dump);
}
