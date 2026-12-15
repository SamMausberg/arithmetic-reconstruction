// Exhaustive binary checks for "What all the deletions forget" §§10-11
// and the rank-one test in "Fifteen answers at every question".
// C++17, assertions enabled. No external libraries or input files.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>

#ifdef NDEBUG
#error These checks require assertions.
#endif

namespace {
using Word = std::uint32_t;
using Count = std::uint64_t;
using std::array;
using std::cout;

// Echelon insertion never changes an existing row. Undo in LIFO order.
struct Space {
    Word rows[32]{};
    int rank = 0;

    int insert(Word x) {
        for (int i = 0; x; ++i) {
            if (!(x & (1u << i))) continue;
            if (rows[i]) {
                x ^= rows[i];
            } else {
                rows[i] = x;
                ++rank;
                return i;
            }
        }
        return -1;
    }

    void undo(int pivot) {
        if (pivot < 0) return;
        rows[pivot] = 0;
        --rank;
    }

    bool contains(Word x) const {
        Space copy = *this;
        return copy.insert(x) < 0;
    }
};

// Enumerate every coordinate subspace J in the displayed basis.
// d(K,J) = 2 dim(K+J) - dim K - dim J. Adjoining one axis to J
// adds 1 if independent modulo K+J and subtracts 1 otherwise.
struct Search {
    int minimum = 100;
    Count optima = 0;

    void visit(int i, int score, Space &sum) {
        if (i < 0) {
            if (score < minimum) {
                minimum = score;
                optima = 1;
            } else if (score == minimum) {
                ++optima;
            }
            return;
        }
        visit(i-1, score, sum);
        int pivot = sum.insert(1u << i);
        visit(i-1, score + (pivot < 0 ? -1 : 1), sum);
        sum.undo(pivot);
    }

    Search(int n, Space K) { visit(n-1, K.rank, K); }
};

Count masks(int n) { return Count{1} << n; }

void pure_parts() {
    Count total = 0;
    for (int k=1; k<=7; ++k) {
        Space D;
        for (int i=1; i<k; ++i) D.insert(1u ^ (3u << (2*i-1)));
        int n = 2*k+3;
        Search positive(n, D);
        assert(positive.minimum == k-1 && positive.optima == 1);
        D.insert(1u ^ (3u << (2*k-1)));
        D.insert(1u ^ (3u << (2*k+1)));
        Search zero(n, D);
        assert(zero.minimum == k+1 && zero.optima == 1);
        total += 2*masks(n);
    }
    cout << "Unique nearest subspace to D and D0 for k=1..7, "
         << total << " coordinate subspaces\n";
}

// The lower bits encode W. The next seven axes start at offset e.
// They are the two variables, one copy and four private positions.
// Express the actual rows in the candidate shifted basis.
void binary(Space &K, int e, Word x, Word y, Word copy, Word target) {
    for (int i=0; i<2; ++i) {
        K.insert((1u << (e+3+i)) ^ (3u << e) ^ x ^ y ^ target);
        K.insert((1u << (e+5+i)) ^ (5u << e) ^ x ^ copy);
    }
}

void positive_members() {
    // Two registers with directions 001 and 110. D is their sum.
    Space D;
    D.insert(7);
    int cases = 0;
    // Test the copy independently, including shifts outside the bit alphabet.
    for (Word x : {0,1,2,4,6}) for (Word y : {0,1})
    for (Word c : {0,1,2,4,6}) for (Word t : {0,1}) {
        Space K = D;
        binary(K, 3, x, y, c, t);
        int p = Search(10, K).minimum;
        bool pass = D.contains(x^y^t) && D.contains(x^c);
        assert(p >= 4 && (p == 4) == pass);
        if (x == c && (x == 0 || x == 1 || x == 6)) assert(p == 4 + !pass);
        ++cases;
    }
    cout << "Single binary test including copy errors, " << cases
         << " cases, " << cases*masks(10) << " coordinate subspaces\n";

    cases = 0;
    for (Word x : {0,6}) for (Word y : {0,1}) for (Word t : {0,1})
    for (Word z : {0,1}) for (Word h : {0,6}) for (Word u : {0,1}) {
        Space K = D;
        binary(K, 3, x, y, x, t);
        binary(K, 10, z, h, z, u);
        bool pass = D.contains(x^y^t) && D.contains(z^h^u);
        assert(Search(17, K).minimum == 7 + !pass);
        ++cases;
    }
    cout << "Two simultaneous binary tests, " << cases << " cases, "
         << cases*masks(17) << " coordinate subspaces\n";

    cases = 0;
    for (Word x : {0,6}) for (Word y : {0,1})
    for (Word z : {0,8,16,24}) for (Word h : {0,8,16,24}) {
        Space K = D, plane;
        binary(K, 5, x, y, x, 0);
        binary(K, 12, z, h, z, 0);
        binary(plane, 2, z>>3, h>>3, z>>3, 0);
        int p = Search(9, plane).minimum;
        assert(p >= 3 && (p == 3) == (z == h));
        assert(Search(19, K).minimum == 4 + !D.contains(x^y) + p);
        ++cases;
    }
    cout << "Bit test and independent transmission plane, " << cases
         << " cases, " << cases*(masks(19)+masks(9)) << " coordinate subspaces\n";
}

void public_member() {
    // W uses seven axes. D0 contains the three independent vectors
    // obtained by adding w0 to the second register direction, u and v.
    Space D0;
    D0.insert(7);
    D0.insert(25);
    D0.insert(97);
    int cases = 0;
    for (Word x : {0,6}) for (Word t : {0,24})
    for (Word u : {0,8,16,24}) for (Word v : {0,32,64,96})
    for (bool bad_copy : {false,true}) {
        Space K = D0;
        // Positions 7..11 are the three variables and their first two copies.
        // Positions 12..17 are the three private coordinate pairs.
        for (int c=0; c<2; ++c) {
            K.insert((1u << (12+c)) ^ (7u << 7) ^ x ^ u ^ v ^ t);
            K.insert((1u << (14+c)) ^ (9u << 7) ^ (bad_copy ? 6u : 0u));
            K.insert((1u << (16+c)) ^ (18u << 7));
        }
        int p = Search(18, K).minimum;
        bool pass = D0.contains(x^u^v^t) && !bad_copy;
        assert(p >= 8 && (p == 8) == pass);
        if (!u && !v && !bad_copy) assert(p == 8 + !pass);
        ++cases;
    }
    cout << "Public member with path shifts and bit copy errors, " << cases
         << " cases, " << cases*masks(18) << " coordinate subspaces\n";
}

void shear_distance() {
    int pairs = 0, permutations = 0;
    for (int w=1; w<=4; ++w) {
        int size = 1 << ((5-w)*w);
        for (int x=0; x<size; ++x) for (int y=0; y<size; ++y) {
            array<Word,5> F{}, G{};
            array<int,5> P{0,1,2,3,4};
            Space identity;
            for (int j=0; j<5; ++j) {
                int shift = j<w ? 0 : (j-w)*w;
                Word mask = j<w ? 0u : ((1u<<w)-1u);
                F[j] = (1u<<j) ^ ((x>>shift)&mask);
                G[j] = (1u<<j) ^ ((y>>shift)&mask);
                identity.insert(F[j]^G[j]);
            }
            do {
                Space diff;
                for (int j=0; j<5; ++j) diff.insert(F[j]^G[P[j]]);
                assert(diff.rank >= identity.rank);
                ++permutations;
            } while (std::next_permutation(P.begin(),P.end()));
            ++pairs;
        }
    }
    cout << "All nontrivial splits in dimension 5, " << pairs
         << " ordered shear pairs, " << permutations << " permutations tested\n";
}

using Basis = array<Word,4>;

bool rank_one_test(Basis F, Basis G) {
    if (F == G) return true;
    for (Word f : F) for (Word g : G) {
        Word w = f^g;
        if (!w) continue;
        Basis x = F, y = G;
        for (auto &a : x) a = std::min(a, a^w);
        for (auto &b : y) b = std::min(b, b^w);
        std::sort(x.begin(),x.end());
        std::sort(y.begin(),y.end());
        if (x == y) return true;
    }
    return false;
}

void rank_one() {
    // Left multiplication reduces every pair of bases to (I,G).
    const Basis F{1,2,4,8};
    int cases = 0, successes = 0;
    for (Word a=1; a<16; ++a) for (Word b=a+1; b<16; ++b)
    for (Word c=b+1; c<16; ++c) for (Word d=c+1; d<16; ++d) {
        Basis G{a,b,c,d};
        Space s;
        for (Word x : G) s.insert(x);
        if (s.rank != 4) continue;
        bool truth = false;
        do {
            Space diff;
            for (int i=0; i<4; ++i) diff.insert(F[i]^G[i]);
            truth |= diff.rank <= 1;
        } while (std::next_permutation(G.begin(),G.end()));
        assert(rank_one_test(F,G) == truth);
        successes += truth;
        ++cases;
    }
    assert(cases == 840);
    cout << "All " << cases << " unordered binary bases in dimension 4, "
         << successes << " at distance at most one from the standard basis\n";
}
} // namespace

int main() {
    shear_distance();
    rank_one();
    pure_parts();
    positive_members();
    public_member();
}
