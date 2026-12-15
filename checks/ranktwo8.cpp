// Direct twisted stabilizers over F2[[u]], with N=1, D=2, h=3.
// Build with c++ -std=c++17 -O3 ranktwo8.cpp -o ranktwo8
//
// Each row lattice H has |GL_3(T_3)| ordinary left cosets U H at level 3.
// Twisted conjugation by U changes U H to H sigma(U).  Write
// U=(I+u S+u^2 T)V for V in GL_3(F_2). The last coefficient drops out.
// For Q=u^2 H^{-1} and Y=u A+u^2 B, the stabilizer test is
//
//    Y = H (A' + u^2 (B' + S A' + A' S)) Q  mod u^3,
//
// where A'=V A V^{-1}, B'=V B V^{-1}.  This is F_2-linear in A,B.
// Every solution lifts uniquely because doubling a depth >=3 and subtracting
// two increases the depth.  The sum of these kernel sizes over H,S,V, divided
// by 512 (the number of S), counts orbits: the ignored T has 512 choices
// while the acting group at precision 3 has order 512^2.
// A fixed matrix is nilpotent, and its square, if nonzero, has valuation
// at most two by the same contraction. Thus A^2 != 0 detects rank two.
// No nilpotent normal forms or centralizer formulas are used here.

#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

using Bits = std::uint32_t;
using Series = std::array<Bits, 3>;
constexpr Bits I = 1 | (1 << 4) | (1 << 8);
constexpr Bits size = 512;
Bits mul[size][size];

Bits matrix_product(Bits a, Bits b) {
    Bits out = 0;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            for (int k = 0; k < 3; ++k)
                out ^= ((a >> (3*i+k)) & (b >> (3*k+j)) & 1) << (3*i+j);
    return out;
}

Bits polynomial_product(Bits a, Bits b) {
    Bits out = 0;
    for (; a; a >>= 1, b <<= 1) if (a & 1) out ^= b;
    return out;
}

void put(Series& a, int position, Bits poly) {
    assert(poly < 8);
    for (int s = 0; s < 3; ++s) a[s] |= ((poly >> s) & 1) << position;
}

std::vector<std::pair<Series, Series>> row_lattices() {
    std::vector<std::pair<Series, Series>> result;
    for (int j=0; j<=2; ++j) for (int l=0; l<=2; ++l) for (int c=0; c<=2; ++c)
        for (Bits x=0; x<(1U<<l); ++x)
        for (Bits y=0; y<(1U<<c); ++y)
        for (Bits z=0; z<(1U<<c); ++z) {
            Bits a = x<<2, b = z<<2, d = (polynomial_product(x,z) ^ (y<<l))<<2;
            if ((a % (1U<<(j+l))) || (b % (1U<<(l+c))) || (d % (1U<<(j+l+c)))) continue;
            Series H{}, Q{};
            put(H,0,1U<<j); put(H,4,1U<<l); put(H,8,1U<<c);
            put(H,1,x); put(H,2,y); put(H,5,z);
            put(Q,0,4U>>j); put(Q,4,4U>>l); put(Q,8,4U>>c);
            put(Q,1,a>>(j+l)); put(Q,2,d>>(j+l+c)); put(Q,5,b>>(l+c));
            for (int i=0; i<=4; ++i) {
                Bits f = 0;
                for (int u=0; u<=2; ++u) if (0<=i-u && i-u<=2) f ^= mul[H[u]][Q[i-u]];
                assert(f==(i==2?I:0));
            }
            result.emplace_back(H,Q);
        }
    return result;
}

int kernel_basis(const std::array<Bits,18>& columns, Bits* basis) {
    Bits pivots[27]{}, originals[27]{};
    int dimension = 0;
    for (int i=0; i<18; ++i) {
        Bits v=columns[i], original=1U<<i;
        for (int p=0; v; ++p) {
            if (!(v & (1U<<p))) continue;
            if (!pivots[p]) {
                pivots[p] = v;
                originals[p] = original;
                break;
            }
            v ^= pivots[p];
            original ^= originals[p];
        }
        if (!v) basis[dimension++]=original;
    }
    return dimension;
}

int main() {
    std::vector<std::pair<Bits,Bits>> group;
    for (Bits V=0; V<size; ++V) for (Bits W=0; W<size; ++W) {
        mul[V][W]=matrix_product(V,W);
        if (mul[V][W]==I) group.emplace_back(V,W);
    }
    auto bases = row_lattices();
    assert(group.size()==168 && bases.size()==129);
    std::uint64_t systems=0, total=0, rank_two=0;
    std::array<std::uint64_t,19> histogram{};
    for (const auto& [H,Q] : bases) {
        Bits transform[size]{};
        for (Bits X=0; X<size; ++X)
            for (int i=0; i<=2; ++i) for (int j=0; j<=2-i; ++j)
                transform[X] ^= mul[mul[H[i]][X]][Q[j]] << (9*(i+j));
        for (const auto& [V,W] : group) {
            Bits basis[9], base[9];
            std::array<Bits,18> columns{};
            for (int i=0; i<9; ++i) {
                Bits E=1U<<i;
                basis[i]=mul[mul[V][E]][W];
                base[i]=transform[basis[i]] ^ (E<<9);
                columns[i+9]=((transform[basis[i]] & 511) ^ E)<<18;
            }
            for (Bits S=0; S<size; ++S) {
                for (int i=0; i<9; ++i) {
                    Bits X=basis[i];
                    Bits correction=transform[mul[S][X]^mul[X][S]] & 511;
                    columns[i]=base[i] ^ (correction<<18);
                }
                Bits vectors[18];
                int dimension=kernel_basis(columns,vectors);
                ++systems;
                ++histogram[dimension];
                total += 1U<<dimension;
                for (Bits mask=1; mask<(1U<<dimension); ++mask) {
                    Bits A=0;
                    for (int j=0; j<dimension; ++j)
                        if (mask & (1U<<j)) A ^= vectors[j] & 511;
                    rank_two += mul[A][A]!=0;
                }
            }
        }
    }
    std::cout << "F2 N=1 D=2 systems " << systems << " stabilizer orders";
    for (int i=0; i<=18; ++i)
        if (histogram[i]) std::cout << " " << (1U<<i) << "x" << histogram[i];
    std::cout << "\nStabilizer sum " << total << " orbits " << total/512 << "\n";
    auto rank_one=total-systems-rank_two;
    std::cout << "By rank in units of c_N " << systems/(512*168) << " "
              << rank_one/(512*168) << " " << rank_two/(512*168) << "\n";
    assert(systems==129*168*512 && rank_one==88*168*512 && rank_two==8*168*512);
}
