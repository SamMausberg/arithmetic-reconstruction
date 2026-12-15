// Local certificates for the sparsity criterion. Compile with c++ -O3 -std=c++17.
// For each word containing 0,1,...,f-1 take the greedy positions for the minor.
#include <algorithm>
#include <iostream>
#include <array>
#include <vector>

using namespace std;
using Value = long long;
using Row = vector<Value>;
using Matrix = vector<Row>;
using Word = vector<int>;
constexpr int p = 65537;

Value power(Value x, Value n) {
    Value a = 1;
    for (; n; n /= 2, x = x*x%p)
        if (n%2) a = a*x%p;
    return a;
}
Value z(Value i) { return power(3,i*i*i*i); }

int determinant(Matrix &M) {
    int n = M.size();
    Value det = 1;
    for (int k = 0; k < n; k++) {
        int r = k;
        while (r < n && !M[r][k]) r++;
        if (r == n) return 0;
        if (r != k) {
            swap(M[r], M[k]);
            det = p-det;
        }
        det = det*M[k][k]%p;
        Value inverse = power(M[k][k], p-2);
        for (int i = k+1; i < n; i++) {
            Value a = p - M[i][k]*inverse%p;
            for (int j = k+1; j < n; j++) M[i][j] = (M[i][j] + a*M[k][j])%p;
        }
    }
    return det;
}

struct Term { Word word, chosen; };
vector<Term> generators(int a, int d, int f) {
    vector<Term> out;
    Word word(a);
    while (true) {
        Word chosen;
        for (int i = 0; i < a; i++)
            if (int(chosen.size()) < f && word[i] == int(chosen.size()))
                chosen.push_back(i);
        if (int(chosen.size()) == f) out.push_back({word, chosen});
        int i = a-1;
        while (i >= 0 && ++word[i] == d) word[i--] = 0;
        if (i < 0) break;
    }
    return out;
}

int check(int d, int a, int s) {
    int f = max(0, a-d+1);
    auto terms = generators(a,d,f);
    int n = terms.size();
    Matrix M(n, Row(n));
    for (int l = 0; l < n; l++) {
        Matrix y(a,Row(d));
        for (int i = 0; i < a; i++)
            for (int j = 0; j < d; j++)
                y[i][j] = power(z(32+d*l+j)+p-z(d*i+j),s);
        for (int k = 0; k < n; k++) {
            auto &[word,chosen] = terms[k];
            Matrix minor(f, Row(f));
            for (int i = 0; i < f; i++)
                for (int j = 0; j < f; j++) minor[i][j] = y[chosen[i]][j];
            Value v = determinant(minor);
            for (int i = 0; i < a; i++)
                if (!binary_search(chosen.begin(),chosen.end(),i)) v = v*y[i][word[i]]%p;
            M[l][k] = v;
        }
    }
    int det = determinant(M);
    cout << d << " " << a << " " << s << " " << n << " " << det << endl;
    return det;
}

int main() {
    const array<int,4> first{20098,7620,24323,46687};
    const array<int,4> expected{46605,63881,48221,41356};
    array<int,4> residues{1,1,1,1};
    cout << "d a s order determinant" << endl;
    for (int s = 3; s <= 63; s += 2) {
        for (int a = 4; a <= 7; a++) {
            Value det = check(4,a,s);
            if (det == 0 || (s == 3 && det != first[a-4])) return 1;
            residues[a-4] = det*residues[a-4]%p;
        }
    }
    cout << "Products mod " << p << endl;
    for (int value : residues) cout << value << endl;
    return residues == expected ? 0 : 1;
}
