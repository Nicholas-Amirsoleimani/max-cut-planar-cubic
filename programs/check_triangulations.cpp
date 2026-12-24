// Checks the theorems of the paper on all simple plane triangulations with at most NMAX vertices, from the definitions.
//   c++ -O2 -std=c++17 -o check_triangulations programs/check_triangulations.cpp && ./check_triangulations [NMAX [FAULT]]
// NMAX = 11 (the default) takes a few seconds, 12 less than a minute, 13 some minutes.  The program ends with "violations: 0".
// FAULT = 1, 2 or 3 checks a wrong statement instead, so that violations must appear with NMAX = 12:
//   1: lambda - 5 in place of lambda - 4 in Theorem 1.2;   2: ten in place of nine vertices in Lemma 3.2;   3: 5n/4 in place of 5n/4 - 1 in Theorem 1.1.
// For every triangulation H and every even set T:
//   Theorem 1.2:  4 t(H,T) <= 2N + max(0, lambda - 4);   Lemma 3.1(c): different leaves are disjoint.
// Lemma 3.2: every face S such that all vertices outside S have degree at least 5 leaves at least 9 vertices outside S.
// Theorem 1.1, for n = 2N - 4 <= 20: the largest cut of the dual graph, by going through all partitions of its vertices.
// The triangulations on N + 1 vertices come from those on N vertices: a new vertex of degree 3, 4 or 5 in the place of 0, 1 or 2 edges.
// (Every triangulation has a vertex of degree 3, 4 or 5 that can be taken out in this way.)  Known numbers: 1, 1, 2, 5, 14, 50, 233, 1249, 7595, 49566.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>
#include <vector>
using namespace std;
typedef unsigned Set;                                   // a set of vertices
const int M = 14;
struct Tri { int n; signed char third[M][M]; };         // third[a][b] = the third vertex of the face on the left of a -> b, or -1

void face(Tri &h, int a, int b, int c) { h.third[a][b] = c; h.third[b][c] = a; h.third[c][a] = b; }

vector<signed char> canonical(const Tri &h) {           // the least code over all starting edges and both orientations
    vector<signed char> best, code;
    for (int mirror = 0; mirror < 2; mirror++) for (int a = 0; a < h.n; a++) for (int b = 0; b < h.n; b++) {
        if (h.third[a][b] < 0) continue;
        int label[M], vertex[M], first[M], k = 2;
        fill(label, label + M, -1);
        label[a] = 0; vertex[0] = a; first[0] = b;
        label[b] = 1; vertex[1] = b; first[1] = a;
        code.clear();
        for (int i = 0; i < k; i++) {
            int v = vertex[i], w = first[i];
            do {
                if (label[w] < 0) { label[w] = k; vertex[k] = w; first[k++] = v; }
                code.push_back(label[w]);
                w = mirror ? h.third[w][v] : h.third[v][w];
            } while (w != first[i]);
            code.push_back(-1);
        }
        if (best.empty() || code < best) best = code;
    }
    return best;
}

Set nb[M];                                              // the neighbors in the current triangulation
Set component(Set in, Set c) {
    for (Set old = 0; old != c;) { old = c; for (int v = 0; v < M; v++) if (old >> v & 1) c |= nb[v] & in; }
    return c;
}

vector<Set> leaves(int n) {                             // the sides of separating triangles that contain no other side
    Set all = (1u << n) - 1;
    set<Set> sides;
    for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) for (int c = b + 1; c < n; c++)
        if ((nb[a] >> b & 1) && (nb[a] >> c & 1) && (nb[b] >> c & 1)) {
            Set rest = all & ~(1u << a | 1u << b | 1u << c), one = rest ? component(rest, rest & -rest) : 0;
            if (one != rest) for (Set left = rest; left;) { Set k = component(rest, left & -left); sides.insert(k); left &= ~k; }
        }
    vector<Set> out;
    for (Set a : sides) if (none_of(sides.begin(), sides.end(), [&](Set b) { return b != a && !(b & ~a); })) out.push_back(a);
    return out;
}

int largestCut(const Tri &h) {                          // of the dual graph
    vector<vector<int>> number(h.n, vector<int>(h.n, -1)), adj;
    int n = 0;
    for (int a = 0; a < h.n; a++) for (int b = 0; b < h.n; b++) if (h.third[a][b] >= 0 && number[a][b] < 0) {
        int c = h.third[a][b];
        number[a][b] = number[b][c] = number[c][a] = n++;
    }
    adj.resize(n);
    for (int a = 0; a < h.n; a++) for (int b = 0; b < h.n; b++) if (h.third[a][b] >= 0) adj[number[a][b]].push_back(number[b][a]);
    vector<int> side(n, 0);
    int cut = 0, best = 0;
    for (Set g = 1; g < 1u << (n - 1); g++) {           // Gray code
        int v = __builtin_ctz(g);
        for (int w : adj[v]) cut += side[w] == side[v] ? 1 : -1;
        side[v] ^= 1;
        best = max(best, cut);
    }
    return best;
}

int main(int argc, char **argv) {
    int nmax = argc > 1 ? atoi(argv[1]) : 11;
    int fault = argc > 2 ? atoi(argv[2]) : 0;
    if (nmax < 4 || nmax >= M || fault < 0 || fault > 3) return 1;
    Tri k4; k4.n = 4; memset(k4.third, -1, sizeof k4.third);
    face(k4, 0, 1, 2); face(k4, 0, 2, 3); face(k4, 0, 3, 1); face(k4, 1, 3, 2);
    vector<Tri> now{k4};
    long long pairs = 0, many = 0, equal = 0, bad = 0, graphs = 0, small[M] = {0};
    for (int n = 4;; n++) {
        for (const Tri &h : now) {
            vector<Set> E;
            for (int a = 0; a < n; a++) { nb[a] = 0; for (int b = 0; b < n; b++) if (h.third[a][b] >= 0) { nb[a] |= 1u << b; if (a < b) E.push_back(1u << a | 1u << b); } }
            for (int a = n; a < M; a++) nb[a] = 0;
            if ((int)E.size() != 3 * n - 6) bad++;
            vector<signed char> t(1u << n, -1);         // t[T] = least number of edges of a T-join, for all even T
            vector<Set> even{0};
            t[0] = 0;
            for (size_t i = 0; i < even.size(); i++) for (Set e : E) if (t[even[i] ^ e] < 0) { t[even[i] ^ e] = t[even[i]] + 1; even.push_back(even[i] ^ e); }
            if (even.size() != 1u << (n - 1)) bad++;
            vector<Set> L = leaves(n);
            for (size_t i = 0; i < L.size(); i++) for (size_t j = 0; j < i; j++) if (L[i] & L[j]) bad++;
            for (Set T : even) {
                int lambda = count_if(L.begin(), L.end(), [&](Set a) { return !(a & ~T); });
                pairs++;
                if (4 * t[T] > 2 * n + max(0, lambda - (fault == 1 ? 5 : 4))) bad++;
                if (lambda >= 5) { many++; equal += 4 * t[T] == 2 * n + lambda - 4; }
            }
            int least = n;
            Set odd = 0, low = 0;                       // vertices of odd degree, vertices of degree at most 4
            for (int v = 0; v < n; v++) { int d = __builtin_popcount(nb[v]); least = min(least, d); if (d & 1) odd |= 1u << v; if (d < 5) low |= 1u << v; }
            for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) for (int c : {h.third[a][b], h.third[b][a]})
                if (c > b && !(low & ~(1u << a | 1u << b | 1u << c))) { small[n - 3]++; if (n - 3 < (fault == 2 ? 10 : 9)) bad++; }
            if (least >= 4 && 2 * n - 4 <= 20) {
                int m = 2 * n - 4, cut = largestCut(h);
                graphs++;
                if (cut != 3 * m / 2 - t[odd] || (4 * cut < 5 * m - (fault == 3 ? 0 : 4) && 38 * cut < 47 * m)) bad++;
            }
        }
        printf("N = %2d: %zu triangulations\n", n, now.size());
        fflush(stdout);
        if (n == nmax) break;
        set<vector<signed char>> seen;
        vector<Tri> next;
        for (const Tri &h : now) for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) if (h.third[a][b] >= 0) for (int out = 0; out < 3; out++) {
            // the neighbors of a in order: v[0], v[1] = b, v[2], v[3]; take out the edges from a to v[1], ..., v[out]
            int v[4] = {h.third[b][a], b, h.third[a][b], 0};
            v[3] = h.third[a][v[2]];
            if (out == 2 && (v[3] == v[0] || v[3] == b)) continue;
            Tri g = h;
            g.n = n + 1;
            for (int i = 1; i <= out; i++) g.third[a][v[i]] = g.third[v[i]][a] = -1;
            int lo = out ? 0 : 1, hi = out ? out + 1 : 2;
            face(g, a, v[lo], n);
            for (int i = lo; i < hi; i++) face(g, v[i], v[i + 1], n);
            face(g, v[hi], a, n);
            if (seen.insert(canonical(g)).second) next.push_back(g);
        }
        now.swap(next);
    }
    printf("Theorem 1.2: %lld pairs (H,T), lambda >= 5 in %lld of them, there with equality in %lld\n", pairs, many, equal);
    printf("Theorem 1.1: %lld graphs with n <= 20\n", graphs);
    printf("Lemma 3.2: pairs (H,S) by the number of vertices outside S:");
    for (int i = 1; i <= nmax - 3; i++) printf(" %d:%lld", i, small[i]);
    printf("\nviolations: %lld\n", bad);
    return bad != 0;
}
