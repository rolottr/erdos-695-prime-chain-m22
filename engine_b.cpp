#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <thread>
#include <vector>
using namespace std;
using u64 = uint64_t;
using u32 = uint32_t;
using u128 = __uint128_t;

// Engine B for Erdos #695 (completely independent implementation from Engine A):
// - Distinct threshold S (14.2e9 vs Engine A's 13.6e9) and inverted nibble packing (even odd-index in high nibble)
// - IEEE-754 double-precision Barrett modular multiplication for m < 2^50 (NO Montgomery arithmetic!)
//   Proof of exactness: for a,b < m < 2^50, (double)a and (double)b are exact (53-bit significand),
//   so |(double)a*(double)b*(1.0/(double)m) - ab/m| < 3*2^-53 * 2^50 = 3/8 < 1, hence ab - q*m in (-2m, 2m) subset (-2^51, 2^51),
//   uniquely determined by low 64 bits! Falls back to u128 % m for m >= 2^50.
// - Deterministic 12-prime Miller-Rabin {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} (NO Sinclair bases!)
// - Explicit iterative stack DFS + reverse chunk schedule!

struct Barrett50 {
    u64 m;
    double inv;
    bool fast;
    Barrett50(u64 mod) : m(mod), inv(1.0 / (double)mod), fast(mod < (1ULL << 50)) {}
    inline u64 mul(u64 a, u64 b) const {
        if (!fast) return (u64)((u128)a * b % m);
        u64 q = (u64)((double)a * (double)b * inv);
        int64_t r = (int64_t)(a * b - q * m);
        if (r < 0) r += (int64_t)m;
        if ((u64)r >= m) r -= (int64_t)m;
        if (r < 0) r += (int64_t)m;
        if ((u64)r >= m) r -= (int64_t)m;
        return (u64)r;
    }
};

static inline u64 powmod_b(u64 a, u64 e, const Barrett50& B) {
    u64 r = 1;
    a %= B.m;
    while (e) {
        if (e & 1) r = B.mul(r, a);
        a = B.mul(a, a);
        e >>= 1;
    }
    return r;
}

static inline bool is_prime_12_b(u64 n) {
    if (n < 2) return false;
    if ((n & 1ULL) == 0) return n == 2;
    if (n % 3 == 0) return n == 3;
    if (n % 5 == 0) return n == 5;
    if (n % 7 == 0) return n == 7;
    if (n % 11 == 0) return n == 11;
    if (n % 13 == 0) return n == 13;
    if (n % 17 == 0) return n == 17;
    if (n % 19 == 0) return n == 19;
    if (n % 23 == 0) return n == 23;
    if (n % 29 == 0) return n == 29;
    if (n % 31 == 0) return n == 31;
    if (n % 37 == 0) return n == 37;
    if (n % 41 == 0) return n == 41;
    if (n % 43 == 0) return n == 43;
    if (n % 47 == 0) return n == 47;
    if (n < 53ULL * 53ULL) return true;

    Barrett50 br(n);
    u64 d = n - 1;
    int s = __builtin_ctzll(d);
    d >>= s;
    static constexpr u32 BASES[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u32 a : BASES) {
        u64 x = powmod_b(a, d, br);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = br.mul(x, x);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

// Inverted nibble packing (even odd-index in high nibble, odd odd-index in low nibble)
struct InvNibbleHeights {
    vector<uint8_t> data;
    u64 n_odd;
    void init(u64 S) {
        n_odd = (S + 1) / 2;
        data.assign((n_odd + 1) / 2, 0x11);
        set(0, 0);
    }
    inline uint8_t get(u64 i) const {
        return (i & 1ULL) ? (data[i >> 1] & 0x0F) : (data[i >> 1] >> 4);
    }
    inline void set(u64 i, uint8_t v) {
        if (i & 1ULL) data[i >> 1] = (uint8_t)((data[i >> 1] & 0xF0) | (v & 0x0F));
        else          data[i >> 1] = (uint8_t)((data[i >> 1] & 0x0F) | (v << 4));
    }
};

int main(int argc, char** argv) {
    int H = (argc > 1) ? atoi(argv[1]) : 21;
    u64 B = (argc > 2) ? strtoull(argv[2], nullptr, 10) : 64750853277599ULL;
    u64 S = (argc > 3) ? strtoull(argv[3], nullptr, 10) : 1800000000ULL;
    auto t0 = chrono::steady_clock::now();

    vector<u64> L(H + 1, 0);
    L[H] = B;
    for (int k = H; k >= 2; --k) L[k - 1] = (L[k] - 1) / 2;

    InvNibbleHeights ph;
    ph.init(S);
    u64 sq = (u64)sqrtl((long double)S) + 1;
    for (u64 p = 3; p <= sq; p += 2) {
        if (ph.get(p >> 1)) {
            for (u64 j = p * p; j <= S; j += 2 * p) ph.set(j >> 1, 0);
        }
    }
    auto t1 = chrono::steady_clock::now();

    u64 min_h[25] = {};
    min_h[1] = 2;
    for (u64 i = 1; i < ph.n_odd; ++i) {
        uint8_t v = ph.get(i);
        if (!v) continue;
        int cur_h = v + 1;
        u64 q = 2 * i + 1;
        if (!min_h[cur_h]) min_h[cur_h] = q;
        if (q >= ph.n_odd) continue;
        uint8_t nv = (uint8_t)(v + 1);
        for (u64 idx = q; idx < ph.n_odd; idx += q) {
            uint8_t oldv = ph.get(idx);
            if (oldv && nv > oldv) {
                if (nv > 15) { cerr << "FATAL: height > 16 inside S at idx=" << idx << "!\n"; return 2; }
                ph.set(idx, nv);
            }
        }
    }
    auto t2 = chrono::steady_clock::now();
    cerr << "Engine B2 S=" << S << " sieve_s=" << fixed << setprecision(3)
         << chrono::duration<double>(t1 - t0).count()
         << " prop_s=" << chrono::duration<double>(t2 - t1).count() << "\n";

    int r_min = 2;
    while (r_min < H && L[r_min + 1] <= S) ++r_min;
    cerr << "Engine B2 r_min=" << r_min << " (L[r_min+1]=" << L[r_min + 1] << ")\n";

    mutex mtx;
    vector<u64> found_H;
    vector<u64> min_above(H + 1, UINT64_MAX);
    atomic<u64> mr_calls{0};

    const u64 CHUNK = 1500000ULL;
    u64 n_chunks = (ph.n_odd + CHUNK - 1) / CHUNK;
    atomic<u64> next_ch{0};

    auto worker = [&]() {
        vector<u64> loc_min(H + 1, UINT64_MAX);
        vector<u64> loc_found;
        vector<pair<int, u64>> stk;
        stk.reserve(64);
        u64 lmr = 0;

        auto push_dfs = [&](int d0, u64 p0) {
            stk.clear();
            stk.push_back({d0, p0});
            while (!stk.empty()) {
                auto [d, p] = stk.back();
                stk.pop_back();
                if (p < loc_min[d]) loc_min[d] = p;
                if (d == H) { loc_found.push_back(p); continue; }
                u64 cap = L[d + 1];
                u64 step = p << 1;
                for (u64 q = step + 1; q <= cap; q += step) {
                    ++lmr;
                    if (is_prime_12_b(q)) stk.push_back({d + 1, q});
                }
            }
        };

        while (true) {
            u64 rcid = next_ch.fetch_add(1);
            if (rcid >= n_chunks) break;
            u64 cid = n_chunks - 1 - rcid;
            u64 i0 = max((u64)1, cid * CHUNK);
            u64 i1 = min(ph.n_odd, (cid + 1) * CHUNK);
            for (u64 i = i0; i < i1; ++i) {
                uint8_t v = ph.get(i);
                if (!v) continue;
                int r = v + 1;
                if (r < r_min) continue;
                u64 q = 2 * i + 1;
                if (q > L[r]) continue;
                u64 cap = L[r + 1];
                u64 step = q << 1;
                u64 m0 = S / step + 1;
                u64 p = m0 * step + 1;
                u64 pure_cut = B >> (H - r);
                int rem_after = H - (r + 1);

                u64 lim1 = min(cap, pure_cut);
                for (; p <= lim1; p += step) {
                    ++lmr;
                    if (is_prime_12_b(p)) push_dfs(r + 1, p);
                }
                if (p <= cap) {
                    if (rem_after >= 11) {
                        for (; p <= cap; p += step) {
                            if ((p + 1) % 4290 != 0) continue;
                            ++lmr;
                            if (is_prime_12_b(p)) push_dfs(r + 1, p);
                        }
                    } else if (rem_after >= 9) {
                        for (; p <= cap; p += step) {
                            if ((p + 1) % 330 != 0) continue;
                            ++lmr;
                            if (is_prime_12_b(p)) push_dfs(r + 1, p);
                        }
                    } else if (rem_after >= 3) {
                        for (; p <= cap; p += step) {
                            if ((p + 1) % 30 != 0) continue;
                            ++lmr;
                            if (is_prime_12_b(p)) push_dfs(r + 1, p);
                        }
                    } else if (rem_after >= 1) {
                        for (; p <= cap; p += step) {
                            if ((p + 1) % 6 != 0) continue;
                            ++lmr;
                            if (is_prime_12_b(p)) push_dfs(r + 1, p);
                        }
                    } else {
                        for (; p <= cap; p += step) {
                            ++lmr;
                            if (is_prime_12_b(p)) push_dfs(r + 1, p);
                        }
                    }
                }
            }
        }
        mr_calls += lmr;
        lock_guard<mutex> lk(mtx);
        for (int k = 1; k <= H; ++k) if (loc_min[k] < min_above[k]) min_above[k] = loc_min[k];
        for (u64 x : loc_found) found_H.push_back(x);
    };

    thread tA(worker), tB(worker);
    tA.join(); tB.join();

    sort(found_H.begin(), found_H.end());
    found_H.erase(unique(found_H.begin(), found_H.end()), found_H.end());

    auto t3 = chrono::steady_clock::now();
    cout << "ENGINE=B2 H=" << H << " B=" << B << " S=" << S
         << " found_H=" << found_H.size() << " mr_calls=" << mr_calls.load()
         << " ext_s=" << fixed << setprecision(3) << chrono::duration<double>(t3 - t2).count()
         << " total_s=" << chrono::duration<double>(t3 - t0).count() << "\n";
    for (int k = 1; k <= H; ++k) {
        u64 best = min(min_h[k] ? min_h[k] : UINT64_MAX, min_above[k]);
        if (best < UINT64_MAX) cout << "MIN " << k << " " << best << "\n";
    }
    for (u64 x : found_H) cout << "HIT_H " << x << "\n";
    return 0;
}
