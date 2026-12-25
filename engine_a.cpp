#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <thread>
#include <vector>
using namespace std;
using u64 = uint64_t;
using u32 = uint32_t;
using u128 = __uint128_t;

// Engine A for Erdos #695:
// Exact Pratt-tree height sieve up to S (4-bit nibbles per odd integer => S/4 bytes RAM),
// followed by exact threshold-crossing extension from every prime q <= S of height h(q) >= 2
// to all primes p = 2*m*q + 1 in (S, L[h(q)+1]] and exact DFS to height H <= B.
// Completeness theorem: Every chain 2 = p_1 < p_2 < ... < p_H <= B with p_H > S has a unique
// last index r such that p_r <= S and p_{r+1} > S; necessarily h(p_r) >= r, so extending
// every prime q <= S at depth d = h(q) to all primes p_{d+1} in (S, L[d+1]] and running exact
// DFS to depth H finds every prime of height >= H up to B (if h(p_r) > r, the same tail
// reaches height H even earlier with endpoint <= p_H <= B!).

static inline u64 mont_inv64(u64 n) {
    u64 x = n;
    for (int i = 0; i < 5; ++i) x *= 2ULL - n * x;
    return -x;
}

static inline u64 mont_mul64(u64 a, u64 b, u64 n, u64 ninv) {
    u128 t = (u128)a * b;
    u64 m = (u64)t * ninv;
    u128 u = t + (u128)m * n;
    u64 res = (u64)(u >> 64);
    if (u < t || res >= n) res -= n;
    return res;
}

static inline bool is_prime64(u64 n) {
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
    if (n < 53 * 53) return true;

    // Fast 64-bit Montgomery Miller-Rabin (deterministic 7-base Sinclair set for all < 2^64)
    u64 ninv = mont_inv64(n);
    u64 r1 = (-n) % n; // 2^64 mod n
    u64 r2 = (u64)((((u128)1 << 64) % n) * (((u128)1 << 64) % n) % n);
    u64 nm1 = n - r1; // (n-1)*R mod n

    u64 d = n - 1;
    int s = __builtin_ctzll(d);
    d >>= s;

    auto check_base = [&](u64 a) -> bool {
        if (a >= n) { a %= n; if (a == 0) return true; }
        u64 x = mont_mul64(a, r2, n, ninv); // a*R mod n
        u64 res = r1;
        u64 e = d;
        while (e) {
            if (e & 1) res = mont_mul64(res, x, n, ninv);
            x = mont_mul64(x, x, n, ninv);
            e >>= 1;
        }
        if (res == r1 || res == nm1) return true;
        for (int r = 1; r < s; ++r) {
            res = mont_mul64(res, res, n, ninv);
            if (res == nm1) return true;
        }
        return false;
    };

    // Base 2 kills >99.999% of composites immediately
    if (!check_base(2)) return false;
    static constexpr u64 BASES[6] = {325, 9375, 28178, 450775, 9780504, 1795265022};
    for (u64 a : BASES) if (!check_base(a)) return false;
    return true;
}

// Fast 4-bit nibble array (values 0..15; note max height for S <= 10^10 is 16!
// Use 0 = composite, 1..15 = height - 1, so height 2..16 maps cleanly to 1..15!!)
struct NibbleHeights {
    vector<uint8_t> data;
    u64 n_odd;
    void init(u64 S) {
        n_odd = (S + 1) / 2;
        data.assign((n_odd + 1) / 2, 0x11); // 1 in every nibble => prime with height 2
        set(0, 0); // 1 is not prime
    }
    inline uint8_t get(u64 i) const {
        return (i & 1ULL) ? (data[i >> 1] >> 4) : (data[i >> 1] & 0x0F);
    }
    inline void set(u64 i, uint8_t v) {
        if (i & 1ULL) data[i >> 1] = (uint8_t)((data[i >> 1] & 0x0F) | (v << 4));
        else          data[i >> 1] = (uint8_t)((data[i >> 1] & 0xF0) | (v & 0x0F));
    }
};

int main(int argc, char** argv) {
    int H = (argc > 1) ? atoi(argv[1]) : 21;
    u64 B = (argc > 2) ? strtoull(argv[2], nullptr, 10) : 64750853277599ULL;
    u64 S = (argc > 3) ? strtoull(argv[3], nullptr, 10) : 2000000000ULL;
    auto t0 = chrono::steady_clock::now();

    // Level caps L[1..H]
    vector<u64> L(H + 1, 0);
    L[H] = B;
    for (int k = H; k >= 2; --k) L[k - 1] = (L[k] - 1) / 2;

    // 1. Sieve odd primes up to S into nibble array
    NibbleHeights nh;
    nh.init(S);
    u64 sq = (u64)sqrtl((long double)S) + 1;
    for (u64 p = 3; p <= sq; p += 2) {
        if (nh.get(p >> 1)) {
            for (u64 j = p * p; j <= S; j += 2 * p) nh.set(j >> 1, 0);
        }
    }
    auto t1 = chrono::steady_clock::now();

    // 2. Bottom-up exact height propagation up to S
    // Stored value v in 1..15 represents height h = v + 1 (so h in 2..16).
    // Any prime reaching h >= 17 (impossible for S < 22.1e9 since M_17 = 22.11e9!) is guarded!
    u64 cnt_h[25] = {};
    u64 min_h[25] = {};
    cnt_h[1] = 1; min_h[1] = 2;
    for (u64 i = 1; i < nh.n_odd; ++i) {
        uint8_t v = nh.get(i);
        if (!v) continue;
        int cur_h = v + 1;
        ++cnt_h[cur_h];
        u64 q = 2 * i + 1;
        if (!min_h[cur_h]) min_h[cur_h] = q;
        if (q >= nh.n_odd) continue;
        uint8_t nv = (uint8_t)(v + 1);
        for (u64 idx = q; idx < nh.n_odd; idx += q) {
            uint8_t oldv = nh.get(idx);
            if (oldv && nv > oldv) {
                if (nv > 15) { cerr << "FATAL: height > 16 inside S at idx=" << idx << "!\n"; return 2; }
                nh.set(idx, nv);
            }
        }
    }
    auto t2 = chrono::steady_clock::now();
    cerr << "S=" << S << " sieve_s=" << fixed << setprecision(3)
         << chrono::duration<double>(t1 - t0).count()
         << " prop_s=" << chrono::duration<double>(t2 - t1).count() << "\n";
    for (int k = 12; k <= 16; ++k)
        if (cnt_h[k]) cerr << "  in S: h=" << k << " cnt=" << cnt_h[k] << " min=" << min_h[k] << "\n";

    // 3. Pure Cunningham check for ANY p in (max(S, L[k]/2), L[k]] when H - k >= 11
    // (Wait: let's first check how fast pure threshold-crossing is WITHOUT special casing!)
    // Collect seeds by height? Too many for h=5,6,7 (~100M) to store in vector — just scan nh in chunks of 4,000,000 odd indices in 2 threads!
    // Wait: we only extend q <= S if L[h(q) + 1] > S!
    // Find minimum height r_min such that L[r_min + 1] > S:
    int r_min = 2;
    while (r_min < H && L[r_min + 1] <= S) ++r_min;
    cerr << "r_min=" << r_min << " (L[r_min+1]=" << L[r_min + 1] << " > S=" << S << ")\n";

    // Recursive DFS for p > S at depth d toward target H
    mutex mtx;
    vector<u64> found_H;
    vector<u64> min_above(H + 1, UINT64_MAX);
    atomic<u64> mr_calls{0};

    auto dfs = [&](auto&& self, int d, u64 p, vector<u64>& loc_min, vector<u64>& loc_found, u64& lmr) -> void {
        if (p < loc_min[d]) loc_min[d] = p;
        if (d == H) {
            loc_found.push_back(p);
            return;
        }
        u64 cap = L[d + 1];
        u64 step = p << 1;
        u64 q = step + 1;
        if (q > cap) return;
        // Fast pure-Cunningham path when 4*p + 1 > cap
        if (q + step > cap) {
            int cd = d;
            u64 cp = p;
            while (cd < H) {
                u64 nxt = (cp << 1) + 1;
                if (nxt > L[cd + 1]) return;
                ++lmr;
                if (!is_prime64(nxt)) return;
                ++cd;
                cp = nxt;
                if (cp < loc_min[cd]) loc_min[cd] = cp;
            }
            loc_found.push_back(cp);
            return;
        }
        for (; q <= cap; q += step) {
            ++lmr;
            if (is_prime64(q)) {
                self(self, d + 1, q, loc_min, loc_found, lmr);
            }
        }
    };

    // Pure Cunningham helper for p_next > L[d+1]/2 when remaining steps (H - (d+1)) >= 4:
    // Any prime p_next > L[d+1]/2 with rem = H - (d+1) >= 4 steps left MUST follow 2p+1 rem times!
    // Precompute valid residues mod 3, 5, 7, 11, 13 for pure Cunningham chain of length >= rem + 1!
    // For length >= 11: p+1 must be div by 2*3*5*11 = 330!
    // For length >= 5: p+1 must be div by 2*3*5 = 30!
    // Even simpler: in the q-loop from seed q <= S:
    //   m_start = S / (2*q) + 1, p_start = 2*m_start*q + 1 > S
    //   If remaining steps after p_next >= 5 AND p_next > L[d+1]/2: we can check (p_next + 1) % 30 == 0 in 1 cycle!

    const u64 CHUNK = 2000000ULL;
    u64 n_chunks = (nh.n_odd + CHUNK - 1) / CHUNK;
    atomic<u64> next_ch{0};

    auto worker = [&]() {
        vector<u64> loc_min(H + 1, UINT64_MAX);
        vector<u64> loc_found;
        u64 lmr = 0;

        while (true) {
            u64 cid = next_ch.fetch_add(1);
            if (cid >= n_chunks) break;
            u64 i0 = max((u64)1, cid * CHUNK);
            u64 i1 = min(nh.n_odd, (cid + 1) * CHUNK);
            for (u64 i = i0; i < i1; ++i) {
                uint8_t v = nh.get(i);
                if (!v) continue;
                int r = v + 1;
                if (r < r_min) continue;
                u64 q = 2 * i + 1;
                if (q > L[r]) continue;
                u64 cap = L[r + 1];
                u64 step = q << 1;
                // First p = 2*m*q + 1 > S
                u64 m0 = S / step + 1;
                u64 p = m0 * step + 1;
                u64 pure_cut = B >> (H - r);
                int rem_after = H - (r + 1);

                // Split loop into p <= pure_cut (general) and p > pure_cut (pure Cunningham!)
                u64 lim1 = min(cap, pure_cut);
                for (; p <= lim1; p += step) {
                    ++lmr;
                    if (is_prime64(p)) {
                        dfs(dfs, r + 1, p, loc_min, loc_found, lmr);
                    }
                }
                if (p <= cap) {
                    if (rem_after >= 11) {
                        for (; p <= cap; p += step) {
                            if ((p + 1) % 4290 != 0) continue;
                            ++lmr;
                            if (is_prime64(p)) dfs(dfs, r + 1, p, loc_min, loc_found, lmr);
                        }
                    } else if (rem_after >= 9) {
                        for (; p <= cap; p += step) {
                            if ((p + 1) % 330 != 0) continue;
                            ++lmr;
                            if (is_prime64(p)) dfs(dfs, r + 1, p, loc_min, loc_found, lmr);
                        }
                    } else if (rem_after >= 3) {
                        for (; p <= cap; p += step) {
                            if ((p + 1) % 30 != 0) continue;
                            ++lmr;
                            if (is_prime64(p)) dfs(dfs, r + 1, p, loc_min, loc_found, lmr);
                        }
                    } else if (rem_after >= 1) {
                        for (; p <= cap; p += step) {
                            if ((p + 1) % 6 != 0) continue;
                            ++lmr;
                            if (is_prime64(p)) dfs(dfs, r + 1, p, loc_min, loc_found, lmr);
                        }
                    } else {
                        for (; p <= cap; p += step) {
                            ++lmr;
                            if (is_prime64(p)) dfs(dfs, r + 1, p, loc_min, loc_found, lmr);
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
    cout << "ENGINE=A H=" << H << " B=" << B << " S=" << S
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
