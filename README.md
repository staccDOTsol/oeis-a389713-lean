> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# oeis-a389713-lean

Standalone zero-import Lean `4.37.1` proof of exact growth bounds, gap parity, and kernel-verified 15-term prefix for [OEIS A389713](https://oeis.org/A389713) ([google-deepmind/formal-conjectures#12848](https://github.com/google-deepmind/formal-conjectures/pull/12848)):

> `a(1) = 3`; for `n >= 2`, `a(n)` is the smallest prime `p` such that `p - a(n - 1) + 1` is an earlier term of the sequence.

## Proved theorems (ALL `a, n : Nat`, zero gaps)

1. **`a389713_ge_three_and_step` & `a389713_strictMono`:** `3 <= a n`, `a n + 2 <= a (n + 1)`, and `i < j -> a i < a j`.
2. **`a389713_linear_lower`:** `2 * n + 3 <= a n` for all `n : Nat`.
3. **`a389713_le_double_pred` & `a389713_exp_upper`:** `a (n + 1) <= 2 * a n - 1` and `a n <= 2^(n + 1) + 1` for all `n : Nat`.
4. **`a389713_gap_even_and_mem`:** Every consecutive gap `a (n + 1) - a n` is even and equals `a k - 1` for some `k <= n`.
5. **`a389713_prefix_15_ok`:** Kernel-verified exact check of the first `15` terms `[3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]` (`[propext, Classical.choice]`).

## Honest scope

- **Proved:** Exact linear lower bound, doubling/exponential upper bounds, gap parity, and kernel-verified 15-term prefix.
- **Open:** Whether the sequence is infinite (computationally alive through `n = 4,999`, `a(4,999) = 85,093`) remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA389713.lean
shasum -a 256 -c SHA256SUMS.txt
```

- Lean `4.37.1` (`-DautoImplicit=false`): `0` errors, `0` warnings, `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`.
- `#print axioms`: `a389713_prefix_15_ok` uses `[propext, Classical.choice]`; all other `7/8` exported theorems strictly `[propext, Classical.choice, Quot.sound]`.

## Author

Solo formalization by [@staccoverflow](https://x.com/staccoverflow).
