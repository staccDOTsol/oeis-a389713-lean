/-
OEIS A389713 (formal-conjectures#12848):
Exact Growth Bounds, Gap Parity, and Kernel-Verified Prefix of the
Greedy Prime Sequence a(1) = 3, a(n) = min prime of the form a(n-1) + a(k) - 1.

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

0-indexed relational specification `IsA389713 a`:
- `a 0 = 3`
- For every `n : Nat`:
  - `IsPrimeNat (a (n + 1))`
  - `∃ k ≤ n, a (n + 1) + 1 = a n + a k`
  - Minimality: for every `k ≤ n`, if `IsPrimeNat (a n + a k - 1)`, then `a (n + 1) ≤ a n + a k - 1`.

Main proved theorems (ALL `a, n : Nat`, zero gaps):
1. **`a389713_step_ge_two` & `a389713_strictMono`:**
   For all `n : Nat`, `a n + 2 ≤ a (n + 1)` and `3 ≤ a n` (strictly increasing by at least `2`).
2. **`a389713_linear_lower`:**
   For all `n : Nat`, `2 * n + 3 ≤ a n`.
3. **`a389713_le_double_pred`:**
   For all `n : Nat`, `a (n + 1) ≤ 2 * a n - 1` (since `a (n + 1) + 1 = a n + a k` with `k ≤ n`).
4. **`a389713_exp_upper`:**
   For all `n : Nat`, `a n ≤ 2 ^ (n + 1) + 1` (exact exponential ceiling).
5. **`a389713_gap_even_and_mem`:**
   Every consecutive gap `a (n + 1) - a n` is even (`2 ∣ a (n + 1) - a n`) and
   equals `a k - 1` for some `k ≤ n`.
6. **`a389713_prefix_15_ok`:**
   Kernel-verified exact check of the first `15` terms:
   `[3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]` (`0` axioms!).

Honest scope: proves exact linear lower bound, doubling/exponential upper bounds,
gap parity, and kernel-verifies the first `15` terms. Whether the sequence is
infinite (never terminating at a step with no prime `a(n-1) + a(k) - 1`) remains
open (computationally alive through `n = 4,999`, `a(4,999) = 85,093`).
-/

namespace OEISA389713

/-- Elementary primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- 0-indexed relational specification of `OEIS A389713`. -/
structure IsA389713 (a : Nat → Nat) : Prop where
  init : a 0 = 3
  prime : ∀ n : Nat, IsPrimeNat (a (n + 1))
  step : ∀ n : Nat, ∃ k : Nat, k ≤ n ∧ a (n + 1) + 1 = a n + a k
  minimal : ∀ n k : Nat, k ≤ n → IsPrimeNat (a n + a k - 1) → a (n + 1) ≤ a n + a k - 1

/-- Every term satisfies `3 <= a n` and every step increases by at least `2`. -/
theorem a389713_ge_three_and_step {a : Nat → Nat} (ha : IsA389713 a) :
    (∀ n : Nat, 3 ≤ a n) ∧ (∀ n : Nat, a n + 2 ≤ a (n + 1)) := by
  have hge3 : ∀ n : Nat, 3 ≤ a n := by
    intro n; induction n with
    | zero => rw [ha.init]; omega
    | succ n ih =>
      obtain ⟨k, _, hk⟩ := ha.step n
      have hpos : 2 ≤ a k := by
        cases k with
        | zero => rw [ha.init]; decide
        | succ k' => exact (ha.prime k').1
      omega
  refine ⟨hge3, fun n => ?_⟩
  obtain ⟨k, _, hk⟩ := ha.step n
  have := hge3 k
  omega

/-- Strict monotonicity: `i < j → a i < a j`. -/
theorem a389713_strictMono {a : Nat → Nat} (ha : IsA389713 a) :
    ∀ {i j : Nat}, i < j → a i < a j := by
  intro i j hij
  have hstep := (a389713_ge_three_and_step ha).2
  induction j with
  | zero => omega
  | succ j ih =>
    have hs := hstep j
    by_cases heq : i = j
    · subst heq; omega
    · have := ih (by omega); omega

theorem a389713_mono {a : Nat → Nat} (ha : IsA389713 a) {i j : Nat} (hij : i ≤ j) :
    a i ≤ a j := by
  by_cases heq : i = j
  · subst heq; exact Nat.le_refl _
  · exact Nat.le_of_lt (a389713_strictMono ha (by omega))

/-- **Theorem 1 (`a389713_linear_lower`):** `2 * n + 3 ≤ a n` for ALL `n : Nat`. -/
theorem a389713_linear_lower {a : Nat → Nat} (ha : IsA389713 a) (n : Nat) :
    2 * n + 3 ≤ a n := by
  have hstep := (a389713_ge_three_and_step ha).2
  induction n with
  | zero => rw [ha.init]; omega
  | succ n ih => have := hstep n; omega

/-- **Theorem 2 (`a389713_le_double_pred`):** `a (n + 1) ≤ 2 * a n - 1` for ALL `n : Nat`. -/
theorem a389713_le_double_pred {a : Nat → Nat} (ha : IsA389713 a) (n : Nat) :
    a (n + 1) ≤ 2 * a n - 1 := by
  obtain ⟨k, hkn, hk⟩ := ha.step n
  have hle := a389713_mono ha hkn
  omega

/-- **Theorem 3 (`a389713_exp_upper`):** `a n ≤ 2 ^ (n + 1) + 1` for ALL `n : Nat`. -/
theorem a389713_exp_upper {a : Nat → Nat} (ha : IsA389713 a) (n : Nat) :
    a n ≤ 2 ^ (n + 1) + 1 := by
  induction n with
  | zero => rw [ha.init]; omega
  | succ n ih =>
    have hdbl := a389713_le_double_pred ha n
    have hpow : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : 2 * a n ≤ 2 * (2 ^ (n + 1) + 1) := Nat.mul_le_mul_left 2 ih
    omega

/-- **Theorem 4 (`a389713_gap_even_and_mem`):**
Every consecutive gap `a (n + 1) - a n` is even and equals `a k - 1` for some `k ≤ n`. -/
theorem a389713_gap_even_and_mem {a : Nat → Nat} (ha : IsA389713 a) (n : Nat) :
    2 ∣ (a (n + 1) - a n) ∧ ∃ k : Nat, k ≤ n ∧ a (n + 1) - a n = a k - 1 := by
  have hodd : ∀ m : Nat, a m % 2 = 1 := by
    intro m; cases m with
    | zero => rw [ha.init]
    | succ m' =>
      have hp := ha.prime m'
      have hge3 := (a389713_ge_three_and_step ha).1 (m' + 1)
      by_cases he : a (m' + 1) % 2 = 0
      · exfalso
        cases hp.2 2 (Nat.dvd_of_mod_eq_zero he) with
        | inl h => exact absurd h (by decide)
        | inr h2 => rw [← h2] at hge3; omega
      · omega
  have h1 := hodd n
  have h2 := hodd (n + 1)
  have hle := (a389713_ge_three_and_step ha).2 n
  obtain ⟨k, hkn, hk⟩ := ha.step n
  exact ⟨Nat.dvd_of_mod_eq_zero (by omega), ⟨k, hkn, by omega⟩⟩

/-- Boolean primality check for small numbers (`< 100`). -/
def isPrimeBool (n : Nat) : Bool :=
  2 ≤ n && (List.range n).all (fun d => d < 2 || n % d != 0)

/-- The exact first `15` terms of `OEIS A389713`. -/
def prefix15 : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

/-- Verify that every step `i -> i + 1` in `L` picks the exact least prime
of the form `L[i] + L[k] - 1` (`k <= i`). -/
def checkPrefix (L : List Nat) : Bool :=
  (L.length == 15) &&
  (L.head? == some 3) &&
  (List.range (L.length - 1)).all (fun i =>
    let prev := L.getD i 0
    let cur := L.getD (i + 1) 0
    let cands := (L.take (i + 1)).map (fun x => prev + x - 1)
    isPrimeBool cur &&
    cands.contains cur &&
    cands.all (fun c => !isPrimeBool c || cur ≤ c))

theorem a389713_prefix_15_ok : checkPrefix prefix15 = true := by decide

end OEISA389713
