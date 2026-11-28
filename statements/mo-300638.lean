import Mathlib

/-!
# Initial values for Inkeri's primality test for Fermat numbers

Source: https://mathoverflow.net/questions/300638 (CC BY-SA 4.0).

Inkeri's test: `F_m = 2^(2^m) + 1` (`m ≥ 2`) is prime iff `F_m` divides `v_{2^m - 2}`, where `v_0 = 8` and
`v_i = v_{i-1}² - 2`. Claim: with `a_n = 62 a_{n-1} - a_{n-2}` (`a_1 = 8`, `a_2 = 488`) and
`b_n = 482 b_{n-1} - b_{n-2}` (`b_1 = 22`, `b_2 = 10582`), every member of `{a_n}` and `{b_n}` can be
used as the initial value `v_0` of Inkeri's test.

We state the claim.

Formalization notes:
* The sequences are any `a, b : ℕ → ℤ` with the given initial terms and recursions (indices from 1).
* `v_{2^m - 2}` is the `(2^m - 2)`-fold iterate of `v ↦ v² - 2` at `v_0`.
* Checked for `v_0 ∈ {a_1, …, a_5, b_1, …, b_5}` and `2 ≤ m ≤ 11`: the criterion is correct (it reports
  `F_2, F_3, F_4` prime and `F_5, …, F_11` composite).
-/

namespace OMA.S_mo_300638

/-- Every `a_n` and `b_n` is a valid initial value for Inkeri's test. -/
theorem main : ∀ a b : ℕ → ℤ, a 1 = 8 → a 2 = 488 → (∀ n, 3 ≤ n → a n = 62 * a (n - 1) - a (n - 2)) →
    b 1 = 22 → b 2 = 10582 → (∀ n, 3 ≤ n → b n = 482 * b (n - 1) - b (n - 2)) →
    ∀ v₀ : ℤ, ((∃ n, 1 ≤ n ∧ v₀ = a n) ∨ (∃ n, 1 ≤ n ∧ v₀ = b n)) → ∀ m : ℕ, 2 ≤ m →
      (Nat.Prime (2 ^ (2 ^ m) + 1) ↔ ((2 : ℤ) ^ (2 ^ m) + 1) ∣ (fun v : ℤ => v ^ 2 - 2)^[2 ^ m - 2] v₀) := by
  sorry

end OMA.S_mo_300638
