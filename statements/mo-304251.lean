import Mathlib

/-!
# Nonvanishing of a class of 6j-symbols

Source: https://mathoverflow.net/questions/304251 (CC BY-SA 4.0).

The asker conjectures that for integers `m ≥ k ≥ 2` the Wigner 6j-symbol
`{k k k; m/2 m/2 m/2}` is nonzero, except for `k = 2, m = 3`. By Racah's single-sum formula this
amounts to the nonvanishing of `∑_{n ∈ ℤ} (-1)^n C(n+1, 3k+1) C(k, n-k-m)³` (binomials vanish out of
range).

We state the conjecture in the combinatorial form given in the question.

Formalization notes:
* `C(k, n-k-m)` is nonzero only for `k + m ≤ n ≤ 2k + m`, so the sum runs over natural `n ≤ 2k + m`,
  with the factor `C(k, n-k-m)³` written explicitly as `0` outside `k + m ≤ n`.
* Checked exactly for `2 ≤ k < 45`, `k ≤ m < 60`: the only zero is at `(k, m) = (2, 3)`.
-/

namespace OMA.S_mo_304251

/-- For `m ≥ k ≥ 2`, `(k, m) ≠ (2, 3)`, the Racah sum is nonzero. -/
theorem main : ∀ k m : ℕ, 2 ≤ k → k ≤ m → (k, m) ≠ (2, 3) →
    ∑ n ∈ Finset.range (2 * k + m + 1), (-1 : ℤ) ^ n * ((n + 1).choose (3 * k + 1) : ℤ) *
      (if k + m ≤ n then ((k.choose (n - k - m) : ℕ) : ℤ) ^ 3 else 0) ≠ 0 := by
  sorry

end OMA.S_mo_304251
