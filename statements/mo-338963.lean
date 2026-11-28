import Mathlib

/-!
# Two sets of character degrees of `S_n`

Source: https://mathoverflow.net/questions/338963 (CC BY-SA 4.0).

Fix `n ≥ 8`. For `i ≤ n/2` let
`X_i = {((n-i+1-k)/(n-i+1)) C(n,k) C(k-1,i-1) | i ≤ k ≤ n-i}`
(the degrees of the irreducible characters of `S_n` for the partitions `(n-k, i, 1^(k-i))`).
Question: are `X_1` and `X_2` disjoint? (The "bonus" question about `X_3` is not stated.)

We state the positive answer.

Formalization notes:
* The elements are computed in `ℚ`; `C(k-1, i-1)` uses natural-number subtraction, harmless since
  `k ≥ i ≥ 1`.
* Checked exactly for `8 ≤ n < 400`: `X_1 ∩ X_2 = ∅`.
-/

namespace OMA.S_mo_338963

/-- For `n ≥ 8`, `X_1` and `X_2` are disjoint. -/
theorem main : ∀ n : ℕ, 8 ≤ n →
    let X : ℕ → Finset ℚ := fun i => (Finset.Icc i (n - i)).image (fun k =>
      ((n : ℚ) - i + 1 - k) / ((n : ℚ) - i + 1) * (n.choose k : ℚ) * ((k - 1).choose (i - 1) : ℚ))
    Disjoint (X 1) (X 2) := by
  sorry

end OMA.S_mo_338963
