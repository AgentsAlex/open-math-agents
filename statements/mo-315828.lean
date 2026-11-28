import Mathlib

/-!
# Can the partition function take perfect power values?

Source: https://mathoverflow.net/questions/315828 (CC BY-SA 4.0).

Perfect powers are the integers `m^k` with `k, m ≥ 2` (`0` and `1` are not counted). Question
(Z.-W. Sun, who conjectured in 2013 a negative answer, verified for `n ≤ 15000`): can the partition
function `p(n)` be a perfect power?

We state the conjectured negative answer. (The further conjectures in the remark are not stated.)

Formalization notes:
* `p(n)` is `Fintype.card (Nat.Partition n)`.
* Checked independently for `n ≤ 1200`: no `p(n)` is a perfect power.
-/

namespace OMA.S_mo_315828

/-- No value of the partition function is a perfect power `m^k` with `m, k ≥ 2`. -/
theorem main : ∀ n m k : ℕ, 2 ≤ m → 2 ≤ k → Fintype.card (Nat.Partition n) ≠ m ^ k := by
  sorry

end OMA.S_mo_315828
