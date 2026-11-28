import Mathlib

/-!
# The determinant `det[((i² + dj²)/p)]` for a nonresidue `d`

Source: https://mathoverflow.net/questions/320206 (CC BY-SA 4.0).

For an odd prime `p` and `d ∈ ℤ` let `T(d, p) = det[((i² + dj²)/p)]_{0 ≤ i, j ≤ (p-1)/2}` (Legendre
symbols). Conjecture (Z.-W. Sun, verified for `p < 5000`): let `p ≡ 1 (mod 4)` and write `p = x² + 4y²`
with `x, y` positive integers. Then there is a positive integer `t(p)`, not depending on `d`, with
`|T(d, p)| = 2^((p-1)/2) t(p)² y` for every `d` with `(d/p) = -1`.

We state the conjecture.

Formalization notes:
* Indices are `Fin ((p-1)/2 + 1)`, cast to `ℤ`; `legendreSym p` needs the instance `Fact p.Prime`.
* The representation `p = x² + 4y²` is taken as hypotheses (it exists and `y` is unique).
* Checked exactly for `p = 5, 13, 17, 29, 37, 41, 53` and every nonresidue `d`: the quotient is the
  square of `t(p) = 1, 3, 4, 91, 81, 180, 1703`, matching the values listed in the question.
-/

namespace OMA.S_mo_320206

/-- `|T(d, p)| = 2^((p-1)/2) t(p)² y` for every nonresidue `d`, with `t(p)` independent of `d`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → ∀ x y : ℕ, 0 < x → 0 < y → p = x ^ 2 + 4 * y ^ 2 →
    ∃ t : ℕ, 0 < t ∧ ∀ d : ℤ, legendreSym p d = -1 →
      |(Matrix.of (fun i j : Fin ((p - 1) / 2 + 1) =>
        legendreSym p (((i : ℕ) : ℤ) ^ 2 + d * ((j : ℕ) : ℤ) ^ 2))).det| =
        2 ^ ((p - 1) / 2) * (t : ℤ) ^ 2 * y := by
  sorry

end OMA.S_mo_320206
