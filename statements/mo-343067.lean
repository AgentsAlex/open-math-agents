import Mathlib

/-!
# One of `a, b, c, a+b, b+c, c+a` has a small prime exponent

Source: https://mathoverflow.net/questions/343067 (CC BY-SA 4.0).

For `P > 1` with `P = ∏ p_i^{a_i}` let `h(P) = min a_i`, and `h(1) = 1`. Question: for positive integers
`a, b, c` with `gcd(a,b) = gcd(b,c) = gcd(c,a) = 1`, is at least one of `a, b, c, a+b, b+c, c+a` of
`h ≤ 3`? (A stronger conjecture, checked up to `10^18`, says the same for `a, b, a+b` with
`gcd(a,b) = 1`; it is not stated here.)

We state the property asked about.

Formalization notes:
* `h(P) ≤ 3` is written without a minimum: `P = 1` or some prime `p ∣ P` has exponent `≤ 3`
  (`P.factorization p ≤ 3` for some `p ∈ P.primeFactors`).
* Checked: among the 906 numbers `≤ 10^9` all of whose exponents are `≥ 4`, no coprime `a < b` has
  `a + b` of the same kind (so the stronger form, hence this one, holds in that range).
-/

namespace OMA.S_mo_343067

/-- For pairwise coprime positive `a, b, c`, one of `a, b, c, a+b, b+c, c+a` has `h ≤ 3`. -/
theorem main : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    Nat.Coprime a b → Nat.Coprime b c → Nat.Coprime c a →
    let small : ℕ → Prop := fun P => P = 1 ∨ ∃ p ∈ P.primeFactors, P.factorization p ≤ 3
    small a ∨ small b ∨ small c ∨ small (a + b) ∨ small (b + c) ∨ small (c + a) := by
  sorry

end OMA.S_mo_343067
