import Mathlib

/-!
# Two congruence conjectures modulo a prime `p`

Source: https://mathoverflow.net/questions/312795 (CC BY-SA 4.0).

Question 1: for a prime `p ≡ 1 (mod 3)`,
`∑_{k=0, k ≠ (p-1)/3}^{(p-1)/2} C(2k,k)/(3k+1) ≡ 0 (mod p)`.
Question 2: for a prime `p > 3`,
`∑_{k=1}^{(p-1)/2} (1/(k C(2k,k))) ∑_{j=1}^{k} C(2j,j)/j ≡ (1/3) B_{p-2}(1/3) (mod p)`,
with `B_n(x)` the Bernoulli polynomials (`∑ B_n(x) t^n/n! = t e^{xt}/(e^t - 1)`).

We state both congruences.

Formalization notes:
* A congruence `x ≡ y (mod p)` between rationals is `0 ≤ padicValRat p ((x - y)/p)`, i.e. `x - y` has
  `p`-adic valuation at least `1` (or is `0`). In Question 1 the excluded index is the only `k` in range
  with `p ∣ 3k + 1`.
* `C(2k,k)` is `Nat.centralBinom k`; `B_n(x)` is `Polynomial.bernoulli n` (Mathlib's convention agrees
  with the generating function above).
* Checked exactly for all primes `5 ≤ p < 120`: both congruences hold.
-/

namespace OMA.S_mo_312795

/-- The two congruences of the question. -/
theorem main :
    (∀ p : ℕ, p.Prime → p % 3 = 1 →
      0 ≤ padicValRat p ((∑ k ∈ (Finset.range ((p - 1) / 2 + 1)).erase ((p - 1) / 3),
        (Nat.centralBinom k : ℚ) / (3 * k + 1)) / p)) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      0 ≤ padicValRat p ((∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
          1 / ((k : ℚ) * Nat.centralBinom k) * ∑ j ∈ Finset.Icc 1 k, (Nat.centralBinom j : ℚ) / j -
        1 / 3 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) / p)) := by
  sorry

end OMA.S_mo_312795
