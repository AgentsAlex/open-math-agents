import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2_H2_R3
import Mathlib

/-
A colouring of ℕ with 3^k colours in which every monochromatic 3-term progression
a, a + t, a + 2t has 12^k ∣ t.

Base case (k = 1): the colour of n depends on n mod 12 through the pattern
0 0 1 0 0 1 1 2 2 1 2 2, which has no monochromatic 3-term progression mod 12 with
difference ≢ 0 (mod 12); this is a finite check (`q_key`, by `decide`).
Induction: colour n by the pair (base colour of n, previous colour of ⌊n / 12⌋). A
monochromatic progression first forces 12 ∣ t, say t = 12 s, and then ⌊(a + j t) / 12⌋ =
⌊a / 12⌋ + j s is a monochromatic progression for the previous colouring, so 12^k ∣ s.
-/

namespace E142Color

/-- The base pattern on residues mod 12. -/
def q : ℕ → Fin 3
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 0 | 5 => 1
  | 6 => 1 | 7 => 2 | 8 => 2 | 9 => 1 | 10 => 2 | _ => 2

lemma q_key : ∀ x < 12, ∀ y < 12,
    q x = q ((x + y) % 12) → q ((x + y) % 12) = q ((x + 2 * y) % 12) → y = 0 := by
  decide

lemma base_key (a t : ℕ) (h1 : q (a % 12) = q ((a + t) % 12))
    (h2 : q ((a + t) % 12) = q ((a + 2 * t) % 12)) : 12 ∣ t := by
  have e1 : (a + t) % 12 = (a % 12 + t % 12) % 12 := Nat.add_mod _ _ _
  have e2 : (a + 2 * t) % 12 = (a % 12 + 2 * (t % 12)) % 12 := by omega
  rw [e1] at h1 h2
  rw [e2] at h2
  have := q_key (a % 12) (Nat.mod_lt _ (by norm_num)) (t % 12) (Nat.mod_lt _ (by norm_num)) h1 h2
  omega

theorem coloring : ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ,
    c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t := by
  intro k
  induction k with
  | zero => exact ⟨fun _ => 0, fun _ t _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    let e : Fin 3 × Fin (3 ^ k) ≃ Fin (3 ^ (k + 1)) :=
      finProdFinEquiv.trans (finCongr (by ring))
    refine ⟨fun n => e (q (n % 12), c (n / 12)), ?_⟩
    intro a t h1 h2
    have h1' := Prod.ext_iff.mp (e.injective h1)
    have h2' := Prod.ext_iff.mp (e.injective h2)
    simp only at h1' h2'
    obtain ⟨s, rfl⟩ := base_key a t h1'.1 h2'.1
    have d1 : (a + 12 * s) / 12 = a / 12 + s := by omega
    have d2 : (a + 2 * (12 * s)) / 12 = a / 12 + 2 * s := by omega
    rw [d1] at h1' h2'
    rw [d2] at h2'
    obtain ⟨u, hu⟩ := hc (a / 12) s h1'.2 h2'.2
    rw [pow_succ, hu]
    exact ⟨u, by ring⟩

end E142Color

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2_H2_R3.H2 :=
  E142Color.coloring
