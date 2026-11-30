import OMAReductions.R_oeis_a245621_R1

/-! Exact positive-cone certificate for the bounded cubic exclusion in A245621.
Derek Orr introduced the greedy sequence and Jacklarmer identified the cubic
collision. For each cone we check the sign of all ten shifted cubic coefficients,
the denominator bound, or a mediant subdivision. The final specialization uses
the reduction's transformed numerator and denominator. -/

namespace BoundedCube

private def Bound : ℕ := 2 * 10^26

private def Cone (a b c d : ℕ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → b*m+d*n ≤ Bound →
    Nat.Coprime (a*m+c*n) (b*m+d*n) →
    (a*m+c*n)^3+8*(a*m+c*n)+2 ≠ 49*(b*m+d*n)^3

private theorem outside {a b c d : ℕ} (h : Bound < b+d) : Cone a b c d := by
  intro m n hm hn hv
  have hb := Nat.mul_le_mul_left b (show 1 ≤ m by omega)
  have hd := Nat.mul_le_mul_left d (show 1 ≤ n by omega)
  simp only [Nat.mul_one] at hb hd
  omega

private theorem splitCone {a b c d : ℕ}
    (he : (a+c)^3+8*(a+c)+2 ≠ 49*(b+d)^3)
    (hl : Cone a b (a+c) (b+d)) (hr : Cone (a+c) (b+d) c d) : Cone a b c d := by
  intro m n hm hn hv hc
  rcases lt_trichotomy m n with h | h | h
  · obtain ⟨k,rfl⟩ : ∃ k, n=m+k := ⟨n-m,by omega⟩
    have hx : a*m+c*(m+k) = (a+c)*m+c*k := by ring
    have hy : b*m+d*(m+k) = (b+d)*m+d*k := by ring
    rw [hx,hy] at hc ⊢
    exact hr m k hm (by omega) (hy ▸ hv) hc
  · subst n
    have hu : m ∣ a*m+c*m := ⟨a+c,by ring⟩
    have hw : m ∣ b*m+d*m := ⟨b+d,by ring⟩
    have hd := Nat.dvd_gcd hu hw
    rw [show Nat.gcd (a*m+c*m) (b*m+d*m) = 1 from hc] at hd
    have hm1 := Nat.dvd_one.mp hd
    subst m
    simpa only [Nat.mul_one] using he
  · obtain ⟨k,rfl⟩ : ∃ k, m=n+k := ⟨m-n,by omega⟩
    have hx : a*(n+k)+c*n = a*k+(a+c)*n := by ring
    have hy : b*(n+k)+d*n = b*k+(b+d)*n := by ring
    rw [hx,hy] at hc ⊢
    exact hl k n (by omega) hn (hy ▸ hv) hc

private structure Cubic where
  c00 : ℤ
  c10 : ℤ
  c01 : ℤ
  c20 : ℤ
  c11 : ℤ
  c02 : ℤ
  c30 : ℤ
  c21 : ℤ
  c12 : ℤ
  c03 : ℤ

private def polynomial (s a b c d : ℤ) : Cubic :=
  let u := a+c
  let v := b+d
  ⟨s*(u^3-49*v^3+8*u+2),
   s*(3*a*u^2-147*b*v^2+8*a), s*(3*c*u^2-147*d*v^2+8*c),
   s*(3*a^2*u-147*b^2*v), s*(6*a*c*u-294*b*d*v), s*(3*c^2*u-147*d^2*v),
   s*(a^3-49*b^3), s*(3*a^2*c-147*b^2*d), s*(3*a*c^2-147*b*d^2), s*(c^3-49*d^3)⟩

private def positive (p : Cubic) : Prop := 0<p.c00 ∧ 0≤p.c10 ∧ 0≤p.c01 ∧ 0≤p.c20 ∧
  0≤p.c11 ∧ 0≤p.c02 ∧ 0≤p.c30 ∧ 0≤p.c21 ∧ 0≤p.c12 ∧ 0≤p.c03

private instance (p : Cubic) : Decidable (positive p) := by unfold positive; infer_instance

private def evaluate (p : Cubic) (x y : ℤ) : ℤ :=
  p.c00 + p.c10*x + p.c01*y + p.c20*x^2 + p.c11*x*y + p.c02*y^2 +
    p.c30*x^3 + p.c21*x^2*y+p.c12*x*y^2+p.c03*y^3

private theorem eval_pos {p : Cubic} (h : positive p) {x y : ℤ}
    (hx : 0≤x) (hy : 0≤y) : 0 < evaluate p x y := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  unfold evaluate
  positivity

private theorem signCone (s : ℤ) {a b c d : ℕ} (h : positive (polynomial s a b c d)) :
    Cone a b c d := by
  intro m n hm hn _ _ he
  obtain ⟨x,rfl⟩ : ∃ x, m=x+1 := ⟨m-1,by omega⟩
  obtain ⟨y,rfl⟩ : ∃ y, n=y+1 := ⟨n-1,by omega⟩
  have hh := eval_pos h (Int.natCast_nonneg x) (Int.natCast_nonneg y)
  have hx : (a:ℤ)*(x+1)+c*(y+1) = ↑(a*(x+1)+c*(y+1)) := by push_cast; rfl
  have hy : (b:ℤ)*(x+1)+d*(y+1) = ↑(b*(x+1)+d*(y+1)) := by push_cast; rfl
  have hz : (↑(a*((x:ℕ)+1)+c*(y+1)):ℤ)^3 + 8*↑(a*(x+1)+c*(y+1))+2 =
      49*(↑(b*(x+1)+d*(y+1)):ℤ)^3 := by exact_mod_cast he
  have hid : evaluate (polynomial s a b c d) x y =
      s*(((a:ℤ)*(x+1)+c*(y+1))^3 -49*(((b:ℤ)*(x+1)+d*(y+1))^3)+
        8*((a:ℤ)*(x+1)+c*(y+1))+2) := by unfold evaluate polynomial; dsimp; ring
  rw [hid,hx,hy] at hh
  have hz' : (↑(a*(x+1)+c*(y+1)):ℤ)^3 -49*(↑(b*(x+1)+d*(y+1)):ℤ)^3 +
      8*↑(a*(x+1)+c*(y+1))+2 = 0 := by omega
  rw [hz',mul_zero] at hh
  exact (lt_irrefl _ hh)

/-- The certificate search: a cone is closed by a sign test, by the bound, or by a mediant split. -/
private def ok : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f+1, a, b, c, d => decide (positive (polynomial (-1) a b c d)) ||
      decide (positive (polynomial 1 a b c d)) || decide (Bound < b+d) ||
      (decide ((a+c)^3+8*(a+c)+2 ≠ 49*(b+d)^3) && ok f a b (a+c) (b+d) && ok f (a+c) (b+d) c d)

private theorem ok_sound : ∀ f a b c d, ok f a b c d = true → Cone a b c d := by
  intro f
  induction f with
  | zero => intro a b c d h; simp [ok] at h
  | succ f ih =>
    intro a b c d h
    simp only [ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | ⟨⟨h, h1⟩, h2⟩
    · exact signCone (-1) h
    · exact signCone 1 h
    · exact outside h
    · exact splitCone h (ih _ _ _ _ h1) (ih _ _ _ _ h2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cone762 : Cone 0 1 1 0 := ok_sound 400 0 1 1 0 (by decide +kernel)

theorem boundedCoprime (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (hb : v ≤ 2*10^26)
    (hc : Nat.Coprime u v) : u^3+8*u+2 ≠ 49*v^3 := by
  simpa only [Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero] using
    cone762 v u hv hu (by simpa only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Bound] using hb)
      (by simpa only [Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero] using hc)

end BoundedCube

theorem OMA.solution : OMA.R_oeis_a245621_R1.H1 := by
  intro u v hu _ hv hb hc
  exact BoundedCube.boundedCoprime u v (by omega) hv hb hc
