import OMAStatements.S_oeis_a190040
import Mathlib

/-!
Proof (transfer-matrix setup kept from the previous proof): a transfer-matrix argument on the last three terms. Appending a term y to a valid
nondecreasing word with last three terms (t, a, b) keeps it valid exactly when b <= y and y is one
of t, a, b or a sum of two of them, so the numbers N(m, s) of valid words of length m + 3 with last
three terms s satisfy N(m+1, (a,b,c)) = sum over t of N(m, (t,a,b)). The fourth difference D of N
satisfies the same recursion; a memoised copy `Fc` of N lets the kernel check D = 0 at m = 8 on all
states, so D vanishes from m = 8 on. Summing over the first two terms gives the recurrence for
n >= 13; the cases n = 11, 12 are checked from the values.
-/

namespace OMAA190040Helpers

open OMA.S_oeis_a190040 Finset

/-- A valid prefix: nondecreasing and following the rule. -/
def V {L : ℕ} (w : Fin L → Fin 9) : Prop := Monotone w ∧ Rule w

instance decV {L : ℕ} : DecidablePred (V (L := L)) := fun w => by
  unfold V Monotone Rule
  infer_instance

/-- The values as a function on `ℕ` (zero outside). -/
def xv {L : ℕ} (w : Fin L → Fin 9) (i : ℕ) : ℕ := if h : i < L then (w ⟨i, h⟩ : ℕ) else 0

/-- The rule at position `i`, for a function on `ℕ`. -/
def C (f : ℕ → ℕ) (i : ℕ) : Prop :=
  (∃ j, j < i ∧ i ≤ j + 3 ∧ f j = f i) ∨ (∃ j k, j < k ∧ k < i ∧ i ≤ j + 3 ∧ f j + f k = f i)

theorem rule_nat {L : ℕ} (w : Fin L → Fin 9) : Rule w ↔ ∀ i, i < L → 2 ≤ i → C (xv w) i := by
  unfold Rule C
  constructor
  · intro h i hi h2
    rcases h ⟨i, hi⟩ h2 with ⟨j, hj, h3, he⟩ | ⟨j, k, hjk, hk, h3, he⟩
    · refine Or.inl ⟨j, hj, h3, ?_⟩
      simp only [xv, dif_pos j.isLt, dif_pos hi]
      rw [he]
    · refine Or.inr ⟨j, k, hjk, hk, h3, ?_⟩
      simp only [xv, dif_pos j.isLt, dif_pos k.isLt, dif_pos hi]
      exact he
  · intro h i h2
    rcases h i i.isLt h2 with ⟨j, hj, h3, he⟩ | ⟨j, k, hjk, hk, h3, he⟩
    · have hjL : j < L := by omega
      refine Or.inl ⟨⟨j, hjL⟩, hj, h3, ?_⟩
      simp only [xv, dif_pos hjL, dif_pos i.isLt] at he
      exact Fin.ext he
    · have hjL : j < L := by omega
      have hkL : k < L := by omega
      refine Or.inr ⟨⟨j, hjL⟩, ⟨k, hkL⟩, hjk, hk, h3, ?_⟩
      simp only [xv, dif_pos hjL, dif_pos hkL, dif_pos i.isLt] at he
      exact he

theorem C_congr (f g : ℕ → ℕ) (i : ℕ) (h : ∀ j, j ≤ i → f j = g j) : C f i ↔ C g i := by
  unfold C
  constructor
  · rintro (⟨j, hj, h3, he⟩ | ⟨j, k, hjk, hk, h3, he⟩)
    · exact Or.inl ⟨j, hj, h3, by rw [← h j (by omega), ← h i le_rfl]; exact he⟩
    · exact Or.inr ⟨j, k, hjk, hk, h3, by
        rw [← h j (by omega), ← h k (by omega), ← h i le_rfl]; exact he⟩
  · rintro (⟨j, hj, h3, he⟩ | ⟨j, k, hjk, hk, h3, he⟩)
    · exact Or.inl ⟨j, hj, h3, by rw [h j (by omega), h i le_rfl]; exact he⟩
    · exact Or.inr ⟨j, k, hjk, hk, h3, by
        rw [h j (by omega), h k (by omega), h i le_rfl]; exact he⟩

theorem xv_snoc {L : ℕ} (w : Fin L → Fin 9) (y : Fin 9) (i : ℕ) :
    xv (Fin.snoc w y : Fin (L + 1) → Fin 9) i =
      if i < L then xv w i else if i = L then (y : ℕ) else 0 := by
  unfold xv
  by_cases h1 : i < L
  · rw [dif_pos (by omega), if_pos h1, dif_pos h1]
    simp [Fin.snoc, h1]
  · rw [if_neg h1]
    by_cases h2 : i = L
    · subst h2
      rw [dif_pos (by omega), if_pos rfl]
      simp [Fin.snoc]
    · rw [dif_neg (by omega), if_neg h2]

/-- The last three terms of a word of length `m + 3`. -/
def st {m : ℕ} (w : Fin (m + 3) → Fin 9) : ℕ × ℕ × ℕ := (xv w m, xv w (m + 1), xv w (m + 2))

/-- The rule for a new last term `c` after a window `t`. -/
def okw (t : ℕ × ℕ × ℕ) (c : ℕ) : Prop :=
  c = t.1 ∨ c = t.2.1 ∨ c = t.2.2 ∨ c = t.1 + t.2.1 ∨ c = t.1 + t.2.2 ∨ c = t.2.1 + t.2.2

instance : ∀ t c, Decidable (okw t c) := fun t c => by unfold okw; infer_instance

theorem rule_snoc {m : ℕ} (w : Fin (m + 3) → Fin 9) (y : Fin 9) :
    Rule (Fin.snoc w y : Fin (m + 3 + 1) → Fin 9) ↔ Rule w ∧ okw (st w) y := by
  rw [rule_nat, rule_nat]
  have hx := xv_snoc w y
  have e3 : xv (Fin.snoc w y : Fin (m + 3 + 1) → Fin 9) (m + 3) = y := by
    rw [hx]
    simp
  have elt : ∀ j, j < m + 3 → xv (Fin.snoc w y : Fin (m + 3 + 1) → Fin 9) j = xv w j :=
    fun j hj => by rw [hx, if_pos hj]
  constructor
  · intro h
    refine ⟨fun i hi h2 => ?_, ?_⟩
    · have := h i (by omega) h2
      rwa [C_congr _ (xv w) i (fun j hj => elt j (by omega))] at this
    · have h3 := h (m + 3) (by omega) (by omega)
      unfold C at h3
      unfold okw st
      simp only
      rcases h3 with ⟨j, hj, h4, he⟩ | ⟨j, k, hjk, hk, h4, he⟩
      · rw [e3, elt j hj] at he
        have : j = m ∨ j = m + 1 ∨ j = m + 2 := by omega
        rcases this with rfl | rfl | rfl <;> omega
      · rw [e3, elt j (by omega), elt k hk] at he
        have : (j = m ∧ k = m + 1) ∨ (j = m ∧ k = m + 2) ∨ (j = m + 1 ∧ k = m + 2) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rintro ⟨h, hok⟩ i hi h2
    by_cases hi3 : i < m + 3
    · rw [C_congr _ (xv w) i (fun j hj => elt j (by omega))]
      exact h i hi3 h2
    · have hi' : i = m + 3 := by omega
      subst hi'
      unfold C
      rw [e3]
      unfold okw st at hok
      simp only at hok
      rcases hok with he | he | he | he | he | he
      · exact Or.inl ⟨m, by omega, by omega, by rw [elt m (by omega)]; omega⟩
      · exact Or.inl ⟨m + 1, by omega, by omega, by rw [elt (m + 1) (by omega)]; omega⟩
      · exact Or.inl ⟨m + 2, by omega, by omega, by rw [elt (m + 2) (by omega)]; omega⟩
      · exact Or.inr ⟨m, m + 1, by omega, by omega, by omega, by
          rw [elt m (by omega), elt (m + 1) (by omega)]; omega⟩
      · exact Or.inr ⟨m, m + 2, by omega, by omega, by omega, by
          rw [elt m (by omega), elt (m + 2) (by omega)]; omega⟩
      · exact Or.inr ⟨m + 1, m + 2, by omega, by omega, by omega, by
          rw [elt (m + 1) (by omega), elt (m + 2) (by omega)]; omega⟩

theorem mono_snoc {k : ℕ} (w : Fin (k + 1) → Fin 9) (y : Fin 9) :
    Monotone (Fin.snoc w y : Fin (k + 1 + 1) → Fin 9) ↔ Monotone w ∧ w (Fin.last k) ≤ y := by
  rw [Fin.monotone_iff_le_succ, Fin.monotone_iff_le_succ, Fin.forall_fin_succ']
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

theorem st_snoc {m : ℕ} (w : Fin (m + 3) → Fin 9) (y : Fin 9) :
    st (m := m + 1) (Fin.snoc w y : Fin (m + 3 + 1) → Fin 9) = ((st w).2.1, (st w).2.2, (y : ℕ)) := by
  unfold st
  rw [xv_snoc, xv_snoc, xv_snoc, if_pos (by omega), if_pos (by omega)]
  simp

theorem last_eq {m : ℕ} (w : Fin (m + 3) → Fin 9) : (w (Fin.last (m + 2)) : ℕ) = (st w).2.2 := by
  show (w (Fin.last (m + 2)) : ℕ) = xv w (m + 2)
  unfold xv
  rw [dif_pos (by omega)]
  rfl

open Classical in
/-- Number of valid words of length `m + 3` whose last three terms are `s`. -/
noncomputable def N (m : ℕ) (s : ℕ × ℕ × ℕ) : ℕ :=
  #(univ.filter fun w : Fin (m + 3) → Fin 9 => V w ∧ st w = s)

theorem st_lt {m : ℕ} (w : Fin (m + 3) → Fin 9) :
    (st w).1 < 9 ∧ (st w).2.1 < 9 ∧ (st w).2.2 < 9 := by
  unfold st xv
  simp only [dif_pos (show m < m + 3 by omega), dif_pos (show m + 1 < m + 3 by omega),
    dif_pos (show m + 2 < m + 3 by omega)]
  exact ⟨(w _).isLt, (w _).isLt, (w _).isLt⟩

theorem st_mono {m : ℕ} (w : Fin (m + 3) → Fin 9) (hw : Monotone w) :
    (st w).1 ≤ (st w).2.1 ∧ (st w).2.1 ≤ (st w).2.2 := by
  unfold st xv
  simp only [dif_pos (show m < m + 3 by omega), dif_pos (show m + 1 < m + 3 by omega),
    dif_pos (show m + 2 < m + 3 by omega)]
  exact ⟨hw (show (⟨m, by omega⟩ : Fin (m + 3)) ≤ ⟨m + 1, by omega⟩ from by
      rw [Fin.le_iff_val_le_val]; simp),
    hw (show (⟨m + 1, by omega⟩ : Fin (m + 3)) ≤ ⟨m + 2, by omega⟩ from by
      rw [Fin.le_iff_val_le_val]; simp)⟩

theorem N_nonmono (m : ℕ) (s : ℕ × ℕ × ℕ) (h : ¬ (s.1 ≤ s.2.1 ∧ s.2.1 ≤ s.2.2)) : N m s = 0 := by
  classical
  unfold N
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro w - ⟨hV, rfl⟩
  exact h (st_mono w hV.1)

theorem N_big (m : ℕ) (s : ℕ × ℕ × ℕ) (h : 9 ≤ s.2.2) : N m s = 0 := by
  classical
  unfold N
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro w - ⟨-, rfl⟩
  have := (st_lt w).2.2
  omega

theorem mono_snoc3 {m : ℕ} (w : Fin (m + 3) → Fin 9) (y : Fin 9) :
    Monotone (Fin.snoc w y : Fin (m + 3 + 1) → Fin 9) ↔ Monotone w ∧ w (Fin.last (m + 2)) ≤ y :=
  mono_snoc (k := m + 2) w y

theorem V_snoc {m : ℕ} (w : Fin (m + 3) → Fin 9) (y : Fin 9) :
    V (Fin.snoc w y : Fin (m + 3 + 1) → Fin 9) ↔ V w ∧ (st w).2.2 ≤ (y : ℕ) ∧ okw (st w) y := by
  unfold V
  rw [mono_snoc3, rule_snoc, Fin.le_iff_val_le_val, last_eq]
  tauto

theorem cond_iff (V0 : Prop) (s1 s2 s3 a b c : ℕ) (hc : c < 9) :
    ((V0 ∧ s3 ≤ c ∧ okw (s1, s2, s3) c) ∧ (s2, s3, c) = (a, b, c)) ↔
      ((c < 9 ∧ b ≤ c ∧ okw (s1, a, b) c) ∧ V0 ∧ (s1, s2, s3) = (s1, a, b)) := by
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, h3⟩
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl, -⟩ := h3
    exact ⟨⟨hc, h1, h2⟩, h0, rfl⟩
  · rintro ⟨⟨-, h1, h2⟩, h0, h3⟩
    simp only [Prod.mk.injEq] at h3
    obtain ⟨-, rfl, rfl⟩ := h3
    exact ⟨⟨h0, h1, h2⟩, rfl⟩

theorem trans (m a b c : ℕ) :
    N (m + 1) (a, b, c) =
      ∑ t ∈ range 9, if c < 9 ∧ b ≤ c ∧ okw (t, a, b) c then N m (t, a, b) else 0 := by
  classical
  let e : Fin 9 × (Fin (m + 3) → Fin 9) ≃ (Fin (m + 3 + 1) → Fin 9) :=
    { toFun := fun p => Fin.snoc p.2 p.1
      invFun := fun w => (w (Fin.last (m + 3)), Fin.init w)
      left_inv := fun p => by simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun w => Fin.snoc_init_self w }
  have hL : N (m + 1) (a, b, c) = ∑ w : Fin (m + 3 + 1) → Fin 9,
      if V w ∧ st (m := m + 1) w = (a, b, c) then 1 else 0 := by
    unfold N
    rw [card_filter]
  rw [hL, ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hR : ∀ t, (if c < 9 ∧ b ≤ c ∧ okw (t, a, b) c then N m (t, a, b) else 0) =
      ∑ v : Fin (m + 3) → Fin 9,
        if (c < 9 ∧ b ≤ c ∧ okw (t, a, b) c) ∧ (V v ∧ st v = (t, a, b)) then 1 else 0 := by
    intro t
    split_ifs with h
    · unfold N
      rw [card_filter]
      exact Finset.sum_congr rfl fun v _ => by simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl fun t _ => hR t]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hl : ∀ y, e (y, v) = (Fin.snoc v y : Fin (m + 3 + 1) → Fin 9) := fun y => rfl
  simp only [hl, V_snoc, st_snoc]
  have hs := st_lt v
  rw [Finset.sum_eq_single (st v).1]
  · by_cases hc : c < 9
    · rw [Finset.sum_eq_single ⟨c, hc⟩]
      · generalize st v = s at hs ⊢
        obtain ⟨s1, s2, s3⟩ := s
        exact if_congr (cond_iff (V v) s1 s2 s3 a b c hc) rfl rfl
      · intro y _ hy
        rw [if_neg]
        rintro ⟨-, h⟩
        apply hy
        apply Fin.ext
        simp only [Prod.mk.injEq] at h
        exact h.2.2
      · intro h
        exact absurd (mem_univ _) h
    · rw [Finset.sum_eq_zero, if_neg]
      · rintro ⟨⟨h, -⟩, -⟩
        exact hc h
      · intro y _
        rw [if_neg]
        rintro ⟨-, h⟩
        simp only [Prod.mk.injEq] at h
        have := y.isLt
        omega
  · intro t _ ht
    rw [if_neg]
    rintro ⟨-, -, h⟩
    exact ht (by rw [h])
  · intro h
    exact absurd (mem_range.mpr hs.1) h

theorem st0 (w : Fin 3 → Fin 9) (a b c : ℕ) (ha : a < 9) (hb : b < 9) (hc : c < 9) :
    st (m := 0) w = (a, b, c) ↔ w = ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩] := by
  unfold st xv
  simp only [dif_pos (show (0 : ℕ) < 0 + 3 by norm_num), dif_pos (show 0 + 1 < 0 + 3 by norm_num),
    dif_pos (show 0 + 2 < 0 + 3 by norm_num), Prod.mk.injEq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    · exact Fin.ext h0
    · exact Fin.ext h1
    · exact Fin.ext h2
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩

theorem N0_one (a b c : ℕ) (ha : a < 9) (hb : b < 9) (hc : c < 9)
    (h : V (![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩] : Fin 3 → Fin 9)) : N 0 (a, b, c) = 1 := by
  classical
  unfold N
  rw [card_eq_one]
  refine ⟨![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩], ?_⟩
  ext w
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨-, -, hs⟩
    exact (st0 w a b c ha hb hc).mp hs
  · rintro rfl
    exact ⟨mem_univ _, h, (st0 _ a b c ha hb hc).mpr rfl⟩

theorem N0_zero (a b c : ℕ) (ha : a < 9) (hb : b < 9) (hc : c < 9)
    (h : ¬ V (![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩] : Fin 3 → Fin 9)) : N 0 (a, b, c) = 0 := by
  classical
  unfold N
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro w - ⟨hV, hs⟩
  rw [(st0 w a b c ha hb hc).mp hs] at hV
  exact h hV

theorem a_eq (m : ℕ) : a (m + 1) = ∑ t ∈ range 9 ×ˢ range 9, N m (t.1, t.2, 8) := by
  classical
  unfold a
  rw [Fintype.card_subtype]
  have e : (univ.filter fun x : Fin (m + 1 + 2) → Fin 9 =>
      Monotone x ∧ x (Fin.last (m + 1 + 1)) = 8 ∧ Rule x) =
      univ.filter fun x : Fin (m + 3) → Fin 9 => V x ∧ (st x).2.2 = 8 := by
    apply filter_congr
    intro x _
    have hl := last_eq (m := m) x
    have h8 : x (Fin.last (m + 2)) = 8 ↔ (x (Fin.last (m + 2)) : ℕ) = 8 := by
      rw [Fin.ext_iff]
      rfl
    unfold V
    change Monotone x ∧ x (Fin.last (m + 2)) = 8 ∧ Rule x ↔ (Monotone x ∧ Rule x) ∧ (st x).2.2 = 8
    rw [h8, hl]
    tauto
  rw [e, card_eq_sum_card_fiberwise (f := fun x : Fin (m + 3) → Fin 9 => ((st x).1, (st x).2.1))
    (t := range 9 ×ˢ range 9) (fun x _ => by
      have := st_lt x
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      exact ⟨this.1, this.2.1⟩)]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold N
  rw [filter_filter]
  congr 1
  apply filter_congr
  intro x _
  constructor
  · rintro ⟨⟨hV, h8⟩, ht⟩
    refine ⟨hV, ?_⟩
    rw [← ht, ← h8]
  · rintro ⟨hV, hs⟩
    rw [hs]
    exact ⟨⟨hV, rfl⟩, rfl⟩

/-- `N` computed by recursion, for the kernel. -/
noncomputable def Fc (m : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
    (fun a b c => if h : a < 9 ∧ b < 9 ∧ c < 9 then
      (if V (![⟨a, h.1⟩, ⟨b, h.2.1⟩, ⟨c, h.2.2⟩] : Fin 3 → Fin 9) then 1 else 0) else 0)
    (fun _ F a b c => ∑ t ∈ range 9, if c < 9 ∧ b ≤ c ∧ okw (t, a, b) c then F t a b else 0) m

theorem FF (m : ℕ) : ∀ a b c, N m (a, b, c) = Fc m a b c := by
  induction m with
  | zero =>
    intro a b c
    show _ = if h : a < 9 ∧ b < 9 ∧ c < 9 then
      (if V (![⟨a, h.1⟩, ⟨b, h.2.1⟩, ⟨c, h.2.2⟩] : Fin 3 → Fin 9) then 1 else 0) else 0
    split_ifs with h hv
    · exact N0_one a b c h.1 h.2.1 h.2.2 hv
    · exact N0_zero a b c h.1 h.2.1 h.2.2 hv
    · rcases (show ¬ (a ≤ b ∧ b ≤ c) ∨ 9 ≤ c by omega) with h' | h'
      exacts [N_nonmono 0 _ h', N_big 0 _ h']
  | succ m ih =>
    intro a b c
    rw [trans]
    exact Finset.sum_congr rfl fun t _ => by simp only [ih] <;> rfl

/-- The fourth difference of the counts. -/
noncomputable def Dd (m : ℕ) (s : ℕ × ℕ × ℕ) : ℤ :=
  (N (m + 4) s : ℤ) - 4 * N (m + 3) s + 6 * N (m + 2) s - 4 * N (m + 1) s + N m s

theorem Dd_succ (m a b c : ℕ) : Dd (m + 1) (a, b, c) =
    ∑ t ∈ range 9, if c < 9 ∧ b ≤ c ∧ okw (t, a, b) c then Dd m (t, a, b) else 0 := by
  unfold Dd
  rw [show m + 1 + 4 = m + 4 + 1 by omega, show m + 1 + 3 = m + 3 + 1 by omega,
    show m + 1 + 2 = m + 2 + 1 by omega, trans (m + 4), trans (m + 3), trans (m + 2),
    trans (m + 1), trans m]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> ring

set_option maxHeartbeats 0 in
theorem Dd_all (m : ℕ) : ∀ a b c, Dd (m + 8) (a, b, c) = 0 := by
  induction m with
  | zero =>
    intro a b c
    by_cases h : a ≤ b ∧ b ≤ c ∧ c < 9
    · have key : ∀ a < 9, ∀ b < 9, ∀ c < 9, a ≤ b → b ≤ c →
          Fc 12 a b c + 6 * Fc 10 a b c + Fc 8 a b c = 4 * Fc 11 a b c + 4 * Fc 9 a b c := by
        decide +kernel
      have := key a (by omega) b (by omega) c h.2.2 h.1 h.2.1
      unfold Dd; simp only [FF, Nat.zero_add, Nat.reduceAdd]; omega
    · have h0 : ∀ k, N k (a, b, c) = 0 := fun k => by
        rcases (show ¬ (a ≤ b ∧ b ≤ c) ∨ 9 ≤ c by omega) with h' | h'
        exacts [N_nonmono k _ h', N_big k _ h']
      simp [Dd, h0]
  | succ m ih =>
    intro a b c
    rw [show m + 1 + 8 = m + 8 + 1 by omega, Dd_succ]
    exact Finset.sum_eq_zero fun t _ => by rw [ih]; simp

theorem hA (m : ℕ) : (a (m + 1) : ℤ) = ∑ t ∈ range 9 ×ˢ range 9, (N m (t.1, t.2, 8) : ℤ) := by
  rw [a_eq, Nat.cast_sum]

theorem ha (k : ℕ) : a (k + 1) = ∑ t ∈ range 9 ×ˢ range 9, Fc k t.1 t.2 8 := by
  rw [a_eq]; exact Finset.sum_congr rfl fun t _ => FF k _ _ _

set_option maxHeartbeats 0 in
theorem vals : a 7 = 246 ∧ a 8 = 349 ∧ a 9 = 472 ∧ a 10 = 617 ∧ a 11 = 786 ∧ a 12 = 981 := by
  refine ⟨(ha 6).trans ?_, (ha 7).trans ?_, (ha 8).trans ?_, (ha 9).trans ?_, (ha 10).trans ?_,
    (ha 11).trans ?_⟩ <;> decide +kernel

theorem result : type_of% @OMA.S_oeis_a190040.main := by
  intro n hn
  obtain ⟨e7, e8, e9, e10, e11, e12⟩ := vals
  rcases (show n = 11 ∨ n = 12 ∨ 13 ≤ n by omega) with rfl | rfl | h
  · norm_num [e7, e8, e9, e10, e11]
  · norm_num [e8, e9, e10, e11, e12]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have h := Finset.sum_eq_zero (s := range 9 ×ˢ range 9) fun t _ => Dd_all m t.1 t.2 8
    simp only [Dd, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hA,
      Nat.add_assoc, Nat.reduceAdd] at h
    simp only [show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega,
      show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega]
    linarith

end OMAA190040Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a190040.main := OMAA190040Helpers.result
