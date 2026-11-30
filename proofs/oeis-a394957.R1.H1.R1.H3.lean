import OMAReductions.R_oeis_a394957_R1_H1_R1

-- Rows 351 to 400: each row of binomials is generated multiplicatively and all pair sums are
-- shown distinct: a collision c_i + c_j = c_k + c_l with i < k <= l < j forces c_j <= 2 c_l, so
-- only close pairs (l, j) need a difference test, done in the kernel; listed exceptional rows
-- are kept apart.

namespace OMA.A394957B5

open OMA.S_oeis_a394957

def rowGen (n : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | m + 1, i, c => c :: rowGen n m (i + 1) (c * (n - i) / (i + 1))

theorem choose_step (n i : ℕ) : n.choose i * (n - i) / (i + 1) = n.choose (i + 1) := by
  rw [← Nat.choose_succ_right_eq]
  exact Nat.mul_div_cancel _ (Nat.succ_pos i)

theorem rowGen_mem (n : ℕ) : ∀ m i v, v ∈ rowGen n m i (n.choose i) →
    ∃ t, i ≤ t ∧ t < i + m ∧ v = n.choose t := by
  intro m
  induction m with
  | zero => intro i v h; simp [rowGen] at h
  | succ m ih =>
    intro i v h
    rw [rowGen, List.mem_cons, choose_step] at h
    rcases h with h | h
    · exact ⟨i, le_rfl, by omega, h⟩
    · obtain ⟨t, h1, h2, h3⟩ := ih (i + 1) v h
      exact ⟨t, by omega, by omega, h3⟩

theorem rowGen_length (n : ℕ) : ∀ m i c, (rowGen n m i c).length = m := by
  intro m
  induction m with
  | zero => intro i c; rfl
  | succ m ih => intro i c; simp [rowGen, ih]

def sums : List ℕ → List ℕ
  | [] => []
  | a :: rest => (a + a) :: (rest.map (a + ·) ++ sums rest)

theorem sums_mem : ∀ (l : List ℕ) (x : ℕ), x ∈ sums l → ∃ a ∈ l, ∃ b ∈ l, x = a + b := by
  intro l
  induction l with
  | nil => intro x h; simp [sums] at h
  | cons a rest ih =>
    intro x h
    simp only [sums, List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨b, hb, h⟩ | h
    · exact ⟨a, List.mem_cons_self .., a, List.mem_cons_self .., h⟩
    · exact ⟨a, List.mem_cons_self .., b, List.mem_cons_of_mem _ hb, h.symm⟩
    · obtain ⟨c, hc, d, hd, e⟩ := ih x h
      exact ⟨c, List.mem_cons_of_mem _ hc, d, List.mem_cons_of_mem _ hd, e⟩

theorem sums_length : ∀ l : List ℕ, 2 * (sums l).length = l.length * (l.length + 1) := by
  intro l
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [sums, List.length_cons, List.length_append, List.length_map]
    nlinarith [ih]

def CP (L : List ℕ) : Prop := ∀ a ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ b ∈ L,
  a < x → x ≤ y → y < b → b ≤ 2 * y → a + b ≠ x + y

theorem sums_nodup : ∀ L : List ℕ, L.Pairwise (· < ·) → CP L → (sums L).Nodup := by
  intro L
  induction L with
  | nil => intro _ _; simp [sums]
  | cons a rest ih =>
    intro hp hc
    rw [List.pairwise_cons] at hp
    have hc' : CP rest := fun a' ha' x hx y hy b hb =>
      hc a' (List.mem_cons_of_mem _ ha') x (List.mem_cons_of_mem _ hx) y
        (List.mem_cons_of_mem _ hy) b (List.mem_cons_of_mem _ hb)
    have ihn := ih hp.2 hc'
    have hrn : rest.Nodup := hp.2.imp (fun h => ne_of_lt h)
    simp only [sums]
    refine List.nodup_cons.mpr ⟨?_, List.Nodup.append (hrn.map (add_right_injective a)) ihn ?_⟩
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
        have := hp.1 b hb
        omega
      · obtain ⟨x, hx, y, hy, e⟩ := sums_mem rest _ hm
        have := hp.1 x hx
        have := hp.1 y hy
        omega
    · intro z hz1 hz2
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz1
      obtain ⟨x, hx, y, hy, e⟩ := sums_mem rest _ hz2
      have hax := hp.1 x hx
      have hay := hp.1 y hy
      rcases le_total x y with hxy | hxy
      · exact hc a (List.mem_cons_self ..) x (List.mem_cons_of_mem _ hx) y
          (List.mem_cons_of_mem _ hy) b (List.mem_cons_of_mem _ hb) hax hxy (by omega) (by omega) e
      · exact hc a (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) x
          (List.mem_cons_of_mem _ hx) b (List.mem_cons_of_mem _ hb) hay hxy (by omega) (by omega)
          (by omega)

def shiftOK (D y : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | _ + 1, _ :: _, [] => true
  | f + 1, x :: xs, t :: ts =>
      if y < x then true
      else if x = t + D then false
      else if x < t + D then shiftOK D y f xs (t :: ts)
      else shiftOK D y f (x :: xs) ts

theorem shiftOK_spec (D y : ℕ) : ∀ f (A B : List ℕ), A.Pairwise (· < ·) → B.Pairwise (· < ·) →
    shiftOK D y f A B = true → ∀ x ∈ A, ∀ t ∈ B, x ≤ y → x ≠ t + D := by
  intro f
  induction f with
  | zero => intro A B _ _ h; simp [shiftOK] at h
  | succ f ih =>
    intro A B hA hB h x' hx' t' ht' hxy e
    cases A with
    | nil => simp at hx'
    | cons x xs =>
      cases B with
      | nil => simp at ht'
      | cons t ts =>
        have hA' := List.pairwise_cons.mp hA
        have hB' := List.pairwise_cons.mp hB
        have hxle : x ≤ x' := by
          rcases List.mem_cons.mp hx' with e1 | hm
          · omega
          · exact le_of_lt (hA'.1 x' hm)
        have htle : t ≤ t' := by
          rcases List.mem_cons.mp ht' with e1 | hm
          · omega
          · exact le_of_lt (hB'.1 t' hm)
        rw [shiftOK] at h
        by_cases h1 : y < x
        · omega
        rw [if_neg h1] at h
        by_cases h2 : x = t + D
        · rw [if_pos h2] at h; exact absurd h (by decide)
        rw [if_neg h2] at h
        by_cases h3 : x < t + D
        · rw [if_pos h3] at h
          rcases List.mem_cons.mp hx' with e1 | hm
          · omega
          · exact ih xs (t :: ts) hA'.2 hB h x' hm t' ht' hxy e
        · rw [if_neg h3] at h
          rcases List.mem_cons.mp ht' with e1 | hm
          · omega
          · exact ih (x :: xs) ts hA hB'.2 h x' hx' t' hm hxy e

def inner (G : List ℕ) (y : ℕ) : List ℕ → Bool
  | [] => true
  | b :: bs => if b ≤ 2 * y then shiftOK (b - y) y (2 * G.length + 2) G G && inner G y bs else true

def outer (G : List ℕ) : List ℕ → Bool
  | [] => true
  | y :: rest => inner G y rest && outer G rest

theorem inner_spec (G : List ℕ) (y : ℕ) : ∀ M : List ℕ, M.Pairwise (· < ·) → inner G y M = true →
    ∀ b ∈ M, b ≤ 2 * y → shiftOK (b - y) y (2 * G.length + 2) G G = true := by
  intro M
  induction M with
  | nil => intro _ _ b hb; simp at hb
  | cons c cs ih =>
    intro hp h b hb hb2
    rw [List.pairwise_cons] at hp
    rw [inner] at h
    split_ifs at h with hc
    · rw [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h.1
      · exact ih hp.2 h.2 b hb hb2
    · rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · have := hp.1 b hb; omega

theorem outer_spec (G : List ℕ) : ∀ M : List ℕ, M.Pairwise (· < ·) → outer G M = true →
    ∀ y ∈ M, ∀ b ∈ M, y < b → b ≤ 2 * y → shiftOK (b - y) y (2 * G.length + 2) G G = true := by
  intro M
  induction M with
  | nil => intro _ _ y hy; simp at hy
  | cons c cs ih =>
    intro hp h y hy b hb hyb hb2
    rw [outer, Bool.and_eq_true] at h
    have hp' := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hy with ey | hy2
    · subst ey
      rcases List.mem_cons.mp hb with eb | hb3
      · omega
      · exact inner_spec G y cs hp'.2 h.1 b hb3 hb2
    · rcases List.mem_cons.mp hb with eb | hb3
      · have := hp'.1 y hy2; omega
      · exact ih hp'.2 h.2 y hy2 b hb3 hyb hb2

theorem chkC_spec (L : List ℕ) (hp : L.Pairwise (· < ·)) (h : outer L L = true) : CP L := by
  intro a ha x hx y hy b hb hax hxy hyb hb2 e
  have hs := outer_spec L L hp h y hy b hb hyb hb2
  exact shiftOK_spec (b - y) y _ L L hp hp hs x hx a ha hxy (by omega)

def incr : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && incr (b :: rest)

theorem incr_chain : ∀ l : List ℕ, incr l = true → List.IsChain (· < ·) l
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: rest, h => by
      simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
      exact List.isChain_cons_cons.mpr ⟨h.1, incr_chain (b :: rest) h.2⟩

theorem incr_nodup (l : List ℕ) (h : incr l = true) : l.Nodup :=
  (List.isChain_iff_pairwise.mp (incr_chain l h)).imp (fun h => ne_of_lt h)

def chk (n : ℕ) : Bool := incr (rowGen n (n / 2 + 1) 0 1) && outer (rowGen n (n / 2 + 1) 0 1) (rowGen n (n / 2 + 1) 0 1)

theorem chk_spec (n : ℕ) (h : chk n = true) : (n / 2 + 2).choose 2 ≤ (sumset n).card := by
  have hcs : rowGen n (n / 2 + 1) 0 1 = rowGen n (n / 2 + 1) 0 (n.choose 0) := by
    rw [Nat.choose_zero_right]
  simp only [chk, Bool.and_eq_true] at h
  have hpw := List.isChain_iff_pairwise.mp (incr_chain _ h.1)
  have hnd : (sums (rowGen n (n / 2 + 1) 0 1)).Nodup :=
    sums_nodup _ hpw (chkC_spec _ hpw h.2)
  have hsub : (sums (rowGen n (n / 2 + 1) 0 1)).toFinset ⊆ sumset n := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := sums_mem _ _ hx
    rw [hcs] at ha hb
    obtain ⟨i, -, hi, rfl⟩ := rowGen_mem n _ 0 a ha
    obtain ⟨j, -, hj, rfl⟩ := rowGen_mem n _ 0 b hb
    unfold sumset
    rw [Finset.mem_image]
    rcases le_total i j with hij | hij
    · exact ⟨(i, j), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩
    · exact ⟨(j, i), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega,
        Nat.add_comm _ _⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at hcard
  have hlen := sums_length (rowGen n (n / 2 + 1) 0 1)
  rw [rowGen_length] at hlen
  rw [Nat.choose_two_right, show n / 2 + 2 - 1 = n / 2 + 1 by omega]
  have e : (n / 2 + 2) * (n / 2 + 1) = (sums (rowGen n (n / 2 + 1) 0 1)).length * 2 := by
    linarith
  rw [e, Nat.mul_div_cancel _ (by norm_num)]
  exact hcard

def exList : List ℕ := [357, 358, 359, 396, 397, 398]

def allChk : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, k + 1 => (decide (lo ∈ exList) || chk lo) && allChk (lo + 1) k

theorem allChk_spec : ∀ k lo, allChk lo k = true →
    ∀ n, lo ≤ n → n < lo + k → n ∈ exList ∨ chk n = true := by
  intro k
  induction k with
  | zero => intro lo _ n h1 h2; omega
  | succ k ih =>
    intro lo h n h1 h2
    simp only [allChk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    by_cases hn : n = lo
    · subst hn; exact h.1
    · exact ih (lo + 1) h.2 n (by omega) (by omega)

theorem exc_spec (n : ℕ) (h : n ∈ exList) : n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
    ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d^2 ∨ n + 3 = d^2 ∨ n + 2 = d^2) := by
  simp only [exList, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨19, by decide, by decide⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨19, by decide, by decide⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨19, by decide, by decide⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨20, by decide, by decide⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨20, by decide, by decide⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨20, by decide, by decide⟩)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ch0 : ∀ c < 10, allChk (351 + (10 * 0 + c)) 1 = true := by
  intro c hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ch1 : ∀ c < 10, allChk (351 + (10 * 1 + c)) 1 = true := by
  intro c hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ch2 : ∀ c < 10, allChk (351 + (10 * 2 + c)) 1 = true := by
  intro c hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ch3 : ∀ c < 10, allChk (351 + (10 * 3 + c)) 1 = true := by
  intro c hc
  interval_cases c <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ch4 : ∀ c < 10, allChk (351 + (10 * 4 + c)) 1 = true := by
  intro c hc
  interval_cases c <;> decide +kernel

theorem cover (n : ℕ) (h1 : 350 < n) (h2 : n ≤ 400) : n ∈ exList ∨ chk n = true := by
  have h : ∀ t < 5, ∀ c < 10, allChk (351 + (10 * t + c)) 1 = true := by
    intro t ht
    interval_cases t
    exacts [ch0, ch1, ch2, ch3, ch4]
  exact allChk_spec _ _ (h ((n - 351) / 10) (by omega) ((n - 351) % 10) (by omega)) n (by omega) (by omega)

end OMA.A394957B5

theorem OMA.solution : OMA.R_oeis_a394957_R1_H1_R1.H3 := by
  intro n h1 h2 hlt
  rcases OMA.A394957B5.cover n h1 h2 with h | h
  · exact OMA.A394957B5.exc_spec n h
  · exact absurd (OMA.A394957B5.chk_spec n h) (Nat.not_le.mpr hlt)
