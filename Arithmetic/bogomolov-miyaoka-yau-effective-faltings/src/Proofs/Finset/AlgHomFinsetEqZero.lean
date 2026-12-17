import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private lemma aux_eq_zero_lem_691 (hC : algHomDef_173) (P : aux_sym_9762 k F) : P.aux_sym_61 (1 : F) = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma aux_eq_lem_3526 (hM : auxDef_6758) (hC : algHomDef_173) (P : aux_sym_9762 k F) {a : F} (ha : a ≠ 0) :
    P.aux_sym_61 a⁻¹ = -P.aux_sym_61 a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, aux_eq_zero_lem_691 hC P] at h
  omega

private lemma aux_lem_6324 (hM : auxDef_6758) (hC : algHomDef_173) (P : aux_sym_9762 k F) {a : F} (ha : a ≠ 0) :
    P.aux_sym_61 (-a) = P.aux_sym_61 a := by
  have h1 : P.aux_sym_61 (algebraMap k F (-1)) = 0 := hC k F P (-1) (neg_ne_zero.2 one_ne_zero)
  have h := hM k F P (algebraMap k F (-1)) a (by simp) ha
  rw [h1, zero_add] at h
  simpa using h

private lemma aux_eq_lem_16617 (hM : auxDef_6758) (hC : algHomDef_173) (P : aux_sym_9762 k F) {z : F} (hz : z ≠ 0)
    (n : ℕ) : P.aux_sym_61 (z ^ n) = n * P.aux_sym_61 z := by
  induction n with
  | zero => simp [aux_eq_zero_lem_691 hC P]
  | succ n ih =>
    rw [pow_succ, hM k F P _ _ (pow_ne_zero _ hz) hz, ih]
    push_cast
    ring

private lemma aux_lem_25731 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (P : aux_sym_9762 k F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (h : P.aux_sym_61 a < P.aux_sym_61 b) :
    a + b ≠ 0 ∧ P.aux_sym_61 (a + b) = P.aux_sym_61 a := by
  have hnb := aux_lem_6324 hM hC P hb
  have hs : P.aux_decl_218 (P.aux_sym_61 a) (a + b) := hA k F P _ a b (Or.inr le_rfl) (Or.inr h.le)
  have hab : a + b ≠ 0 := by
    intro h0
    have : a = -b := eq_neg_of_add_eq_zero_left h0
    rw [this, hnb] at h
    exact lt_irrefl _ h
  refine ⟨hab, ?_⟩
  rcases hs with h0 | hle
  · exact absurd h0 hab
  by_contra aux_sym_8036
  have hlt : P.aux_sym_61 a + 1 ≤ P.aux_sym_61 (a + b) := by omega
  have hsum : P.aux_decl_218 (P.aux_sym_61 a + 1) (a + b + -b) :=
    hA k F P _ _ _ (Or.inr hlt) (Or.inr (by rw [hnb]; omega))
  rcases hsum with h0 | h1
  · exact ha (by simpa using h0)
  · simp at h1

private lemma aux_ne_zero_lem_221 (hS : auxDef_2960) (hM : auxDef_6758) (hC : algHomDef_173) {P Q : aux_sym_9762 k F}
    (hPQ : P ≠ Q) : ∃ z : F, z ≠ 0 ∧ 0 < P.aux_sym_61 z ∧ Q.aux_sym_61 z < 0 := by
  obtain ⟨a, ha, hPa, hQa⟩ := hS k F P Q hPQ
  obtain ⟨b, hb, hQb, hPb⟩ := hS k F Q P hPQ.symm
  refine ⟨a * b⁻¹, mul_ne_zero ha (inv_ne_zero hb), ?_, ?_⟩
  · rw [hM k F P _ _ ha (inv_ne_zero hb), aux_eq_lem_3526 hM hC P hb]
    omega
  · rw [hM k F Q _ _ ha (inv_ne_zero hb), aux_eq_lem_3526 hM hC Q hb]
    omega

private lemma ne_zero_of_finset_lem_21 (hS : auxDef_2960) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (hR : auxDef_6227)
    (P : aux_sym_9762 k F) (T : Finset (aux_sym_9762 k F)) (hP : P ∉ T) :
    ∃ u : F, u ≠ 0 ∧ 0 < P.aux_sym_61 u ∧ ∀ Q ∈ T, Q.aux_sym_61 u < 0 := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ : ∃ x : F, x ∉ P.R := by
      by_contra h
      push Not at h
      exact P.ne_top (eq_top_iff.2 fun x _ => h x)
    have hx' : ¬ P.aux_decl_218 0 x := fun h => hx ((hR k F P x).2 h)
    simp only [aux_sym_9762.aux_decl_218, not_or, not_le] at hx'
    refine ⟨x⁻¹, inv_ne_zero hx'.1, ?_, by simp⟩
    rw [aux_eq_lem_3526 hM hC P hx'.1]
    omega
  | @insert Q T h_step_49029 ih =>
    have h_step_44540 : P ∉ T := fun h => hP (Finset.mem_insert_of_mem h)
    have hPQ : P ≠ Q := fun h => hP (h ▸ Finset.mem_insert_self P T)
    obtain ⟨y, hy, h_step_33559, h_step_4636⟩ := ih h_step_44540
    obtain ⟨z, hz, hPz, hQz⟩ := aux_ne_zero_lem_221 hS hM hC hPQ
    by_cases h_step_34435 : Q.aux_sym_61 y < 0
    · refine ⟨y, hy, h_step_33559, fun Q' hQ' => ?_⟩
      rcases Finset.mem_insert.1 hQ' with rfl | hQ'
      · exact h_step_34435
      · exact h_step_4636 Q' hQ'
    push Not at h_step_34435
    set N := T.sup fun Q' => (-(Q'.aux_sym_61 y)).toNat
    set r := N + 1 with hr
    have hzr : z ^ r ≠ 0 := pow_ne_zero _ hz
    have h_step_26621 : ∀ Q' : aux_sym_9762 k F, Q'.aux_sym_61 (z ^ r) = (r : ℤ) * Q'.aux_sym_61 z :=
      fun Q' => aux_eq_lem_16617 hM hC Q' hz r
    have hr1 : (1 : ℤ) ≤ r := by simp [hr]
    have h_step_56087 : Q.aux_sym_61 (z ^ r) < Q.aux_sym_61 y := by
      rw [h_step_26621]; nlinarith
    obtain ⟨hu, h_step_37183⟩ := aux_lem_25731 hM hA hC Q hzr hy h_step_56087
    rw [add_comm] at hu h_step_37183
    refine ⟨y + z ^ r, hu, ?_, fun Q' hQ' => ?_⟩
    · have hsum : P.aux_decl_218 1 (y + z ^ r) :=
        hA k F P 1 y (z ^ r) (Or.inr (by omega)) (Or.inr (by rw [h_step_26621]; nlinarith))
      rcases hsum with h0 | h1
      · exact absurd h0 hu
      · omega
    rcases Finset.mem_insert.1 hQ' with rfl | hQ'
    · rw [h_step_37183, h_step_26621]; nlinarith
    have h_step_49566 := h_step_4636 Q' hQ'
    by_cases h_step_28206 : 0 ≤ Q'.aux_sym_61 z
    · have hlt : Q'.aux_sym_61 y < Q'.aux_sym_61 (z ^ r) := by rw [h_step_26621]; nlinarith
      rw [(aux_lem_25731 hM hA hC Q' hy hzr hlt).2]
      exact h_step_49566
    · push Not at h_step_28206
      have hle : (((-(Q'.aux_sym_61 y)).toNat : ℕ) : ℤ) ≤ N :=
        Nat.cast_le.2 (Finset.le_sup (f := fun Q' => (-(Q'.aux_sym_61 y)).toNat) hQ')
      have aux_sym_6294 : -(Q'.aux_sym_61 y) ≤ (((-(Q'.aux_sym_61 y)).toNat : ℕ) : ℤ) := Int.self_le_toNat _
      have hrN : (r : ℤ) = N + 1 := by simp [hr]
      have hlt : Q'.aux_sym_61 (z ^ r) < Q'.aux_sym_61 y := by rw [h_step_26621]; nlinarith
      have h := (aux_lem_25731 hM hA hC Q' hzr hy hlt).2
      rw [add_comm] at h
      rw [h, h_step_26621]
      nlinarith

theorem aux_lem_24173 : auxDef_11074 := by
  intro hS hM hA hC hR k F _ _ _ _ S P _
  obtain ⟨u, hu, h_step_32599, hT⟩ := ne_zero_of_finset_lem_21 hS hM hA hC hR P (S.erase P) (by simp)
  exact ⟨u, hu, h_step_32599, fun Q hQ hQP => hT Q (Finset.mem_erase.2 ⟨hQP, hQ⟩)⟩

end aux_sym_5167.AuxNs6291
