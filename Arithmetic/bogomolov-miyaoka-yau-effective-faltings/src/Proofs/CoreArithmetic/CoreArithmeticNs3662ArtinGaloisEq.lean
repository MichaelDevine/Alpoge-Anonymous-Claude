import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private lemma artin_galois_eq_zero_lem_278 (hC : ArtinGaloisStruct412) (P : Place k F) : P.nat_deg_exists_lem (1 : F) = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma core_arithmetic_eq_lem_5304 (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) (P : Place k F) {a : F} (ha : a ≠ 0) :
    P.nat_deg_exists_lem a⁻¹ = -P.nat_deg_exists_lem a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, artin_galois_eq_zero_lem_278 hC P] at h
  omega

private lemma val_iff_lem_118 (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) (P : Place k F) {a : F} (ha : a ≠ 0) :
    P.nat_deg_exists_lem (-a) = P.nat_deg_exists_lem a := by
  have h1 : P.nat_deg_exists_lem (algebraMap k F (-1)) = 0 := hC k F P (-1) (neg_ne_zero.2 one_ne_zero)
  have h := hM k F P (algebraMap k F (-1)) a (by simp) ha
  rw [h1, zero_add] at h
  simpa using h

private lemma witt_subspace_eq_lem_3564 (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) (P : Place k F) {z : F} (hz : z ≠ 0)
    (n : ℕ) : P.nat_deg_exists_lem (z ^ n) = n * P.nat_deg_exists_lem z := by
  induction n with
  | zero => simp [artin_galois_eq_zero_lem_278 hC P]
  | succ n ih =>
    rw [pow_succ, hM k F P _ _ (pow_ne_zero _ hz) hz, ih]
    push_cast
    ring

private lemma core_arithmetic_eq_lem_19856 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (P : Place k F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (h : P.nat_deg_exists_lem a < P.nat_deg_exists_lem b) :
    a + b ≠ 0 ∧ P.nat_deg_exists_lem (a + b) = P.nat_deg_exists_lem a := by
  have hnb := val_iff_lem_118 hM hC P hb
  have hs : P.suppSumProdDef (P.nat_deg_exists_lem a) (a + b) := hA k F P _ a b (Or.inr le_rfl) (Or.inr h.le)
  have hab : a + b ≠ 0 := by
    intro h0
    have : a = -b := eq_neg_of_add_eq_zero_left h0
    rw [this, hnb] at h
    exact lt_irrefl _ h
  refine ⟨hab, ?_⟩
  rcases hs with h0 | hle
  · exact absurd h0 hab
  by_contra coeff_ne_zero_of_val_lem
  have hlt : P.nat_deg_exists_lem a + 1 ≤ P.nat_deg_exists_lem (a + b) := by omega
  have hsum : P.suppSumProdDef (P.nat_deg_exists_lem a + 1) (a + b + -b) :=
    hA k F P _ _ _ (Or.inr hlt) (Or.inr (by rw [hnb]; omega))
  rcases hsum with h0 | h1
  · exact ha (by simpa using h0)
  · simp at h1

private lemma core_arithmetic_ne_zero_lem_152 (hS : ArtinGaloisStruct150) (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) {P Q : Place k F}
    (hPQ : P ≠ Q) : ∃ z : F, z ≠ 0 ∧ 0 < P.nat_deg_exists_lem z ∧ Q.nat_deg_exists_lem z < 0 := by
  obtain ⟨a, ha, hPa, hQa⟩ := hS k F P Q hPQ
  obtain ⟨b, hb, hQb, hPb⟩ := hS k F Q P hPQ.symm
  refine ⟨a * b⁻¹, mul_ne_zero ha (inv_ne_zero hb), ?_, ?_⟩
  · rw [hM k F P _ _ ha (inv_ne_zero hb), core_arithmetic_eq_lem_5304 hM hC P hb]
    omega
  · rw [hM k F Q _ _ ha (inv_ne_zero hb), core_arithmetic_eq_lem_5304 hM hC Q hb]
    omega

private lemma core_arithmetic_ne_zero_lem_530 (hS : ArtinGaloisStruct150) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (hR : ArtinGaloisStruct296)
    (P : Place k F) (T : Finset (Place k F)) (hP : P ∉ T) :
    ∃ u : F, u ≠ 0 ∧ 0 < P.nat_deg_exists_lem u ∧ ∀ Q ∈ T, Q.nat_deg_exists_lem u < 0 := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ : ∃ x : F, x ∉ P.R := by
      by_contra h
      push Not at h
      exact P.ne_top (eq_top_iff.2 fun x _ => h x)
    have hx' : ¬ P.suppSumProdDef 0 x := fun h => hx ((hR k F P x).2 h)
    simp only [Place.suppSumProdDef, not_or, not_le] at hx'
    refine ⟨x⁻¹, inv_ne_zero hx'.1, ?_, by simp⟩
    rw [core_arithmetic_eq_lem_5304 hM hC P hx'.1]
    omega
  | @insert Q T h_step_hyp_55370 ih =>
    have h_step_hyp_50318 : P ∉ T := fun h => hP (Finset.mem_insert_of_mem h)
    have hPQ : P ≠ Q := fun h => hP (h ▸ Finset.mem_insert_self P T)
    obtain ⟨y, hy, h_step_hyp_38010, h_step_hyp_5276⟩ := ih h_step_hyp_50318
    obtain ⟨z, hz, hPz, hQz⟩ := core_arithmetic_ne_zero_lem_152 hS hM hC hPQ
    by_cases h_step_hyp_38968 : Q.nat_deg_exists_lem y < 0
    · refine ⟨y, hy, h_step_hyp_38010, fun Q' hQ' => ?_⟩
      rcases Finset.mem_insert.1 hQ' with rfl | hQ'
      · exact h_step_hyp_38968
      · exact h_step_hyp_5276 Q' hQ'
    push Not at h_step_hyp_38968
    set N := T.sup fun Q' => (-(Q'.nat_deg_exists_lem y)).toNat
    set r := N + 1 with hr
    have hzr : z ^ r ≠ 0 := pow_ne_zero _ hz
    have h_step_hyp_30152 : ∀ Q' : Place k F, Q'.nat_deg_exists_lem (z ^ r) = (r : ℤ) * Q'.nat_deg_exists_lem z :=
      fun Q' => witt_subspace_eq_lem_3564 hM hC Q' hz r
    have hr1 : (1 : ℤ) ≤ r := by simp [hr]
    have h_nat_deg_lt_hyp_26 : Q.nat_deg_exists_lem (z ^ r) < Q.nat_deg_exists_lem y := by
      rw [h_step_hyp_30152]; nlinarith
    obtain ⟨hu, h_step_hyp_42156⟩ := core_arithmetic_eq_lem_19856 hM hA hC Q hzr hy h_nat_deg_lt_hyp_26
    rw [add_comm] at hu h_step_hyp_42156
    refine ⟨y + z ^ r, hu, ?_, fun Q' hQ' => ?_⟩
    · have hsum : P.suppSumProdDef 1 (y + z ^ r) :=
        hA k F P 1 y (z ^ r) (Or.inr (by omega)) (Or.inr (by rw [h_step_hyp_30152]; nlinarith))
      rcases hsum with h0 | h1
      · exact absurd h0 hu
      · omega
    rcases Finset.mem_insert.1 hQ' with rfl | hQ'
    · rw [h_step_hyp_42156, h_step_hyp_30152]; nlinarith
    have h_step_hyp_55972 := h_step_hyp_5276 Q' hQ'
    by_cases h_step_hyp_31988 : 0 ≤ Q'.nat_deg_exists_lem z
    · have hlt : Q'.nat_deg_exists_lem y < Q'.nat_deg_exists_lem (z ^ r) := by rw [h_step_hyp_30152]; nlinarith
      rw [(core_arithmetic_eq_lem_19856 hM hA hC Q' hy hzr hlt).2]
      exact h_step_hyp_55972
    · push Not at h_step_hyp_31988
      have hle : (((-(Q'.nat_deg_exists_lem y)).toNat : ℕ) : ℤ) ≤ N :=
        Nat.cast_le.2 (Finset.le_sup (f := fun Q' => (-(Q'.nat_deg_exists_lem y)).toNat) hQ')
      have ideal_mem_lem_130 : -(Q'.nat_deg_exists_lem y) ≤ (((-(Q'.nat_deg_exists_lem y)).toNat : ℕ) : ℤ) := Int.self_le_toNat _
      have hrN : (r : ℤ) = N + 1 := by simp [hr]
      have hlt : Q'.nat_deg_exists_lem (z ^ r) < Q'.nat_deg_exists_lem y := by rw [h_step_hyp_30152]; nlinarith
      have h := (core_arithmetic_eq_lem_19856 hM hA hC Q' hzr hy hlt).2
      rw [add_comm] at h
      rw [h, h_step_hyp_30152]
      nlinarith

theorem core_arithmetic_eq_lem_18632 : IsArtinGaloisEqPred1720 := by
  intro hS hM hA hC hR k F _ _ _ _ S P _
  obtain ⟨u, hu, h_val_hyp_196, hT⟩ := core_arithmetic_ne_zero_lem_530 hS hM hA hC hR P (S.erase P) (by simp)
  exact ⟨u, hu, h_val_hyp_196, fun Q hQ hQP => hT Q (Finset.mem_erase.2 ⟨hQP, hQ⟩)⟩

end Arithmetic2.CoreArithmeticNs3662
