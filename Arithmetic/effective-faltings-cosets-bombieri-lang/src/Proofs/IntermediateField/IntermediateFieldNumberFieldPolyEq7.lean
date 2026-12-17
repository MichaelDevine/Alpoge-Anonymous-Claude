module
public import Proofs.NumberField.NumberFieldPlaceDerivation
public import Proofs.NumberField.NumberFieldPolyFinrankLe5
public import Proofs.NumberField.NumberFieldPolyAlgHomEq
public import Proofs.NumberField.NumberFieldPlaceFinrankEq13
public import Proofs.NumberField.NumberFieldPlace
public import Proofs.NumberField.NumberFieldPlaceAlgHomLt
public import Proofs.NumberField.NumberFieldPolyFinrankEq4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_340
open aux_sym_4157 NumberField Height Polynomial Module

private theorem aux_eq_lem_6672 {F₀ F : Type} [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F)
    (x : F₀) : ht (f x) = ht x := by
  let := f.toAlgebra
  have hmul : finrank ℚ F₀ * finrank F₀ F = finrank ℚ F := Module.finrank_mul_finrank ℚ F₀ F
  have h := aux_sym_5167.AuxNs4620.Frame.AuxNs1028.AuxNs1385.finrank_alg_hom_eq_lem_22
    (aux_sym_5167.AuxNs4620.Frame.AuxNs1028.aux_lem_26295 aux_sym_5167.AuxNs4620.Frame.AuxNs1028.aux_lem_24353
      aux_sym_5167.AuxNs4620.Frame.AuxNs1028.aux_lem_31663) F₀ F x
  have h0 : (0 : ℝ) < finrank F₀ F := by exact_mod_cast Module.finrank_pos
  have h1 : (0 : ℝ) < finrank ℚ F₀ := by exact_mod_cast Module.finrank_pos
  unfold ht
  change logHeight₁ (algebraMap F₀ F x) / _ = _
  rw [h, ← hmul]
  push_cast
  field_simp

private theorem eq_of_number_field_aeval_lem {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (x : F) {r : L} (hr : aeval r (minpoly ℚ x) = 0) : ht r = ht x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly ℚ x).aroots L := mem_aroots.mpr ⟨minpoly.ne_zero hx, hr⟩
  set φ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hx).symm ⟨r, hmem⟩
  have hφ : φ (IntermediateField.AdjoinSimple.gen ℚ x) = r :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hx ⟨r, hmem⟩
  have h1 := aux_eq_lem_6672 φ.toRingHom (IntermediateField.AdjoinSimple.gen ℚ x)
  have h2 := aux_eq_lem_6672 (IntermediateField.adjoin ℚ ({x} : Set F)).val.toRingHom (IntermediateField.AdjoinSimple.gen ℚ x)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ] at h1
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val,
    IntermediateField.AdjoinSimple.coe_gen] at h2
  rw [h1, h2]

theorem aux_lem_20148 : numberFieldFinrankCoeffDef := by
  intro F _ _ x k
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  set p := minpoly ℚ x with hp
  obtain ⟨L, _, _, hA, e, -, aux_sym_5060⟩ :=
    aux_sym_5167.AuxNs4620.Frame.AuxNs1028.aux_lem_8048 ℚ p (minpoly.monic hx) (Algebra.IsSeparable.isSeparable ℚ x)
  obtain rfl : hA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have aux_sym_5102 : ∀ j, ht (e j) = ht x := fun j => by
    refine eq_of_number_field_aeval_lem x ?_
    rw [aeval_def, eval₂_eq_eval_map, ← hp, aux_sym_5060, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hcoeff : algebraMap ℚ L (p.coeff k) = (∏ j, (X - C (e j))).coeff k := by
    rw [← aux_sym_5060, coeff_map]
  have hL : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hL' : (finrank ℚ L : ℝ) ≠ 0 := hL.ne'
  have aux_sym_5417 : ∀ y : L, logHeight₁ y = finrank ℚ L * ht y := fun y => by
    unfold ht; field_simp
  have hbound := aux_sym_5167.AuxNs4620.Frame.AuxNs1028.aux_decl_970 L e k
  rw [← hcoeff, aux_sym_5417] at hbound
  simp only [aux_sym_5417, aux_sym_5102, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbound
  have h_step_43670 : ht (p.coeff k) ≤ p.natDegree * (ht x + Real.log 2) := by
    rw [← aux_eq_lem_6672 (algebraMap ℚ L)]
    have hmul : (finrank ℚ L : ℝ) * ht (algebraMap ℚ L (p.coeff k)) ≤
        finrank ℚ L * (p.natDegree * (ht x + Real.log 2)) :=
      hbound.trans_eq (by ring)
    exact le_of_mul_le_mul_left hmul hL
  have hd : (p.natDegree : ℝ) ≤ finrank ℚ F := by exact_mod_cast minpoly.natDegree_le x
  have hx0 : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  calc ht (p.coeff k) ≤ p.natDegree * (ht x + Real.log 2) := h_step_43670
    _ ≤ finrank ℚ F * (ht x + 1) := by
      gcongr

end aux_sym_5167.V.AuxNs1934.aux_sym_340
