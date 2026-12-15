import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

section Helpers

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem ideal_abs_exists_lem_26 (P : Place k F) : P.nat_deg_exists_lem 0 = 0 := by
  have h_closed_hyp_32 : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  have hnot : ¬ BddAbove (Set.univ : Set ℕ) := not_bddAbove_univ
  unfold Place.nat_deg_exists_lem Place.IsIdealAbsExistsPred6
  rw [h_closed_hyp_32, Nat.sSup_of_not_bddAbove hnot]
  simp

private theorem coeff_eq_lem_110 (P : Place k F) (z f : F) (i : ℤ) :
    (P.sum_exists_lem_8 z f).coeff i = P.mvpoly_poly_tot_deg_exists_lem z i f := by
  have h : (Function.support fun i => P.mvpoly_poly_tot_deg_exists_lem z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.nat_deg_exists_lem f, ?_⟩).isPWO
    intro i hi
    by_contra hlt
    exact hi (by simp [Place.mvpoly_poly_tot_deg_exists_lem, lt_of_not_ge hlt])
  simp [Place.sum_exists_lem_8, h]

private theorem matrix_linear_eq_lem_5304 [MatrixLinearNs232 k F] (hmul : ArtinGaloisStruct316) (hconst : ArtinGaloisStruct412) (P : Place k F)
    (z : F) (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.sum_exists_lem_8 z f) {f : F} (hf : f ≠ 0) :
    (φ f).order = P.nat_deg_exists_lem f := by
  have low : ∀ g : F, g ≠ 0 → P.nat_deg_exists_lem g ≤ (φ g).order := by
    intro g hg
    have coeff_ne_zero_of_val_lem : φ g ≠ 0 := (map_ne_zero φ).mpr hg
    by_contra hlt
    push Not at hlt
    have hc : (φ g).coeff (φ g).order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.mp coeff_ne_zero_of_val_lem
    have h_step_hyp_40776 : ∀ i, (φ g).coeff i = P.mvpoly_poly_tot_deg_exists_lem z i g := fun i => by rw [hφ g, coeff_eq_lem_110]
    rw [h_step_hyp_40776] at hc
    exact hc (by simp [Place.mvpoly_poly_tot_deg_exists_lem, hlt])
  have hsum : P.nat_deg_exists_lem f + P.nat_deg_exists_lem f⁻¹ = 0 := by
    rw [← hmul k F P f f⁻¹ hf (inv_ne_zero hf), mul_inv_cancel₀ hf, ← map_one (algebraMap k F)]
    exact hconst k F P 1 one_ne_zero
  have horder : (φ f).order + (φ f⁻¹).order = 0 := by
    rw [← HahnSeries.order_mul ((map_ne_zero φ).mpr hf) ((map_ne_zero φ).mpr (inv_ne_zero hf)),
      ← map_mul, mul_inv_cancel₀ hf, map_one, HahnSeries.order_one]
  have h1 := low f hf
  have h2 := low f⁻¹ (inv_ne_zero hf)
  omega

private def matrixLinearDef_512 {E : Type} [Field E] [Algebra k E] (A : Derivation ℤ E E)
    (h : ∀ c : k, A (algebraMap k E c) = 0) : Derivation k E E where
  toFun := A
  map_add' := A.map_add
  map_smul' c e := by
    simp only [RingHom.id_apply, Algebra.smul_def, A.leibniz, h, Algebra.algebraMap_self,
      mul_zero, add_zero]
  map_one_eq_zero' := A.map_one_eq_zero
  leibniz' := A.leibniz

end Helpers

section Local

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [MatrixLinearNs232 k F] [MatrixLinearNs232 k E]

private theorem matrix_linear_eq_lem_10806 (hmul : ArtinGaloisStruct316) (hconst : ArtinGaloisStruct412) (hmem : ArtinGaloisStruct296)
    (h_step_hyp_20302 : ArtinGaloisStruct334) (h_sum_eq_zero_hyp : ArtinGaloisStruct600) (h_step_hyp_15338 : ArtinGaloisStruct500) (matrix_linear_eq_lem_5150 : ArtinGaloisStruct354)
    (diff_deriv_eq_lem_12 : SumStruct90) (h_step_hyp_50812 : Frame k F) (h_step_hyp_45938 : Frame k E)
    (hD : ∀ f : F, h_step_hyp_45938.D (algebraMap F E f) = algebraMap F E (h_step_hyp_50812.D f)) (Q : Place k E) :
    h_step_hyp_45938.K Q = (Q.matrix_linear_ne_zero_lem_412 F : ℤ) * h_step_hyp_50812.K (Q.IsPolynomialRingsLePred F) + Q.matrix_linear_ne_zero_lem_412 F - 1 := by
  have : CharZero k := MatrixLinearNs232.val_fld_5046 (F := F)
  obtain ⟨t, ht⟩ := h_step_hyp_20302 k F (Q.IsPolynomialRingsLePred F)
  obtain ⟨w, hw⟩ := h_step_hyp_20302 k E Q
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rintro rfl
    rw [ideal_abs_exists_lem_26] at ht
    exact zero_ne_one ht
  have hte : Q.nat_deg_exists_lem (algebraMap F E t) = Q.matrix_linear_ne_zero_lem_412 F := by rw [h_sum_eq_zero_hyp k F E Q t matrix_linear_exists_lem_1318, ht, mul_one]
  have hpos : 0 < (Q.matrix_linear_ne_zero_lem_412 F : ℤ) := by
    have hsum : (Q.IsPolynomialRingsLePred F).nat_deg_exists_lem t + (Q.IsPolynomialRingsLePred F).nat_deg_exists_lem t⁻¹ = 0 := by
      rw [← hmul k F _ t t⁻¹ matrix_linear_exists_lem_1318 (inv_ne_zero matrix_linear_exists_lem_1318), mul_inv_cancel₀ matrix_linear_exists_lem_1318,
        ← map_one (algebraMap k F)]
      exact hconst k F _ 1 one_ne_zero
    have hinv : Q.nat_deg_exists_lem (algebraMap F E t⁻¹) = -(Q.matrix_linear_ne_zero_lem_412 F : ℤ) := by
      rw [h_sum_eq_zero_hyp k F E Q t⁻¹ (inv_ne_zero matrix_linear_exists_lem_1318)]
      have h1 : (Q.IsPolynomialRingsLePred F).nat_deg_exists_lem t⁻¹ = -1 := by linarith
      rw [h1]
      ring
    have h_step_hyp_55338 : t⁻¹ ∉ (Q.IsPolynomialRingsLePred F).R := by
      rw [hmem k F _ t⁻¹]
      rintro (h | h)
      · exact inv_ne_zero matrix_linear_exists_lem_1318 h
      · linarith
    have h_step_hyp_56162 : ¬ Q.suppSumProdDef 0 (algebraMap F E t⁻¹) := by
      rw [← hmem k E Q]
      exact fun h => h_step_hyp_55338 (ValuationSubring.mem_comap.mpr h)
    simp only [Place.suppSumProdDef, not_or, not_le] at h_step_hyp_56162
    linarith [h_step_hyp_56162.2]
  obtain ⟨φ, hφ, -⟩ := matrix_linear_eq_lem_5150 k E Q w hw
  have h_step_hyp_40776 : ∀ f i, (φ f).coeff i = Q.mvpoly_poly_tot_deg_exists_lem w i f := fun f i => by rw [hφ, coeff_eq_lem_110]
  have hb : ∀ c : k, (h_step_hyp_45938.D.restrictScalars ℤ) (algebraMap k E c) =
      algebraMap k E ((0 : Derivation ℤ k k) c) := by
    intro c
    simp
  have sumDef_264 : ∀ (f : E) (i : ℤ), Q.mvpoly_poly_tot_deg_exists_lem w i (h_step_hyp_45938.D f) =
      ∑ j ∈ Finset.Icc (Q.nat_deg_exists_lem (h_step_hyp_45938.D w)) (i + 1 - Q.nat_deg_exists_lem f),
        Q.mvpoly_poly_tot_deg_exists_lem w j (h_step_hyp_45938.D w) * ((i - j + 1 : ℤ) : k) * Q.mvpoly_poly_tot_deg_exists_lem w (i - j + 1) f := by
    intro f i
    have h := (diff_deriv_eq_lem_12 k E Q w (h_step_hyp_45938.D.restrictScalars ℤ) 0 hw hb).2 f i
    simpa only [Derivation.restrictScalars_apply, Derivation.zero_apply, zero_add] using h
  have h_le_hyp_2874 : h_step_hyp_45938.D w ≠ 0 := by
    intro h0
    have core_arithmetic_eq_lem_7230 : ∀ i, (φ (h_step_hyp_45938.D h_step_hyp_45938.x)).coeff i = 0 := by
      intro i
      rw [h_step_hyp_40776, sumDef_264, h0]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← h_step_hyp_40776, map_zero, HahnSeries.coeff_zero, zero_mul, zero_mul]
    have h1 : φ (h_step_hyp_45938.D h_step_hyp_45938.x) = 0 := HahnSeries.ext (funext core_arithmetic_eq_lem_7230)
    rw [h_step_hyp_45938.hD, map_one] at h1
    exact one_ne_zero h1
  have hlead : ∀ f : E, f ≠ 0 → Q.mvpoly_poly_tot_deg_exists_lem w (Q.nat_deg_exists_lem f) f ≠ 0 := by
    intro f hf
    rw [← h_step_hyp_40776, ← matrix_linear_eq_lem_5304 hmul hconst Q w φ hφ hf]
    exact mt HahnSeries.coeff_order_eq_zero.mp ((map_ne_zero φ).mpr hf)
  have h_ne_zero_hyp_1018 : algebraMap F E t ≠ 0 := (map_ne_zero _).mpr matrix_linear_exists_lem_1318
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i < Q.nat_deg_exists_lem (h_step_hyp_45938.D w) + Q.matrix_linear_ne_zero_lem_412 F - 1, Q.mvpoly_poly_tot_deg_exists_lem w i (h_step_hyp_45938.D (algebraMap F E t)) = 0 := by
    intro i hi
    rw [sumDef_264, hte, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hat : Q.mvpoly_poly_tot_deg_exists_lem w (Q.nat_deg_exists_lem (h_step_hyp_45938.D w) + Q.matrix_linear_ne_zero_lem_412 F - 1) (h_step_hyp_45938.D (algebraMap F E t)) ≠ 0 := by
    rw [sumDef_264, hte, show Q.nat_deg_exists_lem (h_step_hyp_45938.D w) + (Q.matrix_linear_ne_zero_lem_412 F : ℤ) - 1 + 1 - Q.matrix_linear_ne_zero_lem_412 F = Q.nat_deg_exists_lem (h_step_hyp_45938.D w) by ring,
      Finset.Icc_self, Finset.sum_singleton,
      show Q.nat_deg_exists_lem (h_step_hyp_45938.D w) + (Q.matrix_linear_ne_zero_lem_412 F : ℤ) - 1 - Q.nat_deg_exists_lem (h_step_hyp_45938.D w) + 1 = Q.matrix_linear_ne_zero_lem_412 F by ring]
    refine mul_ne_zero (mul_ne_zero (hlead _ h_le_hyp_2874) ?_) ?_
    · have coeff_ne_zero_of_val_lem : Q.matrix_linear_ne_zero_lem_412 F ≠ 0 := by omega
      exact_mod_cast coeff_ne_zero_of_val_lem
    · rw [← hte]
      exact hlead _ h_ne_zero_hyp_1018
  have val_fld_2864 : h_step_hyp_45938.D (algebraMap F E t) ≠ 0 := by
    intro h0
    rw [h0, ← h_step_hyp_40776, map_zero, HahnSeries.coeff_zero] at hat
    exact hat rfl
  have h_step_hyp_39716 : Q.nat_deg_exists_lem (h_step_hyp_45938.D (algebraMap F E t)) = Q.nat_deg_exists_lem (h_step_hyp_45938.D w) + Q.matrix_linear_ne_zero_lem_412 F - 1 := by
    rw [← matrix_linear_eq_lem_5304 hmul hconst Q w φ hφ val_fld_2864]
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rwa [h_step_hyp_40776])) ?_
    by_contra hlt
    push Not at hlt
    exact mt HahnSeries.coeff_order_eq_zero.mp ((map_ne_zero φ).mpr val_fld_2864)
      (by rw [h_step_hyp_40776]; exact polynomial_rings_le_of_mvpoly_poly_lem_152 _ hlt)
  have h_step_hyp_19442 : h_step_hyp_50812.D t ≠ 0 := fun h => val_fld_2864 (by rw [hD, h, map_zero])
  have h_step_hyp_20746 : Q.nat_deg_exists_lem (h_step_hyp_45938.D (algebraMap F E t)) = Q.matrix_linear_ne_zero_lem_412 F * (Q.IsPolynomialRingsLePred F).nat_deg_exists_lem (h_step_hyp_50812.D t) := by
    rw [hD]
    exact h_sum_eq_zero_hyp k F E Q _ h_step_hyp_19442
  rw [h_step_hyp_15338 k E h_step_hyp_45938 Q w hw, h_step_hyp_15338 k F h_step_hyp_50812 _ t ht]
  linear_combination h_step_hyp_39716 - h_step_hyp_20746

end Local

theorem matrix_linear_eq_lem_5522 : IsArtinGaloisEqPred1610 := by
  intro hsum h_sum_eq_zero_hyp h_deg_hyp_8 h_step_hyp_15338 hframe schemes_curves_eq_lem_3492 _ h_step_hyp_39324 h_step_hyp_53318 hmul _ hconst hmem h_step_hyp_20302 _ k F E
    _ _ _ _ _ _ _ _ _ _
  have : CharZero k := MatrixLinearNs232.val_fld_5046 (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨x, hx, -⟩ := MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := k) (F := F)
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, h_coeff_ne_zero_hyp_14⟩ := hframe k F x hxc
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  obtain ⟨A, hA, -⟩ := schemes_curves_eq_lem_3492 F E (D.restrictScalars ℤ)
  have h_step_hyp_5882 : ∀ c : k, A (algebraMap k E c) = 0 := by
    intro c
    rw [IsScalarTower.algebraMap_apply k F E, hA]
    simp
  let h_step_hyp_50812 : Frame k F := ⟨x, D, h_coeff_ne_zero_hyp_14⟩
  let h_step_hyp_45938 : Frame k E := ⟨algebraMap F E x, matrixLinearDef_512 A h_step_hyp_5882, by
    change A (algebraMap F E x) = 1
    rw [hA, Derivation.restrictScalars_apply, h_coeff_ne_zero_hyp_14, map_one]⟩
  have hD : ∀ f : F, h_step_hyp_45938.D (algebraMap F E f) = algebraMap F E (h_step_hyp_50812.D f) := fun f => hA f
  have hloc : ∀ Q : Place k E, h_step_hyp_45938.K Q = (Q.matrix_linear_ne_zero_lem_412 F : ℤ) * h_step_hyp_50812.K (Q.IsPolynomialRingsLePred F) + Q.matrix_linear_ne_zero_lem_412 F - 1 :=
    matrix_linear_eq_lem_10806 hmul hconst hmem h_step_hyp_20302 h_sum_eq_zero_hyp h_step_hyp_15338 h_step_hyp_53318 h_step_hyp_39324 h_step_hyp_50812 h_step_hyp_45938 hD
  choose T hT h_eq_hyp_5438 using fun P : Place k F => hsum k F E P
  have hU : ∀ Q : Place k E, Q ∉ h_step_hyp_50812.K.support.biUnion T → h_step_hyp_50812.K (Q.IsPolynomialRingsLePred F) = 0 := by
    intro Q hQ
    by_contra h
    exact hQ (Finset.mem_biUnion.mpr ⟨_, Finsupp.mem_support_iff.mpr h, (hT _ Q).mp rfl⟩)
  refine ⟨h_step_hyp_45938.K.support ∪ h_step_hyp_50812.K.support.biUnion T, fun Q hQ => ?_, ?_⟩
  · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hQ
    have h := hloc Q
    rw [hQ.1, hU Q hQ.2] at h
    omega
  · have h_step_hyp_35106 : h_step_hyp_45938.K.deg_ne_lem = ∑ Q ∈ h_step_hyp_45938.K.support ∪ h_step_hyp_50812.K.support.biUnion T, h_step_hyp_45938.K Q :=
      Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ => rfl)
    have h_nat_deg_hyp_76 : h_step_hyp_50812.K.deg_ne_lem = ∑ P ∈ h_step_hyp_50812.K.support, h_step_hyp_50812.K P := rfl
    rw [Finset.sum_congr rfl (fun Q _ => hloc Q)] at h_step_hyp_35106
    simp only [add_sub_assoc] at h_step_hyp_35106
    rw [Finset.sum_add_distrib] at h_step_hyp_35106
    have hdisj : Set.PairwiseDisjoint (h_step_hyp_50812.K.support : Set (Place k F)) T := by
      intro P _ P' _ coeff_ne_zero_of_val_lem
      exact Finset.disjoint_left.mpr fun Q h1 h2 =>
        coeff_ne_zero_of_val_lem (((hT P Q).mpr h1).symm.trans ((hT P' Q).mpr h2))
    have h_eq_hyp_1326 : ∑ Q ∈ h_step_hyp_45938.K.support ∪ h_step_hyp_50812.K.support.biUnion T,
        (Q.matrix_linear_ne_zero_lem_412 F : ℤ) * h_step_hyp_50812.K (Q.IsPolynomialRingsLePred F) = Module.finrank F E * h_step_hyp_50812.K.deg_ne_lem := by
      rw [← Finset.sum_subset Finset.subset_union_right
        (fun Q _ hQ => by rw [hU Q hQ, mul_zero]), Finset.sum_biUnion hdisj, h_nat_deg_hyp_76, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.sum_congr rfl (fun Q hQ => by rw [(hT P Q).mpr hQ] :
          ∀ Q ∈ T P, (Q.matrix_linear_ne_zero_lem_412 F : ℤ) * h_step_hyp_50812.K (Q.IsPolynomialRingsLePred F) = (Q.matrix_linear_ne_zero_lem_412 F : ℤ) * h_step_hyp_50812.K P),
        ← Finset.sum_mul, ← Nat.cast_sum, h_eq_hyp_5438 P]
    linear_combination -h_deg_hyp_8 k E h_step_hyp_45938 + h_step_hyp_35106 + h_eq_hyp_1326 + (Module.finrank F E : ℤ) * h_deg_hyp_8 k F h_step_hyp_50812

end Arithmetic2.CoreArithmeticNs3662
