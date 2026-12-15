import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private theorem artin_galois_eq_lem_2574 (IsConvexMeasureExistsPred82 : AbsStruct76) {y : F} (hy : y ≠ 0) (P : Place k F) :
    matrixLinearDef_1382 k y P = max 0 (-(P.nat_deg_exists_lem y)) := by
  unfold matrixLinearDef_1382
  refine SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ ((IsConvexMeasureExistsPred82 k F y hy).subset fun Q hQ => ?_) P
  simp only [Function.mem_support, Set.mem_ofPred_eq] at hQ ⊢
  intro h
  apply hQ
  rw [h]
  simp

omit [MatrixLinearNs232 k F] in
private theorem artin_galois_eq_of_lin_indep_lem_4 {x : F} (hx : Transcendental k x) :
    LinearIndependent k fun j : ℕ => x ^ j := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
  simpa [Polynomial.coe_basisMonomials, Function.comp_def] using h

theorem artin_galois_eq_lem_8200 : IsArtinGaloisEqPred1684 := by
  intro hN hI hF hS hM _ _ _ IsConvexMeasureExistsPred82 _ k F _ _ _ _ x hx
  obtain ⟨matrix_linear_mem_lem_1702, hfin⟩ := hN k F x hx
  have := hfin
  have hx0 : x ≠ 0 := by simpa using hx 0
  let u := Module.finBasis (IntermediateField.adjoin k {x}) F
  have hu0 : ∀ i, (u i : F) ≠ 0 := fun i => u.ne_zero i
  let C : SchemesCurvesNs8 k F := ∑ i, matrixLinearDef_1382 k (u i : F)
  have h_le_hyp_1434 : ∀ (P : Place k F) (i : Fin (Module.finrank (IntermediateField.adjoin k {x}) F)),
      max 0 (-(P.nat_deg_exists_lem (u i))) ≤ C P := by
    intro P i
    rw [← artin_galois_eq_lem_2574 IsConvexMeasureExistsPred82 (hu0 i) P]
    simp only [C, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.single_le_sum (f := fun i => matrixLinearDef_1382 k (u i : F) P) (fun i' _ => ?_)
      (Finset.mem_univ i)
    rw [artin_galois_eq_lem_2574 IsConvexMeasureExistsPred82 (hu0 i') P]
    exact le_max_left _ _
  have val_fld_5594 : 0 ≤ C := by
    intro P
    by_cases hn : Module.finrank (IntermediateField.adjoin k {x}) F = 0
    · simp only [C, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply]
      exact Finset.sum_nonneg fun i _ => by
        rw [artin_galois_eq_lem_2574 IsConvexMeasureExistsPred82 (hu0 i) P]
        exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (h_le_hyp_1434 P ⟨0, Nat.pos_of_ne_zero hn⟩)
  refine ⟨C.deg_ne_lem, fun r => ?_⟩
  set A := (r : ℤ) • matrixLinearDef_1382 k x with hA
  have hmem : ∀ (j : Fin (r + 1)) (i : Fin (Module.finrank (IntermediateField.adjoin k {x}) F)),
      x ^ (j : ℕ) * u i ∈ matrixDef_200 k (A + C) := by
    intro j i
    rw [hI k F]
    intro P
    right
    have hj : (j : ℤ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp j.2
    rw [hM k F P _ _ (pow_ne_zero _ hx0) (hu0 i), P.artin_galois_eq_lem_18 hM hx0]
    simp only [hA, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [artin_galois_eq_lem_2574 IsConvexMeasureExistsPred82 hx0 P]
    have hc := h_le_hyp_1434 P i
    have hui := le_max_right 0 (-(P.nat_deg_exists_lem (u i)))
    rcases le_total 0 (P.nat_deg_exists_lem x) with h | h
    · rw [max_eq_left (by omega)]
      nlinarith
    · rw [max_eq_right (by omega)]
      nlinarith
  let V := matrixDef_200 k (A + C)
  let v : Fin (r + 1) × Fin (Module.finrank (IntermediateField.adjoin k {x}) F) → V :=
    fun p => ⟨x ^ (p.1 : ℕ) * u p.2, hmem p.1 p.2⟩
  have deriv_coeff_nat_deg_le_lem_6 : LinearIndependent k fun j : Fin (r + 1) =>
      (IntermediateField.AdjoinSimple.gen k x) ^ (j : ℕ) := by
    refine LinearIndependent.of_comp (IsScalarTower.toAlgHom k (IntermediateField.adjoin k {x}) F).toLinearMap ?_
    have h := (artin_galois_eq_of_lin_indep_lem_4 matrix_linear_mem_lem_1702).comp (fun j : Fin (r + 1) => (j : ℕ))
      Fin.val_injective
    convert h using 1
    funext j
    simp
  have mvpoly_poly_tot_deg_le_lem_206 := linearIndependent_smul deriv_coeff_nat_deg_le_lem_6 u.linearIndependent
  have core_arithmetic_eq_lem_15176 : LinearIndependent k v := by
    refine LinearIndependent.of_comp V.subtype ?_
    convert mvpoly_poly_tot_deg_le_lem_206 using 1
    funext p
    simp [v, Algebra.smul_def]
  have : FiniteDimensional k V := hF k F _
  have hcard := core_arithmetic_eq_lem_15176.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have core_arithmetic_exists_lem_630 := hS k F A (A + C) (le_add_of_nonneg_right val_fld_5594)
  rw [add_sub_cancel_left] at core_arithmetic_exists_lem_630
  have h_card_le_hyp_198 : ((r + 1 : ℕ) : ℤ) * Module.finrank (IntermediateField.adjoin k {x}) F ≤
      Module.finrank k V := by exact_mod_cast hcard
  push_cast at h_card_le_hyp_198
  have hn : (0 : ℤ) ≤ Module.finrank (IntermediateField.adjoin k {x}) F := by positivity
  linarith

end Arithmetic2.CoreArithmeticNs3662
