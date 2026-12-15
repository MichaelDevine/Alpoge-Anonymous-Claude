import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private theorem matrix_linear_iff_lem_516 (IsConvexMeasureExistsPred82 : AbsStruct76) {x : F} (hx : x ≠ 0) :
    (matrixLinearDef_1382 k x).deg_ne_lem = (core_arithmetic_eq_lem_300 k x).artinGaloisDef_748 := by
  have hfin : (Function.support fun P : Place k F => max 0 (-(P.nat_deg_exists_lem x))).Finite := by
    refine (IsConvexMeasureExistsPred82 k F x hx).subset fun P hP => ?_
    intro h0
    apply hP
    simp only [h0, neg_zero, max_self]
  have happ : ∀ P : Place k F, matrixLinearDef_1382 k x P = max 0 (-(P.nat_deg_exists_lem x)) := fun P =>
    SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ hfin P
  have hsub : (matrixLinearDef_1382 k x).support ⊆ (core_arithmetic_eq_lem_300 k x).support := by
    intro P hP
    rw [Finsupp.mem_support_iff] at hP ⊢
    rw [supp_eq_lem IsConvexMeasureExistsPred82 hx]
    intro h0
    apply hP
    rw [happ, h0, neg_zero, max_self]
  unfold SchemesCurvesNs8.deg_ne_lem SchemesCurvesNs8.artinGaloisDef_748
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => rfl), Finsupp.sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [happ, supp_eq_lem IsConvexMeasureExistsPred82 hx]

private theorem finrank_le_lem_132 (hM : ArtinGaloisStruct316) (IsConvexMeasureExistsPred82 : AbsStruct76) (hF : ArtinGaloisStruct182)
    (hI : ArtinGaloisStruct230) (A : SchemesCurvesNs8 k F) {z : F} (hz : z ≠ 0) :
    Module.finrank k (matrixDef_200 k (A - core_arithmetic_eq_lem_300 k z)) ≤ Module.finrank k (matrixDef_200 k A) := by
  have := hF k F A
  have mvpoly_poly_coeff_eq_lem_106 : ∀ f ∈ matrixDef_200 k (A - core_arithmetic_eq_lem_300 k z), LinearMap.mulLeft k z⁻¹ f ∈ matrixDef_200 k A := by
    intro f hf
    rw [hI k F] at hf ⊢
    intro P
    have hf' := hf P
    rw [Finsupp.sub_apply, supp_eq_lem IsConvexMeasureExistsPred82 hz] at hf'
    have hzi : P.suppSumProdDef (-(P.nat_deg_exists_lem z)) z⁻¹ :=
      (P.matrix_linear_iff_lem_570 (inv_ne_zero hz)).mpr (le_of_eq (P.artin_galois_eq_lem_9850 hM hz).symm)
    have h := P.matrix_linear_le_lem_176 hM hzi hf'
    rw [show -P.nat_deg_exists_lem z + -(A P - P.nat_deg_exists_lem z) = -(A P) by ring] at h
    exact h
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.mulLeft k z⁻¹).restrict mvpoly_poly_coeff_eq_lem_106) ?_
  intro f g hfg
  apply Subtype.ext
  have h := congrArg Subtype.val hfg
  simp only [LinearMap.coe_restrict_apply, LinearMap.mulLeft_apply] at h
  exact mul_left_cancel₀ (inv_ne_zero hz) h

theorem artin_galois_eq_lem_7824 : IsArtinGaloisEqPred558 := by
  intro hPL h_step_hyp_56208 h_eq_hyp_594 hF hS hI IsConvexMeasureExistsPred82 hM _ _ _ _ k F _ _ _ _
  obtain ⟨x, hxt, -⟩ := MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := k) (F := F)
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    rintro c rfl
    exact hxt (isAlgebraic_algebraMap c)
  have hx0 : x ≠ 0 := by simpa using hnc 0
  obtain ⟨c, hc⟩ := hPL k F x hnc
  obtain ⟨hfd, hpd⟩ := h_step_hyp_56208 k F x hnc
  set n := Module.finrank (IntermediateField.adjoin k {x}) F with hn
  have hnpos : 0 < n := Module.finrank_pos
  have h_eq_hyp_3906 : (matrixLinearDef_1382 k x).deg_ne_lem = n := by rw [matrix_linear_iff_lem_516 IsConvexMeasureExistsPred82 hx0, hpd]
  refine ⟨c + 1, fun E => ?_⟩
  set B := matrixLinearDef_1382 k x
  set A := E ⊔ 0
  have h_step_hyp_8266 : E ≤ A := le_sup_left
  have h_ne_zero_hyp_1368 : 0 ≤ A := le_sup_right
  set r : ℕ := (c + A.deg_ne_lem + 1).toNat
  have hr : c + A.deg_ne_lem + 1 ≤ (r : ℤ) * n := by
    have h1 : c + A.deg_ne_lem + 1 ≤ (r : ℤ) := Int.self_le_toNat _
    have h2 : (r : ℤ) ≤ (r : ℤ) * n := by
      have : (1 : ℤ) ≤ n := by exact_mod_cast hnpos
      nlinarith [Int.natCast_nonneg r]
    linarith
  have h_step_hyp_18696 : ((r : ℤ) • B).deg_ne_lem = (r : ℤ) * n := by rw [SchemesCurvesNs8.matrix_linear_le_lem_708, h_eq_hyp_3906]
  have hsub : (r : ℤ) • B - A ≤ (r : ℤ) • B := sub_le_self _ h_ne_zero_hyp_1368
  have h2 := hS k F _ _ hsub
  rw [sub_sub_cancel] at h2
  have hpos : 0 < Module.finrank k (matrixDef_200 k ((r : ℤ) • B - A)) := by
    have := hc r
    have : (0 : ℤ) < Module.finrank k (matrixDef_200 k ((r : ℤ) • B - A)) := by linarith
    exact_mod_cast this
  obtain ⟨z, h_mem_hyp_3538, h_step_hyp_21172⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := matrixDef_200 k ((r : ℤ) • B - A))
    (by intro h; rw [h, finrank_bot] at hpos; exact lt_irrefl 0 hpos)
  have hle : A - core_arithmetic_eq_lem_300 k z ≤ (r : ℤ) • B := by
    intro P
    rw [hI k F] at h_mem_hyp_3538
    have h := (P.matrix_linear_iff_lem_570 h_step_hyp_21172).mp (h_mem_hyp_3538 P)
    rw [Finsupp.sub_apply, supp_eq_lem IsConvexMeasureExistsPred82 h_step_hyp_21172]
    rw [Finsupp.sub_apply] at h
    linarith
  have h3 := hS k F _ _ hle
  have h1 := hS k F _ _ h_step_hyp_8266
  have h4 := finrank_le_lem_132 hM IsConvexMeasureExistsPred82 hF hI A h_step_hyp_21172
  rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, h_eq_hyp_594 k F z h_step_hyp_21172, h_step_hyp_18696] at h3
  rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258] at h1
  have := hc r
  have h_eq_hyp_1048 : (Module.finrank k (matrixDef_200 k (A - core_arithmetic_eq_lem_300 k z)) : ℤ) ≤ Module.finrank k (matrixDef_200 k A) := by
    exact_mod_cast h4
  linarith

end Arithmetic2.CoreArithmeticNs3662
