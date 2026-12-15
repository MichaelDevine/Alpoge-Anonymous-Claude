module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart62
public import Proofs.MatrixLinear.AnalyticZeroFreeZmodZmod216

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

theorem matrix_linear_le_lem_2238 (D : Data2 M k) (D' : Data2 M (k + 1)) (hg : ∀ v : Fin k, D'.g v.castSucc = D.g v)
    (hz : ∀ v : Fin k, D'.z v.castSucc = D.z v) (hR : ∀ v : Fin k, D'.R v.castSucc = D.R v)
    {p : K × K} (hp : p ≠ 0) :
    (norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 - norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2) / 2 - norm_integral_eq_of_measurable_lem (D'.z (Fin.last k)) ^ 2 ≤
      D.matrixLinearDef_38.matrixDef_630 (D'.g (Fin.last k)) (D'.z (Fin.last k)) (D'.R (Fin.last k)) := by
  classical
  let CoreArithmeticNs646 : Data2 M (k + 1) :=
    { D' with
      z := fun v => if v = Fin.last k then 0 else D'.z v
      int := fun v => by
        show ConvexMeasureNs836 (if v = Fin.last k then 0 else D'.z v) (D'.R v)
        by_cases h : v = Fin.last k
        · rw [if_pos h]
          exact ConvexMeasureNs836.mvpoly_poly_eq_lem_20.mono (Nat.zero_le _)
        · rw [if_neg h]
          exact D'.int v }
  have matrix_linear_mem_lem_2216 : ∀ v : Fin k, ∃ c : K, CoreArithmeticNs646.g (Fin.castSuccEmb v) 0 = c • D.g v 0 := fun v =>
    ⟨1, by simp [CoreArithmeticNs646, hg v]⟩
  have deriv_card_coeff_prop_lem : ∀ v : Fin k, CoreArithmeticNs646.z (Fin.castSuccEmb v) = (D.z v).convex_measure_eq_lem_126 (((fun _ : Fin k => (0 : ℤ)) v : ℤ) : ℝ) := by
    intro v
    simp [CoreArithmeticNs646, hz v]
  have h_step_hyp_32024 : ∀ w ∉ Set.range (Fin.castSuccEmb : Fin k ↪ Fin (k + 1)), CoreArithmeticNs646.z w = 0 := by
    intro w hw
    have hwl : w = Fin.last k := by
      by_contra coeff_ne_zero_of_val_lem
      exact hw ⟨w.castPred coeff_ne_zero_of_val_lem, by simp⟩
    simp [CoreArithmeticNs646, hwl]
  have hD0 : CoreArithmeticNs646.matrixLinearDef_38 = D.matrixLinearDef_38 := by
    apply matrix_linear_eq_lem_2442
    funext a
    have := sum_eq_lem_816 D CoreArithmeticNs646 Fin.castSuccEmb (fun _ => (0 : ℤ)) matrix_linear_mem_lem_2216 deriv_card_coeff_prop_lem h_step_hyp_32024 a
    simpa using this
  set nd : Fin (k + 1) → OnePoint K := fun v => zmodZmodDef_216 (D'.g v) with hnd
  have hinj : Function.Injective nd := inj_eq_lem_246 D'
  set N : Finset (OnePoint K) := Finset.univ.image nd with h_step_hyp_57466
  let z' : OnePoint K → M.F := fun s => if h : ∃ v, nd v = s then D'.z h.choose else 0
  let z0 : OnePoint K → M.F := fun s => if s = nd (Fin.last k) then 0 else z' s
  have hz' : ∀ v, D'.z v = z' (nd v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    show D'.z v = if h : ∃ w, nd w = nd v then D'.z h.choose else 0
    rw [dif_pos h, hinj h.choose_spec]
  have h_step_hyp_21172 : ∀ v, CoreArithmeticNs646.z v = z0 (nd v) := by
    intro v
    show (if v = Fin.last k then 0 else D'.z v) = (if nd v = nd (Fin.last k) then 0 else z' (nd v))
    by_cases core_arithmetic_eq_lem_15176 : v = Fin.last k
    · rw [if_pos core_arithmetic_eq_lem_15176, if_pos (by rw [core_arithmetic_eq_lem_15176])]
    · have coeff_ne_zero_of_val_lem : nd v ≠ nd (Fin.last k) := fun h => core_arithmetic_eq_lem_15176 (hinj h)
      rw [if_neg core_arithmetic_eq_lem_15176, if_neg coeff_ne_zero_of_val_lem]
      exact hz' v
  have hN : ∀ s, s ∈ N ↔ s ∈ Set.range nd := by
    intro s
    simp [h_step_hyp_57466]
  have h_step_hyp_622 : ∀ v, D'.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0 := fun v => matrix_linear_eq_zero_of_matrix_lem_100 (D'.g v)
  have h_step_hyp_10946 : ∀ v, CoreArithmeticNs646.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0 := h_step_hyp_622
  have H0 := Data2.convex_measure_lt_lem_356 CoreArithmeticNs646 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) N z0 nd hN h_step_hyp_10946 h_step_hyp_21172
  have H' := Data2.convex_measure_lt_lem_356 D' (ConvexMeasureNs412.mvpoly_poly_eq_lem K) N z' nd hN h_step_hyp_622 hz'
  have h_step_hyp_36482 := (H0.linearRecurrenceDef_4 H').2
  rw [hD0] at h_step_hyp_36482
  have h_le_hyp_9900 : nd (Fin.last k) ∈ N := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hx : z' (nd (Fin.last k)) = D'.z (Fin.last k) := (hz' _).symm
  have h_step_hyp_10306 : z0 (nd (Fin.last k)) = 0 := if_pos rfl
  have hoff : ∀ s, s ≠ nd (Fin.last k) → z0 s = z' s := fun s hs => if_neg hs
  have hdist : ∑ s ∈ N, dist (z0 s) (z' s) = norm_integral_eq_of_measurable_lem (D'.z (Fin.last k)) := by
    rw [Finset.sum_eq_single_of_mem (nd (Fin.last k)) h_le_hyp_9900]
    · rw [h_step_hyp_10306, hx]
      have := convex_measure_le_lem_3588 (0 : M.F) (D'.z (Fin.last k))
      rwa [convex_measure_eq_lem_2438] at this
    · intro s _ hs
      rw [hoff s hs, dist_self]
  have h_step_hyp_31798 : ConvexMeasureNs1422.PolynomialRingsLemmasNs N z' (D.matrixLinearDef_38.convexMeasureDef_74 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) 0) - ConvexMeasureNs1422.PolynomialRingsLemmasNs N z0 (D.matrixLinearDef_38.convexMeasureDef_74 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) 0) =
      ConvexMeasureNs1422.convex_measure_le_lem_46 (nd (Fin.last k)) (D'.z (Fin.last k)) (D.matrixLinearDef_38.convexMeasureDef_74 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) 0) := by
    unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem (nd (Fin.last k)) h_le_hyp_9900]
    · rw [h_step_hyp_10306, hx, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, sub_zero]
    · intro s _ hs
      rw [hoff s hs, sub_self]
  have hcon : ConvexMeasureNs1422.convex_measure_le_lem_46 (nd (Fin.last k)) (D'.z (Fin.last k)) (D.matrixLinearDef_38.convexMeasureDef_74 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) 0) =
      D.matrixLinearDef_38.matrixDef_630 (D'.g (Fin.last k)) (D'.z (Fin.last k)) (D'.R (Fin.last k)) := by
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : (ConvexMeasureNs412.mvpoly_poly_eq_lem K).matrix_linear_exists_of_poly_lem 0 (nd (Fin.last k)) = nd (Fin.last k) := matrix_linear_lt_lem_8 _ _
    rw [CoreArithmeticNs2430.convex_measure_eq_lem_1866, witt_subspace_prop_of_mvpoly_poly_lem_138]
    simp only [ConvexMeasureNs412.convex_measure_eq_lem_7286, one_smul, NNReal.coe_one, div_one]
    show D.matrixLinearDef_38.convex_measure_le_lem_46 (matrixDef_26 (zmodZmodDef_216 (D'.g (Fin.last k)))) (D'.z (Fin.last k)) = _
    rw [matrix_linear_eq_of_matrix_det_lem_14 D.matrixLinearDef_38 (D'.det _), CoreArithmeticNs2430.matrix_linear_eq_lem_8522 (D'.det _) D.matrixLinearDef_38 (D'.int _)]
  have hn1 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convexMeasureDef_74 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) 0) ^ 2 = norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 := by
    rw [← convex_measure_eq_zero_lem_266, CoreArithmeticNs2430.convex_measure_eq_lem_408, CoreArithmeticNs2430.matrix_linear_le_lem_1108 _ hp]
  have hn2 : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convexMeasureDef_74 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) 0) ^ 2 = norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 := by
    rw [← convex_measure_eq_zero_lem_266, CoreArithmeticNs2430.convex_measure_eq_lem_408, CoreArithmeticNs2430.matrix_linear_le_lem_1108 _ hp]
  rw [h_step_hyp_31798, hdist, hcon, hn1, hn2] at h_step_hyp_36482
  linarith

theorem matrix_linear_ne_zero_lem_48 (D : Data2 M k) {ζ : ℝ} (hζ : ∀ v, norm_integral_eq_of_measurable_lem (D.z v) ≤ ζ) {p : K × K} (hp : p ≠ 0) :
    D.matrixLinearDef_38.matrix_linear_le_lem_12 ≤ ((k : ℝ) ^ 2 * ζ ^ 2 - norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2) / 2 := by
  have IsPolyCoeffNatDegLePred6 := D.convex_measure_eq_lem_2138
  unfold Data2.PolynomialRingsLemmasNs at IsPolyCoeffNatDegLePred6
  rw [D.matrixLinearDef_38.matrix_linear_le_lem_1108 hp] at IsPolyCoeffNatDegLePred6
  have coreArithmeticDef_2740 : ∀ v, D.matrixLinearDef_38.matrixDef_630 (D.g v) (D.z v) (D.R v) ≤ ζ * norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) := by
    intro v
    have h1 := (matrix_linear_le_lem_220 (D.det v) D.matrixLinearDef_38 (D.z v) (D.R v) (D.int v)).2
    have hp' : ((-(D.g v) 0 1, (D.g v) 0 0) : K × K) ≠ 0 := by
      intro h
      apply D.det v
      have matrix_linear_le_lem_662 : (D.g v) 0 1 = 0 := by simpa using congrArg Prod.fst h
      have h_step_hyp_49946 : (D.g v) 0 0 = 0 := by simpa using congrArg Prod.snd h
      rw [Matrix.det_fin_two, matrix_linear_le_lem_662, h_step_hyp_49946]
      ring
    have e1 := D.matrixLinearDef_38.matrix_linear_le_lem_1108 hp
    have e2 := D.matrixLinearDef_38.matrix_linear_le_lem_1108 hp'
    have h2 : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (-(D.g v) 0 1, (D.g v) 0 0)) ≤ norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) := by
      nlinarith [convex_measure_eq_zero_lem_728 (D.matrixLinearDef_38.convex_measure_eq_lem_120 (-(D.g v) 0 1, (D.g v) 0 0)), convex_measure_eq_zero_lem_728 (D.matrixLinearDef_38.convex_measure_eq_lem_120 p)]
    calc D.matrixLinearDef_38.matrixDef_630 (D.g v) (D.z v) (D.R v) ≤ tensorLiouvilleDef_126 (D.z v) (D.matrixLinearDef_38.convex_measure_eq_lem_120 (-(D.g v) 0 1, (D.g v) 0 0)) := h1
      _ ≤ |tensorLiouvilleDef_126 (D.z v) (D.matrixLinearDef_38.convex_measure_eq_lem_120 (-(D.g v) 0 1, (D.g v) 0 0))| := le_abs_self _
      _ ≤ norm_integral_eq_of_measurable_lem (D.z v) * norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (-(D.g v) 0 1, (D.g v) 0 0)) := abs_le_lem_606 _ _
      _ ≤ ζ * norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) :=
        mul_le_mul (hζ v) h2 (convex_measure_eq_zero_lem_728 _) ((convex_measure_eq_zero_lem_728 _).trans (hζ v))
  have hsum : ∑ v, D.matrixLinearDef_38.matrixDef_630 (D.g v) (D.z v) (D.R v) ≤ k * (ζ * norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p)) := by
    calc ∑ v, D.matrixLinearDef_38.matrixDef_630 (D.g v) (D.z v) (D.R v) ≤ ∑ _v : Fin k, ζ * norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) :=
          Finset.sum_le_sum fun v _ => coreArithmeticDef_2740 v
      _ = k * (ζ * norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p)) := by simp
  nlinarith [sq_nonneg ((k : ℝ) * ζ - norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p))]

end AnalyticZeroFree
