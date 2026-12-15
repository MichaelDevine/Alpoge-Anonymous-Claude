import Proofs.WittSubspace.AllDegreesFormAlgebraLiesOver2

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 Arithmetic2.E.ConstantFamily
open ConvexMeasureNs826 CoreArithmeticNs170
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : ConvexMeasureNs860 dep)

private theorem matrix_linear_prop_of_card_sum_lem {t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {C₀ : ℝ} (h : S.GeneralPosition t C₀)
    {Y : ℝ → S.Ω.Sub Unit} (x : WittSubspaceNs1048.ConvexMeasureNs106 dep → WittSubspaceNs46 S.p) (T : Finset ι)
    (matrix_linear_mem_of_ideal_lem_42 : ∀ d (c : ℝ), c ≤ ∑ β ∈ InjSurjStruct dep T, (S.P.A + S.P.Δ - 3 - ConvexMeasureNs1770.IsConvexMeasureLePred102 S.p (artinGaloisDef_1574 dep) S.mvpoly_poly_det_exists_lem_2 d β) →
      (S.m.a.G.core_arithmetic_prop_lem_12 {d}).matrixLinearDef_58 (coreArithmeticDef_584 S.m.a.T x) ≤ S.m.lift (Y c))
    {θ : ℝ} {a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep}
    (ha : WittSubspaceNs1048.matrixLinearDef_1512 S.p (WittSubspaceNs1048.wittSubspaceDef_564 T) a ≤
      θ - 3 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) {J : S.m.N.toCoreArithmeticNs170.matrixLinearDef_1282}
    (matrix_eq_zero_lem_168 : J ∈ WittSubspaceNs1048.abs_exists_lem_108 S.p (CoreArithmeticNs2718 S.p) (dep := WittSubspaceNs1048.convexMeasureDef_112 dep) S.m.a.T
      fun w => ∀ β, w β ≤ 2 * S.p ^ (S.mvpoly_poly_det_exists_lem_2 + β.1.2)) :
    (S.abelianHeightsDef_4 t).matrixLinearDef_58 (WittSubspaceNs1048.val (dep := WittSubspaceNs1048.convexMeasureDef_112 dep) S.m.a.T x * J *
        S.h.ϱ (MvPolynomial.monomial a 1)) ≤ S.m.lift (Y ((InjSurjStruct dep T).card * S.P.A - θ)) := by
  rw [Sub.matrix_linear_eq_lem_2128, Sub.matrix_linear_eq_lem_2128]
  refine (Sub.core_arithmetic_le_lem_2282 _ ((Sub.core_arithmetic_le_lem_2282 J (S.mvpoly_poly_abs_exists_lem_6 a t)).trans (S.abs_exists_lem_310 matrix_eq_zero_lem_168 _))).trans ?_
  refine S.m.a.G.matrix_linear_le_lem_1798 ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine matrix_linear_mem_of_ideal_lem_42 _ _ ?_
  have artin_galois_eq_lem_548 : ∀ β ∈ InjSurjStruct dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.IsConvexMeasureLePred102 (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.mvpoly_poly_det_exists_lem_2 + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (MatrixLinearNs1746.convex_measure_lt_lem_2 S) _)).2 (by exact_mod_cast hw β)
    linarith [MatrixLinearNs1746.convex_measure_eq_lem_5522 S d w β, (MatrixLinearNs1746.convex_measure_le_lem_1016 h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum artin_galois_eq_lem_548)
  rw [← hs, MatrixLinearNs1746.prime_sum_eq_lem] at ha
  simp only [← MatrixLinearNs1746.sum_lt_lem_114, MatrixLinearNs1746.sum_mem_lem_2068] at ha
  have card : ((InjSurjStruct dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.convex_measure_le_lem_1602]) (by linarith [S.convex_measure_le_lem_1602])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

private theorem matrix_linear_prop_of_sum_lem_68 {t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {C₀ : ℝ} (h : S.GeneralPosition t C₀)
    {Y : ℝ → S.Ω.Sub Unit} {x : WittSubspaceNs1048.ConvexMeasureNs106 dep → WittSubspaceNs46 S.p} {e : WittSubspaceNs1048.CoreArithmeticNs16 (AlgClosureLoc6 S.p) dep}
    (T : Finset ι) (θ : ℝ) (matrix_linear_mem_lem_1702 : MatrixStruct84 S.mvpoly_poly_det_exists_lem_2 S.m.a.T S.h.ϱ e x)
    (matrix_linear_mem_of_ideal_lem_42 : ∀ d (c : ℝ), c ≤ ∑ β ∈ InjSurjStruct dep T, (S.P.A + S.P.Δ - 3 - ConvexMeasureNs1770.IsConvexMeasureLePred102 S.p (artinGaloisDef_1574 dep) S.mvpoly_poly_det_exists_lem_2 d β) →
      (S.m.a.G.core_arithmetic_prop_lem_12 {d}).matrixLinearDef_58 (coreArithmeticDef_584 S.m.a.T x) ≤ S.m.lift (Y c)) :
    (WittSubspaceNs1048.IsSubmoduleAbsLePred6 S.p dep (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.wittSubspaceDef_564 T)
        (θ - 3 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ)).map (LinearMap.mulLeft (CoreArithmeticNs2718 S.p) e) ≤
      MatrixLinearNs1746.matrix_linear_mem_lem_2820 S t (S.m.lift (S.X.M S.P ⊓ Y ((InjSurjStruct dep T).card * S.P.A - θ) ⊔ S.X.CoreArithmeticNs16 S.P)) := by
  refine Submodule.map_le_iff_le_comap.2 (MatrixLinearNs1746.mvpoly_poly_le_lem_136 fun a ha => ?_)
  obtain ⟨J, matrix_eq_zero_lem_168, err⟩ := matrix_linear_mem_lem_1702
  have main := (matrix_linear_prop_of_card_sum_lem S h x T matrix_linear_mem_of_ideal_lem_42 ha matrix_eq_zero_lem_168).trans (MatrixLinearNs1746.convex_measure_le_lem_2138 _)
  have small := (MatrixLinearNs1746.core_arithmetic_le_lem_4212 err ((S.abelianHeightsDef_4 t).matrixLinearDef_58 (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.X.M S.P ⊓ Y ((InjSurjStruct dep T).card * S.P.A - θ) ⊔ S.X.CoreArithmeticNs16 S.P))
  rw [← Sub.matrix_linear_eq_lem_2128] at small
  have total := (Sub.submodule_matrix_le_lem_6 _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

private theorem card_le_lem_564 {t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {C₀ : ℝ} (h : S.GeneralPosition t C₀) {y : ι → WittSubspaceNs46 S.p}
    {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : SumStruct146 S y T Y) (θ : ℝ) :
    S.submoduleDef_14 t (WittSubspaceNs1048.poly_deriv_ne_zero_of_inf_place_finrank_lem S.p dep (AlgClosureLoc6 S.p) S.P.N (WittSubspaceNs1048.submoduleDef_36 dep (AlgClosureLoc6 S.p) y (WittSubspaceNs1048.wittSubspaceDef_564 T)
        (θ - 3 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ))) ≤
      S.submoduleDef_226 t (S.X.M S.P ⊓ Y ((InjSurjStruct dep T).card * S.P.A - θ) ⊔ S.X.CoreArithmeticNs16 S.P) := by
  obtain ⟨x, e, prop_fld_2186, tr, mv⟩ := hY.move
  rw [← prop_fld_2186.2 _ S.convex_measure_le_lem_1372]
  refine matrix_linear_iff_of_submodule_lem_38.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.matrix_linear_le_lem_182 h φ le_sup_right (matrix_linear_prop_of_sum_lem_68 S h T θ tr mv hφ)

private theorem matrix_linear_le_lem_1466 {y : ι → WittSubspaceNs46 S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : SumStruct146 S y T Y)
    {θ θ' : ℝ} (hθ : θ ≤ θ') :
    WittSubspaceNs1048.poly_deriv_ne_zero_of_inf_place_finrank_lem S.p dep (AlgClosureLoc6 S.p) S.P.N (WittSubspaceNs1048.submoduleDef_36 dep (AlgClosureLoc6 S.p) y (WittSubspaceNs1048.wittSubspaceDef_564 T) θ) ≤
      WittSubspaceNs1048.poly_deriv_ne_zero_of_inf_place_finrank_lem S.p dep (AlgClosureLoc6 S.p) S.P.N (WittSubspaceNs1048.submoduleDef_36 dep (AlgClosureLoc6 S.p) y (WittSubspaceNs1048.wittSubspaceDef_564 T) θ') := by
  obtain ⟨x, e, prop_fld_2186, -⟩ := hY.move
  rw [← prop_fld_2186.2 _ S.convex_measure_le_lem_1372, ← prop_fld_2186.2 _ S.convex_measure_le_lem_1372]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans hθ))

private theorem finrank_eq_lem_92 (y : ι → WittSubspaceNs46 S.p) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.poly_deriv_ne_zero_of_inf_place_finrank_lem S.p dep (AlgClosureLoc6 S.p) S.P.N
        (WittSubspaceNs1048.submoduleDef_36 dep (AlgClosureLoc6 S.p) y (WittSubspaceNs1048.wittSubspaceDef_564 T) θ)) : ℝ) =
      MatrixLinearNs1746.card_le_of_mvpoly_poly_lem_20 S (fun β => polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) β) θ := by
  rw [WittSubspaceNs1048.finrank_ncard_abs_le_lem, MatrixLinearNs1746.card_le_of_mvpoly_poly_lem_20]
  simp only [MatrixLinearNs1746.sum_lt_lem_114]
  exact congrArg (fun s : Set (WittSubspaceNs1048.CombinatoricsGraphNs4 dep) => (s.ncard : ℝ))
    (Set.ext fun a => (MatrixLinearNs1746.convex_measure_iff_lem_96 S _ θ a).symm)

private theorem card_le_lem_642 {y : ι → WittSubspaceNs46 S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : SumStruct146 S y T Y)
    (θ : ℝ) : matrixLinearDef_900 (S.X.M S.P ⊓ Y ((InjSurjStruct dep T).card * S.P.A - θ) ⊔ S.X.CoreArithmeticNs16 S.P) - matrixLinearDef_900 (S.X.CoreArithmeticNs16 S.P) ≤
      (convexMeasureDef_662 (artinGaloisDef_1574 dep) S.κ).real (S.P.absDef_52 (MatrixLinearNs2330 (fun β => polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) β)
        (θ + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) S.P.N)) := by
  rw [hY.len]
  exact MatrixLinearNs1746.card_le_lem_606 S.X S.P (by linarith [S.convex_measure_le_lem_1602]) _ _ θ

theorem matrix_linear_eq_lem_7232 : IsWittSubspaceEqPred148 := by
  intro h_step_hyp_9728 h_step_hyp_35562 absDef_294 ι _ _ dep C₀ S hε t h y T Y θ hT hY
  have hτ := MatrixLinearNs1746.matrix_linear_eq_lem_6252 hT
  have wide : (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * 1 ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.convex_measure_le_lem_1602]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ with h_step_hyp_27092
  set Z := S.X.M S.P ⊓ Y ((InjSurjStruct dep T).card * S.P.A - θ) ⊔ S.X.CoreArithmeticNs16 S.P with IsConvexMeasureExistsPred82
  set b := fun c : ℝ => WittSubspaceNs1048.poly_deriv_ne_zero_of_inf_place_finrank_lem S.p dep (AlgClosureLoc6 S.p) S.P.N
    (WittSubspaceNs1048.submoduleDef_36 dep (AlgClosureLoc6 S.p) y (WittSubspaceNs1048.wittSubspaceDef_564 T) c) with hb
  have below : S.submoduleDef_14 t (b θ') ≤ S.submoduleDef_226 t Z := card_le_lem_564 S h hY θ
  have h_step_hyp_41484 : S.submoduleDef_14 t (b θ') ≤ S.submoduleDef_14 t (b θ) :=
    MatrixLinearNs1746.matrix_linear_le_of_submodule_lem_24 S t (matrix_linear_le_lem_1466 S hY (show θ' ≤ θ by linarith))
  have det_eq_lem_342 := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (S.submoduleDef_226 t Z) (S.submoduleDef_14 t (b θ')) (S.submoduleDef_14 t (b θ))
  rw [ConvexMeasureNs2062.convex_measure_le_lem_2826 _ (S.submoduleDef_14 t (b θ')), ConvexMeasureNs2062.convex_measure_eq_lem_1834 below, ConvexMeasureNs2062.convex_measure_eq_lem_1834 h_step_hyp_41484] at det_eq_lem_342
  simp only [convex_measure_eq_lem_1920, MatrixLinearNs1746.finrank_eq_of_submodule_lem_20, hb, finrank_eq_lem_92] at det_eq_lem_342
  have len := (abs_le.1 (h_step_hyp_9728 dep C₀ S hε t h Z le_sup_right (sup_le inf_le_left S.convex_measure_le_lem_1320))).2
  have coreArithmeticDef_646 := card_le_lem_642 S hY θ
  have flat := (abs_le.1 (MatrixLinearNs1746.card_abs_le_lem_20 S (fun β => polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) β)
    (θ + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ))).2
  have cut := (MatrixLinearNs1746.matrix_linear_le_lem_1098 S _ (c := θ + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (h_step_hyp_35562 dep S _ θ' hτ)
  have low := MatrixLinearNs1746.abs_le_lem_1570 h hτ θ'
  have high := absDef_294 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : absDef_34 (absDef dep) C₀ * S.P.ε * S.X.convexMeasureDef_642 S.P = coreArithmeticDef_1108 (absDef dep) C₀ * S.P.ε * S.X.convexMeasureDef_642 S.P +
      20 * (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * S.P.ε * S.X.convexMeasureDef_642 S.P + coreArithmeticDef_188 (absDef dep) * S.P.ε * S.X.convexMeasureDef_642 S.P +
      absDef_452 (absDef dep) C₀ * S.P.ε * S.X.convexMeasureDef_642 S.P + 2 * (2 * |C₀| * S.P.ε * S.X.convexMeasureDef_642 S.P) := by
    simp only [absDef_34, Arithmetic2.E.ConstantFamily.absDef]; ring
  show _ ≤ absDef_34 (absDef dep) C₀ * S.P.ε * S.X.convexMeasureDef_642 S.P
  rw [split]
  linarith

end Arithmetic2.AllDegreesForm
