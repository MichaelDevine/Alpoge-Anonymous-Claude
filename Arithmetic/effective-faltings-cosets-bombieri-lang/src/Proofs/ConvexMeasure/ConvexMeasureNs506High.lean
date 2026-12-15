module

public import Proofs.ConvexMeasure.ConvexMeasureNs506DefsSum606

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
open CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj

theorem high {lam η : ℝ} {T : TowerConstants W n lam η} {yh : (towerBound → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh) {c : ℝ≥0}
    (hc : lam ≤ c) {δ₁ δ₂ D ν : ℝ} (up : IsConvexMeasureLePred118 δ₁ yh fun E => lam.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W E)
    (convex_measure_exists_lem_240 : ∀ E E', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') → dist (c • T.G j E' ⊞₂ yh (mvpolyPolyDef_42 E E' p)) (c • T.G j E' ⊞₂ yh E) ≤ δ₂)
    (hD : ∀ E E' : towerBound → ZMod (p ^ n), MatrixLinearNs1134 E → MatrixLinearNs1134 E' → norm_integral_eq_of_measurable_lem (lam.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W E ⊞₂ c • T.G j E') ≤ D)
    (hν : ∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (yh E)) ≤ ν) :
    IsConvexMeasureLePred118 (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := fun E E₀ hu => by
  obtain ⟨submoduleDef_44, h_step_hyp_30172, h_step_hyp_43428⟩ := convex_measure_iff_lem_102.1 hu
  obtain ⟨h_step_hyp_24462, h_step_hyp_4896, h_step_hyp_1000⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n)) hu.1
  obtain ⟨E', h_step_hyp_9118, h_step_hyp_53114⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n)) (hu.1.mvpoly_poly_eq_lem_28 h_step_hyp_4896.1)
  have i₀ : Indep E₀ h_step_hyp_24462 := (convex_measure_eq_lem_5114 h_step_hyp_1000 (inj_eq_lem_156 _ _)).symm
  have fL : ∀ A B : towerBound → ZMod (p ^ n), IsConvexMeasureEqPred184 (mvpolyPolyDef_42 A B p) (mvpoly_poly_eq_lem_28 A B) := fun A B => by unfold mvpolyPolyDef_42; tac_step_22
  obtain ⟨h_step_hyp_59308, h_step_hyp_55550⟩ : MatrixLinearNs1134 (mvpolyPolyDef_42 E₀ h_step_hyp_24462 p) ∧ Indep (mvpolyPolyDef_42 E₀ h_step_hyp_24462 p) h_step_hyp_24462 := shift h_step_hyp_30172 i₀ (by tac_step_22)
  set l := lam.toNNReal
  have convex_measure_eq_lem_1910 := T.convex_measure_le_lem_3974 j hj.le
  have h_le_hyp_672 : ∀ {L}, MatrixLinearNs1134 L → ConvexMeasureConeNs14 (c • T.G j L) := fun hL => (convex_measure_eq_lem_1910.coreArithmeticDef_824 _ hL).smul c
  have mvpolyPolyAbsDef_50 : ∀ {L}, MatrixLinearNs1134 L → ConvexMeasureConeNs2 L (c • T.G j L) := fun hL => convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv hL (core_arithmetic_eq_lem_17244 _) c
  have IsArtinGaloisExistsPred252 : ConvexMeasureConeNs2 (mvpolyPolyDef_42 E₀ h_step_hyp_24462 p) (l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_42 E₀ h_step_hyp_24462 p)) := convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 h_step_hyp_59308.1) l
  set x := l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_42 E₀ h_step_hyp_24462 p) ⊞₂ c • T.G j h_step_hyp_24462 with hx
  have fx : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₀ h_step_hyp_24462) x := convex_measure_eq_lem_178 (IsArtinGaloisExistsPred252.mono (fL _ _)) ((mvpolyPolyAbsDef_50 h_step_hyp_4896).mono (inj_eq_lem_156 _ _))
  have IsCombinatoricsGraphLePred60 : ConvexMeasureConeNs14 x := (convex_measure_eq_lem_350 h_step_hyp_55550 ((convex_measure_eq_lem_3042 h_step_hyp_59308.1).smul l) IsArtinGaloisExistsPred252 (mvpolyPolyAbsDef_50 h_step_hyp_4896)).2 (h_le_hyp_672 h_step_hyp_4896)
  have IsMatrixLinearEqPred602 : absDef_484 E₀ x = l • T.f j E₀ := T.prop_fld_1330 j hj c hc E₀ h_step_hyp_24462 (matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_30172 h_step_hyp_4896 i₀)
  have step : ∀ {A A' : towerBound → ZMod (p ^ n)}, MatrixLinearNs1134 A → MatrixLinearNs1134 A' → Indep A (mvpoly_poly_eq_lem_28 E₀ h_step_hyp_24462) →
      Indep A' (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A E₀) h_step_hyp_24462) →
      dist (absDef_484 (mvpoly_poly_eq_lem_28 E₀ A) ((c • T.G j A' ⊞₂ yh A) ⊞₂ x)) (yh A ⊞₂ l • T.f j E₀) ≤ √(2 * D * ν) ∧
      (c • T.G j A' ⊞₂ yh (mvpolyPolyDef_42 A A' p)) ⊞₂ x =
        (c • T.G j A' ⊞₂ c • T.G j h_step_hyp_24462) ⊞₂ (yh (mvpolyPolyDef_42 A A' p) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_42 E₀ h_step_hyp_24462 p)) ∧
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A A' p) (mvpolyPolyDef_42 E₀ h_step_hyp_24462 p)) := fun {A A'} core_arithmetic_mem_lem_1174 h_eq_hyp_3112 iA h_step_hyp_52014 => by
    have polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A E₀) h_step_hyp_24462) (yh A) := (hy.polynomial_rings_exists_lem core_arithmetic_mem_lem_1174).mono (by tac_step_22)
    have fx' : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A E₀) h_step_hyp_24462) x := fx.mono (by tac_step_22)
    obtain ⟨h_step_hyp_62058, iL⟩ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A A' p) (mvpolyPolyDef_42 E₀ h_step_hyp_24462 p)) ∧ Indep (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A A' p) (mvpolyPolyDef_42 E₀ h_step_hyp_24462 p)) (mvpoly_poly_eq_lem_28 A' h_step_hyp_24462) :=
      shift (f := fun ω => (((p : ℤ) : ZMod (p ^ n)) * A' ω, ((p : ℤ) : ZMod (p ^ n)) * h_step_hyp_24462 ω))
        (matrix_linear_prop_of_lin_indep_zmod_lem_2 core_arithmetic_mem_lem_1174 h_step_hyp_30172 (convex_measure_eq_lem_5114 iA (convex_measure_eq_lem_7102 _ _))) (h_step_hyp_52014.convex_measure_eq_lem_18 (iA.convex_measure_eq_lem_18 i₀).1).2 (by tac_step_22)
    refine ⟨?_, ?_, h_step_hyp_62058⟩
    · rw [← (convex_measure_eq_lem_3186 h_step_hyp_52014 (h_le_hyp_672 h_eq_hyp_3112) (mvpolyPolyAbsDef_50 h_eq_hyp_3112) polynomial_rings_eq_lem_7266 fx').2,
        convex_measure_eq_lem_982 h_step_hyp_52014 (by tac_step_22) (h_le_hyp_672 h_eq_hyp_3112) (mvpolyPolyAbsDef_50 h_eq_hyp_3112) (convex_measure_eq_lem_178 polynomial_rings_eq_lem_7266 fx'), convex_measure_eq_lem_5090 (yh A), convex_measure_eq_lem_5090 (yh A), ← IsMatrixLinearEqPred602]
      have := convex_measure_le_lem_3888 iA.symm (convex_measure_eq_lem_7102 _ _) (core_arithmetic_eq_lem_17244 A) fx (hy.polynomial_rings_exists_lem core_arithmetic_mem_lem_1174) IsCombinatoricsGraphLePred60
        (IsMatrixLinearEqPred602 ▸ ((T.convex_measure_eq_lem_4822 j hj).coreArithmeticDef_824 _ h_step_hyp_30172).smul l) (hD _ _ h_step_hyp_59308 h_step_hyp_4896) ((convex_measure_le_lem_3762 (hy.polynomial_rings_exists_lem core_arithmetic_mem_lem_1174)).symm ▸ hν A core_arithmetic_mem_lem_1174)
      rwa [convex_measure_le_lem_3762 (hy.polynomial_rings_exists_lem core_arithmetic_mem_lem_1174)] at this
    · rw [hx, convex_measure_eq_lem_5090 (l • IsMvpolyPolyIdealEqZeroPred12 W _)]
      exact (convex_measure_eq_lem_7626 iL.symm (h_le_hyp_672 h_eq_hyp_3112) (h_le_hyp_672 h_step_hyp_4896)
        ((convex_measure_eq_lem_350 (convex_measure_eq_lem_5114 h_step_hyp_52014 (inj_eq_lem_156 _ _)) (h_le_hyp_672 h_eq_hyp_3112) (mvpolyPolyAbsDef_50 h_eq_hyp_3112) (mvpolyPolyAbsDef_50 h_step_hyp_4896)).2 (h_le_hyp_672 h_step_hyp_4896))
        ((mvpolyPolyAbsDef_50 h_eq_hyp_3112).mono (convex_measure_eq_lem_7102 _ _)) ((mvpolyPolyAbsDef_50 h_step_hyp_4896).mono (inj_eq_lem_156 _ _))
        ((hy.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 h_step_hyp_62058).1).mono (convex_measure_eq_lem_7102 _ _)) (IsArtinGaloisExistsPred252.mono (inj_eq_lem_156 _ _))).2.2
  have h_step_hyp_4482 : Indep E (mvpoly_poly_eq_lem_28 E₀ h_step_hyp_24462) := ((convex_measure_eq_lem_5114 h_step_hyp_1000 (by tac_step_22 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 E₀ E) (mvpoly_poly_eq_lem_28 E E₀))).convex_measure_eq_lem_18
    h_step_hyp_43428.symm).1.symm.mono (core_arithmetic_eq_lem_17244 _) (by tac_step_22)
  obtain ⟨core_arithmetic_mem_lem_1174, iA⟩ := shift submoduleDef_44 h_step_hyp_4482 (convex_measure_eq_lem_7102 _ _)
  obtain ⟨h_eq_hyp_3112, h_step_hyp_52014⟩ := shift h_step_hyp_9118 h_step_hyp_53114 (inj_eq_lem_156 _ _)
  obtain ⟨a₀, b₀, h_step_hyp_62058⟩ := step submoduleDef_44 h_step_hyp_9118 h_step_hyp_4482 h_step_hyp_53114
  obtain ⟨a₁, b₁, -⟩ := step core_arithmetic_mem_lem_1174 h_eq_hyp_3112 iA (convex_measure_eq_lem_5114 h_step_hyp_52014 (by tac_step_22))
  have h_eq_hyp_5356 := (core_arithmetic_ne_zero_lem_660 _ _ x).trans (convex_measure_exists_lem_240 E E' (matrix_linear_prop_of_lin_indep_zmod_lem_2 submoduleDef_44 h_step_hyp_9118 (convex_measure_eq_lem_5114 h_step_hyp_53114 (by tac_step_22)).symm))
  have h_eq_hyp_8994 := (core_arithmetic_ne_zero_lem_660 _ _ x).trans (convex_measure_exists_lem_240 _ _ (matrix_linear_prop_of_lin_indep_zmod_lem_2 core_arithmetic_mem_lem_1174 h_eq_hyp_3112 (convex_measure_eq_lem_5114 h_step_hyp_52014 (by tac_step_22)).symm))
  have flat := T.prop_fld_906 j hj.le _ _ (matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_9118 h_step_hyp_4896 (convex_measure_eq_lem_5114 h_step_hyp_53114 (inj_eq_lem_156 _ _)))
  rw [b₀] at h_eq_hyp_5356
  rw [b₁, ← convex_measure_eq_lem_5054, flat, convex_measure_eq_lem_5054, show mvpolyPolyDef_42 (fun ω => E ω + E₀ ω) (fun ω => E' ω + h_step_hyp_24462 ω) p =
    fun ω => mvpolyPolyDef_42 E E' p ω + mvpolyPolyDef_42 E₀ h_step_hyp_24462 p ω from funext fun ω => by simp only [mvpolyPolyDef_42]; ring] at h_eq_hyp_8994
  have mid := (convex_measure_le_lem_2110 (c • T.G j E' ⊞₂ c • T.G j h_step_hyp_24462) _ _).trans (up _ _ h_step_hyp_62058)
  have IsSumEqZeroPred6 := (convex_measure_le_lem_992 (mvpoly_poly_eq_lem_28 E₀ E) _ _).trans ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((dist_comm _ _).trans_le h_eq_hyp_8994) mid) h_eq_hyp_5356))
  have part : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 E₀ E) (mvpoly_poly_eq_lem_28 E₀ fun ω => E ω + E₀ ω) := fun ω ω' e => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [convex_measure_eq_lem_4194 (Z' := mvpoly_poly_eq_lem_28 E₀ E) (by tac_step_22) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add a₁ IsSumEqZeroPred6) a₀).trans_eq (by ring))

variable {s : Sc} {C₀ : ℕ} (h : CombinatoricsGraphNs s n C₀ p) {T : TowerConstants W n s.lam s.IsConvexMeasureLePred} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (towerBound → ZMod q) → W.M.F} (hS : PolynomialRingsNs1658 T j δ yo) {ρ : ℝ≥0}
include h hS

theorem low (h_eq_hyp_1520 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : towerBound → ZMod (p ^ n), MatrixLinearNs1134 E → MatrixLinearNs1134 E' → norm_integral_eq_of_measurable_lem (ρ • T.q j E ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W E') ≤ D)
    (hν : ∀ E : towerBound → ZMod (p ^ n), MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (IsZmodZmodExistsPred8 s.idealNormIdealDiscrDef_2 ρ yo E)) ≤ ν) :
    IsConvexMeasureLePred118 (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ))) (fun E => s.idealNormIdealDiscrDef_2 • T.G (j + 1) E) (IsZmodZmodExistsPred8 s.idealNormIdealDiscrDef_2 ρ yo) :=
    fun E' E hu => by
  obtain ⟨h_step_hyp_9118, submoduleDef_44, h_step_hyp_43428⟩ := convex_measure_iff_lem_102.1 hu
  obtain ⟨X, h_step_hyp_17554, iX⟩ := sum_eq_zero_of_submodule_card_lem (ZMod q) hu.1
  have h_eq_hyp_5418 := matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_17554 submoduleDef_44 (convex_measure_eq_lem_5114 iX (inj_eq_lem_156 _ _))
  obtain ⟨B, h_eq_hyp_9048, abs_mem_lem_250⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n)) (h_step_hyp_9118.1.mvpoly_poly_eq_lem_28 h_eq_hyp_5418.1)
  have convex_measure_eq_lem_1910 := T.prop_fld_360 j hj
  have h_eq_hyp_4052 := convex_measure_eq_lem_1114 h_eq_hyp_5418
  set MatrixLinearNs2518 := mvpolyPolyDef_12 X fun ω => -core_arithmetic_iff_lem_206 E ω with h_step_hyp_8462
  have h_eq_hyp_2088 : IsConvexMeasureEqPred184 MatrixLinearNs2518 (mvpoly_poly_eq_lem_28 X E) := by rw [h_step_hyp_8462]; tac_step_22
  have step : ∀ {B₁ A : towerBound → ZMod (p ^ n)}, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₁ A) → Indep (mvpoly_poly_eq_lem_28 B₁ A) (mvpoly_poly_eq_lem_28 X E) →
      dist (absDef_484 (mvpoly_poly_eq_lem_28 A E) ((ρ • T.q j B₁ ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W fun ω => A ω + B₁ ω) ⊞₂ sumDef_606 s.idealNormIdealDiscrDef_2 ρ yo X E))
        (s.idealNormIdealDiscrDef_2 • T.G (j + 1) A ⊞₂ IsZmodZmodExistsPred8 s.idealNormIdealDiscrDef_2 ρ yo E) ≤ √(2 * D * ν) + √(s.lam ^ 2 / ρ) ∧
      (ρ • T.q j B₁ ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W fun ω => A ω + B₁ ω) ⊞₂ sumDef_606 s.idealNormIdealDiscrDef_2 ρ yo X E =
        ρ • (T.q j B₁ ⊞₂ yo MatrixLinearNs2518) ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B₁ ω) X) := fun {B₁ A} h_step_hyp_48376 h_mvpoly_poly_hyp_34 => by
    obtain ⟨h_step_hyp_10868, core_arithmetic_mem_lem_1174, i₁⟩ := convex_measure_iff_lem_102.1 h_step_hyp_48376
    obtain ⟨uS, matrixLinearDef_988⟩ := shift core_arithmetic_mem_lem_1174 i₁.symm (core_arithmetic_eq_lem_17244 B₁)
    have euclid_norm_eq_lem_8 := (convex_measure_eq_lem_1910.coreArithmeticDef_824 _ h_step_hyp_10868).smul ρ
    have h_step_hyp_52440 := (convex_measure_eq_lem_3042 (W := W) uS.1).smul s.idealNormIdealDiscrDef_2
    have matrixMatrixDef_222 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B₁ A) (ρ • T.q j B₁) := convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv h_step_hyp_10868 (convex_measure_eq_lem_7102 _ _) ρ
    have IsArtinGaloisExistsPred252 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B₁ A) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W fun ω => A ω + B₁ ω) := convex_measure_prop_lem_1136 convex_measure_eq_zero_lem_496 uS (by tac_step_22) _
    have IsCombinatoricsGraphLePred60 := (convex_measure_eq_lem_350 matrixLinearDef_988.symm euclid_norm_eq_lem_8 (convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv h_step_hyp_10868 (core_arithmetic_eq_lem_17244 _) ρ) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 uS.1) s.idealNormIdealDiscrDef_2)).2 h_step_hyp_52440
    constructor
    · have e := convex_measure_eq_lem_2370 (convex_measure_eq_lem_2526 convex_measure_eq_lem_1910.eqv ρ) s.idealNormIdealDiscrDef_2 (matrix_linear_prop_of_lin_indep_zmod_lem_2 core_arithmetic_mem_lem_1174 h_step_hyp_10868 i₁.symm)
      obtain ⟨n₄, h_step_hyp_28846⟩ := T.prop_fld_464 j hj ρ hρ A core_arithmetic_mem_lem_1174
      have e' := zmod_exists_lem_28 s.idealNormIdealDiscrDef_2 ρ hS.eqv h_eq_hyp_5418
      have := convex_measure_le_lem_3888 h_mvpoly_poly_hyp_34 (inj_eq_lem_156 _ _) (inj_eq_lem_156 _ _) (convex_measure_eq_lem_178 matrixMatrixDef_222 IsArtinGaloisExistsPred252) (convex_measure_eq_lem_4518 s.idealNormIdealDiscrDef_2 ρ hS.eqv h_eq_hyp_5418) IsCombinatoricsGraphLePred60 (e ▸ n₄)
        (hD _ _ h_step_hyp_10868 uS) (e' ▸ hν E submoduleDef_44)
      rw [← e, ← e'] at this
      exact (dist_triangle _ _ _).trans (add_le_add this ((core_arithmetic_ne_zero_lem_660 _ _ _).trans (Real.le_sqrt_of_sq_le h_step_hyp_28846)))
    · rw [sumDef_606, ← (convex_measure_eq_lem_7626 h_mvpoly_poly_hyp_34 euclid_norm_eq_lem_8 h_step_hyp_52440 IsCombinatoricsGraphLePred60 matrixMatrixDef_222 IsArtinGaloisExistsPred252 (convex_measure_prop_lem_1136 hS.eqv h_eq_hyp_4052 h_eq_hyp_2088 ρ)
        (convex_measure_prop_lem_1136 convex_measure_eq_zero_lem_496 h_step_hyp_17554 (convex_measure_eq_lem_7102 _ _) _)).2.2, (convex_measure_eq_zero_lem_1022 (h_mvpoly_poly_hyp_34.mono (by tac_step_22) (convex_measure_eq_lem_7102 _ _))).1, convex_measure_eq_lem_5054,
        convex_measure_eq_lem_5054]
  have i₀ : Indep (mvpoly_poly_eq_lem_28 B E') (mvpoly_poly_eq_lem_28 X E) := (abs_mem_lem_250.convex_measure_eq_lem_18 (iX.convex_measure_eq_lem_18 h_step_hyp_43428).2).1
  have u₀ := matrix_linear_prop_of_lin_indep_zmod_lem_2 h_eq_hyp_9048 h_step_hyp_9118 (convex_measure_eq_lem_5114 abs_mem_lem_250 (convex_measure_eq_lem_7102 _ _))
  obtain ⟨u₁, i₁⟩ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => B ω + (matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω - E ω)) fun ω => E' ω + E ω) ∧
      Indep (mvpoly_poly_eq_lem_28 (fun ω => B ω + (matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω - E ω)) fun ω => E' ω + E ω) (mvpoly_poly_eq_lem_28 X E) :=
    shift (f := fun ω => (matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω - E ω, E ω)) u₀ i₀ (by tac_step_22)
  obtain ⟨a₀, b₀⟩ := step u₀ i₀
  obtain ⟨a₁, b₁⟩ := step u₁ i₁
  have statement_type_bridge : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => (E' ω + E ω) + (B ω + (matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω - E ω))) X) =
      IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => E' ω + B ω) X) := by
    refine convex_measure_eq_lem_5488 (fun ω ω' e => ?_) fun ω ω' e => ?_ <;>
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, matrixLinearDef_666, core_arithmetic_iff_lem_206] at e ⊢ <;> obtain ⟨e₁, e₂⟩ := e
    · exact ⟨by rw [e₂]; linear_combination e₁, e₂⟩
    · exact ⟨by rw [e₂] at e₁; linear_combination e₁, e₂⟩
  have part : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 E' E) (mvpoly_poly_eq_lem_28 (fun ω => E' ω + E ω) E) := fun ω ω' e => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
  have h_step_hyp_12362 : Indep B MatrixLinearNs2518 := convex_measure_eq_lem_5114 abs_mem_lem_250 (convex_measure_eq_lem_1398 h_eq_hyp_2088 (inj_eq_lem_156 _ _))
  have deriv_norm_integral_le_lem_2 := hS.deriv_norm_integral_le_lem_2 MatrixLinearNs2518 h_eq_hyp_4052 B h_eq_hyp_9048 h_step_hyp_12362
  have wrap := (convex_measure_ne_lem_50 h_step_hyp_17554 (V := fun ω => -core_arithmetic_iff_lem_206 E ω) (convex_measure_eq_lem_5114 iX (by tac_step_22)) (m := (p : ℝ) ^ n)
    fun ω => by simpa using abs_zmod_le_lem_14 E ω).trans h_eq_hyp_1520
  have dq := sum_ne_zero_of_abs_lem h.convex_measure_le_lem_854 h.log_card_zmod_le_lem_14 convex_measure_eq_lem_1910.eqv (val_iff_lem.1 (T.core_arithmetic_eq_lem_5852 j hj)) (convex_measure_iff_lem_102.1 u₁).1
    (shift (f := fun ω => ((MatrixLinearNs2518 ω).val : ZMod (p ^ n))) h_eq_hyp_9048 h_step_hyp_12362 (by tac_step_22)).1
    ((convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem hw => coeff_ne_zero_of_val_lem (by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hw
      simp only [Int.cast_add, Int.cast_neg, zmod_le_lem_2] at this
      rw [matrixLinearDef_666, sub_eq_add_neg, ← this, core_arithmetic_iff_lem_206, Int.cast_natCast])).trans
      (wrap.trans (by linarith [h.tendstoCardNcardDef 3, h.tendstoCardNcardDef 4])))
  have IsSumEqZeroPred6 : dist (ρ • (T.q j (fun ω => B ω + (matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω - E ω)) ⊞₂ yo MatrixLinearNs2518) ⊞₂
      s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => E' ω + B ω) X))
      (ρ • (T.q j B ⊞₂ yo MatrixLinearNs2518) ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => E' ω + B ω) X)) ≤ ρ * (δ + 1) := by
    refine (core_arithmetic_ne_zero_lem_660 _ _ _).trans ?_
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    refine mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans
      ((add_le_add ((core_arithmetic_ne_zero_lem_660 _ _ _).trans dq) deriv_norm_integral_le_lem_2).trans ?_)) ρ.coe_nonneg
    linarith [h.convex_measure_le_lem_1106 h.convex_measure_le_lem_3926.2]
  rw [b₀] at a₀
  rw [b₁, statement_type_bridge, convex_measure_eq_lem_4194 (Z' := mvpoly_poly_eq_lem_28 E' E) (by tac_step_22) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add a₁ ((convex_measure_le_lem_992 _ _ _).trans IsSumEqZeroPred6)) a₀).trans_eq (by ring))

theorem convex_measure_le_of_log_card_lem_8 (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : ConvexMeasureNs742 T j δ m yo) {q' : ℕ} [NeZero q']
    (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m) {X : towerBound → ZMod q} {X' : towerBound → ZMod q'} {E : towerBound → ZMod (p ^ n)}
    (h_step_hyp_17554 : MatrixLinearNs1134 X) (submoduleDef_44 : MatrixLinearNs1134 E) (hi : Indep X (mvpoly_poly_eq_lem_28 E X')) (hat : card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (absDef_484 X' (ρ • yo X ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 X')))) (IsZmodZmodExistsPred8 s.idealNormIdealDiscrDef_2 ρ yo E) ≤ ρ * (3 * δ + 1) := by
  classical
  obtain ⟨h_eq_hyp_4052, IsPolynomialRingsLtPred158⟩ := convex_measure_prop_of_zmod_lem_138 (V := core_arithmetic_iff_lem_206 X') h_step_hyp_17554 hi (by tac_step_22)
  have h_eq_hyp_536 := matrix_linear_prop_of_lin_indep_zmod_lem_2 h_eq_hyp_4052 submoduleDef_44 (convex_measure_eq_lem_5114 IsPolynomialRingsLtPred158 (convex_measure_eq_lem_7102 _ _))
  have combinatorics_graph_mem_lem_228 : IsConvexMeasureEqPred184 X (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 X')) X') := fun ω ω' e => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, mvpolyPolyDef_12, core_arithmetic_iff_lem_206] at e
    simpa [e.2] using e.1
  rw [zmod_exists_lem_28 s.idealNormIdealDiscrDef_2 ρ hS.eqv h_eq_hyp_536, ← convex_measure_eq_lem_1676 IsPolynomialRingsLtPred158 (convex_measure_eq_lem_7102 _ _) (convex_measure_eq_lem_4518 s.idealNormIdealDiscrDef_2 ρ hS.eqv h_eq_hyp_536),
    ← convex_measure_eq_lem_1676 IsPolynomialRingsLtPred158 (inj_eq_lem_156 _ _) (convex_measure_eq_lem_178 (convex_measure_prop_lem_1136 hS.eqv h_step_hyp_17554 combinatorics_graph_mem_lem_228 ρ) (convex_measure_prop_lem_1136 convex_measure_eq_zero_lem_496 h_eq_hyp_4052 (convex_measure_eq_lem_7102 _ _) _))]
  refine (convex_measure_le_lem_992 _ _ _).trans ((core_arithmetic_ne_zero_lem_660 _ _ _).trans ?_)
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  set V : towerBound → ℤ := fun ω => if E ω = matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X') ω then core_arithmetic_iff_lem_206 X' ω - core_arithmetic_iff_lem_206 E ω else 0 with hV
  have polynomial_rings_eq_lem_1896 : IsConvexMeasureEqPred184 V (mvpoly_poly_eq_lem_28 E X') := by rw [hV]; tac_step_22
  have one := hP.one X V h_step_hyp_17554 (convex_measure_eq_lem_5114 hi polynomial_rings_eq_lem_1896) fun ω => by
    have h₁ : (core_arithmetic_iff_lem_206 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast abs_zmod_le_lem_10 E ω
    have h₂ := abs_zmod_le_lem_10 X' ω
    have h₃ := zmod_le_lem_82 E ω
    have h₄ := zmod_le_lem_82 X' ω
    simp only [hV]
    split_ifs with e
    · refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
      · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, zmod_le_lem_2, e, matrixLinearDef_666, sub_self]
      · rw [Int.cast_sub, abs_le]
        constructor <;> linarith
    · exact ⟨dvd_zero _, by rw [Int.cast_zero, abs_zero]; linarith⟩
  have up := sum_ne_zero_of_abs_lem h.convex_measure_le_lem_854 hq hS.eqv hS.up (convex_measure_prop_of_zmod_lem_138 h_step_hyp_17554 hi polynomial_rings_eq_lem_1896).1 (convex_measure_eq_lem_1114 h_eq_hyp_536)
    ((convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem e => coeff_ne_zero_of_val_lem (by simp only [mvpolyPolyDef_12, hV, ite_eq_left e]; push_cast; ring)).trans hat)
  linarith [dist_triangle_left (yo X) (yo (mvpolyPolyDef_12 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 X')) fun ω => -core_arithmetic_iff_lem_206 E ω)) (yo (mvpolyPolyDef_12 X V)),
    h.convex_measure_le_lem_1106 h.convex_measure_le_lem_3926.2]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
