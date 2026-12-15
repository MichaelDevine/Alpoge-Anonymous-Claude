module

public import Proofs.ConvexMeasure.ConvexMeasureNs506DefsSum606Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
open CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj

theorem high {lam η : ℝ} {T : TowerConstants W n lam η} {yh : (towerBound → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh)
    {c : ℝ≥0} (hc : lam ≤ c)
    {δ₁ δ₂ D ν : ℝ} (up : IsConvexMeasureLePred118 δ₁ yh fun E => lam.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W E)
    (convex_measure_exists_lem_240 : ∀ E E', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') →
      dist (c • T.G j E' ⊞₂ yh (mvpolyPolyDef_42 E E' p)) (c • T.G j E' ⊞₂ yh E) ≤ δ₂)
    (hD : ∀ E E' : towerBound → ZMod (p ^ n), MatrixLinearNs1134 E → MatrixLinearNs1134 E' →
      norm_integral_eq_of_measurable_lem (lam.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W E ⊞₂ c • T.G j E') ≤ D)
    (hν : ∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (yh E)) ≤ ν) :
    IsConvexMeasureLePred118 (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := by
  intro E E' hu
  beta_reduce
  obtain ⟨submoduleDef_44, h_step_hyp_9118, h_step_hyp_34392⟩ := convex_measure_iff_lem_102.1 hu
  obtain ⟨E'', h_eq_hyp_5446, i''⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n)) hu.1
  have i₁ := convex_measure_prop_lem_478 i'' h_step_hyp_34392
  have h_eq_hyp_2972 := convex_measure_eq_lem_5114 i'' (convex_measure_eq_lem_7102 _ _)
  obtain ⟨h_step_hyp_62058, iL⟩ : MatrixLinearNs1134 (mvpolyPolyDef_42 E' E'' p) ∧ Indep (mvpolyPolyDef_42 E' E'' p) (mvpoly_poly_eq_lem_28 E'' E) :=
    shift (f := fun ω => ((p : ℤ) : ZMod (p ^ n)) * E'' ω) h_step_hyp_9118 i₁ (by tac_step_22)
  have h_eq_hyp_6480 := convex_measure_eq_lem_5114 iL (convex_measure_eq_lem_7102 _ _)
  have i₂ := convex_measure_prop_lem_478 i₁ h_eq_hyp_2972
  have i₃ := convex_measure_prop_lem_478 iL h_eq_hyp_2972
  obtain ⟨core_arithmetic_mem_lem_1174, iA⟩ := shift submoduleDef_44 i₂ (convex_measure_eq_lem_7102 E' E'')
  obtain ⟨h_eq_hyp_9048, abs_mem_lem_250⟩ := shift submoduleDef_44 i₃ (convex_measure_eq_lem_7102 (mvpolyPolyDef_42 E' E'' p) E'')
  have h_step_hyp_10520 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 E' E'' p) E'') (mvpoly_poly_eq_lem_28 E' E'') := fun ω ω' e => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
    simp [mvpolyPolyDef_42, e.1, e.2]
  have h_step_hyp_52014 := convex_measure_eq_lem_5114 iA h_step_hyp_10520
  have submoduleDef_132 := convex_measure_prop_lem_478 (convex_measure_prop_lem_478 h_step_hyp_52014 h_eq_hyp_6480) (convex_measure_eq_lem_5114 h_step_hyp_52014 (convex_measure_eq_lem_7102 _ _))
  have polynomialRingsDef_984 := convex_measure_prop_lem_478 (convex_measure_prop_lem_478 abs_mem_lem_250 h_eq_hyp_6480) (convex_measure_eq_lem_5114 abs_mem_lem_250 (convex_measure_eq_lem_7102 _ _))
  have artin_galois_le_lem_508 := convex_measure_eq_lem_5114 (convex_measure_prop_lem_478 abs_mem_lem_250 h_eq_hyp_6480) (core_arithmetic_eq_lem_21136 (inj_eq_lem_156 _ _) (convex_measure_eq_lem_7102 _ _))
  have artinGaloisDef_678 := convex_measure_eq_lem_5114 (convex_measure_prop_lem_478 i₃ h_eq_hyp_6480) (core_arithmetic_eq_lem_21136 (inj_eq_lem_156 _ _) (convex_measure_eq_lem_7102 _ _))
  have h_step_hyp_52440 := (convex_measure_eq_lem_3042 (W := W) h_step_hyp_62058.1).smul lam.toNNReal
  have convex_measure_eq_lem_1910 := T.convex_measure_le_lem_3974 j hj.le
  have h_le_hyp_672 := (convex_measure_eq_lem_1910.coreArithmeticDef_824 _ h_eq_hyp_5446).smul c
  have ArtinGaloisNs1956 : ∀ A, MatrixLinearNs1134 A → Indep (mvpolyPolyDef_42 E' E'' p) (mvpoly_poly_eq_lem_28 E'' A) →
      lam.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_42 E' E'' p) ⊞₂ (c • T.G j E'' ⊞₂ yh A) =
        (lam.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_42 E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A := fun A core_arithmetic_mem_lem_1174 hi =>
    (convex_measure_eq_lem_3186 hi h_step_hyp_52440 (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 h_step_hyp_62058.1) _) (convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv h_eq_hyp_5446 (convex_measure_eq_lem_7102 _ _) c)
      ((hy.polynomial_rings_exists_lem core_arithmetic_mem_lem_1174).mono (inj_eq_lem_156 _ _))).2
  have ArtinGaloisNs2232 : ∀ A, MatrixLinearNs1134 A → Indep E'' (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 E' E'' p) A) →
      c • T.G j E'' ⊞₂ (yh A ⊞₂ lam.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_42 E' E'' p)) =
        (lam.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_42 E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A := fun A core_arithmetic_mem_lem_1174 hi => by
    rw [convex_measure_eq_lem_5090 (yh A), (convex_measure_eq_lem_3186 hi h_le_hyp_672 (convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv h_eq_hyp_5446 (core_arithmetic_eq_lem_17244 _) c)
      (convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 h_step_hyp_62058.1).mono (convex_measure_eq_lem_7102 _ _)) _) ((hy.polynomial_rings_exists_lem core_arithmetic_mem_lem_1174).mono (inj_eq_lem_156 _ _))).2,
      convex_measure_eq_lem_5090 (c • T.G j E'')]
  have line := T.prop_fld_1330 j hj c hc E' E'' (matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_9118 h_eq_hyp_5446 (convex_measure_eq_lem_5114 i₁ (convex_measure_eq_lem_7102 _ _)))
  have fx := convex_measure_eq_lem_178 (convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 h_step_hyp_62058.1).mono (convex_measure_eq_lem_1398 (convex_measure_eq_lem_7102 _ _) h_step_hyp_10520)) lam.toNNReal)
      (convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv h_eq_hyp_5446 (inj_eq_lem_156 _ _) c)
  have IsCombinatoricsGraphLePred60 := (convex_measure_eq_lem_350 h_eq_hyp_6480 h_step_hyp_52440 (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 h_step_hyp_62058.1) _)
    (convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv h_eq_hyp_5446 (core_arithmetic_eq_lem_17244 _) c)).2 h_le_hyp_672
  have sum_exists_of_lin_indep_lem : ConvexMeasureConeNs14 (absDef_484 E' (lam.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_42 E' E'' p) ⊞₂ c • T.G j E'')) := by
    rw [line]; exact ((T.convex_measure_eq_lem_4822 j hj).coreArithmeticDef_824 _ h_step_hyp_9118).smul _
  have proj : ∀ A, MatrixLinearNs1134 A → Indep (mvpoly_poly_eq_lem_28 E' E'') A →
      dist (absDef_484 (mvpoly_poly_eq_lem_28 E' A) ((lam.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_42 E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A))
        (lam.toNNReal • T.f j E' ⊞₂ yh A) ≤ √(2 * D * ν) := fun A core_arithmetic_mem_lem_1174 hi => by
    have := convex_measure_le_lem_3888 (D := D) (ν := ν) hi (convex_measure_eq_lem_7102 E' E'') (core_arithmetic_eq_lem_17244 A) fx
      (hy.polynomial_rings_exists_lem core_arithmetic_mem_lem_1174) IsCombinatoricsGraphLePred60 sum_exists_of_lin_indep_lem
      (hD _ _ h_step_hyp_62058 h_eq_hyp_5446) (by rw [convex_measure_le_lem_3762 (hy.polynomial_rings_exists_lem core_arithmetic_mem_lem_1174)]; exact hν A core_arithmetic_mem_lem_1174)
    rwa [line, convex_measure_le_lem_3762 (hy.polynomial_rings_exists_lem core_arithmetic_mem_lem_1174)] at this
  have part : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 E' E) (mvpoly_poly_eq_lem_28 E' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have d₁ := proj _ core_arithmetic_mem_lem_1174 iA.symm
  rw [convex_measure_eq_lem_4194 (by tac_step_22) part] at d₁
  have d₂ := proj E submoduleDef_44 i₂.symm
  have hδ₂ := dist_nonneg.trans (convex_measure_exists_lem_240 E E'' (matrix_linear_prop_of_lin_indep_zmod_lem_2 submoduleDef_44 h_eq_hyp_5446 h_eq_hyp_2972.symm))
  rw [convex_measure_eq_lem_5090 (yh _), convex_measure_eq_lem_5090 (yh E)]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((dist_comm _ _).trans_le d₁)
    ((convex_measure_le_lem_992 (mvpoly_poly_eq_lem_28 E' E) _ _).trans (?_ : _ ≤ δ₁ + δ₂))) d₂).trans (by linarith))
  have h_step_hyp_24650 : mvpolyPolyDef_42 (fun ω => E ω + E' ω) E'' p = fun ω => E ω + mvpolyPolyDef_42 E' E'' p ω :=
    funext fun ω => by simp only [mvpolyPolyDef_42]; ring
  have polynomial_rings_eq_lem_1446 := convex_measure_exists_lem_240 _ _ (matrix_linear_prop_of_lin_indep_zmod_lem_2 core_arithmetic_mem_lem_1174 h_eq_hyp_5446 (convex_measure_eq_lem_5114 iA (inj_eq_lem_156 _ _)))
  rw [h_step_hyp_24650] at polynomial_rings_eq_lem_1446
  have matrixLinearDef_1424 := up E (mvpolyPolyDef_42 E' E'' p) (matrix_linear_prop_of_lin_indep_zmod_lem_2 submoduleDef_44 h_step_hyp_62058 (convex_measure_eq_lem_5114 i₃ (convex_measure_eq_lem_7102 _ _)))
  rw [← ArtinGaloisNs1956 _ core_arithmetic_mem_lem_1174 submoduleDef_132, ← ArtinGaloisNs2232 E submoduleDef_44 artinGaloisDef_678]
  exact (dist_triangle _ _ _).trans ((add_le_add
    ((convex_measure_le_lem_2110 _ _ _).trans ((dist_comm _ _).trans_le polynomial_rings_eq_lem_1446))
    (show _ ≤ δ₁ by rw [ArtinGaloisNs1956 _ h_eq_hyp_9048 polynomialRingsDef_984, ← ArtinGaloisNs2232 _ h_eq_hyp_9048 artin_galois_le_lem_508]; exact (convex_measure_le_lem_2110 _ _ _).trans matrixLinearDef_1424)).trans
      (by linarith))

variable {s : Sc} {C₀ : ℕ} (h : CombinatoricsGraphNs s n C₀ p) {T : TowerConstants W n s.lam s.IsConvexMeasureLePred} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (towerBound → ZMod q) → W.M.F} (hS : PolynomialRingsNs1658 T j δ yo) {ρ : ℝ≥0}
include h hS

theorem low (h_eq_hyp_1520 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : towerBound → ZMod (p ^ n), MatrixLinearNs1134 E → MatrixLinearNs1134 E' → norm_integral_eq_of_measurable_lem (ρ • T.q j E ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W E') ≤ D)
    (hν : ∀ E : towerBound → ZMod (p ^ n), MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (IsZmodZmodExistsPred8 s.idealNormIdealDiscrDef_2 ρ yo E)) ≤ ν) :
    IsConvexMeasureLePred118 (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ)))
      (fun E => s.idealNormIdealDiscrDef_2 • T.G (j + 1) E) (IsZmodZmodExistsPred8 s.idealNormIdealDiscrDef_2 ρ yo) := by
  intro A B hu
  simp only [Sc.idealNormIdealDiscrDef_2] at hD hν ⊢
  obtain ⟨core_arithmetic_mem_lem_1174, h_eq_hyp_9048, h_eq_hyp_7604⟩ := convex_measure_iff_lem_102.1 hu
  obtain ⟨W', h_eq_hyp_4052, IsPolynomialRingsLtPred158⟩ := sum_eq_zero_of_submodule_card_lem (ZMod q) hu.1
  obtain ⟨C₀, coreArithmeticDef_854, iC⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n)) (h_eq_hyp_4052.1.mvpoly_poly_eq_lem_28 hu.1)
  have h_step_hyp_16880 : Indep W' B := convex_measure_eq_lem_5114 IsPolynomialRingsLtPred158 (inj_eq_lem_156 _ _)
  have h_step_hyp_17554 := convex_measure_prop_of_zmod_lem_138 (V := core_arithmetic_iff_lem_206 B) h_eq_hyp_4052 h_step_hyp_16880 (by tac_step_22)
  have h_eq_hyp_3370 := matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_17554.1 h_eq_hyp_9048 h_step_hyp_17554.2
  have h_step_hyp_52014 := convex_measure_prop_lem_478 (convex_measure_eq_lem_5114 IsPolynomialRingsLtPred158 (core_arithmetic_eq_lem_21136 (inj_eq_lem_156 _ _) (convex_measure_eq_lem_7102 _ _))) h_eq_hyp_7604.symm
  obtain ⟨uS, matrixLinearDef_988⟩ := shift core_arithmetic_mem_lem_1174 h_step_hyp_52014 (inj_eq_lem_156 W' B)
  obtain ⟨h_step_hyp_24446, h_step_hyp_16054⟩ := shift (f := fun ω => ((mvpolyPolyDef_12 W' (core_arithmetic_iff_lem_206 B) ω).val - B ω : ZMod (p ^ n))) coreArithmeticDef_854 iC
    fun ω ω' e => by simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e; simp only [mvpolyPolyDef_12, core_arithmetic_iff_lem_206, e.1, e.2.2]
  obtain ⟨IsPolynomialRingsExistsPred342, -⟩ := shift (f := fun ω => ((W' ω).val : ZMod (p ^ n))) coreArithmeticDef_854
    (convex_measure_eq_lem_5114 iC (convex_measure_eq_lem_7102 _ _)) fun ω ω' e => by simp only [e]
  have base : ∀ {A' C' : towerBound → ZMod (p ^ n)}, Indep C' (mvpoly_poly_eq_lem_28 A' (mvpoly_poly_eq_lem_28 W' B)) → Indep A' (mvpoly_poly_eq_lem_28 W' B) →
      Indep (mvpoly_poly_eq_lem_28 A' C') (mvpoly_poly_eq_lem_28 W' B) := fun h h' =>
    convex_measure_eq_lem_6492 (h.convex_measure_eq_lem_18 h').1 (core_arithmetic_eq_lem_21136 (inj_eq_lem_156 _ _) (convex_measure_eq_lem_7102 _ _))
  have b₀ := base (convex_measure_eq_lem_5114 iC (by tac_step_22)) h_step_hyp_52014
  have b₁ := base (convex_measure_eq_lem_5114 h_step_hyp_16054 (by tac_step_22)) matrixLinearDef_988
  have mvpolyPolySumDef_62 := T.prop_fld_464 j hj ρ hρ
  have polynomial_rings_eq_lem_5644 := T.prop_fld_360 j hj
  have side : ∀ A' C', MatrixLinearNs1134 A' → MatrixLinearNs1134 C' → Indep A' C' → Indep (mvpoly_poly_eq_lem_28 A' C') (mvpoly_poly_eq_lem_28 W' B) →
      dist (exp_le_of_measurable_lem W s.lam.toNNReal (fun E' => ρ • T.q j E') A' ⊞₂ IsZmodZmodExistsPred8 s.lam.toNNReal ρ yo B)
        (absDef_484 (mvpoly_poly_eq_lem_28 A' B) ((ρ • T.q j C' ⊞₂ s.lam.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W fun ω => A' ω + C' ω) ⊞₂
          sumDef_606 s.lam.toNNReal ρ yo (mvpolyPolyDef_12 W' (core_arithmetic_iff_lem_206 B)) B)) ≤
          √(2 * D * ν) := fun A' C' h_eq_hyp_3112 h_step_hyp_37508 h_eq_hyp_8884 b => by
    obtain ⟨h_step_hyp_19124, h_step_hyp_21572⟩ := shift h_eq_hyp_3112 h_eq_hyp_8884 (core_arithmetic_eq_lem_17244 C')
    have mvpolyPolyMvpolyDef_106 := convex_measure_eq_lem_2370 (convex_measure_eq_lem_2526 polynomial_rings_eq_lem_5644.eqv ρ) s.lam.toNNReal (matrix_linear_prop_of_lin_indep_zmod_lem_2 h_eq_hyp_3112 h_step_hyp_37508 h_eq_hyp_8884)
    have := convex_measure_le_lem_3888 (D := D) (ν := ν) (convex_measure_eq_lem_5114 b (by tac_step_22))
      (convex_measure_eq_lem_7102 A' C') (inj_eq_lem_156 _ B)
      (convex_measure_eq_lem_178 (convex_measure_prop_lem_1136 polynomial_rings_eq_lem_5644.eqv h_step_hyp_37508 (inj_eq_lem_156 _ _) ρ) (convex_measure_prop_lem_1136 convex_measure_eq_zero_lem_496 h_step_hyp_19124 (by tac_step_22) _))
      (convex_measure_eq_lem_4518 _ ρ hS.eqv h_eq_hyp_3370) ((convex_measure_eq_lem_350 h_step_hyp_21572.symm ((polynomial_rings_eq_lem_5644.coreArithmeticDef_824 _ h_step_hyp_37508).smul ρ)
        (convex_measure_prop_lem_1136 polynomial_rings_eq_lem_5644.eqv h_step_hyp_37508 (core_arithmetic_eq_lem_17244 _) ρ) (convex_measure_prop_lem_1136 convex_measure_eq_zero_lem_496 h_step_hyp_19124 (core_arithmetic_eq_lem_17244 _) _)).2
          ((convex_measure_eq_lem_3042 h_step_hyp_19124.1).smul _))
      (by have := (mvpolyPolySumDef_62 A' h_eq_hyp_3112).1; rwa [mvpolyPolyMvpolyDef_106] at this) (hD _ _ h_step_hyp_37508 h_step_hyp_19124)
      (by have := hν B h_eq_hyp_9048; rwa [zmod_exists_lem_28 _ ρ hS.eqv h_eq_hyp_3370] at this)
    rw [dist_comm, mvpolyPolyMvpolyDef_106, zmod_exists_lem_28 _ ρ hS.eqv h_eq_hyp_3370]
    exact this
  have d₀ := side A C₀ core_arithmetic_mem_lem_1174 coreArithmeticDef_854 (convex_measure_eq_lem_5114 iC (by tac_step_22)).symm b₀
  have d₁ := side _ _ uS h_step_hyp_24446 (convex_measure_eq_lem_5114 h_step_hyp_16054 (by tac_step_22)).symm b₁
  rw [convex_measure_eq_lem_4194 (Z := mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) B) (Z' := mvpoly_poly_eq_lem_28 A B) (by tac_step_22) (fun ω ω' e => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩)] at d₁
  have IsMvpolyPolyEqPred34 : ∀ A' C', MatrixLinearNs1134 A' → MatrixLinearNs1134 C' → Indep A' C' →
      Indep (mvpoly_poly_eq_lem_28 A' C') (mvpoly_poly_eq_lem_28 W' B) →
      (ρ • T.q j C' ⊞₂ s.lam.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W fun ω => A' ω + C' ω) ⊞₂
          sumDef_606 s.lam.toNNReal ρ yo (mvpolyPolyDef_12 W' (core_arithmetic_iff_lem_206 B)) B =
        ρ • (T.q j C' ⊞₂ yo W') ⊞₂
          s.lam.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A' ω + C' ω) (mvpolyPolyDef_12 W' (core_arithmetic_iff_lem_206 B))) :=
      fun A' C' h_eq_hyp_3112 h_step_hyp_37508 h_eq_hyp_8884 b => by
    obtain ⟨h_step_hyp_19124, h_step_hyp_21572⟩ := shift h_eq_hyp_3112 h_eq_hyp_8884 (core_arithmetic_eq_lem_17244 C')
    have i := convex_measure_eq_lem_5114 (convex_measure_eq_lem_6492 b
      (by tac_step_22 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 C' fun ω => A' ω + C' ω) (mvpoly_poly_eq_lem_28 A' C')))
      (by tac_step_22 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 W' (mvpolyPolyDef_12 W' (core_arithmetic_iff_lem_206 B))) (mvpoly_poly_eq_lem_28 W' B))
    have hW : mvpolyPolyDef_12 (mvpolyPolyDef_12 W' (core_arithmetic_iff_lem_206 B)) (fun ω => -core_arithmetic_iff_lem_206 B ω) = W' :=
      funext fun ω => by simp only [mvpolyPolyDef_12]; push_cast; ring
    rw [sumDef_606, hW, ← (convex_measure_eq_lem_7626 i ((polynomial_rings_eq_lem_5644.coreArithmeticDef_824 _ h_step_hyp_37508).smul ρ) ((convex_measure_eq_lem_3042 h_step_hyp_19124.1).smul _)
      ((convex_measure_eq_lem_350 h_step_hyp_21572.symm ((polynomial_rings_eq_lem_5644.coreArithmeticDef_824 _ h_step_hyp_37508).smul ρ) (convex_measure_prop_lem_1136 polynomial_rings_eq_lem_5644.eqv h_step_hyp_37508 (core_arithmetic_eq_lem_17244 _) ρ)
        (convex_measure_prop_lem_1136 convex_measure_eq_zero_lem_496 h_step_hyp_19124 (core_arithmetic_eq_lem_17244 _) _)).2 ((convex_measure_eq_lem_3042 h_step_hyp_19124.1).smul _))
      (convex_measure_prop_lem_1136 polynomial_rings_eq_lem_5644.eqv h_step_hyp_37508 (convex_measure_eq_lem_7102 _ _) ρ) (convex_measure_prop_lem_1136 convex_measure_eq_zero_lem_496 h_step_hyp_19124 (inj_eq_lem_156 _ _) _)
      (convex_measure_prop_lem_1136 hS.eqv h_eq_hyp_4052 (convex_measure_eq_lem_7102 _ _) ρ) (convex_measure_prop_lem_1136 convex_measure_eq_zero_lem_496 h_step_hyp_17554.1 (inj_eq_lem_156 _ _) _)).2.2,
      ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054,
      ← (convex_measure_eq_zero_lem_1022 (convex_measure_eq_lem_5114 (convex_measure_eq_lem_6492 i (inj_eq_lem_156 _ _)) (inj_eq_lem_156 _ _))).1]
  have hF : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω + (C₀ ω + ((mvpolyPolyDef_12 W' (core_arithmetic_iff_lem_206 B) ω).val - B ω : ZMod (p ^ n))))
      (mvpolyPolyDef_12 W' (core_arithmetic_iff_lem_206 B))) =
      IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + C₀ ω) (mvpolyPolyDef_12 W' (core_arithmetic_iff_lem_206 B))) := by
    refine convex_measure_eq_lem_5488 (fun ω ω' e => ?_) (fun ω ω' e => ?_) <;>
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢ <;> refine ⟨?_, e.2⟩
    · linear_combination e.1 + congrArg (fun x : ZMod q => (x.val : ZMod (p ^ n))) e.2
    · linear_combination e.1 - congrArg (fun x : ZMod q => (x.val : ZMod (p ^ n))) e.2
  have core := (convex_measure_le_lem_992 (mvpoly_poly_eq_lem_28 A B) _ _).trans_eq (congrArg₂ dist
    (IsMvpolyPolyEqPred34 _ _ uS h_step_hyp_24446 (convex_measure_eq_lem_5114 h_step_hyp_16054 (by tac_step_22)).symm b₁)
    (IsMvpolyPolyEqPred34 A C₀ core_arithmetic_mem_lem_1174 coreArithmeticDef_854 (convex_measure_eq_lem_5114 iC (by tac_step_22)).symm b₀))
  rw [hF] at core
  have norm_sum_eq_lem_28 := sum_ne_zero_of_abs_lem (by linarith [h.combinatorics_graph_le_lem_480]) h.log_card_zmod_le_lem_14 polynomial_rings_eq_lem_5644.eqv (val_iff_lem.1 (T.core_arithmetic_eq_lem_5852 j hj)) h_step_hyp_24446 IsPolynomialRingsExistsPred342
    ((convex_measure_iff_lem_124 (B := fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 W' (core_arithmetic_iff_lem_206 B)) ω ≠ core_arithmetic_iff_lem_206 W' ω + core_arithmetic_iff_lem_206 B ω) fun ω coeff_ne_zero_of_val_lem heq => coeff_ne_zero_of_val_lem (by
      have := congrArg (fun z : ℤ => (z : ZMod (p ^ n))) heq
      simp only [core_arithmetic_iff_lem_206, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at this
      beta_reduce
      linear_combination this)).trans
      ((convex_measure_ne_lem_50 (V := core_arithmetic_iff_lem_206 B) h_eq_hyp_4052 (convex_measure_eq_lem_5114 h_step_hyp_16880 (by tac_step_22)) (m := (p : ℝ) ^ n)
        fun ω => by exact_mod_cast abs_zmod_le_lem_14 B ω).trans (h_eq_hyp_1520.trans
        (pow_le_pow_of_le_one (inv_nonneg.2 (by linarith [h.combinatorics_graph_le_lem_480]))
          (inv_le_one_of_one_le₀ (by linarith [h.combinatorics_graph_le_lem_480])) (by norm_num)))))
  have kw := h.convex_measure_le_lem_1106 h.convex_measure_le_lem_3926.2
  have matrixLinearDef_978 : _ ≤ δ + 1 := ((dist_triangle _ _ _).trans (add_le_add
    ((core_arithmetic_ne_zero_lem_660 _ _ (yo W')).trans norm_sum_eq_lem_28)
    (hS.deriv_norm_integral_le_lem_2 W' h_eq_hyp_4052 C₀ coreArithmeticDef_854 (convex_measure_eq_lem_5114 iC (convex_measure_eq_lem_7102 _ _))))).trans (by linarith)
  have g₁ := Real.le_sqrt_of_sq_le (mvpolyPolySumDef_62 _ uS).2
  have g₀ := Real.le_sqrt_of_sq_le (mvpolyPolySumDef_62 A core_arithmetic_mem_lem_1174).2
  rw [dist_comm] at g₁ d₀
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((core_arithmetic_ne_zero_lem_660 _ _ _).trans g₁)
    ((dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add d₁
      (core.trans ((core_arithmetic_ne_zero_lem_660 _ _ _).trans
      ((CoreArithmeticNs3666.convex_measure_eq_zero_lem _ _ _).trans_le (mul_le_mul_of_nonneg_left matrixLinearDef_978 ρ.coe_nonneg))))) d₀)))
        ((core_arithmetic_ne_zero_lem_660 _ _ _).trans g₀)).trans_eq (by ring))

theorem convex_measure_le_of_log_card_lem_8 (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ}
    (hP : ConvexMeasureNs742 T j δ m yo)
    {q' : ℕ} [NeZero q'] (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m)
    {X : towerBound → ZMod q} {X' : towerBound → ZMod q'} {E : towerBound → ZMod (p ^ n)}
    (h_step_hyp_17554 : MatrixLinearNs1134 X) (submoduleDef_44 : MatrixLinearNs1134 E) (hi : Indep X (mvpoly_poly_eq_lem_28 E X'))
    (hat : card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (absDef_484 X' (ρ • yo X ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 X')))) (IsZmodZmodExistsPred8 s.idealNormIdealDiscrDef_2 ρ yo E) ≤
      ρ * (3 * δ + 1) := by
  obtain ⟨h_step_hyp_18576, iY⟩ := convex_measure_prop_of_zmod_lem_138 (V := core_arithmetic_iff_lem_206 X') h_step_hyp_17554 hi (by tac_step_22)
  have h_eq_hyp_4552 := matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_18576 submoduleDef_44 (convex_measure_eq_lem_5114 iY (convex_measure_eq_lem_7102 _ _))
  rw [zmod_exists_lem_28 s.idealNormIdealDiscrDef_2 ρ hS.eqv h_eq_hyp_4552, ← convex_measure_eq_lem_1676 iY (convex_measure_eq_lem_7102 E X') (convex_measure_eq_lem_4518 s.idealNormIdealDiscrDef_2 ρ hS.eqv h_eq_hyp_4552), sumDef_606,
    ← convex_measure_eq_lem_1676 hi (inj_eq_lem_156 E X') (convex_measure_eq_lem_178 (convex_measure_prop_lem_1136 hS.eqv h_step_hyp_17554 (convex_measure_eq_lem_7102 _ _) ρ)
      (convex_measure_prop_lem_1136 convex_measure_eq_zero_lem_496 h_step_hyp_18576 (by tac_step_22) s.idealNormIdealDiscrDef_2))]
  refine (convex_measure_le_lem_992 _ _ _).trans ((core_arithmetic_ne_zero_lem_660 _ _ _).trans ?_)
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  rw [show mvpolyPolyDef_12 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 X')) (fun ω => -core_arithmetic_iff_lem_206 E ω) =
    mvpolyPolyDef_12 X (fun ω => core_arithmetic_iff_lem_206 X' ω - core_arithmetic_iff_lem_206 E ω) from funext fun ω => by simp only [mvpolyPolyDef_12]; push_cast; ring]
  have convex_measure_exists_lem_240 := hP.one X (fun ω => core_arithmetic_iff_lem_206 X' ω - core_arithmetic_iff_lem_206 (matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 X')) ω) h_step_hyp_17554
    (convex_measure_eq_lem_5114 hi (by tac_step_22)) fun ω => by
    have h₁ : (core_arithmetic_iff_lem_206 (matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 X')) ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast abs_zmod_le_lem_10 _ ω
    refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, zmod_le_lem_2]
      simp [matrixLinearDef_666]
    · rw [Int.cast_sub, abs_le]
      constructor <;> linarith [abs_zmod_le_lem_10 X' ω, zmod_le_lem_82 (matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 X')) ω, zmod_le_lem_82 X' ω]
  have norm_sum_eq_lem_28 := sum_ne_zero_of_abs_lem (by linarith [h.combinatorics_graph_le_lem_480]) hq hS.eqv hS.up
    (convex_measure_prop_of_zmod_lem_138 (V := (fun ω => core_arithmetic_iff_lem_206 X' ω - core_arithmetic_iff_lem_206 (matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 X')) ω)) h_step_hyp_17554 hi (by tac_step_22)).1
    (convex_measure_prop_of_zmod_lem_138 (V := (fun ω => core_arithmetic_iff_lem_206 X' ω - core_arithmetic_iff_lem_206 E ω)) h_step_hyp_17554 hi (by tac_step_22)).1
    ((convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem heq => coeff_ne_zero_of_val_lem (by simp only [mvpolyPolyDef_12, core_arithmetic_iff_lem_206, heq])).trans hat)
  have kw := h.convex_measure_le_lem_1106 h.convex_measure_le_lem_3926.2
  have := dist_triangle (yo X) (yo (mvpolyPolyDef_12 X (fun ω => core_arithmetic_iff_lem_206 X' ω - core_arithmetic_iff_lem_206 (matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 X')) ω)))
    (yo (mvpolyPolyDef_12 X (fun ω => core_arithmetic_iff_lem_206 X' ω - core_arithmetic_iff_lem_206 E ω)))
  rw [dist_comm] at convex_measure_exists_lem_240
  linarith

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
