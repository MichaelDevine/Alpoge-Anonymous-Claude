module

public import Proofs.ConvexMeasure.MatrixLinearNs370SumNeZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
open CoreArithmeticNs3666 ConvexMeasureNs506

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {Γ Δ : Type} {n : ℕ}

omit [NeZero p] in
theorem convex_measure_le_lem_834 [Fintype Γ] [AddCommGroup Γ] {x : (towerBound → Γ) → W.M.F} (hx : ConvexMeasureStruct116 x) {ϱ : ℝ≥0}
    (h : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) {y : W.M.F} (hy : ConvexMeasureConeNs2 E y) {β γ Q : ℝ}
    (low : ConvexMeasureNs250 β x E id y) (high : IsConvexMeasureLePred118 β (IsConvexMeasureIffPred24 E y) x) (hγ : norm_integral_eq_of_measurable_lem (absDef_564 y) + β ≤ γ) (hQ : norm_integral_eq_of_measurable_lem (x E) ≤ Q) :
    dist y (x E) ≤ √(γ * (4 * Q + γ)) := by
  obtain ⟨eqv, base⟩ := convex_measure_eq_lem_4758 hE hy
  have polynomial_rings_le_lem_1078 : norm_integral_eq_of_measurable_lem (x E) ^ 2 - β * norm_integral_eq_of_measurable_lem (x E) ≤ tensorLiouvilleDef_126 (x E) y := convex_measure_le_lem_2224 hx h hE.1 (f := id) hE hy low
  have core_arithmetic_le_lem_1400 := convex_measure_le_lem_2856 eqv hx high hE
  rw [base] at core_arithmetic_le_lem_1400
  obtain ⟨E', h_exp_le_hyp_114, i'⟩ := sum_eq_zero_of_submodule_card_lem Γ hE.1
  have h_ne_zero_hyp_1158 : 0 ≤ β := dist_nonneg.trans (low E' h_exp_le_hyp_114 i')
  have p0 := convex_measure_eq_zero_lem_728 (absDef_564 y)
  have x0 := convex_measure_eq_zero_lem_728 (x E)
  have sq : norm_integral_eq_of_measurable_lem y ^ 2 ≤ (norm_integral_eq_of_measurable_lem (x E) + γ) ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 y) (by linarith) 2
  refine Real.le_sqrt_of_sq_le ?_
  rw [abs_le_lem_16, convex_measure_eq_lem_500]
  nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : 0 ≤ γ), mul_le_mul_of_nonneg_right (by linarith : β ≤ γ) x0]

section ConvexMeasureNs544
variable {lam η τ κ ℓ δ π : ℝ} {T : TowerConstants W n lam η} (ok : ConvexMeasureSitesNs2 (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
  {yh : (towerBound → ZMod (p ^ n)) → W.M.F} (mid : CoreArithmeticNs2922 T j δ yh) {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
  {artinGaloisDef_1116 : W.M.F} (core_arithmetic_eq_lem_9086 : artinGaloisDef_1116 = IsConvexMeasureLePred26 (convexMeasureDef_858 η lam) fun v => yh (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : norm_integral_eq_of_measurable_lem (absDef_564 artinGaloisDef_1116) ≤ π)
include mid hE
omit [W.IsDense] in
theorem convex_measure_le_lem_3574 (v : ℤ) : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (yh (mvpolyPolyDef_42 E₁ E₂ v)) :=
  (mid.eqv.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE v)).1).mono (convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _) v)
include ok hp hj core_arithmetic_eq_lem_9086 hπ
theorem convex_measure_prop_lem_1494 (hτ : 0 ≤ τ) :
    ConvexMeasureNs250 (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) (mvpolyPolyDef_42 E₁ E₂ 6) id (absDef_484 (mvpolyPolyDef_42 E₁ E₂ 6) artinGaloisDef_1116) :=
  convex_measure_prop_of_zmod_lem_48 ok hp hj (.inr rfl) hE.1 (convex_measure_iff_lem_102.1 hE).2.1 (inj_eq_lem_156 _ _) (convex_measure_eq_lem_7102 _ _)
    (fun v => convex_measure_le_lem_3574 mid hE (convexMeasureDef_106 v)) (fun _ _ hL iL => mid.low _ _ (matrix_linear_prop_of_lin_indep_zmod_lem_2 hL (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE _)).1
      (convex_measure_eq_lem_5114 iL (convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _) _)))) core_arithmetic_eq_lem_9086 hπ
    (convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _) 6) ((abs_eq_zero_lem_78 fun _ h => h rfl).trans_le hτ)
theorem convex_measure_prop_lem_1666 :
    IsConvexMeasureLePred118 (3 * δ + 2 * √(20 * lam * ℓ * π)) (IsConvexMeasureIffPred24 (mvpolyPolyDef_42 E₁ E₂ 6) (absDef_484 (mvpolyPolyDef_42 E₁ E₂ 6) artinGaloisDef_1116)) (T.q j) := by
  have hG := T.convex_measure_le_lem_3974 j hj.le
  have hq := T.prop_fld_360 j hj
  obtain ⟨A, hA, hi⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n) × ZMod (p ^ n)) hE.1
  set A₁ : towerBound → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : towerBound → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂) := hA
  replace hi : Indep (mvpoly_poly_eq_lem_28 A₁ A₂) (mvpoly_poly_eq_lem_28 E₁ E₂) := hi
  obtain ⟨σ, σ₁, σ₂, σA⟩ := convex_measure_eq_lem_5316 hE hi.symm (convex_measure_eq_lem_7102 A₁ A₂) (inj_eq_lem_156 A₁ A₂)
  have h_eq_hyp_8626 := (convex_measure_iff_lem_102.1 hA).2.1
  have h_eq_hyp_8084 := (convex_measure_iff_lem_102.1 hE).2.1
  have fL : ∀ s, IsConvexMeasureEqPred184 (mvpolyPolyDef_42 A₁ A₂ s) (mvpoly_poly_eq_lem_28 A₁ A₂) := convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _)
  have fL' : ∀ s, IsConvexMeasureEqPred184 (mvpolyPolyDef_42 E₁ E₂ s) (mvpoly_poly_eq_lem_28 E₁ E₂) := convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _)
  have h_step_hyp_62058 : ∀ s, MatrixLinearNs1134 (mvpolyPolyDef_42 A₁ A₂ s) := fun s => (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA s)).1
  have h_step_hyp_4218 : ∀ s, MatrixLinearNs1134 (mvpolyPolyDef_42 E₁ E₂ s) := fun s => (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE s)).1
  have h_step_hyp_37756 : ∀ s, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 E₁ E₂ s) (mvpolyPolyDef_42 A₁ A₂ s)) := fun s =>
    matrix_linear_prop_of_lin_indep_zmod_lem_2 (h_step_hyp_4218 s) (h_step_hyp_62058 s) (hi.symm.mono (fL' s) (fL s))
  have h_step_hyp_41754 : ∀ s, convex_measure_eq_lem_1760 σ (mvpolyPolyDef_42 A₁ A₂ s) = mvpolyPolyDef_42 A₁ A₂ s := fun s => convex_measure_eq_lem_7710 σA (fL s)
  have h_step_hyp_32758 : ∀ s, convex_measure_eq_lem_1760 σ (mvpolyPolyDef_42 E₁ E₂ s) = fun ω => mvpolyPolyDef_42 E₁ E₂ s ω + mvpolyPolyDef_42 A₁ A₂ s ω := fun s => by
    rw [convex_measure_eq_lem_5410, σ₁, σ₂, convex_measure_eq_of_zmod_lem_22]
  have h_step_hyp_50060 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) artinGaloisDef_1116 := core_arithmetic_eq_lem_9086 ▸ convex_measure_prop_lem_1080 hp hE.1
    (fun v => convex_measure_eq_lem_178 (convex_measure_le_lem_3574 mid hE _) (convex_measure_eq_lem_7566 ((hG.eqv.polynomial_rings_exists_lem h_eq_hyp_8084).mono (inj_eq_lem_156 _ _)) _)) _
  have main := convex_measure_prop_of_zmod_lem_248 ok hp hj (.inl rfl) hA hi h_eq_hyp_8084 (inj_eq_lem_156 _ _) (fun v => convex_measure_le_lem_3574 mid hE (convexMeasureDef_106 v)) σ (δ := δ)
    ?_ (fun v => ?_) core_arithmetic_eq_lem_9086 hπ
  rotate_left
  · rw [convex_measure_eq_lem_3814, hG.eqv σ _ h_eq_hyp_8626, hG.eqv σ _ h_eq_hyp_8084, σ₂, convex_measure_eq_lem_7710 σA (inj_eq_lem_156 _ _), convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 (T.G j A₂)]
    exact T.prop_fld_906 j hj.le _ _ (matrix_linear_prop_of_lin_indep_zmod_lem_2 h_eq_hyp_8084 h_eq_hyp_8626 (hi.symm.mono (inj_eq_lem_156 _ _) (inj_eq_lem_156 _ _)))
  · rw [convex_measure_eq_lem_3814, smul_comm σ, (T.convex_measure_eq_lem_4822 j hj).eqv σ _ (h_step_hyp_62058 _), h_step_hyp_41754, mid.eqv σ _ (h_step_hyp_4218 _), h_step_hyp_32758, convex_measure_eq_lem_5090,
      convex_measure_eq_lem_5090 (_ • T.f j _)]
    exact mid.high _ _ (h_step_hyp_37756 _)
  have part : convex_measure_eq_lem_1760 σ (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6)) = mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) fun ω => mvpolyPolyDef_42 E₁ E₂ 6 ω + mvpolyPolyDef_42 A₁ A₂ 6 ω :=
    funext fun ω => Prod.ext (congrFun (h_step_hyp_41754 6) ω) (congrFun (h_step_hyp_32758 6) ω)
  have proj := (convex_measure_le_lem_1268 (g := σ) (Z := mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6)) (part ▸ by tac_step_22) (part ▸ fun ω ω' e =>
    Prod.ext (Prod.mk.inj e).1 (add_right_cancel ((Prod.mk.inj e).2.trans (by rw [(Prod.mk.inj e).1])))) _).trans main
  rw [convex_measure_eq_lem_4904 (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA 6)).2.2 (zmod_eq_lem_196 hi 6) (fL' 6) (hq.coreArithmeticDef_824 _ (h_step_hyp_62058 6)) (hq.eqv.polynomial_rings_exists_lem (h_step_hyp_62058 6))
    ((hG.coreArithmeticDef_824 _ h_eq_hyp_8626).smul _) (convex_measure_eq_lem_7566 (hG.eqv.polynomial_rings_exists_lem h_eq_hyp_8626) _) h_step_hyp_50060, convex_measure_eq_lem_3814, hq.eqv σ _ (h_step_hyp_62058 6), h_step_hyp_41754] at proj
  obtain ⟨eqv, base⟩ := convex_measure_eq_lem_4758 (h_step_hyp_4218 6) (convex_measure_le_lem_1530 (mvpolyPolyDef_42 E₁ E₂ 6) artinGaloisDef_1116)
  refine convex_measure_prop_lem_398 eqv hq.eqv (h_step_hyp_37756 6) ?_
  rwa [← h_step_hyp_32758, convex_measure_exists_lem_258 (convex_measure_le_lem_1530 _ artinGaloisDef_1116), base, convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 _ (T.q j _)]
end ConvexMeasureNs544

variable {s : Sc} {T : TowerConstants W n s.lam s.IsConvexMeasureLePred} {κ ℓ δ : ℝ} (ok : ConvexMeasureSitesNs2 (p ^ n) s.lam s.IsConvexMeasureLePred (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : ConvexMeasureNs2232 s (p ^ n) q q')
  {yh : (towerBound → ZMod (p ^ n)) → W.M.F} (mid : CoreArithmeticNs2922 T j δ yh)
include ok hj mid
omit hp in
theorem convex_measure_le_of_zmod_lem_98 {E₁ E₂ E₁' E₂' : towerBound → ZMod (p ^ n)} {V₁ V₂ : towerBound → ℤ} (h₁ : ConvexMeasureNs1482 s E₁ V₁) (h₂ : ConvexMeasureNs1482 s E₂ V₂)
    (h₁' : ConvexMeasureNs1482 s E₁' V₁) (h₂' : ConvexMeasureNs1482 s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂) (yh E₁' ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂') ≤ 2 * δ + 2 * (s.lam * κ) := by
  have := ok.coreArithmeticDef_620.sum_ne_zero_of_abs_lem mid.eqv mid.up h₁.1 h₁'.1 (convex_measure_ne_of_zmod_lem_6 h₁ h₁')
  rw [ok.convex_measure_eq_lem_5786] at this
  linarith [convex_measure_eq_lem_7224 (yh E₁) (s.idealNormIdealDiscrDef_2 • T.G j E₂) (yh E₁') (s.idealNormIdealDiscrDef_2 • T.G j E₂'), convex_measure_le_of_zmod_lem_56 (T := T) ok hj h₂ h₂']

include sz in
omit hp in
theorem convex_measure_le_of_zmod_lem_92 {E₁ E₂ : towerBound → ZMod (p ^ n)} (h₁ : ConvexMeasureNs1482 s E₁ (core_arithmetic_iff_lem_206 B.X)) (h₂ : ConvexMeasureNs1482 s E₂ (core_arithmetic_iff_lem_206 B.Y)) :
    ∃ z : W.M.F, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z ∧ ∀ E₁' E₂', ConvexMeasureNs1482 s E₁' (core_arithmetic_iff_lem_206 B.X) → ConvexMeasureNs1482 s E₂' (core_arithmetic_iff_lem_206 B.Y) →
      dist z (yh E₁' ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have h_eq_hyp_2068 := (B.deriv_norm_eventually_lem sz.two sz.core_arithmetic_eq_lem_9458).1
  refine ⟨absDef_484 (mvpoly_poly_eq_lem_28 B.X B.Y) (yh E₁ ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂), convex_measure_le_lem_1530 _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have sum_ne_zero_of_abs_lem := convex_measure_le_lem_968 (mvpoly_poly_eq_lem_28 B.X B.Y) (yh E₁ ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂) (δ := 2 * δ + 2 * (s.lam * κ)) fun g hg => by
    rw [convex_measure_eq_lem_3814, mid.eqv g _ h₁.1, smul_comm g, (T.convex_measure_le_lem_3974 j hj.le).eqv g _ h₂.1]
    exact convex_measure_le_of_zmod_lem_98 ok hj mid (convex_measure_prop_of_zmod_lem_8 h₁ h_eq_hyp_2068 (by tac_step_22) hg) (convex_measure_prop_of_zmod_lem_8 h₂ h_eq_hyp_2068 (by tac_step_22) hg) h₁ h₂
  exact (dist_triangle_left _ _ _).trans ((add_le_add sum_ne_zero_of_abs_lem (convex_measure_le_of_zmod_lem_98 ok hj mid h₁ h₂ h₁' h₂')).trans_eq (by ring))

include hp sz
theorem convex_measure_le_lem_1906 : ∃ z : W.M.F, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z ∧
    (∀ E₁ E₂, ConvexMeasureNs1482 s E₁ (core_arithmetic_iff_lem_206 B.X) → ConvexMeasureNs1482 s E₂ (core_arithmetic_iff_lem_206 B.Y) →
      dist z (yh E₁ ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → norm_integral_eq_of_measurable_lem (absDef_564 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z)) ≤ π →
      norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ → 2 * s.lam * √(n + 1) ≤ Q →
      ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.MatrixLinearNs2568) →
        dist (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z)) (T.q j E) ≤ 3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.deriv_norm_eventually_lem sz.two sz.core_arithmetic_eq_lem_9458
  obtain ⟨h_eq_hyp_3028, h_step_hyp_18576, core_arithmetic_le_lem_5848⟩ := convex_measure_iff_lem_102.1 (sz.convex_measure_eq_lem_2300 B 6)
  have sh := sz.share
  have matrix_linear_eq_lem_3930 := sz.convex_measure_ne_lem_22
  obtain ⟨h_step_hyp_51078, h_step_hyp_16800, h_step_hyp_54800⟩ := sz.submoduleDef_50 _ h_eq_hyp_3028
  obtain ⟨artinGaloisDef_162, us, is, mvpolyPolyIdealDef_138⟩ := convex_measure_ne_lem_66 (V := matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (zmodDef_102 B 6))) core_arithmetic_le_lem_5848 (fun _ _ e => by rw [matrixLinearDef_666, matrixLinearDef_666, core_arithmetic_iff_lem_206, core_arithmetic_iff_lem_206, e]) h_step_hyp_16800
  obtain ⟨E₀, u₀, p₀⟩ := sz.matrix_linear_exists_of_submodule_lem _ h_step_hyp_18576
  obtain ⟨E₂, tensorLiouvilleDef_56, i₂, p₂⟩ := convex_measure_ne_lem_66 (V := matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 B.Y)) is.symm (by tac_step_22) u₀
  replace mvpolyPolyIdealDef_138 := mvpolyPolyIdealDef_138.trans h_step_hyp_54800
  replace p₂ := p₂.trans p₀
  have h_step_hyp_31082 : Indep E₂ (mvpoly_poly_eq_lem_28 artinGaloisDef_162 (zmodDef_102 B 6)) := convex_measure_eq_lem_6492 i₂ (convex_measure_eq_lem_7102 _ _)
  set E₁ := mvpolyPolyDef_42 artinGaloisDef_162 E₂ (-6)
  have hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) := convex_measure_eq_lem_7176 (matrix_linear_prop_of_lin_indep_zmod_lem_2 us tensorLiouvilleDef_56 (convex_measure_eq_lem_5114 h_step_hyp_31082 (convex_measure_eq_lem_7102 _ _)).symm) _
  have complex_analytic_ne_zero_lem_6 : mvpolyPolyDef_42 E₁ E₂ 6 = artinGaloisDef_162 := funext fun ω => by simp [E₁, mvpolyPolyDef_42]
  have p₁ := sz.convex_measure_ne_of_zmod_lem_2 B mvpolyPolyIdealDef_138 p₂
  have h_step_hyp_5650 : ConvexMeasureNs1482 s E₂ (core_arithmetic_iff_lem_206 B.Y) := ⟨tensorLiouvilleDef_56, by linarith⟩
  have h_step_hyp_46458 : ∀ v : Fin 3, ConvexMeasureNs1482 s (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) (core_arithmetic_iff_lem_206 (zmodDef_102 B (convexMeasureDef_106 v))) := fun v =>
    ⟨(convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE _)).1, by linarith [sz.convex_measure_ne_of_zmod_lem_22 B p₁ p₂ (zmod_ne_lem_70 v)]⟩
  obtain ⟨z, abelianHeightsDef_16, sum_ne_zero_of_abs_lem⟩ := convex_measure_le_of_zmod_lem_92 ok hj B sz mid ⟨(convex_measure_iff_lem_102.1 hE).1, by linarith⟩ h_step_hyp_5650
  refine ⟨z, abelianHeightsDef_16, sum_ne_zero_of_abs_lem, fun π e γ Q he hπ hπ' hγ hQ E hat => ?_⟩
  set u := IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z
  have matrixLinearDef_580 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) u := convex_measure_prop_lem_1080 hp uXY.1 (fun v => convex_measure_prop_lem_300 B abelianHeightsDef_16 _) _
  set artinGaloisDef_1116 := IsConvexMeasureLePred26 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) fun v => yh (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂ with core_arithmetic_eq_lem_9086
  have polynomial_rings_eq_lem_7266 : ∀ v : Fin 3, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (yh (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂) := fun v =>
    convex_measure_eq_lem_178 (convex_measure_le_lem_3574 mid hE _) (convex_measure_eq_lem_7566 (((T.convex_measure_le_lem_3974 j hj.le).eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56).mono (inj_eq_lem_156 _ _)) _)
  have close : dist artinGaloisDef_1116 u ≤ 3 * e := by
    refine (sum_le_lem_1428 hp hE.1 uXY.1 polynomial_rings_eq_lem_7266 (fun v => convex_measure_prop_lem_300 B abelianHeightsDef_16 _) _).trans
      ((Finset.sum_le_card_nsmul _ _ e fun v _ => ?_).trans_eq (by simp))
    have := (sum_ne_zero_of_abs_lem _ _ (sz.convex_measure_eq_of_zmod_lem_154 B (h_step_hyp_46458 v)) (sz.convex_measure_eq_of_zmod_lem_502 B h_step_hyp_5650 (convexMeasureDef_106 v))).trans he
    rwa [← _root_.dist_smul (B.g (convexMeasureDef_106 v)), convex_measure_eq_lem_3814, smul_comm (B.g _), mid.eqv _ _ ((h_step_hyp_46458 v).1.convex_measure_eq_lem_1760 _),
      (T.convex_measure_le_lem_3974 j hj.le).eqv _ _ (tensorLiouvilleDef_56.convex_measure_eq_lem_1760 _), convex_measure_eq_lem_6624, convex_measure_eq_lem_6624, dist_comm] at this
  have close' : dist (absDef_484 artinGaloisDef_162 artinGaloisDef_1116) (absDef_484 (zmodDef_102 B 6) u) ≤ 3 * e := by
    rw [← convex_measure_eq_lem_3882 h_step_hyp_31082 (convex_measure_eq_lem_7102 _ _) ((convex_measure_prop_lem_1080 hp hE.1 polynomial_rings_eq_lem_7266 _).mono
        (core_arithmetic_eq_lem_21136 (convex_measure_eq_lem_2946 (inj_eq_lem_156 _ _) (convex_measure_eq_lem_7102 _ _) _) (convex_measure_eq_lem_7102 _ _))),
      ← convex_measure_eq_lem_3882 is.symm (inj_eq_lem_156 _ _) (matrixLinearDef_580.mono (convex_measure_eq_lem_3412 B 6))]
    exact (convex_measure_le_lem_992 _ _ _).trans close
  have h_surj_hyp_72 := (convex_measure_le_lem_900 _ _).trans (add_le_add hπ close)
  have low := convex_measure_prop_lem_1494 ok hp hj mid hE core_arithmetic_eq_lem_9086 h_surj_hyp_72 (by positivity)
  have high := convex_measure_prop_lem_1666 ok hp hj mid hE core_arithmetic_eq_lem_9086 h_surj_hyp_72
  rw [complex_analytic_ne_zero_lem_6] at low high
  have sumDef_256 : 0 ≤ 2 * s.lam * κ := by have := ok.log_le_lem_232; have := ok.convex_measure_le_lem_2960; positivity
  have main := convex_measure_le_lem_834 (T.prop_fld_360 j hj) (T.core_arithmetic_eq_lem_5852 j hj) us (convex_measure_le_lem_1530 artinGaloisDef_162 artinGaloisDef_1116) low
    (fun E E' h => (high E E' h).trans (le_add_of_nonneg_right sumDef_256))
    ((add_le_add_left ((convex_measure_le_lem_900 _ _).trans (add_le_add hπ' close')) _).trans hγ) ((T.prop_fld_494 j hj _ us).trans hQ)
  have last := (ok.coreArithmeticDef_620.convex_measure_le_lem_3234 (T.prop_fld_360 j hj).eqv (T.core_arithmetic_eq_lem_5852 j hj) us hat.1
    (convex_measure_ne_of_zmod_lem_6 ⟨us, mvpolyPolyIdealDef_138.trans (by linarith)⟩ hat)).trans (mul_le_mul_of_nonneg_right ok.sum_le_lem_802 ok.convex_measure_le_lem_2960)
  exact (dist_triangle4 _ _ _ _).trans (add_le_add_three (dist_comm (absDef_484 artinGaloisDef_162 artinGaloisDef_1116) _ ▸ close') main last)

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
