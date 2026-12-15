module

public import Proofs.ConvexMeasure.ConvexMeasureNs1908SumNeZero

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 (convex_measure_eq_lem_3882)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_le_lem_2856 convex_measure_le_lem_2224)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
open CoreArithmeticNs3666 ConvexMeasureNs506

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {Γ Δ : Type} {n : ℕ}

omit [NeZero p] in
theorem convex_measure_le_lem_834 [Fintype Γ] [AddCommGroup Γ] {x : (towerBound → Γ) → W.M.F} (hx : ConvexMeasureStruct116 x)
    {ϱ : ℝ≥0} (h : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) {y : W.M.F} (hy : ConvexMeasureConeNs2 E y)
    {β γ Q : ℝ} (low : ConvexMeasureNs250 β x E id y) (high : IsConvexMeasureLePred118 β (IsConvexMeasureIffPred24 E y) x)
    (hγ : norm_integral_eq_of_measurable_lem (absDef_564 y) + β ≤ γ) (hQ : norm_integral_eq_of_measurable_lem (x E) ≤ Q) :
    dist y (x E) ≤ √(γ * (4 * Q + γ)) := by
  obtain ⟨eqv, base⟩ := convex_measure_eq_lem_4758 hE hy
  have hb := convex_measure_le_lem_2856 eqv hx high hE
  rw [base] at hb
  have ha := convex_measure_le_lem_2224 hx h hE.1 (f := id) hE hy low
  rw [Function.id_comp, convex_measure_eq_lem_500] at ha
  obtain ⟨E', h_exp_le_hyp_114, i'⟩ := sum_eq_zero_of_submodule_card_lem Γ hE.1
  have hβ : 0 ≤ β := dist_nonneg.trans (low E' h_exp_le_hyp_114 i')
  have hd := abs_le_lem_16 y (x E)
  have h₀ := convex_measure_eq_zero_lem_728 (x E)
  have h₁ := convex_measure_eq_zero_lem_728 (absDef_564 y)
  have sq := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 y) (hb.trans (by linarith : _ ≤ norm_integral_eq_of_measurable_lem (x E) + γ)) 2
  rw [← Real.sqrt_sq dist_nonneg]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : (0 : ℝ) ≤ γ)])

section ConvexMeasureNs544
variable {lam η τ κ ℓ δ π : ℝ} {T : TowerConstants W n lam η} (ok : ConvexMeasureSitesNs2 (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p)
  {j : ℕ} (hj : j < n) {yh : (towerBound → ZMod (p ^ n)) → W.M.F} (mid : CoreArithmeticNs2922 T j δ yh)
  {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {artinGaloisDef_1116 : W.M.F}
  (core_arithmetic_eq_lem_9086 : artinGaloisDef_1116 = IsConvexMeasureLePred26 (convexMeasureDef_858 η lam) fun v => yh (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : norm_integral_eq_of_measurable_lem (absDef_564 artinGaloisDef_1116) ≤ π)
include mid hE
omit [W.IsDense] in
theorem convex_measure_le_lem_3574 (v : ℤ) : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (yh (mvpolyPolyDef_42 E₁ E₂ v)) :=
  (mid.eqv.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE v)).1).mono
    (convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _) v)

include ok hp hj core_arithmetic_eq_lem_9086 hπ
theorem convex_measure_prop_lem_1494 (hτ : 0 ≤ τ) :
    ConvexMeasureNs250 (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) (mvpolyPolyDef_42 E₁ E₂ 6) id
      (absDef_484 (mvpolyPolyDef_42 E₁ E₂ 6) artinGaloisDef_1116) := by
  refine convex_measure_prop_of_zmod_lem_48 ok hp hj (.inr rfl) hE.1 (convex_measure_iff_lem_102.1 hE).2.1 (inj_eq_lem_156 _ _) (convex_measure_eq_lem_7102 _ _)
    (c := fun v => yh (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v))) (fun v => convex_measure_le_lem_3574 mid hE _) (fun v L hL iL => ?_) core_arithmetic_eq_lem_9086 hπ
    (convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _) 6) ((abs_eq_zero_lem_78 fun _ h => h rfl).trans_le hτ)
  have lv := convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 E₁ E₂) (inj_eq_lem_156 E₁ E₂) (convexMeasureDef_106 v)
  exact mid.low L _ (matrix_linear_prop_of_lin_indep_zmod_lem_2 hL (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE (convexMeasureDef_106 v))).1 (convex_measure_eq_lem_5114 iL lv))

theorem convex_measure_prop_lem_1666 :
    IsConvexMeasureLePred118 (3 * δ + 2 * √(20 * lam * ℓ * π)) (IsConvexMeasureIffPred24 (mvpolyPolyDef_42 E₁ E₂ 6) (absDef_484 (mvpolyPolyDef_42 E₁ E₂ 6) artinGaloisDef_1116))
      (T.q j) := by
  have hG := T.convex_measure_le_lem_3974 j hj.le
  have hq := T.prop_fld_360 j hj
  obtain ⟨A, hA, hi⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n) × ZMod (p ^ n)) hE.1
  set A₁ : towerBound → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : towerBound → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂) := hA
  replace hi : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) (mvpoly_poly_eq_lem_28 A₁ A₂) := hi.symm
  obtain ⟨σ, σ₁, σ₂, σA⟩ := convex_measure_eq_lem_5316 hE hi (convex_measure_eq_lem_7102 A₁ A₂) (inj_eq_lem_156 A₁ A₂)
  have lE := convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 E₁ E₂) (inj_eq_lem_156 E₁ E₂)
  have abelianHeightsDef_64 := convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 A₁ A₂) (inj_eq_lem_156 A₁ A₂)
  have submoduleDef_44 := fun s => (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE s)).1
  have core_arithmetic_mem_lem_1174 := fun s => (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA s)).1
  have h_step_hyp_15132 := fun s => matrix_linear_prop_of_lin_indep_zmod_lem_2 (submoduleDef_44 s) (core_arithmetic_mem_lem_1174 s) (convex_measure_eq_lem_5114 (convex_measure_eq_lem_6492 hi (lE s)) (abelianHeightsDef_64 s))
  have h_eq_hyp_8626 := (convex_measure_iff_lem_102.1 hA).2.1
  have h_eq_hyp_8084 := (convex_measure_iff_lem_102.1 hE).2.1
  have h_step_hyp_13762 : ∀ s, convex_measure_eq_lem_1760 σ (mvpolyPolyDef_42 E₁ E₂ s) = fun ω => mvpolyPolyDef_42 E₁ E₂ s ω + mvpolyPolyDef_42 A₁ A₂ s ω := fun s => by
    rw [convex_measure_eq_lem_5410, σ₁, σ₂, convex_measure_eq_of_zmod_lem_22]
  have h_step_hyp_41754 : ∀ s, convex_measure_eq_lem_1760 σ (mvpolyPolyDef_42 A₁ A₂ s) = mvpolyPolyDef_42 A₁ A₂ s := fun s => convex_measure_eq_lem_7710 σA (abelianHeightsDef_64 s)
  have main := convex_measure_prop_of_zmod_lem_248 ok hp hj (.inl rfl) hA hi.symm h_eq_hyp_8084 (inj_eq_lem_156 _ _)
    (c := fun v => yh (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v))) (fun v => convex_measure_le_lem_3574 mid hE _) σ (δ := δ) ?_ (fun v => ?_)
    core_arithmetic_eq_lem_9086 hπ
  rotate_left
  · rw [convex_measure_eq_lem_3814, hG.eqv σ _ h_eq_hyp_8626, hG.eqv σ _ h_eq_hyp_8084, convex_measure_eq_lem_7710 σA (inj_eq_lem_156 _ _), σ₂, convex_measure_eq_lem_5090,
      T.prop_fld_906 j hj.le _ _ (matrix_linear_prop_of_lin_indep_zmod_lem_2 h_eq_hyp_8084 h_eq_hyp_8626 (convex_measure_eq_lem_5114 (convex_measure_eq_lem_6492 hi (inj_eq_lem_156 _ _))
        (inj_eq_lem_156 _ _))), convex_measure_eq_lem_5090]
  · rw [convex_measure_eq_lem_3814, smul_comm σ, (T.convex_measure_eq_lem_4822 j hj).eqv σ _ (core_arithmetic_mem_lem_1174 _), h_step_hyp_41754, mid.eqv σ _ (submoduleDef_44 _), h_step_hyp_13762]
    simpa only [convex_measure_eq_lem_5090] using mid.high _ _ (h_step_hyp_15132 (convexMeasureDef_106 v))
  have h_step_hyp_50060 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) artinGaloisDef_1116 := core_arithmetic_eq_lem_9086 ▸ convex_measure_prop_lem_1080 hp hE.1
    (fun v => convex_measure_eq_lem_178 (convex_measure_le_lem_3574 mid hE _) (convex_measure_eq_lem_7566 ((hG.eqv.polynomial_rings_exists_lem h_eq_hyp_8084).mono (inj_eq_lem_156 _ _)) _)) _
  have matrixMatrixDef_222 : σ • T.q j (mvpolyPolyDef_42 A₁ A₂ 6) = T.q j (mvpolyPolyDef_42 A₁ A₂ 6) := by rw [hq.eqv σ _ (core_arithmetic_mem_lem_1174 6), h_step_hyp_41754]
  have part : convex_measure_eq_lem_1760 σ (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6)) =
      mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (convex_measure_eq_lem_1760 σ (mvpolyPolyDef_42 E₁ E₂ 6)) := funext fun ω => Prod.ext (congrFun (h_step_hyp_41754 6) ω) rfl
  have key : absDef_484 (mvpolyPolyDef_42 E₁ E₂ 6) artinGaloisDef_1116 ⊞₂ T.q j (mvpolyPolyDef_42 A₁ A₂ 6) = absDef_484 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6))
      ((T.q j (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ convexMeasureDef_912 η lam • T.G j A₂) ⊞₂ artinGaloisDef_1116) := by
    rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_4904 (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA 6)).2.2 (zmod_eq_lem_196 hi.symm 6)
      (lE 6) (hq.coreArithmeticDef_824 _ (core_arithmetic_mem_lem_1174 6)) (hq.eqv.polynomial_rings_exists_lem (core_arithmetic_mem_lem_1174 6)) ((hG.coreArithmeticDef_824 _ h_eq_hyp_8626).smul _)
      (convex_measure_eq_lem_7566 (hG.eqv.polynomial_rings_exists_lem h_eq_hyp_8626) _) h_step_hyp_50060]
  obtain ⟨eqv, base⟩ := convex_measure_eq_lem_4758 (submoduleDef_44 6) (convex_measure_le_lem_1530 (mvpolyPolyDef_42 E₁ E₂ 6) artinGaloisDef_1116)
  refine convex_measure_prop_lem_398 eqv hq.eqv (h_step_hyp_15132 6) ?_
  rw [← h_step_hyp_13762, convex_measure_exists_lem_258 (convex_measure_le_lem_1530 _ artinGaloisDef_1116), base, ← matrixMatrixDef_222, ← convex_measure_eq_lem_3814, matrixMatrixDef_222, key]
  refine (convex_measure_le_lem_1268 (part ▸ fun ω ω' e => ?_) (part ▸ fun ω ω' e => ?_) _).trans main
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (by rw [h_step_hyp_13762]; simp only [e₁, e₂])
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [h_step_hyp_13762] at e₂
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (by rw [e₁])))

end ConvexMeasureNs544

variable {s : Sc} {T : TowerConstants W n s.lam s.IsConvexMeasureLePred} {κ ℓ δ : ℝ}
  (ok : ConvexMeasureSitesNs2 (p ^ n) s.lam s.IsConvexMeasureLePred (2 * s.J⁻¹ ^ 4) κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ}
  [NeZero q] [NeZero q'] (B : Box q q') (sz : ConvexMeasureNs2232 s (p ^ n) q q')
  {yh : (towerBound → ZMod (p ^ n)) → W.M.F} (mid : CoreArithmeticNs2922 T j δ yh)
include ok hj mid
omit hp in
theorem convex_measure_le_of_zmod_lem_98 {E₁ E₂ E₁' E₂' : towerBound → ZMod (p ^ n)} {V₁ V₂ : towerBound → ℤ} (h₁ : ConvexMeasureNs1482 s E₁ V₁)
    (h₂ : ConvexMeasureNs1482 s E₂ V₂) (h₁' : ConvexMeasureNs1482 s E₁' V₁) (h₂' : ConvexMeasureNs1482 s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂) (yh E₁' ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂') ≤
      2 * δ + 2 * (s.lam * κ) := by
  have a := ok.coreArithmeticDef_620.sum_ne_zero_of_abs_lem mid.eqv mid.up h₁.1 h₁'.1 (convex_measure_ne_of_zmod_lem_6 h₁ h₁')
  have b := convex_measure_le_of_zmod_lem_56 (T := T) ok hj h₂ h₂'
  rw [ok.convex_measure_eq_lem_5786] at a
  linarith [convex_measure_eq_lem_7224 (yh E₁) (s.idealNormIdealDiscrDef_2 • T.G j E₂) (yh E₁') (s.idealNormIdealDiscrDef_2 • T.G j E₂')]

include sz in
omit hp in
theorem convex_measure_le_of_zmod_lem_92 {E₁ E₂ : towerBound → ZMod (p ^ n)} (h₁ : ConvexMeasureNs1482 s E₁ (core_arithmetic_iff_lem_206 B.X))
    (h₂ : ConvexMeasureNs1482 s E₂ (core_arithmetic_iff_lem_206 B.Y)) :
    ∃ z : W.M.F, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z ∧ ∀ E₁' E₂', ConvexMeasureNs1482 s E₁' (core_arithmetic_iff_lem_206 B.X) → ConvexMeasureNs1482 s E₂' (core_arithmetic_iff_lem_206 B.Y) →
      dist z (yh E₁' ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have loc : Loc (mvpoly_poly_eq_lem_28 B.X B.Y) := (B.deriv_norm_eventually_lem sz.two sz.core_arithmetic_eq_lem_9458).1
  set u := yh E₁ ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂
  refine ⟨absDef_484 (mvpoly_poly_eq_lem_28 B.X B.Y) u, convex_measure_le_lem_1530 _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have sum_ne_zero_of_abs_lem : dist u (absDef_484 (mvpoly_poly_eq_lem_28 B.X B.Y) u) ≤ 2 * δ + 2 * (s.lam * κ) :=
    convex_measure_le_lem_968 _ u fun g hg => by
      rw [convex_measure_eq_lem_3814, smul_comm g, mid.eqv g _ h₁.1, (T.convex_measure_le_lem_3974 j hj.le).eqv g _ h₂.1]
      exact convex_measure_le_of_zmod_lem_98 ok hj mid (convex_measure_prop_of_zmod_lem_8 h₁ loc (by tac_step_22) hg) (convex_measure_prop_of_zmod_lem_8 h₂ loc (by tac_step_22) hg)
        h₁ h₂
  linarith [convex_measure_le_of_zmod_lem_98 ok hj mid h₁ h₂ h₁' h₂', dist_triangle_left (absDef_484 (mvpoly_poly_eq_lem_28 B.X B.Y) u)
    (yh E₁' ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂') u]

include hp sz
theorem convex_measure_le_lem_1906 : ∃ z : W.M.F, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z ∧
    (∀ E₁ E₂, ConvexMeasureNs1482 s E₁ (core_arithmetic_iff_lem_206 B.X) → ConvexMeasureNs1482 s E₂ (core_arithmetic_iff_lem_206 B.Y) →
      dist z (yh E₁ ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → norm_integral_eq_of_measurable_lem (absDef_564 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z)) ≤ π →
      norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ →
      2 * s.lam * √(n + 1) ≤ Q → ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.MatrixLinearNs2568) →
        dist (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z)) (T.q j E) ≤
          3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.deriv_norm_eventually_lem sz.two sz.core_arithmetic_eq_lem_9458
  obtain ⟨h_eq_hyp_2792, h_step_hyp_18576, h_step_hyp_38724⟩ := convex_measure_iff_lem_102.1 (sz.convex_measure_eq_lem_2300 B 6)
  have J₀ := sz.convex_measure_ne_lem_22
  have J₁ := sz.share
  obtain ⟨F₀, h_step_hyp_18280, h_step_hyp_21314⟩ := sz.submoduleDef_50 _ h_eq_hyp_2792
  obtain ⟨F, IsMvpolyPolyMatrixExistsPred80, h_step_hyp_48996, polynomial_rings_eq_lem_4284⟩ := convex_measure_ne_lem_66 (V := matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (zmodDef_102 B 6))) h_step_hyp_38724
    (fun ω ω' e => by simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, e]) h_step_hyp_18280
  obtain ⟨G₀, h_step_hyp_42202, h_step_hyp_16516⟩ := sz.matrix_linear_exists_of_submodule_lem _ h_step_hyp_18576
  obtain ⟨E₂, h_eq_hyp_8084, h_step_hyp_31082, h_step_hyp_59366⟩ := convex_measure_ne_lem_66 (V := matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 B.Y)) h_step_hyp_48996.symm (by tac_step_22) h_step_hyp_42202
  replace polynomial_rings_eq_lem_4284 := polynomial_rings_eq_lem_4284.trans h_step_hyp_21314
  replace h_step_hyp_59366 := h_step_hyp_59366.trans h_step_hyp_16516
  have h_step_hyp_16058 : Indep E₂ (mvpoly_poly_eq_lem_28 F B.MatrixLinearNs2568) := convex_measure_eq_lem_6492 h_step_hyp_31082 (convex_measure_eq_lem_7102 _ _)
  set E₁ := mvpolyPolyDef_42 F E₂ (-6)
  have hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) :=
    convex_measure_eq_lem_7176 (matrix_linear_prop_of_lin_indep_zmod_lem_2 IsMvpolyPolyMatrixExistsPred80 h_eq_hyp_8084 (convex_measure_eq_lem_5114 h_step_hyp_16058 (convex_measure_eq_lem_7102 _ _)).symm) _
  have L₆ : mvpolyPolyDef_42 E₁ E₂ 6 = F := funext fun ω => by simp only [E₁, mvpolyPolyDef_42]; push_cast; ring
  have p₁ : card_abs_prod_le_lem (fun ω => E₁ ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 B.X) ω) ≤ 5 * s.J⁻¹ ^ 5 :=
    (sz.convex_measure_ne_of_zmod_lem_2 B polynomial_rings_eq_lem_4284 h_step_hyp_59366).trans_eq (by ring)
  have h_step_hyp_4578 : ConvexMeasureNs1482 s E₁ (core_arithmetic_iff_lem_206 B.X) := ⟨(convex_measure_iff_lem_102.1 hE).1, by linarith⟩
  have h_step_hyp_5650 : ConvexMeasureNs1482 s E₂ (core_arithmetic_iff_lem_206 B.Y) := ⟨h_eq_hyp_8084, by linarith⟩
  have h_step_hyp_56440 : ∀ v : Fin 3, ConvexMeasureNs1482 s (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) (core_arithmetic_iff_lem_206 (zmodDef_102 B (convexMeasureDef_106 v))) := fun v =>
    ⟨(convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE _)).1, by linarith [sz.convex_measure_ne_of_zmod_lem_22 B p₁ h_step_hyp_59366 (zmod_ne_lem_70 v)]⟩
  obtain ⟨z, abelianHeightsDef_16, sum_ne_zero_of_abs_lem⟩ := convex_measure_le_of_zmod_lem_92 ok hj B sz mid h_step_hyp_4578 h_step_hyp_5650
  refine ⟨z, abelianHeightsDef_16, sum_ne_zero_of_abs_lem, fun π e γ Q he hπ h_step_hyp_60908 hγ hQ E hat => ?_⟩
  set u := IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z
  set artinGaloisDef_1116 := IsConvexMeasureLePred26 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) fun v => yh (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂ with core_arithmetic_eq_lem_9086
  have fl : ∀ v : Fin 3, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (yh (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂) := fun v =>
    convex_measure_eq_lem_178 (convex_measure_le_lem_3574 mid hE _) (convex_measure_eq_lem_7566 (((T.convex_measure_le_lem_3974 j hj.le).eqv.polynomial_rings_exists_lem h_eq_hyp_8084).mono (inj_eq_lem_156 _ _)) _)
  have artin_galois_eq_lem_548 : ∀ v : Fin 3, dist (yh (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂) (B.g (convexMeasureDef_106 v) • z) ≤ e :=
    fun v => by
      have d := (sum_ne_zero_of_abs_lem _ _ (sz.convex_measure_eq_of_zmod_lem_154 B (h_step_hyp_56440 v)) (sz.convex_measure_eq_of_zmod_lem_502 B h_step_hyp_5650 (convexMeasureDef_106 v))).trans he
      rw [← _root_.dist_smul (B.g (convexMeasureDef_106 v)), convex_measure_eq_lem_3814, smul_comm (B.g _), mid.eqv _ _ ((h_step_hyp_56440 v).1.convex_measure_eq_lem_1760 _),
        (T.convex_measure_le_lem_3974 j hj.le).eqv _ _ (h_eq_hyp_8084.convex_measure_eq_lem_1760 _), convex_measure_eq_lem_6624, convex_measure_eq_lem_6624, dist_comm] at d
      exact d
  have close : dist artinGaloisDef_1116 u ≤ 3 * e := (sum_le_lem_1428 hp hE.1 uXY.1 fl (fun v => convex_measure_prop_lem_300 B abelianHeightsDef_16 _) _).trans
    ((Finset.sum_le_sum fun v _ => artin_galois_eq_lem_548 v).trans_eq (by simp))
  have proj := (convex_measure_le_lem_992 (mvpoly_poly_eq_lem_28 F B.MatrixLinearNs2568) artinGaloisDef_1116 u).trans close
  rw [convex_measure_eq_lem_3882 h_step_hyp_16058 (convex_measure_eq_lem_7102 _ _) ((convex_measure_prop_lem_1080 hp hE.1 fl _).mono
      (core_arithmetic_eq_lem_21136 (convex_measure_eq_lem_2946 (inj_eq_lem_156 _ _) (convex_measure_eq_lem_7102 _ _) _) (convex_measure_eq_lem_7102 _ _))),
    convex_measure_eq_lem_3882 (Z := mvpoly_poly_eq_lem_28 F B.MatrixLinearNs2568) (E := B.MatrixLinearNs2568) (u := u) h_step_hyp_48996.symm (inj_eq_lem_156 _ _)
      ((convex_measure_prop_lem_1080 hp uXY.1 (fun v => convex_measure_prop_lem_300 B abelianHeightsDef_16 _) _).mono (convex_measure_eq_lem_3412 B 6))] at proj
  have h_surj_hyp_72 : norm_integral_eq_of_measurable_lem (absDef_564 artinGaloisDef_1116) ≤ π + 3 * e := (convex_measure_le_lem_900 _ _).trans (add_le_add hπ close)
  have low := convex_measure_prop_lem_1494 ok hp hj mid hE core_arithmetic_eq_lem_9086 h_surj_hyp_72 (by positivity)
  have high := convex_measure_prop_lem_1666 ok hp hj mid hE core_arithmetic_eq_lem_9086 h_surj_hyp_72
  rw [L₆] at low high
  have sumDef_256 : 0 ≤ 2 * s.lam * κ := mul_nonneg (mul_nonneg zero_le_two ok.log_le_lem_232) ok.convex_measure_le_lem_2960
  have main := convex_measure_le_lem_834 (γ := γ) (Q := Q) (T.prop_fld_360 j hj) (T.core_arithmetic_eq_lem_5852 j hj) IsMvpolyPolyMatrixExistsPred80 (convex_measure_le_lem_1530 F artinGaloisDef_1116)
    low (fun X X' h => (high X X' h).trans (le_add_of_nonneg_right sumDef_256))
    (by linarith [convex_measure_le_lem_900 (absDef_484 F artinGaloisDef_1116) (absDef_484 B.MatrixLinearNs2568 u)]) ((T.prop_fld_494 j hj F IsMvpolyPolyMatrixExistsPred80).trans hQ)
  have last := (ok.coreArithmeticDef_620.convex_measure_le_lem_3234 (T.prop_fld_360 j hj).eqv (T.core_arithmetic_eq_lem_5852 j hj) IsMvpolyPolyMatrixExistsPred80 hat.1
    (convex_measure_ne_of_zmod_lem_6 ⟨IsMvpolyPolyMatrixExistsPred80, polynomial_rings_eq_lem_4284.trans (by linarith)⟩ hat)).trans
      (mul_le_mul_of_nonneg_right ok.sum_le_lem_802 ok.convex_measure_le_lem_2960)
  linarith [dist_triangle4 (absDef_484 B.MatrixLinearNs2568 u) (absDef_484 F artinGaloisDef_1116) (T.q j F) (T.q j E),
    dist_comm (absDef_484 F artinGaloisDef_1116) (absDef_484 B.MatrixLinearNs2568 u)]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
