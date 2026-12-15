module

public import Proofs.ConvexMeasure.MatrixLinearNs370MatrixLinearLe
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure14
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 ConvexMeasureNs506

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Γ Δ : Type}

namespace ConvexMeasureNs1908
section IsPrimeZmodLtPred8
variable {m : ℕ} [NeZero m] {E₁ E₂ : towerBound → ZMod m}
omit [NeZero m] in
theorem convex_measure_eq_lem_2946 {Z : towerBound → Δ} (h₁ : IsConvexMeasureEqPred184 E₁ Z) (h₂ : IsConvexMeasureEqPred184 E₂ Z) (s : ℤ) : IsConvexMeasureEqPred184 (mvpolyPolyDef_42 E₁ E₂ s) Z :=
  fun ω ω' e => by rw [mvpolyPolyDef_42, mvpolyPolyDef_42, h₁ ω ω' e, h₂ ω ω' e]
theorem convex_measure_eq_lem_7176 (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : ℤ) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 E₁ E₂ s) E₂) := by
  obtain ⟨u₁, tensorLiouvilleDef_56, i⟩ := convex_measure_iff_lem_102.1 h
  obtain ⟨u, i'⟩ := shift (f := fun ω => (s : ZMod m) * E₂ ω) u₁ i fun _ _ e => congrArg _ e
  exact matrix_linear_prop_of_lin_indep_zmod_lem_2 u tensorLiouvilleDef_56 i'
omit [NeZero m] in
theorem zmod_eq_lem_196 {Z : towerBound → Δ} (h : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z) (s : ℤ) : Indep (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 E₁ E₂ s) E₂) Z :=
  convex_measure_eq_lem_6492 h (core_arithmetic_eq_lem_21136 (convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _) s) (inj_eq_lem_156 _ _))
omit [NeZero m] in
theorem convex_measure_eq_of_zmod_lem_22 (V₁ V₂ : towerBound → ZMod m) (s : ℤ) : mvpolyPolyDef_42 (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s =
    fun ω => mvpolyPolyDef_42 E₁ E₂ s ω + mvpolyPolyDef_42 V₁ V₂ s ω := funext fun ω => by simp only [mvpolyPolyDef_42]; ring
omit [NeZero m] in
theorem convex_measure_eq_lem_5410 (g : convexMeasureDef_312) (s : ℤ) : convex_measure_eq_lem_1760 g (mvpolyPolyDef_42 E₁ E₂ s) = mvpolyPolyDef_42 (convex_measure_eq_lem_1760 g E₁) (convex_measure_eq_lem_1760 g E₂) s := rfl
end IsPrimeZmodLtPred8

abbrev IsConvexMeasureLePred26 (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F := core_arithmetic_prop_lem_2 W θ (IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) y 6)
variable [W.IsDense] (hp : 7 ≤ p)
include hp
theorem convex_measure_prop_lem_1080 {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, ConvexMeasureConeNs2 Z (y v)) (θ : ℝ≥0) :
    ConvexMeasureConeNs2 Z (IsConvexMeasureLePred26 θ y) := convex_measure_le_lem_1146 IsConvexMeasureExistsPred82 (convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) hy 6) θ
theorem convex_measure_eq_lem_4742 {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, ConvexMeasureConeNs2 Z (y v)) (θ : ℝ≥0) (g : convexMeasureDef_312) :
    g • IsConvexMeasureLePred26 θ y = IsConvexMeasureLePred26 θ fun v => g • y v := by
  rw [convex_measure_eq_lem_7094 g ((convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) hy 6).convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82), convex_measure_eq_of_inj_zmod_lem_10 (inj_zmod_mem_lem hp)]
theorem sum_le_lem_1428 {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F}
    (hy : ∀ v, ConvexMeasureConeNs2 Z (y v)) (hy' : ∀ v, ConvexMeasureConeNs2 Z' (y' v)) (θ : ℝ≥0) :
    dist (IsConvexMeasureLePred26 θ y) (IsConvexMeasureLePred26 θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (convex_measure_le_lem_2350 ((convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) hy 6).convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82) ((convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) hy' 6).convex_measure_eq_lem_7594 hZ') θ).trans
    (sum_le_lem_792 p (inj_zmod_mem_lem hp) y y' 6)
theorem sum_le_lem_574 {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, ConvexMeasureConeNs2 Z (y v)) (θ : ℝ≥0) (g : convexMeasureDef_312) :
    dist (g • IsConvexMeasureLePred26 θ y) (IsConvexMeasureLePred26 θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [convex_measure_eq_lem_4742 hp IsConvexMeasureExistsPred82 hy]
  exact sum_le_lem_1428 hp (IsConvexMeasureExistsPred82.convex_measure_eq_lem_1760 g) IsConvexMeasureExistsPred82 (fun v => (hy v).smul g) hy θ

omit hp [W.IsDense] in
theorem convex_measure_prop_of_zmod_lem_310 [NeZero p] {n : ℕ} {lam η : ℝ} {T : TowerConstants W n lam η} {j : ℕ} (hj : j < n)
    {r : (towerBound → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) : ConvexMeasureStruct116 r ∧ Le r (IsMvpolyPolyIdealEqZeroPred12 W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.convex_measure_eq_lem_4822 j hj, T.val_le_lem_24 j hj⟩, ⟨T.convex_measure_le_lem_3974 _ hj, T.convex_measure_prop_lem_922 _ hj⟩]
end ConvexMeasureNs1908
open ConvexMeasureNs1908

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstants W n lam η}
theorem convex_measure_prop_of_zmod_lem_244 (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (towerBound → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {Z : towerBound → Δ} (hi : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, ConvexMeasureConeNs2 Z (y v)) (σ : convexMeasureDef_312) {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ lam.toNNReal • T.G j E₂
    let artinGaloisDef_1116 := core_arithmetic_prop_lem_2 W (convexMeasureDef_858 η lam) (IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) y 6)
    let Φ := T.q j (mvpolyPolyDef_42 E₁ E₂ 6) ⊞₂ convexMeasureDef_912 η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ artinGaloisDef_1116)) (Φ ⊞₂ artinGaloisDef_1116) ≤
      δ + 2 * √(2 * (∑ v, norm_integral_eq_of_measurable_lem (x v) + convexMeasureDef_858 η lam * √(H (mvpoly_poly_eq_lem_28 E₁ E₂))) * norm_integral_eq_of_measurable_lem (absDef_564 artinGaloisDef_1116)) := by
  intro x artinGaloisDef_1116 Φ hδ
  obtain ⟨nu, artin_galois_iff_lem_482, add⟩ := T.core_arithmetic_prop_lem_3838 j hj r hr E₁ E₂ hE
  have h_eq_hyp_8084 := (convex_measure_iff_lem_102.1 hE).2.1
  have mvpolyPolyAbsDef_50 : ConvexMeasureConeNs2 E₂ (T.G j E₂) := (T.convex_measure_le_lem_3974 j hj.le).eqv.polynomial_rings_exists_lem h_eq_hyp_8084
  have fx : ∀ v, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (x v) := fun v => convex_measure_eq_lem_178
    (convex_measure_eq_lem_7566 (((convex_measure_prop_of_zmod_lem_310 hj hr).1.eqv.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE _)).1).mono
      (convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _) _)) _) (convex_measure_eq_lem_7566 (mvpolyPolyAbsDef_50.mono (inj_eq_lem_156 _ _)) _)
  obtain ⟨h_step_hyp_62058, -, iL⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE 6)
  have artinGaloisDef_908 : ConvexMeasureConeNs14 Φ := (convex_measure_eq_lem_350 iL ((T.prop_fld_360 j hj).coreArithmeticDef_824 _ h_step_hyp_62058) ((T.prop_fld_360 j hj).eqv.polynomial_rings_exists_lem h_step_hyp_62058) (convex_measure_eq_lem_7566 mvpolyPolyAbsDef_50 _)).2
    (((T.convex_measure_le_lem_3974 j hj.le).coreArithmeticDef_824 _ h_eq_hyp_8084).smul _)
  have move := (sum_le_lem_574 hp (hE.1.mvpoly_poly_eq_lem_28 hi.2.1) (y := fun v => x v ⊞₂ y v)
    (fun v => convex_measure_eq_lem_178 ((fx v).mono (convex_measure_eq_lem_7102 _ _)) ((hy v).mono (inj_eq_lem_156 _ _))) (convexMeasureDef_858 η lam) σ).trans hδ
  have sum_ne_zero_of_abs_lem := convex_measure_le_lem_2700 hE hi (convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) fx 6) (convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) hy 6) (convexMeasureDef_858 η lam) nu (artin_galois_iff_lem_482 ▸ artinGaloisDef_908)
  rw [← add Z y hi hy, artin_galois_iff_lem_482] at sum_ne_zero_of_abs_lem
  set w := IsConvexMeasureLePred26 (convexMeasureDef_858 η lam) fun v => x v ⊞₂ y v
  have mvpoly_poly_val_iff_lem_2 : dist w (Φ ⊞₂ artinGaloisDef_1116) ≤ √(2 * (∑ v, norm_integral_eq_of_measurable_lem (x v) + convexMeasureDef_858 η lam * √(H (mvpoly_poly_eq_lem_28 E₁ E₂))) * norm_integral_eq_of_measurable_lem (absDef_564 artinGaloisDef_1116)) := by
    refine Real.le_sqrt_of_sq_le (sum_ne_zero_of_abs_lem.trans ?_)
    gcongr
    exacts [convex_measure_eq_zero_lem_728 _, sum_le_lem_174 p (inj_zmod_mem_lem hp) x 6]
  have det_eq_lem_342 := dist_triangle4 (σ • (Φ ⊞₂ artinGaloisDef_1116)) (σ • w) w (Φ ⊞₂ artinGaloisDef_1116)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ artinGaloisDef_1116) w] at det_eq_lem_342
  linarith

namespace ConvexMeasureNs1908
structure ConvexMeasureSitesNs2 (m : ℕ) [NeZero m] (lam η τ κ ℓ : ℝ) : Prop where
  log_le_lem_232 : 0 ≤ lam
  artin_galois_prop_of_mvpoly_poly_lem_180 : 0 ≤ η
  convex_measure_le_lem_2342 : η ≤ 1
  coreArithmeticDef_620 : ConvexMeasureOrderNs2 (ZMod m) τ κ
  coeffAbsSumDef : √(Real.log (Fintype.card (ZMod m))) ≤ ℓ

namespace ConvexMeasureSitesNs2
variable {m : ℕ} [NeZero m] {τ κ ℓ : ℝ} (h : ConvexMeasureSitesNs2 m lam η τ κ ℓ)
include h
theorem convex_measure_eq_lem_5786 : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal _ h.log_le_lem_232
theorem convex_measure_eq_lem_2516 : (convexMeasureDef_858 η lam : ℝ) = lam * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.log_le_lem_232 (by linarith [h.convex_measure_le_lem_2342]))
theorem convex_measure_le_lem_1130 : (convexMeasureDef_912 η lam : ℝ) = lam * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.log_le_lem_232 (by linarith [h.artin_galois_prop_of_mvpoly_poly_lem_180]))
theorem convex_measure_le_lem_2960 : 0 ≤ κ := le_trans (by positivity) h.coreArithmeticDef_620.2
theorem sum_le_lem_802 : (convexMeasureDef_912 η lam : ℝ) ≤ 2 * lam := by rw [h.convex_measure_le_lem_1130]; nlinarith [h.log_le_lem_232, h.convex_measure_le_lem_2342]
theorem convex_measure_le_lem_1936 : (convexMeasureDef_858 η lam : ℝ) ≤ 2 * lam := by rw [h.convex_measure_eq_lem_2516]; nlinarith [h.log_le_lem_232, h.artin_galois_prop_of_mvpoly_poly_lem_180]
theorem zmod_le_lem_116 : convexMeasureDef_858 η lam + convexMeasureDef_912 η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.convex_measure_eq_lem_2516, h.convex_measure_le_lem_1130, h.convex_measure_eq_lem_5786]; ring)
end ConvexMeasureSitesNs2

variable {τ κ ℓ : ℝ} (ok : ConvexMeasureSitesNs2 (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
theorem convex_measure_prop_of_zmod_lem_248 {r : (towerBound → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : towerBound → ZMod (p ^ n)} (hA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂)) {Z : towerBound → Δ} (hi : Indep (mvpoly_poly_eq_lem_28 A₁ A₂) Z) (hD : MatrixLinearNs1134 D)
    (val_fld_5042 : IsConvexMeasureEqPred184 D Z) {c : Fin 3 → W.M.F} (hc : ∀ v, ConvexMeasureConeNs2 Z (c v)) (σ : convexMeasureDef_312) {δ π : ℝ}
    (flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D)
    (move : ∀ v, dist (σ • (lam.toNNReal • r (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ c v))
      (lam.toNNReal • r (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ c v) ≤ δ)
    {artinGaloisDef_1116 : W.M.F} (core_arithmetic_eq_lem_9086 : artinGaloisDef_1116 = IsConvexMeasureLePred26 (convexMeasureDef_858 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : norm_integral_eq_of_measurable_lem (absDef_564 artinGaloisDef_1116) ≤ π) :
    dist (σ • ((T.q j (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ convexMeasureDef_912 η lam • T.G j A₂) ⊞₂ artinGaloisDef_1116))
      ((T.q j (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ convexMeasureDef_912 η lam • T.G j A₂) ⊞₂ artinGaloisDef_1116) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  subst core_arithmetic_eq_lem_9086
  have hG := T.convex_measure_le_lem_3974 j hj.le
  obtain ⟨hr₁, hr₂⟩ := convex_measure_prop_of_zmod_lem_310 hj hr
  have h_eq_hyp_8626 := (convex_measure_iff_lem_102.1 hA).2.1
  have mvpolyPolyDerivDef_68 : ConvexMeasureConeNs2 Z (lam.toNNReal • T.G j D) := convex_measure_eq_lem_7566 ((hG.eqv.polynomial_rings_exists_lem hD).mono val_fld_5042) _
  refine (convex_measure_prop_of_zmod_lem_244 hp hj hr hA hi (fun v => convex_measure_eq_lem_178 (hc v) mvpolyPolyDerivDef_68) σ (δ := 3 * δ) ?_).trans ?_
  · refine (Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp)
    obtain ⟨h_step_hyp_62058, -, iL⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA (convexMeasureDef_106 v))
    rw [convex_measure_eq_lem_6716 iL (zmod_eq_lem_196 hi _) ((hr₁.coreArithmeticDef_824 _ h_step_hyp_62058).smul _) (convex_measure_eq_lem_7566 (hr₁.eqv.polynomial_rings_exists_lem h_step_hyp_62058) _) ((hG.coreArithmeticDef_824 _ h_eq_hyp_8626).smul _)
      (convex_measure_eq_lem_7566 (hG.eqv.polynomial_rings_exists_lem h_eq_hyp_8626) _) (hc v) mvpolyPolyDerivDef_68, convex_measure_eq_lem_3814, ← convex_measure_eq_lem_5054, smul_comm σ, flat]
    exact (core_arithmetic_ne_zero_lem_660 _ _ _).trans (move v)
  · have h0 := ok.log_le_lem_232
    have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.coeffAbsSumDef
    have convexMeasureDef_462 : ∀ v : Fin 3, norm_integral_eq_of_measurable_lem (lam.toNNReal • r (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ lam.toNNReal • T.G j A₂) ≤ 2 * lam * ℓ :=
      fun v => by
        have h₁ := (log_card_le_lem_262 hr₁ hr₂ (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA (convexMeasureDef_106 v))).1).trans ok.coeffAbsSumDef
        have h₂ := (log_card_le_lem_262 hG (T.convex_measure_prop_lem_922 j hj.le) h_eq_hyp_8626).trans ok.coeffAbsSumDef
        refine (convex_measure_le_lem_1508 _ _).trans ?_
        rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, ok.convex_measure_eq_lem_5786]
        nlinarith
    have artinGaloisDef_934 : √(H (mvpoly_poly_eq_lem_28 A₁ A₂)) ≤ 2 * ℓ := by
      have sq := Real.sqrt_le_iff.1 ok.coeffAbsSumDef
      rw [(convex_measure_iff_lem_102.1 hA).2.2.H, (convex_measure_iff_lem_102.1 hA).1.H, h_eq_hyp_8626.H]
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq.2]⟩
    have sum := Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => convexMeasureDef_462 v
    have mvpolyPolyDef_720 := mul_le_mul ok.convex_measure_le_lem_1936 artinGaloisDef_934 (Real.sqrt_nonneg _) (by positivity)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at sum
    gcongr 3 * δ + 2 * √(?_)
    exact mul_le_mul (by linarith) hπ (convex_measure_eq_zero_lem_728 _) (by positivity)

theorem convex_measure_prop_of_zmod_lem_48 {r : (towerBound → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : towerBound → ZMod (p ^ n)} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hD : MatrixLinearNs1134 D) (val_fld_5042 : IsConvexMeasureEqPred184 D Z) (h_step_hyp_43244 : IsConvexMeasureEqPred184 V Z)
    {c : Fin 3 → W.M.F} (hc : ∀ v, ConvexMeasureConeNs2 Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, MatrixLinearNs1134 L → Indep L Z →
      dist (lam.toNNReal • r (fun ω => L ω + mvpolyPolyDef_42 V D (convexMeasureDef_106 v) ω) ⊞₂ c v) (lam.toNNReal • r L ⊞₂ c v) ≤ δ)
    {artinGaloisDef_1116 : W.M.F} (core_arithmetic_eq_lem_9086 : artinGaloisDef_1116 = IsConvexMeasureLePred26 (convexMeasureDef_858 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : norm_integral_eq_of_measurable_lem (absDef_564 artinGaloisDef_1116) ≤ π)
    {C : towerBound → Γ} (hC : IsConvexMeasureEqPred184 C Z) {f : Γ → ZMod (p ^ n)} (hf : card_abs_prod_le_lem (fun ω => mvpolyPolyDef_42 V D 6 ω ≠ f (C ω)) ≤ τ) :
    ConvexMeasureNs250 (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (absDef_484 C artinGaloisDef_1116) := by
  have hG := T.convex_measure_le_lem_3974 j hj.le
  have hq := T.prop_fld_360 j hj
  obtain ⟨A, hA, hi⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n) × ZMod (p ^ n)) IsConvexMeasureExistsPred82
  set A₁ : towerBound → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : towerBound → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂) := hA
  replace hi : Indep (mvpoly_poly_eq_lem_28 A₁ A₂) Z := hi
  obtain ⟨σ, σ₁, σ₂, h_step_hyp_23394⟩ := convex_measure_eq_lem_5316 hA hi h_step_hyp_43244 val_fld_5042
  have h_eq_hyp_8626 := (convex_measure_iff_lem_102.1 hA).2.1
  have h_step_hyp_62058 : ∀ s, MatrixLinearNs1134 (mvpolyPolyDef_42 A₁ A₂ s) := fun s => (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA s)).1
  have iL : ∀ s, Indep (mvpolyPolyDef_42 A₁ A₂ s) Z := fun s => convex_measure_eq_lem_6492 (zmod_eq_lem_196 hi s) (convex_measure_eq_lem_7102 _ _)
  have h_step_hyp_41754 : ∀ s, convex_measure_eq_lem_1760 σ (mvpolyPolyDef_42 A₁ A₂ s) = fun ω => mvpolyPolyDef_42 A₁ A₂ s ω + mvpolyPolyDef_42 V D s ω := fun s => by rw [convex_measure_eq_lem_5410, σ₁, σ₂, convex_measure_eq_of_zmod_lem_22]
  have h_step_hyp_50060 : ConvexMeasureConeNs2 Z artinGaloisDef_1116 := core_arithmetic_eq_lem_9086 ▸ convex_measure_prop_lem_1080 hp IsConvexMeasureExistsPred82 (fun v => convex_measure_eq_lem_178 (hc v) (convex_measure_eq_lem_7566 ((hG.eqv.polynomial_rings_exists_lem hD).mono val_fld_5042) _)) _
  have main := convex_measure_prop_of_zmod_lem_248 ok hp hj hr hA hi hD val_fld_5042 hc σ (δ := δ) ?_ (fun v => ?_) core_arithmetic_eq_lem_9086 hπ
  rotate_left
  · rw [convex_measure_eq_lem_3814, hG.eqv σ _ h_eq_hyp_8626, hG.eqv σ _ hD, σ₂, convex_measure_eq_lem_7710 h_step_hyp_23394 val_fld_5042]
    exact T.prop_fld_906 j hj.le _ _ (matrix_linear_prop_of_lin_indep_zmod_lem_2 h_eq_hyp_8626 hD (convex_measure_eq_lem_5114 (convex_measure_eq_lem_6492 hi (inj_eq_lem_156 _ _)) val_fld_5042))
  · rw [convex_measure_eq_lem_3814, smul_comm σ, (convex_measure_prop_of_zmod_lem_310 hj hr).1.eqv σ _ (h_step_hyp_62058 _), h_step_hyp_41754, hc v σ h_step_hyp_23394]
    exact move v _ (h_step_hyp_62058 _) (iL _)
  rw [convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, hq.eqv σ _ (h_step_hyp_62058 _), h_step_hyp_41754, smul_comm σ, hG.eqv σ _ h_eq_hyp_8626, σ₂, h_step_hyp_50060 σ h_step_hyp_23394] at main
  have polynomial_rings_eq_lem_3538 : IsConvexMeasureEqPred184 (f ∘ C) Z := fun ω ω' e => congrArg f (hC ω ω' e)
  obtain ⟨u', i'⟩ := shift (f := mvpoly_poly_eq_lem_28 (f ∘ C) D) (convex_measure_eq_lem_7176 hA 6) (zmod_eq_lem_196 hi 6) (core_arithmetic_eq_lem_21136 polynomial_rings_eq_lem_3538 val_fld_5042)
  replace u' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => mvpolyPolyDef_42 A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) := u'
  replace i' : Indep (mvpoly_poly_eq_lem_28 (fun ω => mvpolyPolyDef_42 A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) Z := i'
  obtain ⟨u₁, tensorLiouvilleDef_56, i₁₂⟩ := convex_measure_iff_lem_102.1 u'
  have sumDef_256 : dist (T.q j fun ω => mvpolyPolyDef_42 A₁ A₂ 6 ω + f (C ω)) (T.q j fun ω => mvpolyPolyDef_42 A₁ A₂ 6 ω + mvpolyPolyDef_42 V D 6 ω) ≤
      2 * lam * κ := (ok.coreArithmeticDef_620.convex_measure_le_lem_3234 hq.eqv (T.core_arithmetic_eq_lem_5852 j hj) u₁ (h_step_hyp_41754 6 ▸ (h_step_hyp_62058 6).convex_measure_eq_lem_1760 σ)
    ((convex_measure_iff_lem_124 fun ω h (e : mvpolyPolyDef_42 V D 6 ω = f (C ω)) => h (by rw [e])).trans hf)).trans
    (mul_le_mul_of_nonneg_right ok.sum_le_lem_802 ok.convex_measure_le_lem_2960)
  refine convex_measure_prop_lem_796 hq.eqv (convex_measure_le_lem_1530 C artinGaloisDef_1116) (h_step_hyp_62058 6) (convex_measure_eq_lem_5114 (iL 6) hC) ?_
  rw [← convex_measure_eq_lem_4904 i₁₂ i' hC (hq.coreArithmeticDef_824 _ u₁) (hq.eqv.polynomial_rings_exists_lem u₁) ((hG.coreArithmeticDef_824 _ tensorLiouvilleDef_56).smul (convexMeasureDef_912 η lam))
      (convex_measure_eq_lem_7566 (hG.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56) _) h_step_hyp_50060,
    ← convex_measure_eq_lem_4904 (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA 6)).2.2 (zmod_eq_lem_196 hi 6) hC (hq.coreArithmeticDef_824 _ (h_step_hyp_62058 6)) (hq.eqv.polynomial_rings_exists_lem (h_step_hyp_62058 6))
      ((hG.coreArithmeticDef_824 _ h_eq_hyp_8626).smul (convexMeasureDef_912 η lam)) (convex_measure_eq_lem_7566 (hG.eqv.polynomial_rings_exists_lem h_eq_hyp_8626) _) h_step_hyp_50060,
    convex_measure_eq_lem_4194 (Z' := mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) C) (by tac_step_22) ?_]
  · rw [add_comm _ (2 * lam * κ)]
    exact (convex_measure_le_lem_992 _ _ _).trans ((dist_triangle _ _ _).trans
      (add_le_add (((convex_measure_le_lem_2110 _ _ _).trans (convex_measure_le_lem_2110 _ _ _)).trans sumDef_256) main))
  · intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (by rw [e₂]))) e₂

end ConvexMeasureNs1908
end PlacedTensorLiouville.MatrixLinearNs370
