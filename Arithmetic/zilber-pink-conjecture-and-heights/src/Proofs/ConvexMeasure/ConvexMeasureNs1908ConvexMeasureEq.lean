module

public import Proofs.ConvexMeasure.MatrixLinearNs370MatrixLinearLePart4
public import Proofs.ConvexMeasure.MatrixLinearNs1134ConvexMeasure14
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 (ConvexMeasureOrderNs2 convex_measure_eq_lem_6716 convex_measure_le_lem_2110 convex_measure_le_lem_1268 convex_measure_eq_lem_5758 convex_measure_eq_lem_5316)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 (convex_measure_eq_lem_178 convex_measure_le_lem_1530 convex_measure_eq_lem_7566 convex_measure_le_lem_1508 log_card_le_lem_262 convex_measure_le_lem_992)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 (convex_measure_eq_lem_4904 convex_measure_eq_lem_7710)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_350 closed_abs_eq_lem_2 convex_measure_le_lem_2700 convex_measure_le_lem_1146 convex_measure_le_lem_2350 sum_eq_zero_of_submodule_card_lem)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_7094 absDef_564 convex_measure_eq_lem_4194 convex_measure_eq_lem_5218)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134 (H)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs506

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Γ Δ : Type}

namespace ConvexMeasureNs1908
open _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
section IsPrimeZmodLtPred8
variable {m : ℕ} [NeZero m] {E₁ E₂ : towerBound → ZMod m}

omit [NeZero m] in
theorem convex_measure_eq_lem_2946 {Z : towerBound → Δ} (h₁ : IsConvexMeasureEqPred184 E₁ Z) (h₂ : IsConvexMeasureEqPred184 E₂ Z) (s : ℤ) :
    IsConvexMeasureEqPred184 (mvpolyPolyDef_42 E₁ E₂ s) Z := by
  intro ω ω' h
  simp only [mvpolyPolyDef_42, h₁ ω ω' h, h₂ ω ω' h]

theorem convex_measure_eq_lem_7176 (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : ℤ) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 E₁ E₂ s) E₂) := by
  let e : ZMod m × ZMod m ≃ ZMod m × ZMod m :=
    { toFun := fun a => (a.1 + (s : ZMod m) * a.2, a.2)
      invFun := fun a => (a.1 - (s : ZMod m) * a.2, a.2)
      left_inv := fun a => by simp
      right_inv := fun a => by simp }
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e

omit [NeZero m] in
theorem zmod_eq_lem_196 {Z : towerBound → Δ} (h : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z) (s : ℤ) :
    Indep (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 E₁ E₂ s) E₂) Z :=
  h.mono (core_arithmetic_eq_lem_21136 (convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _) s) (inj_eq_lem_156 _ _)) (core_arithmetic_eq_lem_17244 Z)

omit [NeZero m] in
theorem convex_measure_eq_of_zmod_lem_22 (V₁ V₂ : towerBound → ZMod m) (s : ℤ) : mvpolyPolyDef_42 (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s =
    fun ω => mvpolyPolyDef_42 E₁ E₂ s ω + mvpolyPolyDef_42 V₁ V₂ s ω := by
  funext ω
  simp only [mvpolyPolyDef_42]
  ring

omit [NeZero m] in
theorem convex_measure_eq_lem_5410 (g : convexMeasureDef_312) (s : ℤ) : convex_measure_eq_lem_1760 g (mvpolyPolyDef_42 E₁ E₂ s) = mvpolyPolyDef_42 (convex_measure_eq_lem_1760 g E₁) (convex_measure_eq_lem_1760 g E₂) s := rfl

end IsPrimeZmodLtPred8

abbrev IsConvexMeasureLePred26 (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F := core_arithmetic_prop_lem_2 W θ (IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) y 6)
variable [W.IsDense] (hp : 7 ≤ p)
include hp
theorem convex_measure_prop_lem_1080 {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, ConvexMeasureConeNs2 Z (y v)) (θ : ℝ≥0) :
    ConvexMeasureConeNs2 Z (IsConvexMeasureLePred26 θ y) :=
  convex_measure_le_lem_1146 IsConvexMeasureExistsPred82 (convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) hy 6) θ

theorem convex_measure_eq_lem_4742 {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, ConvexMeasureConeNs2 Z (y v))
    (θ : ℝ≥0) (g : convexMeasureDef_312) : g • IsConvexMeasureLePred26 θ y = IsConvexMeasureLePred26 θ fun v => g • y v := by
  rw [IsConvexMeasureLePred26, convex_measure_eq_lem_7094 g ((convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) hy 6).convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82), convex_measure_eq_of_inj_zmod_lem_10 (inj_zmod_mem_lem hp)]

theorem sum_le_lem_1428 {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F}
    (hy : ∀ v, ConvexMeasureConeNs2 Z (y v)) (hy' : ∀ v, ConvexMeasureConeNs2 Z' (y' v)) (θ : ℝ≥0) :
    dist (IsConvexMeasureLePred26 θ y) (IsConvexMeasureLePred26 θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (convex_measure_le_lem_2350 ((convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) hy 6).convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82) ((convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) hy' 6).convex_measure_eq_lem_7594 hZ')
    θ).trans (sum_le_lem_792 p (inj_zmod_mem_lem hp) y y' 6)

theorem sum_le_lem_574 {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, ConvexMeasureConeNs2 Z (y v))
    (θ : ℝ≥0) (g : convexMeasureDef_312) : dist (g • IsConvexMeasureLePred26 θ y) (IsConvexMeasureLePred26 θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [convex_measure_eq_lem_4742 hp IsConvexMeasureExistsPred82 hy]
  exact sum_le_lem_1428 hp (IsConvexMeasureExistsPred82.convex_measure_eq_lem_1760 g) IsConvexMeasureExistsPred82 (fun v => (hy v).smul g) hy θ

omit hp [W.IsDense] in
theorem convex_measure_prop_of_zmod_lem_310 [NeZero p] {n : ℕ} {lam η : ℝ} {T : TowerConstants W n lam η} {j : ℕ} (hj : j < n)
    {r : (towerBound → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    ConvexMeasureStruct116 r ∧ Le r (IsMvpolyPolyIdealEqZeroPred12 W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.convex_measure_eq_lem_4822 j hj, T.val_le_lem_24 j hj⟩, ⟨T.convex_measure_le_lem_3974 (j + 1) hj, T.convex_measure_prop_lem_922 (j + 1) hj⟩]

end ConvexMeasureNs1908
open ConvexMeasureNs1908

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstants W n lam η}
theorem convex_measure_prop_of_zmod_lem_244 (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (towerBound → ZMod (p ^ n)) → W.M.F}
    (hr : r = T.f j ∨ r = T.G (j + 1)) {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    {Z : towerBound → Δ} (hi : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z) {y : Fin 3 → W.M.F} (hy : ∀ v, ConvexMeasureConeNs2 Z (y v)) (σ : convexMeasureDef_312)
    {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ lam.toNNReal • T.G j E₂
    let artinGaloisDef_1116 := core_arithmetic_prop_lem_2 W (convexMeasureDef_858 η lam) (IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) y 6)
    let Φ := T.q j (mvpolyPolyDef_42 E₁ E₂ 6) ⊞₂ convexMeasureDef_912 η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ artinGaloisDef_1116)) (Φ ⊞₂ artinGaloisDef_1116) ≤
      δ + 2 * √(2 * (∑ v, norm_integral_eq_of_measurable_lem (x v) + convexMeasureDef_858 η lam * √(H (mvpoly_poly_eq_lem_28 E₁ E₂))) * norm_integral_eq_of_measurable_lem (absDef_564 artinGaloisDef_1116)) := by
  intro x artinGaloisDef_1116 Φ hδ
  obtain ⟨hN, h_eq_hyp_4572, hsplit⟩ := T.core_arithmetic_prop_lem_3838 j hj r hr E₁ E₂ hE
  have hinj := inj_zmod_mem_lem hp
  have hG := T.convex_measure_le_lem_3974 j hj.le
  have fx : ∀ v, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (x v) := fun v =>
    convex_measure_eq_lem_178 (convex_measure_eq_lem_7566 (((convex_measure_prop_of_zmod_lem_310 hj hr).1.eqv.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE _)).1).mono
      (convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _) _)) _)
      (convex_measure_eq_lem_7566 ((hG.eqv.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 hE).2.1).mono (inj_eq_lem_156 _ _)) _)
  have matrixLinearDef_580 := convex_measure_prop_of_inj_zmod_lem hinj fx 6
  have polynomial_rings_eq_lem_7266 := convex_measure_prop_of_inj_zmod_lem hinj hy 6
  set w := IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) x 6 ⊞₂ IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) y 6 with hw
  have IsProdLePred14 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) Z) w :=
    convex_measure_eq_lem_178 (matrixLinearDef_580.mono (convex_measure_eq_lem_7102 _ _)) (polynomial_rings_eq_lem_7266.mono (inj_eq_lem_156 _ _))
  have hloc := hi.1.mvpoly_poly_eq_lem_28 hi.2.1
  obtain ⟨h_eq_hyp_2792, core_arithmetic_eq_lem_20322, core_arithmetic_le_lem_5848⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE 6)
  have hΦ : ConvexMeasureConeNs14 Φ := (convex_measure_eq_lem_350 core_arithmetic_le_lem_5848 ((T.prop_fld_360 j hj).coreArithmeticDef_824 _ h_eq_hyp_2792) ((T.prop_fld_360 j hj).eqv.polynomial_rings_exists_lem h_eq_hyp_2792)
    (convex_measure_eq_lem_7566 (hG.eqv.polynomial_rings_exists_lem core_arithmetic_eq_lem_20322) _)).2 ((hG.coreArithmeticDef_824 _ core_arithmetic_eq_lem_20322).smul _)
  have hcb := convex_measure_le_lem_2700 hE hi matrixLinearDef_580 polynomial_rings_eq_lem_7266 (convexMeasureDef_858 η lam) hN (h_eq_hyp_4572 ▸ hΦ)
  rw [h_eq_hyp_4572] at hcb
  have hε := (le_abs_self _).trans (Real.abs_le_sqrt (hcb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (sum_le_lem_174 p hinj x 6) le_rfl) zero_le_two)
    (convex_measure_eq_zero_lem_728 _))))
  set mvpolyPolyDef_574 := core_arithmetic_prop_lem_2 W (convexMeasureDef_858 η lam) w with h_step_hyp_22396
  have hσ : dist (σ • mvpolyPolyDef_574) mvpolyPolyDef_574 ≤ δ := by
    rw [h_step_hyp_22396, convex_measure_eq_lem_7094 σ (IsProdLePred14.convex_measure_eq_lem_7594 hloc)]
    refine (convex_measure_le_lem_2350 ((IsProdLePred14.smul σ).convex_measure_eq_lem_7594 (hloc.convex_measure_eq_lem_1760 σ)) (IsProdLePred14.convex_measure_eq_lem_7594 hloc) _).trans ?_
    rw [hw, ← hsplit Z y hi hy, convex_measure_eq_of_inj_zmod_lem_10 hinj]
    exact (sum_le_lem_792 p hinj _ _ 6).trans hδ
  have h4 := dist_triangle4 (σ • (Φ ⊞₂ artinGaloisDef_1116)) (σ • mvpolyPolyDef_574) mvpolyPolyDef_574 (Φ ⊞₂ artinGaloisDef_1116)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ artinGaloisDef_1116)] at h4
  linarith

namespace ConvexMeasureNs1908
open _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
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

theorem sum_le_lem_802 : (convexMeasureDef_912 η lam : ℝ) ≤ 2 * lam := by
  rw [h.convex_measure_le_lem_1130]; nlinarith [h.log_le_lem_232, h.convex_measure_le_lem_2342]

theorem convex_measure_le_lem_1936 : (convexMeasureDef_858 η lam : ℝ) ≤ 2 * lam := by
  rw [h.convex_measure_eq_lem_2516]; nlinarith [h.log_le_lem_232, h.artin_galois_prop_of_mvpoly_poly_lem_180]

theorem zmod_le_lem_116 : convexMeasureDef_858 η lam + convexMeasureDef_912 η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.convex_measure_eq_lem_2516, h.convex_measure_le_lem_1130, h.convex_measure_eq_lem_5786]; ring)

end ConvexMeasureSitesNs2

variable {τ κ ℓ : ℝ} (ok : ConvexMeasureSitesNs2 (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
theorem convex_measure_prop_of_zmod_lem_248 {r : (towerBound → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : towerBound → ZMod (p ^ n)} (hA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂)) {Z : towerBound → Δ}
    (hi : Indep (mvpoly_poly_eq_lem_28 A₁ A₂) Z) (hD : MatrixLinearNs1134 D) (val_fld_5042 : IsConvexMeasureEqPred184 D Z) {c : Fin 3 → W.M.F}
    (hc : ∀ v, ConvexMeasureConeNs2 Z (c v)) (σ : convexMeasureDef_312) {δ π : ℝ}
    (flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D)
    (move : ∀ v, dist (σ • (lam.toNNReal • r (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ c v))
      (lam.toNNReal • r (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ c v) ≤ δ)
    {artinGaloisDef_1116 : W.M.F} (core_arithmetic_eq_lem_9086 : artinGaloisDef_1116 = IsConvexMeasureLePred26 (convexMeasureDef_858 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D)
    (hπ : norm_integral_eq_of_measurable_lem (absDef_564 artinGaloisDef_1116) ≤ π) :
    dist (σ • ((T.q j (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ convexMeasureDef_912 η lam • T.G j A₂) ⊞₂ artinGaloisDef_1116))
      ((T.q j (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ convexMeasureDef_912 η lam • T.G j A₂) ⊞₂ artinGaloisDef_1116) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  have hG := T.convex_measure_le_lem_3974 j hj.le
  have hrn := convex_measure_prop_of_zmod_lem_310 hj hr
  have mvpolyPolyDerivDef_68 := convex_measure_eq_lem_7566 ((hG.eqv.polynomial_rings_exists_lem hD).mono val_fld_5042) lam.toNNReal
  have key := convex_measure_prop_of_zmod_lem_244 (δ := 3 * δ) hp hj hr hA hi (fun v => convex_measure_eq_lem_178 (hc v) mvpolyPolyDerivDef_68) σ
  dsimp only at key
  subst core_arithmetic_eq_lem_9086
  have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.coeffAbsSumDef
  have hsum : ∀ a : ℝ, ∑ _v : Fin 3, a = 3 * a := fun a => by simp
  obtain ⟨-, core_arithmetic_mem_lem_1174, -⟩ := convex_measure_iff_lem_102.1 hA
  refine (key ((Finset.sum_le_sum fun v _ => ?_).trans (hsum δ).le)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two))
  · obtain ⟨h_step_hyp_62058, -, h_step_hyp_2010⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA (convexMeasureDef_106 v))
    rw [convex_measure_eq_lem_6716 h_step_hyp_2010 (zmod_eq_lem_196 hi _) ((hrn.1.coreArithmeticDef_824 _ h_step_hyp_62058).smul _) (convex_measure_eq_lem_7566 (hrn.1.eqv.polynomial_rings_exists_lem h_step_hyp_62058) _)
      ((hG.coreArithmeticDef_824 _ core_arithmetic_mem_lem_1174).smul _) (convex_measure_eq_lem_7566 (hG.eqv.polynomial_rings_exists_lem core_arithmetic_mem_lem_1174) _) (hc v) mvpolyPolyDerivDef_68, convex_measure_eq_lem_3814]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [← convex_measure_eq_lem_5054, smul_comm σ lam.toNNReal (T.G j A₂ ⊞₂ T.G j D), flat, dist_self, zero_add]
    exact move v
  have hnx : ∀ L E, MatrixLinearNs1134 L → MatrixLinearNs1134 E →
      norm_integral_eq_of_measurable_lem (lam.toNNReal • r L ⊞₂ lam.toNNReal • T.G j E) ≤ 2 * lam * ℓ := fun L E h_step_hyp_62058 submoduleDef_44 => by
    have a1 := mul_le_mul_of_nonneg_left ((log_card_le_lem_262 hrn.1 hrn.2 h_step_hyp_62058).trans ok.coeffAbsSumDef) ok.log_le_lem_232
    have a2 := mul_le_mul_of_nonneg_left ((log_card_le_lem_262 hG (T.convex_measure_prop_lem_922 j hj.le) submoduleDef_44).trans ok.coeffAbsSumDef)
      ok.log_le_lem_232
    refine (convex_measure_le_lem_1508 _ _).trans ?_
    rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, ok.convex_measure_eq_lem_5786]
    linarith
  have hS := (Finset.sum_le_sum fun (v : Fin 3) _ =>
    hnx _ _ (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA (convexMeasureDef_106 v))).1 core_arithmetic_mem_lem_1174).trans (hsum _).le
  have hc0 : (Fintype.card (ZMod (p ^ n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hH : √(H (mvpoly_poly_eq_lem_28 A₁ A₂)) ≤ 3 / 2 * ℓ := Real.sqrt_le_iff.2 ⟨by linarith, by
    rw [MatrixLinearNs1134.H hA, Fintype.card_prod, Nat.cast_mul, Real.log_mul hc0 hc0]
    nlinarith [(Real.sqrt_le_iff.1 ok.coeffAbsSumDef).2]⟩
  have hθ := mul_le_mul ok.convex_measure_le_lem_1936 hH (Real.sqrt_nonneg _) (by linarith [ok.log_le_lem_232])
  have nat_deg_lt_fld_2 := (convex_measure_eq_zero_lem_728 _).trans hπ
  have h_eq_hyp_32 := mul_le_mul (add_le_add hS hθ) hπ (convex_measure_eq_zero_lem_728 _) (by nlinarith [ok.log_le_lem_232])
  nlinarith [ok.log_le_lem_232, mul_nonneg (mul_nonneg ok.log_le_lem_232 hℓ) nat_deg_lt_fld_2]

theorem convex_measure_prop_of_zmod_lem_48 {r : (towerBound → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : towerBound → ZMod (p ^ n)} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hD : MatrixLinearNs1134 D) (val_fld_5042 : IsConvexMeasureEqPred184 D Z)
    (h_step_hyp_43244 : IsConvexMeasureEqPred184 V Z) {c : Fin 3 → W.M.F} (hc : ∀ v, ConvexMeasureConeNs2 Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, MatrixLinearNs1134 L → Indep L Z →
      dist (lam.toNNReal • r (fun ω => L ω + mvpolyPolyDef_42 V D (convexMeasureDef_106 v) ω) ⊞₂ c v) (lam.toNNReal • r L ⊞₂ c v)
        ≤ δ)
    {artinGaloisDef_1116 : W.M.F} (core_arithmetic_eq_lem_9086 : artinGaloisDef_1116 = IsConvexMeasureLePred26 (convexMeasureDef_858 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D)
    (hπ : norm_integral_eq_of_measurable_lem (absDef_564 artinGaloisDef_1116) ≤ π) {C : towerBound → Γ} (hC : IsConvexMeasureEqPred184 C Z) {f : Γ → ZMod (p ^ n)}
    (hf : card_abs_prod_le_lem (fun ω => mvpolyPolyDef_42 V D 6 ω ≠ f (C ω)) ≤ τ) :
    ConvexMeasureNs250 (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (absDef_484 C artinGaloisDef_1116) := by
  have hG := T.convex_measure_le_lem_3974 j hj.le
  have h_dvd_hyp_110 := T.prop_fld_360 j hj
  obtain ⟨A, h_not_hyp_8, h_card_le_hyp_46⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n) × ZMod (p ^ n)) IsConvexMeasureExistsPred82
  set A₁ := fun ω => (A ω).1
  set A₂ := fun ω => (A ω).2
  have hA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂) := h_not_hyp_8
  have hi : Indep (mvpoly_poly_eq_lem_28 A₁ A₂) Z := h_card_le_hyp_46
  obtain ⟨σ, h₁, h₂, h_step_hyp_32206⟩ := convex_measure_eq_lem_5316 hA hi h_step_hyp_43244 val_fld_5042
  have hL : ∀ s, convex_measure_eq_lem_1760 σ (mvpolyPolyDef_42 A₁ A₂ s) = fun ω => mvpolyPolyDef_42 A₁ A₂ s ω + mvpolyPolyDef_42 V D s ω := fun s => by
    rw [convex_measure_eq_lem_5410, h₁, h₂, convex_measure_eq_of_zmod_lem_22]
  have mvpolyPolyDerivDef_68 := convex_measure_eq_lem_7566 ((hG.eqv.polynomial_rings_exists_lem hD).mono val_fld_5042) lam.toNNReal
  have h_step_hyp_50060 : ConvexMeasureConeNs2 Z artinGaloisDef_1116 := core_arithmetic_eq_lem_9086 ▸ convex_measure_prop_lem_1080 hp IsConvexMeasureExistsPred82 (fun v => convex_measure_eq_lem_178 (hc v) mvpolyPolyDerivDef_68) _
  obtain ⟨-, h_eq_hyp_8626, -⟩ := convex_measure_iff_lem_102.1 hA
  have flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D := by
    rw [convex_measure_eq_lem_3814, hG.eqv σ A₂ h_eq_hyp_8626, hG.eqv σ D hD, h₂, convex_measure_eq_lem_7710 h_step_hyp_32206 val_fld_5042]
    exact T.prop_fld_906 j hj.le A₂ D (convex_measure_iff_lem_102.2 ⟨h_eq_hyp_8626, hD, hi.mono (inj_eq_lem_156 _ _) val_fld_5042⟩)
  have hW := convex_measure_prop_of_zmod_lem_248 ok hp hj hr hA hi hD val_fld_5042 hc σ flat (fun v => by
    obtain ⟨h_step_hyp_62058, -, -⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA (convexMeasureDef_106 v))
    rw [convex_measure_eq_lem_3814, smul_comm σ lam.toNNReal, (convex_measure_prop_of_zmod_lem_310 hj hr).1.eqv σ _ h_step_hyp_62058, hL, hc v σ h_step_hyp_32206]
    exact move v _ h_step_hyp_62058 ((zmod_eq_lem_196 hi _).mono (convex_measure_eq_lem_7102 _ _) (core_arithmetic_eq_lem_17244 Z))) core_arithmetic_eq_lem_9086 hπ
  obtain ⟨h_eq_hyp_2792, core_arithmetic_eq_lem_20322, core_arithmetic_le_lem_5848⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA 6)
  have iZ := (zmod_eq_lem_196 hi 6).mono (convex_measure_eq_lem_7102 _ _) (core_arithmetic_eq_lem_17244 Z)
  have polynomial_rings_eq_lem_1896 := convex_measure_eq_lem_2946 h_step_hyp_43244 val_fld_5042 6
  set P := mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) Z
  have IsCombinatoricsGraphLePred42 : IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 σ P) P ∧ IsConvexMeasureEqPred184 P (convex_measure_eq_lem_1760 σ P) := by
    change IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 σ (mvpolyPolyDef_42 A₁ A₂ 6)) (convex_measure_eq_lem_1760 σ Z)) P ∧
      IsConvexMeasureEqPred184 P (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 σ (mvpolyPolyDef_42 A₁ A₂ 6)) (convex_measure_eq_lem_1760 σ Z))
    rw [hL, h_step_hyp_32206]
    refine ⟨fun ω ω' e => ?_, fun ω ω' e => ?_⟩ <;> simp only [P, mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
    · rw [e.1, polynomial_rings_eq_lem_1896 ω ω' e.2]; exact ⟨rfl, e.2⟩
    · rw [polynomial_rings_eq_lem_1896 ω ω' e.2] at e; exact ⟨add_right_cancel e.1, e.2⟩
  have h_step_hyp_47972 := (convex_measure_le_lem_1268 IsCombinatoricsGraphLePred42.1 IsCombinatoricsGraphLePred42.2 _).trans hW
  have ideal_mem_lem_130 : absDef_484 Z artinGaloisDef_1116 = artinGaloisDef_1116 := convex_measure_mem_lem_500 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2) h_step_hyp_50060
  rw [convex_measure_eq_lem_4904 core_arithmetic_le_lem_5848 (zmod_eq_lem_196 hi 6) (core_arithmetic_eq_lem_17244 Z) (h_dvd_hyp_110.coreArithmeticDef_824 _ h_eq_hyp_2792) (h_dvd_hyp_110.eqv.polynomial_rings_exists_lem h_eq_hyp_2792)
    ((hG.coreArithmeticDef_824 _ core_arithmetic_eq_lem_20322).smul _) (convex_measure_eq_lem_7566 (hG.eqv.polynomial_rings_exists_lem core_arithmetic_eq_lem_20322) _) h_step_hyp_50060, ideal_mem_lem_130, convex_measure_eq_lem_3814,
    h_dvd_hyp_110.eqv σ _ h_eq_hyp_2792, hL, h_step_hyp_50060 σ h_step_hyp_32206] at h_step_hyp_47972
  obtain ⟨τ', e₁, e₂⟩ :=
    convex_measure_eq_lem_5758 (f := fun ω => f (C ω)) h_eq_hyp_2792 iZ fun ω ω' e => congrArg f (hC ω ω' e)
  have u1 : MatrixLinearNs1134 fun ω => mvpolyPolyDef_42 A₁ A₂ 6 ω + f (C ω) := e₁ ▸ h_eq_hyp_2792.convex_measure_eq_lem_1760 τ'
  have core_arithmetic_le_lem_4728 : Indep (fun ω => mvpolyPolyDef_42 A₁ A₂ 6 ω + f (C ω)) Z := by
    have := iZ.convex_measure_eq_lem_1760 τ'; rwa [e₁, e₂] at this
  have h_step_hyp_30140 := ok.coreArithmeticDef_620.convex_measure_le_lem_3234 h_dvd_hyp_110.eqv (T.core_arithmetic_eq_lem_5852 j hj) (hL 6 ▸ h_eq_hyp_2792.convex_measure_eq_lem_1760 σ) u1
    (by simpa only [ne_eq, add_right_inj] using hf)
  refine convex_measure_prop_lem_796 h_dvd_hyp_110.eqv (convex_measure_le_lem_1530 C artinGaloisDef_1116) h_eq_hyp_2792 (iZ.mono (core_arithmetic_eq_lem_17244 _) hC) ?_
  rw [← convex_measure_eq_lem_5218 core_arithmetic_le_lem_4728 hC (h_dvd_hyp_110.coreArithmeticDef_824 _ u1) (h_dvd_hyp_110.eqv.polynomial_rings_exists_lem u1) h_step_hyp_50060,
    ← convex_measure_eq_lem_5218 iZ hC (h_dvd_hyp_110.coreArithmeticDef_824 _ h_eq_hyp_2792) (h_dvd_hyp_110.eqv.polynomial_rings_exists_lem h_eq_hyp_2792) h_step_hyp_50060,
    convex_measure_eq_lem_4194 (Z' := mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) C) (fun ω ω' e => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢; exact ⟨by rw [e.1, e.2], e.2⟩) (fun ω ω' e => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢; obtain ⟨e1, e2⟩ := e; rw [e2] at e1
      exact ⟨add_right_cancel e1, e2⟩)]
  refine (convex_measure_le_lem_992 _ _ _).trans ((dist_triangle _ (T.q j (fun ω => mvpolyPolyDef_42 A₁ A₂ 6 ω + mvpolyPolyDef_42 V D 6 ω) ⊞₂ artinGaloisDef_1116)
    _).trans ?_)
  have := (convex_measure_le_lem_2110 _ _ artinGaloisDef_1116).trans h_step_hyp_30140
  rw [dist_comm] at this
  nlinarith [ok.sum_le_lem_802, ok.convex_measure_le_lem_2960]

end ConvexMeasureNs1908
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
