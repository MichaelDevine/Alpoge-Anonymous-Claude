module

public import Proofs.ConvexMeasure.HeightsMvpolyPolyLt
import Proofs.CoreArithmetic.ConvexMeasureNs320WeightsCoreArithmeticEq
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart24

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666 ConvexMeasureNs320

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def matrixLinearDef_1552 (ζ : SchemesCurvesNs758 W n) (E : Fin 2 → towerBound → ZMod (p ^ n)) (v : Fin 3) : W.M.F :=
  ζ (fun _ : Unit => ![E 0, E 0 + E 1, E 1] v) fun q => top n 1 q.2
def tensorLiouvilleDef_20 (ζ : SchemesCurvesNs758 W n) (E : Fin 2 → towerBound → ZMod (p ^ n)) : W.M.F := ζ E fun q => top n (![2, 1] q.1) q.2

omit [NeZero p] in
private theorem convex_measure_eq_of_zmod_lem_306 (E : Fin 2 → towerBound → ZMod (p ^ n)) :
    matrixLinearDef_1552 ζ E = ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] := by
  funext v
  fin_cases v <;> rfl
omit [NeZero p] in
private theorem zmod_eq_lem_1080 (E : Fin 2 → towerBound → ZMod (p ^ n)) : tensorLiouvilleDef_20 ζ E = ζ E (core_arithmetic_eq_lem_2052 n ![2, 1]) := rfl
private theorem convex_measure_eq_of_zmod_lem_648 (h : ZmodZmodStruct ζ κ κ₁ l) {E : Fin 2 → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (tensorLiouvilleDef_20 ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← convex_measure_eq_zero_lem_266, zmod_eq_lem_1080, sum_eq_lem_2068 h hE]
  norm_num

theorem convex_measure_prop_of_zmod_lem_264 (h : ZmodZmodStruct ζ κ κ₁ l) {E : Fin 2 → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    let hP := primeDef_4 p (MatrixLinearNs1366 _) (matrixLinearDef_1552 ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (tensorLiouvilleDef_20 ζ E) ^ 2 ≤ 5 * (n * κ) - CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem hP ^ 2 := by
  intro hP
  have three := convex_measure_le_lem_2454 W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  have split : tensorLiouvilleDef_20 ζ E = zeta ζ (E 0) ⊞₂ (zeta ζ (E 0) ⊞₂ zeta ζ (E 1)) := by
    rw [core_arithmetic_eq_of_zmod_lem_170 h hE, ← core_arithmetic_ne_lem_104 h hE, ← h.add E _ _ hE, ← sum_le_lem_662, zmod_eq_lem_1080]
    congr 2
    funext α
    fin_cases α <;> norm_num
  rw [core_arithmetic_eq_of_zmod_lem_156 h (prime_integral_eq_lem.1 hE), ← convex_measure_eq_of_zmod_lem_306] at three
  have PolynomialRingsNs1186 := convex_measure_le_lem_3684 hP (zeta ζ (E 0)) (zeta ζ (E 0) ⊞₂ zeta ζ (E 1))
  rw [← split, convex_measure_eq_lem_500 hP (zeta ζ _), convex_measure_eq_lem_500 hP (_ ⊞₂ _)] at PolynomialRingsNs1186
  rw [abs_le_lem_16, convex_measure_eq_of_zmod_lem_648 h hE]
  linarith

section h_step_hyp_62034
variable (h : ZmodZmodStruct ζ κ κ₁ l) {E : Fin 2 → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
  {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)))

private def convexMeasureDef_740 (q l₁ l₂ : ℕ) : Fin 3 → towerBound → ℕ := ![IsMvpolyPolyLtPred22 q l₁, fun ω => IsMvpolyPolyLtPred22 q l₁ ω + IsMvpolyPolyLtPred22 q l₂ ω, IsMvpolyPolyLtPred22 q l₂]
private theorem convex_measure_eq_lem_5274 (v : Fin 3) : MatrixLinearNs370.IsConvexMeasureEqPred184 (convexMeasureDef_740 q l₁ l₂ v) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [convexMeasureDef_740, e₁, e₂]
private def shift (E : Fin 2 → towerBound → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : towerBound) : ZMod (p ^ n) :=
  E α ω + ![(IsMvpolyPolyLtPred22 q l₁ ω : ZMod (p ^ n)), IsMvpolyPolyLtPred22 q l₂ ω] α

omit [NeZero p] in
include hq hi in
private theorem log_sum_le_lem_140 (z : Fin 3 → W.M.F) :
    ∑ v, dist (z v ⊞₂ convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v)) (z v ⊞₂ IsMatrixLinearLePred W l q l₁ l₂ v) ≤ l * √(Real.log 2) := by
  have loc : Loc fun ω => IsMvpolyPolyLtPred22 q l₁ ω + IsMvpolyPolyLtPred22 q l₂ ω := hi.2.1.convex_measure_eq_lem_7476 (convex_measure_eq_lem_5274 1)
  have carry : dist (MatrixLinearNs370.IsMvpolyPolyIdealEqZeroPred12 W fun ω => IsMvpolyPolyLtPred22 q l₁ ω + IsMvpolyPolyLtPred22 q l₂ ω) (MatrixLinearNs370.IsMvpolyPolyIdealEqZeroPred12 W fun ω => (IsMvpolyPolyLtPred22 q l₁ ω + IsMvpolyPolyLtPred22 q l₂ ω) % q) ≤
      √(Real.log 2) := by
    refine Real.le_sqrt_of_sq_le ((MatrixLinearNs370.convex_measure_eq_lem_5416 loc fun _ _ e => congrArg (· % q) e).trans_le (log_le_lem_774 loc ?_))
    intro ω
    linarith [zmod_lt_lem_14 hq l₁ ω, zmod_lt_lem_14 hq l₂ ω]
  have one := convex_measure_eq_lem_7224 (z 1) (convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ 1)) (z 1) (IsMatrixLinearLePred W l q l₁ l₂ 1)
  rw [dist_self, zero_add] at one
  rw [Fin.sum_univ_three, show IsMatrixLinearLePred W l q l₁ l₂ 0 = convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ 0) from rfl,
    show IsMatrixLinearLePred W l q l₁ l₂ 2 = convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ 2) from rfl, dist_self, dist_self, zero_add, add_zero]
  exact one.trans ((CoreArithmeticNs3666.convex_measure_eq_zero_lem l _ _).trans_le (mul_le_mul_of_nonneg_left carry l.2))

include h hE hi in
private theorem convex_measure_eq_lem_3424 {g : SchemesCurvesNs400} (hg : ∀ α, convex_measure_eq_lem_1760 g (E α) = shift E q l₁ l₂ α)
    (hW : convex_measure_eq_lem_1760 g (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)) = MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)) (v : Fin 3) :
    g • (matrixLinearDef_1552 ζ E v ⊞₂ convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v)) = matrixLinearDef_1552 ζ E v ⊞₂ convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v) := by
  obtain ⟨u₀, u₁, -⟩ := MatrixLinearNs370.convex_measure_iff_lem_102.1 (prime_integral_eq_lem.1 hE)
  have u : ∀ v, MatrixLinearNs1134 (![E 0, E 0 + E 1, E 1] v) := fun v => by
    fin_cases v
    exacts [u₀, (MatrixLinearNs370.convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 (prime_integral_eq_lem.1 hE))).1, u₁]
  have ind : Indep (![E 0, E 0 + E 1, E 1] v) (convexMeasureDef_740 q l₁ l₂ v) := hi.mono (fun ω ω' e => by
    fin_cases v <;> simp [congrFun e 0, congrFun e 1]) (convex_measure_eq_lem_5274 v)
  have move : convex_measure_eq_lem_1760 g (![E 0, E 0 + E 1, E 1] v) = fun ω => ![E 0, E 0 + E 1, E 1] v ω + convexMeasureDef_740 q l₁ l₂ v ω := by
    funext ω
    have h₀ := congrFun (hg 0) ω
    have h₁ := congrFun (hg 1) ω
    simp only [Function.comp_apply, shift] at h₀ h₁
    fin_cases v <;> simp [convexMeasureDef_740, h₀, h₁, add_add_add_comm]
  rw [MatrixLinearNs370.convex_measure_eq_lem_3814, (core_arithmetic_eq_lem_17170 l ind.2.1).2.mono (convex_measure_eq_lem_5274 v) g hW]
  exact (congrArg (· ⊞₂ _) ((core_arithmetic_eq_lem_11646 h (u v) g).trans (congrArg _ move))).trans (core_arithmetic_eq_of_zmod_lem_232 h (u v) ind Nat.cast)

omit [Fact p.Prime] in
include hE hi in
private theorem convex_measure_eq_lem_4406 : (MatrixLinearNs1134 fun ω α => shift E q l₁ l₂ α ω) ∧
    Indep (fun ω α => shift E q l₁ l₂ α ω) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)) :=
  hi.wittSubspaceDef_454 hE fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]

include h hE hq hi in
private theorem log_le_of_zmod_lem {δ : ℝ}
    (hδ : dist (primeDef_4 p (MatrixLinearNs1366 _) (fun v => matrixLinearDef_1552 ζ E v ⊞₂ IsMatrixLinearLePred W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) ≤ δ) :
    dist (tensorLiouvilleDef_20 ζ (shift E q l₁ l₂) ⊞₂ convexMeasureDef_374 W l q l₁ l₂) (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := MatrixLinearNs370.combinatorics_graph_eq_lem_4516 hE hi fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
  have hg' : ∀ α, convex_measure_eq_lem_1760 g (E α) = shift E q l₁ l₂ α := fun α => funext fun ω => congrFun (congrFun hg ω) α
  set h₀ := primeDef_4 p (MatrixLinearNs1366 _) (fun v => matrixLinearDef_1552 ζ E v ⊞₂ convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) with hh₀
  have fix : g • h₀ = h₀ := by
    rw [hh₀, convex_measure_eq_of_inj_lem_32 p W g inj_lt_lem_28]
    simp only [convex_measure_eq_lem_3424 h hE hi hg' hW]
  have move : g • (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) = tensorLiouvilleDef_20 ζ (shift E q l₁ l₂) ⊞₂ convexMeasureDef_374 W l q l₁ l₂ := by
    rw [MatrixLinearNs370.convex_measure_eq_lem_3814, convexMeasureDef_374, (core_arithmetic_eq_lem_17170 _ hi.2.1).2 g hW, zmod_eq_lem_1080, h.zmod_eq_lem_226 E _ g hE, funext hg', zmod_eq_lem_1080]
  have sum_ne_zero_of_abs_lem : dist h₀ (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) ≤ l * √(Real.log 2) + δ := (dist_triangle _ _ _).trans
    (add_le_add ((sum_le_of_inj_lem_14 W.mass p inj_lt_lem_28 _ _ _).1.trans (log_sum_le_lem_140 hq hi _)) hδ)
  have mvpoly_poly_val_iff_lem_2 : dist h₀ (g • (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂)) = dist h₀ (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) := by
    rw [← _root_.dist_smul g h₀ (_ ⊞₂ _), fix]
  rw [← move]
  linarith [dist_triangle_left (g • (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂)) (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) h₀]

include h hE hi in
private theorem convex_measure_eq_lem_1126 : CoreArithmeticNs3666.tensorLiouvilleDef_126 (zeta ζ (E 0)) (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) = 2 * (n * κ) := by
  have := core_arithmetic_eq_lem_4848 h hE hi (zmod_eq_zero_lem_6 _) (core_arithmetic_eq_lem_17170 (3 / 2 * l) hi.2.1) (core_arithmetic_eq_lem_2052 n (Pi.single 0 1)) (core_arithmetic_eq_lem_2052 n ![2, 1])
  rw [convex_measure_eq_lem_2852, sum_eq_lem_2068 h hE, core_arithmetic_ne_lem_104 h hE] at this
  simpa using! this

include h hE in
private theorem convex_measure_le_of_zmod_lem_78 {Δ : Type} {A : towerBound → ZMod (p ^ n)} {Z : towerBound → Δ} (hA : MatrixLinearNs1134 A) (h_card_le_hyp_46 : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 A Z)) (c : ℝ≥0) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (zeta ζ fun ω => A ω + E 0 ω) (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_462 W c (MatrixLinearNs370.mvpoly_poly_eq_lem_28 A Z)) ≤ c * (n * κ₁) := by
  have u₀ : MatrixLinearNs1134 (E 0) := (MatrixLinearNs370.convex_measure_iff_lem_102.1 (prime_integral_eq_lem.1 hE)).1
  have u : MatrixLinearNs1134 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 A (E 0)) := MatrixLinearNs370.convex_measure_iff_lem_102.2
    ⟨hA, u₀, hi.symm.mono (fun _ _ e => congrArg Prod.fst e) fun _ _ e => congrFun e 0⟩
  have coreArithmeticDef_1330 : MatrixLinearNs370.IsConvexMeasureEqPred234 W (MatrixLinearNs370.mvpoly_poly_eq_lem_28 A Z) (zeta ζ A) := zmod_eq_lem_262 h hA fun _ _ e => congrArg Prod.fst e
  have fL : MatrixLinearNs370.IsConvexMeasureEqPred234 W (MatrixLinearNs370.mvpoly_poly_eq_lem_28 A Z) (convexMeasureDef_462 W c (MatrixLinearNs370.mvpoly_poly_eq_lem_28 A Z)) := core_arithmetic_eq_lem_17170 c hi.2.1
  have IsSumZmodLePred8 := convex_measure_eq_lem_7224 (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0)) (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_462 W c (MatrixLinearNs370.mvpoly_poly_eq_lem_28 A Z)) (zeta ζ (E 0))
  rw [dist_self, add_zero, core_arithmetic_eq_of_zmod_lem_156 h u, convex_measure_eq_lem_5090 (zeta ζ A), ← core_arithmetic_ne_lem_104 h hE, zmod_eq_lem_1080, core_arithmetic_eq_lem_1776 h hE hi fL] at IsSumZmodLePred8
  have sq := pow_le_pow_left₀ dist_nonneg IsSumZmodLePred8 2
  rw [h.prod E _ _ _ _ _ hE hi coreArithmeticDef_1330 fL, h.add E _ _ hE, convex_measure_eq_lem_5090 (ζ E _), convex_measure_le_lem_3588, abs_le_lem_16, abs_le_lem_16,
    core_arithmetic_eq_lem_5878 h hA h_card_le_hyp_46, core_arithmetic_eq_lem_22922 h hA, core_arithmetic_eq_lem_22922 h (MatrixLinearNs370.convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 u)).1,
    ← convex_measure_eq_zero_lem_266 (_ ⊞₂ _), core_arithmetic_eq_lem_4848 h hE hi fL fL, convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266] at sq
  rw [zmod_eq_lem_1080]
  linarith

include h hE hq hi in
private theorem log_le_lem_1394 (hl : l₁ ≠ l₂) {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (zeta ζ (shift E q l₁ l₂ 0)) (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have q0 : (0 : ℝ) < q := by positivity
  have hN : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; linarith [mul_le_mul_of_nonneg_right hε' q0.le]
  have core_arithmetic_eq_lem_19336 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  obtain ⟨Y, h_step_hyp_10548, hA, h_card_le_hyp_46, hY, sum_ne_zero_of_abs_lem⟩ := abelian_heights_exists_lem_34 (N := p ^ n) hq hl (by exact_mod_cast hN) hi
  replace sum_ne_zero_of_abs_lem := sum_ne_zero_of_abs_lem.trans ((div_le_iff₀ q0).2 ((Nat.cast_pow p n).trans_le hε))
  set η := √(Real.binEntropy ε + 3 * ε * Real.log q)
  have coreArithmeticDef_620 : ∀ {H π a : ℝ}, H ≤ Real.binEntropy π + π * a → 0 ≤ π → π ≤ ε → 0 ≤ a → a ≤ 3 * Real.log q →
      √H ≤ η := fun hH h0 hπ ha ha' =>
    Real.sqrt_le_sqrt (hH.trans ((log_card_zmod_le_lem_10 h0 hπ hε' ha ha').trans_eq (by ring)))
  have back : MatrixLinearNs370.IsConvexMeasureEqPred184 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 Y (IsMvpolyPolyLtPred22 q l₂))
      (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun ω => (Y ω : ZMod (p ^ n))) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun ω => Y ω / p ^ n) (IsMvpolyPolyLtPred22 q l₂))) := fun ω ω' e => by
    simp only [MatrixLinearNs370.mvpoly_poly_eq_lem_28, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff'] at e ⊢
    exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), e.1, e.2.1, Nat.div_add_mod], e.2.2⟩
  have polynomial_rings_le_lem_1864 : MatrixLinearNs370.IsConvexMeasureEqPred184 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun ω => (Y ω : ZMod (p ^ n))) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun ω => Y ω / p ^ n) (IsMvpolyPolyLtPred22 q l₂)))
      (MatrixLinearNs370.mvpoly_poly_eq_lem_28 Y (IsMvpolyPolyLtPred22 q l₂)) := fun ω ω' e => by
    simp only [MatrixLinearNs370.mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
    simp only [e.1, e.2, and_self]
  have exact := convex_measure_le_of_zmod_lem_78 h hE hA h_card_le_hyp_46 (hY.mono (fun _ _ e => e) polynomial_rings_le_lem_1864) (3 / 2 * l)
  rw [show convexMeasureDef_462 W _ _ = convexMeasureDef_462 W _ (MatrixLinearNs370.mvpoly_poly_eq_lem_28 Y (IsMvpolyPolyLtPred22 q l₂)) from congrArg (_ • ·) (MatrixLinearNs370.convex_measure_eq_lem_5488 polynomial_rings_le_lem_1864 back)] at exact
  have artin_galois_eq_lem_1126 : MatrixLinearNs1134 (shift E q l₁ l₂ 0) := (MatrixLinearNs370.convex_measure_iff_lem_102.1 (prime_integral_eq_lem.1 (convex_measure_eq_lem_4406 hE hi).1)).1
  have h_step_hyp_21270 : MatrixLinearNs1134 fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω := (MatrixLinearNs370.convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 (MatrixLinearNs370.convex_measure_iff_lem_102.2
    ⟨hA, (MatrixLinearNs370.convex_measure_iff_lem_102.1 (prime_integral_eq_lem.1 hE)).1, hY.symm.mono (fun _ _ e => congrArg Prod.fst (polynomial_rings_le_lem_1864 _ _ e))
      fun _ _ e => congrFun e 0⟩))).1
  have derivDef_58 : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * η := by
    refine (core_arithmetic_le_of_zmod_lem_6 h artin_galois_eq_lem_1126 h_step_hyp_21270).trans (mul_le_mul_of_nonneg_left (coreArithmeticDef_620
      (MatrixLinearNs370.log_card_ne_lem_2 ((artin_galois_eq_lem_1126.1.mvpoly_poly_eq_lem_28 h_step_hyp_21270.1).comp fun x => x.1 - x.2) 0) (convex_measure_le_lem_3616 _)
      ((convex_measure_iff_lem_124 fun ω hω e => hω ?_).trans sum_ne_zero_of_abs_lem) (Real.log_natCast_nonneg _) ?_) (by positivity))
    · rw [ZMod.card]
      linarith [Real.log_le_log (by exact_mod_cast NeZero.pos (p ^ n)) hN]
    · simp [shift, e, add_comm]
  have abs_sum_le_of_matrix_det_lem : ∀ {Z : towerBound → ℕ}, (∀ ω, Z ω < q) → (Set.range (MatrixLinearNs370.mvpoly_poly_eq_lem_28 Z (IsMvpolyPolyLtPred22 q l₂))).ncard ≤ q ^ 2 := fun IsConvexMeasureExistsPred82 => by
    refine (Set.ncard_le_ncard (t := ↑(Finset.range q ×ˢ Finset.range q)) ?_).trans_eq (by simp [sq])
    rintro _ ⟨ω, rfl⟩
    simp [IsConvexMeasureExistsPred82 ω, zmod_lt_lem_14 hq]
  have log_le_lem_30 : Real.log (q ^ 2 : ℕ) ≤ 3 * Real.log q := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have polynomial_rings_prop_lem_664 : dist (convexMeasureDef_374 W l q l₁ l₂) (convexMeasureDef_462 W (3 / 2 * l) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 Y (IsMvpolyPolyLtPred22 q l₂))) ≤ 3 * l * η := by
    have h₁ := coreArithmeticDef_620 (MatrixLinearNs370.log_ne_of_ncard_lem hi.2.1 hY.2.1 (abs_sum_le_of_matrix_det_lem (zmod_lt_lem_14 hq l₁))) (convex_measure_le_lem_3616 _)
      ((convex_measure_iff_lem_124 fun ω hω e => hω (Prod.ext e rfl)).trans sum_ne_zero_of_abs_lem) (Real.log_natCast_nonneg _) log_le_lem_30
    have h₂ := coreArithmeticDef_620 (MatrixLinearNs370.log_ne_of_ncard_lem hY.2.1 hi.2.1 (abs_sum_le_of_matrix_det_lem h_step_hyp_10548)) (convex_measure_le_lem_3616 _)
      ((convex_measure_iff_lem_124 fun ω hω e => hω (Prod.ext e.symm rfl)).trans sum_ne_zero_of_abs_lem) (Real.log_natCast_nonneg _) log_le_lem_30
    have swap := MatrixLinearNs370.log_card_sum_le_lem_82 (hY.2.1.mvpoly_poly_eq_lem_28 hi.2.1) (Z' := MatrixLinearNs370.mvpoly_poly_eq_lem_28 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 Y (IsMvpolyPolyLtPred22 q l₂)))
      fun _ _ e => congrArg Prod.swap e
    replace h₂ := (Real.sqrt_le_sqrt (sub_le_sub_right swap _)).trans h₂
    refine (convex_measure_le_lem_496 W _ hi.2.1 hY.2.1).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (NNReal.coe_nonneg _)).trans_eq ?_)
    push_cast
    ring
  have polynomial_rings_exists_of_coeff_lem_6 : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have h_le_hyp_11736 : 0 ≤ n * κ := core_arithmetic_eq_lem_22922 h artin_galois_eq_lem_1126 ▸ sq_nonneg _
    have h₁ : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (tensorLiouvilleDef_20 ζ E) ≤ 3 * √(n * κ) := abs_le_of_sq_le_sq' (by
      rw [convex_measure_eq_of_zmod_lem_648 h hE, mul_pow, Real.sq_sqrt h_le_hyp_11736]; linarith) (by positivity) |>.2
    have h₂ : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_374 W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := abs_le_of_sq_le_sq' (by
      rw [(log_eq_lem_192 W l hq hl).1, mul_pow, mul_pow, Real.sq_sqrt core_arithmetic_eq_lem_19336]
      linarith [mul_nonneg (sq_nonneg (l : ℝ)) core_arithmetic_eq_lem_19336]) (by positivity) |>.2
    have h₃ := convex_measure_eq_lem_7224 (tensorLiouvilleDef_20 ζ E) (convexMeasureDef_374 W l q l₁ l₂) 0 0
    rw [convex_measure_eq_lem_2852] at h₃
    exact h₃.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have c₁ := convex_measure_le_lem_66 (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) (zeta ζ (shift E q l₁ l₂ 0))
    (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
  have c₂ := convex_measure_le_lem_66 (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂)
    (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_462 W (3 / 2 * l) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 Y (IsMvpolyPolyLtPred22 q l₂)))
  have dp := convex_measure_eq_lem_7224 (tensorLiouvilleDef_20 ζ E) (convexMeasureDef_374 W l q l₁ l₂) (tensorLiouvilleDef_20 ζ E) (convexMeasureDef_462 W (3 / 2 * l) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 Y (IsMvpolyPolyLtPred22 q l₂)))
  rw [dist_self, zero_add] at dp
  rw [convex_measure_eq_lem_500 (_ ⊞₂ _), convex_measure_eq_lem_500 (_ ⊞₂ _)] at c₁
  rw [sqrt_eq_lem_10 h h_step_hyp_21270] at c₂
  replace c₁ := c₁.trans (mul_le_mul polynomial_rings_exists_of_coeff_lem_6 derivDef_58 dist_nonneg (by positivity))
  replace c₂ := c₂.trans (mul_le_mul_of_nonneg_left (dp.trans polynomial_rings_prop_lem_664) (Real.sqrt_nonneg _))
  have pos₁ : 0 ≤ l * η * √(n * κ) := by positivity
  have pos₂ : 0 ≤ l * η * (l * √(Real.log q)) := by positivity
  push_cast at exact
  linarith

end h_step_hyp_62034

theorem convex_measure_le_of_zmod_lem_162 (h : ZmodZmodStruct ζ κ κ₁ l) {E : Fin 2 → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (primeDef_4 p (MatrixLinearNs1366 _) (fun v => matrixLinearDef_1552 ζ E v ⊞₂ IsMatrixLinearLePred W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨h_exp_le_hyp_114, hi'⟩ := convex_measure_eq_lem_4406 hE hi
  have IsSumZmodLePred8 := convex_measure_le_lem_66 (zeta ζ (shift E q l₁ l₂ 0)) (tensorLiouvilleDef_20 ζ (shift E q l₁ l₂) ⊞₂ convexMeasureDef_374 W l q l₁ l₂)
    (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂)
  rw [convex_measure_eq_lem_1126 h h_exp_le_hyp_114 hi', sqrt_eq_lem_10 h (MatrixLinearNs370.convex_measure_iff_lem_102.1 (prime_integral_eq_lem.1 h_exp_le_hyp_114)).1] at IsSumZmodLePred8
  linarith [log_le_lem_1394 h hE hq hi hl hε hε',
    mul_le_mul_of_nonneg_left (log_le_of_zmod_lem h hE hq hi hδ) (Real.sqrt_nonneg (n * κ))]

end PlacedTensorLiouville.Heights
