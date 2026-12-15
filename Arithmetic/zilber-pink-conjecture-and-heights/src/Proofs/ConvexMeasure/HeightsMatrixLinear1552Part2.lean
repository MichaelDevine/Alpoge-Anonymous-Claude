module
public import Proofs.ConvexMeasure.HeightsMvpolyPolyLtPart2
import Proofs.CoreArithmetic.ConvexMeasureNs320WeightsCoreArithmeticEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52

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
  funext v; fin_cases v <;> rfl

omit [NeZero p] in
private theorem zmod_eq_lem_1080 (E : Fin 2 → towerBound → ZMod (p ^ n)) : tensorLiouvilleDef_20 ζ E = ζ E (core_arithmetic_eq_lem_2052 n ![2, 1]) := rfl

private theorem convex_measure_eq_of_zmod_lem_490 (h : ZmodZmodStruct ζ κ κ₁ l) {E : Fin 2 → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    tensorLiouvilleDef_20 ζ E = zeta ζ (E 0) ⊞₂ (zeta ζ (E 0) ⊞₂ zeta ζ (E 1)) := by
  have e : (![2, 1] : Fin 2 → ℝ≥0) = Pi.single 0 1 + 1 := by
    funext v; fin_cases v <;> norm_num
  rw [zmod_eq_lem_1080, e, sum_le_lem_662, h.add _ _ _ hE, core_arithmetic_ne_lem_104 h hE, core_arithmetic_eq_of_zmod_lem_170 h hE]

private theorem convex_measure_eq_of_zmod_lem_648 (h : ZmodZmodStruct ζ κ κ₁ l) {E : Fin 2 → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (tensorLiouvilleDef_20 ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, zmod_eq_lem_1080, sum_eq_lem_2068 h hE]
  simp [Fin.sum_univ_two]
  norm_num

theorem convex_measure_prop_of_zmod_lem_264 (h : ZmodZmodStruct ζ κ κ₁ l) {E : Fin 2 → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    let hP := primeDef_4 p (MatrixLinearNs1366 _) (matrixLinearDef_1552 ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (tensorLiouvilleDef_20 ζ E) ^ 2 ≤ 5 * (n * κ) - CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem hP ^ 2 := by
  intro hP
  have h_step_hyp_24760 : MatrixLinearNs370.MatrixLinearNs1134 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (E 0) (E 1)) :=
    MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (finTwoArrowEquiv _)
  have three := convex_measure_le_lem_2454 W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  simp only at three
  rw [core_arithmetic_eq_of_zmod_lem_156 h h_step_hyp_24760, ← convex_measure_eq_of_zmod_lem_306] at three
  have sup := convex_measure_le_lem_3684 hP (zeta ζ (E 0)) (zeta ζ (E 0) ⊞₂ zeta ζ (E 1))
  rw [← convex_measure_eq_of_zmod_lem_490 h hE] at sup
  have le : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem hP ^ 2 ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 hP (tensorLiouvilleDef_20 ζ E) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 hP, CoreArithmeticNs3666.convex_measure_eq_lem_500 hP] at sup
    exact three.trans sup
  rw [CoreArithmeticNs3666.abs_le_lem_16, convex_measure_eq_of_zmod_lem_648 h hE]
  linarith

private def convexMeasureDef_740 (q l₁ l₂ : ℕ) : Fin 3 → towerBound → ℕ := ![IsMvpolyPolyLtPred22 q l₁, fun ω => IsMvpolyPolyLtPred22 q l₁ ω + IsMvpolyPolyLtPred22 q l₂ ω, IsMvpolyPolyLtPred22 q l₂]

private theorem convex_measure_eq_lem_5274 {q l₁ l₂ : ℕ} (v : Fin 3) :
    MatrixLinearNs370.IsConvexMeasureEqPred184 (convexMeasureDef_740 q l₁ l₂ v) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [convexMeasureDef_740, e₁, e₂]

private theorem convex_measure_eq_lem_1462 (q l₁ l₂ : ℕ) : MatrixLinearNs370.Loc (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)) := ⟨_, convex_measure_prop_lem_56⟩

omit [NeZero p] in
private theorem convex_measure_eq_lem_2608 {q l₁ l₂ : ℕ} :
    convexMeasureDef_374 W l q l₁ l₂ = convexMeasureDef_462 W (3 / 2 * l) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)) := rfl

private def shift (E : Fin 2 → towerBound → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : towerBound) : ZMod (p ^ n) :=
  E α ω + ![(IsMvpolyPolyLtPred22 q l₁ ω : ZMod (p ^ n)), IsMvpolyPolyLtPred22 q l₂ ω] α

omit [Fact p.Prime] in
private theorem convex_measure_eq_of_zmod_lem_122 {E : Fin 2 → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) (v : Fin 3) :
    MatrixLinearNs1134 (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) ∧
      MatrixLinearNs370.IsConvexMeasureEqPred184 (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) (fun ω α => E α ω) := by
  have u := MatrixLinearNs370.convex_measure_iff_lem_316.1 hE
  fin_cases v
  · exact ⟨u.1 0, fun ω ω' e => congrFun e 0⟩
  · exact ⟨(MatrixLinearNs370.convex_measure_iff_lem_102.1 (ConvexMeasureNs320.convex_measure_eq_lem_792 (ConvexMeasureNs320.prime_integral_eq_lem.1 hE))).1,
      fun ω ω' e => by
        have e₀ : E 0 ω = E 0 ω' := congrFun e 0
        have e₁ : E 1 ω = E 1 ω' := congrFun e 1
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [e₀, e₁]⟩
  · exact ⟨u.1 1, fun ω ω' e => congrFun e 1⟩

omit [Fact p.Prime] in
private theorem convex_measure_eq_lem_4406 {E : Fin 2 → towerBound → ZMod (p ^ n)} {q l₁ l₂ : ℕ} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (hi : Indep (fun ω α => E α ω) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂))) :
    (MatrixLinearNs1134 fun ω α => shift E q l₁ l₂ α ω) ∧
      Indep (fun ω α => shift E q l₁ l₂ α ω) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)) :=
  hi.wittSubspaceDef_454 hE fun z => Equiv.addRight ![(z.1 : ZMod (p ^ n)), z.2]

omit [Fact p.Prime] in
private theorem log_sum_ne_zero_lem {E : Fin 2 → towerBound → ZMod (p ^ n)} {q l₁ l₂ : ℕ} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (hi : Indep (fun ω α => E α ω) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂))) :
    ∃ g : SchemesCurvesNs400, (∀ α, convex_measure_eq_lem_1760 g (E α) = shift E q l₁ l₂ α) ∧
      convex_measure_eq_lem_1760 g (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)) = MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂) := by
  obtain ⟨g, h₁, h₂⟩ := MatrixLinearNs370.combinatorics_graph_eq_lem_4516 hE hi fun z => Equiv.addRight ![(z.1 : ZMod (p ^ n)), z.2]
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun h₁ ω) α, h₂⟩

private theorem convex_measure_eq_lem_1126 (h : ZmodZmodStruct ζ κ κ₁ l) {E : Fin 2 → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hi : Indep (fun ω α => E α ω) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂))) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (zeta ζ (E 0)) (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) = 2 * (n * κ) := by
  have e := core_arithmetic_eq_lem_4848 h hE hi (zmod_eq_zero_lem_6 _) (core_arithmetic_eq_lem_17170 (3 / 2 * l) (convex_measure_eq_lem_1462 q l₁ l₂))
    (core_arithmetic_eq_lem_2052 n (Pi.single 0 1)) (core_arithmetic_eq_lem_2052 n ![2, 1])
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_2852, CoreArithmeticNs3666.convex_measure_eq_zero_lem_578, add_zero, sum_eq_lem_2068 h hE, core_arithmetic_ne_lem_104 h hE] at e
  rw [convex_measure_eq_lem_2608,
    zmod_eq_lem_1080 (ζ := ζ) E, e]
  simp [Fin.sum_univ_two]

private theorem convex_measure_le_of_zmod_lem_78 (h : ZmodZmodStruct ζ κ κ₁ l) {E : Fin 2 → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {Δ : Type} {A : towerBound → ZMod (p ^ n)} {Z : towerBound → Δ} (hA : MatrixLinearNs1134 A) (h_card_le_hyp_46 : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 A Z)) (c : ℝ≥0) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (zeta ζ fun ω => A ω + E 0 ω) (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_462 W c (MatrixLinearNs370.mvpoly_poly_eq_lem_28 A Z)) ≤ c * (n * κ₁) := by
  have u0 : MatrixLinearNs1134 (E 0) := (MatrixLinearNs370.convex_measure_iff_lem_316.1 hE).1 0
  have i0 : Indep A (E 0) := (hi.mono (fun ω ω' e => congrFun e 0) (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7102 A Z)).symm
  have wittSubspaceDef_454 := core_arithmetic_eq_of_zmod_lem_156 h (MatrixLinearNs370.convex_measure_iff_lem_102.2 ⟨hA, u0, i0⟩)
  have h_step_hyp_32480 : MatrixLinearNs370.Loc (MatrixLinearNs370.mvpoly_poly_eq_lem_28 A Z) := hA.1.mvpoly_poly_eq_lem_28 h_card_le_hyp_46.2.1
  have coreArithmeticDef_1330 := zmod_eq_lem_262 h hA (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7102 A Z)
  have fL := core_arithmetic_eq_lem_17170 (W := W) c h_step_hyp_32480
  have both := core_arithmetic_eq_lem_4848 h hE hi coreArithmeticDef_1330 fL (core_arithmetic_eq_lem_2052 n (Pi.single 0 1)) (core_arithmetic_eq_lem_2052 n ![2, 1])
  have one := core_arithmetic_eq_lem_4848 h hE hi (zmod_eq_zero_lem_6 _) fL (core_arithmetic_eq_lem_2052 n (Pi.single 0 1)) (core_arithmetic_eq_lem_2052 n ![2, 1])
  rw [core_arithmetic_ne_lem_104 h hE, ← zmod_eq_lem_1080 (ζ := ζ) E, core_arithmetic_eq_lem_5878 h hA h_card_le_hyp_46] at both
  rw [core_arithmetic_ne_lem_104 h hE, ← zmod_eq_lem_1080 (ζ := ζ) E, CoreArithmeticNs3666.convex_measure_eq_lem_2852, CoreArithmeticNs3666.convex_measure_eq_zero_lem_578, add_zero] at one
  have sup := CoreArithmeticNs3666.convex_measure_le_lem_3684 (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_462 W c (MatrixLinearNs370.mvpoly_poly_eq_lem_28 A Z)) (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0))
  rw [wittSubspaceDef_454, CoreArithmeticNs3666.convex_measure_eq_lem_5090 (zeta ζ A), CoreArithmeticNs3666.convex_measure_eq_lem_500 _ (zeta ζ (E 0) ⊞₂ _), both,
    CoreArithmeticNs3666.convex_measure_eq_lem_500 _ (zeta ζ (E 0)), one, CoreArithmeticNs3666.convex_measure_eq_lem_500] at sup
  linarith

omit [NeZero p] in
private theorem log_sum_le_lem_140 {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (z : Fin 3 → W.M.F) :
    ∑ v, dist (z v ⊞₂ convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v)) (z v ⊞₂ IsMatrixLinearLePred W l q l₁ l₂ v) ≤ l * √(Real.log 2) := by
  have artin_galois_eq_lem_548 : ∀ v, dist (z v ⊞₂ convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v)) (z v ⊞₂ IsMatrixLinearLePred W l q l₁ l₂ v) ≤
      dist (convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v)) (convexMeasureDef_462 W l (convexMeasureDef_760 q l₁ l₂ v)) := fun v => by
    rw [convex_measure_lt_lem_390]
    simpa using CoreArithmeticNs3666.convex_measure_eq_lem_7224 (z v) (convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v)) (z v) (convexMeasureDef_462 W l (convexMeasureDef_760 q l₁ l₂ v))
  have h_step_hyp_58302 : MatrixLinearNs370.Loc (fun ω => IsMvpolyPolyLtPred22 q l₁ ω + IsMvpolyPolyLtPred22 q l₂ ω) := (convex_measure_eq_lem_1462 q l₁ l₂).convex_measure_eq_lem_7476 (convex_measure_eq_lem_5274 1)
  have h_step_hyp_5950 : MatrixLinearNs370.Loc fun ω => (IsMvpolyPolyLtPred22 q l₁ ω + IsMvpolyPolyLtPred22 q l₂ ω) % q := h_step_hyp_58302.comp (· % q)
  have h_step_hyp_18170 : MatrixLinearNs370.H (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun ω => IsMvpolyPolyLtPred22 q l₁ ω + IsMvpolyPolyLtPred22 q l₂ ω) fun ω => (IsMvpolyPolyLtPred22 q l₁ ω + IsMvpolyPolyLtPred22 q l₂ ω) % q) =
      MatrixLinearNs370.H (fun ω => IsMvpolyPolyLtPred22 q l₁ ω + IsMvpolyPolyLtPred22 q l₂ ω) :=
    le_antisymm (MatrixLinearNs370.log_card_sum_le_lem_82 h_step_hyp_58302 fun _ _ e => by simp only [MatrixLinearNs370.mvpoly_poly_eq_lem_28, e])
      (MatrixLinearNs370.log_card_sum_le_lem_82 (h_step_hyp_58302.mvpoly_poly_eq_lem_28 h_step_hyp_5950) (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _))
  have carry := ConvexMeasureNs320.log_le_lem_774 h_step_hyp_58302 (q := q) fun ω => by
    have := ConvexMeasureNs320.zmod_lt_lem_14 hq l₁ ω; have := ConvexMeasureNs320.zmod_lt_lem_14 hq l₂ ω; omega
  have mid : dist (convexMeasureDef_462 W l fun ω => IsMvpolyPolyLtPred22 q l₁ ω + IsMvpolyPolyLtPred22 q l₂ ω) (convexMeasureDef_462 W l fun ω => (IsMvpolyPolyLtPred22 q l₁ ω + IsMvpolyPolyLtPred22 q l₂ ω) % q) ≤
      l * √(Real.log 2) := by
    refine (convex_measure_le_lem_496 W l h_step_hyp_58302 h_step_hyp_5950).trans ?_
    rw [h_step_hyp_18170, sub_self, Real.sqrt_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt carry) l.2
  rw [Fin.sum_univ_three]
  have e0 := artin_galois_eq_lem_548 0
  have e1 := artin_galois_eq_lem_548 1
  have e2 := artin_galois_eq_lem_548 2
  simp only [convexMeasureDef_740, convexMeasureDef_760, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, dist_self] at e0 e1 e2 ⊢
  linarith [e1.trans mid]

private theorem convex_measure_eq_lem_3424 (h : ZmodZmodStruct ζ κ κ₁ l) {E : Fin 2 → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hi : Indep (fun ω α => E α ω) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂))) {g : SchemesCurvesNs400}
    (hg : ∀ α, convex_measure_eq_lem_1760 g (E α) = shift E q l₁ l₂ α)
    (hW : convex_measure_eq_lem_1760 g (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)) = MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)) (v : Fin 3) :
    g • (matrixLinearDef_1552 ζ E v ⊞₂ convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v)) = matrixLinearDef_1552 ζ E v ⊞₂ convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v) := by
  obtain ⟨hu, hf⟩ := convex_measure_eq_of_zmod_lem_122 hE v
  have polynomial_rings_eq_lem_358 : convex_measure_eq_lem_1760 g (convexMeasureDef_740 q l₁ l₂ v) = convexMeasureDef_740 q l₁ l₂ v := funext fun ω =>
    convex_measure_eq_lem_5274 v _ _ (congrFun hW ω)
  have h_step_hyp_58302 := (convex_measure_eq_lem_1462 q l₁ l₂).convex_measure_eq_lem_7476 (convex_measure_eq_lem_5274 (q := q) (l₁ := l₁) (l₂ := l₂) v)
  have ind : Indep (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) (convexMeasureDef_740 q l₁ l₂ v) := hi.mono hf (convex_measure_eq_lem_5274 v)
  have IsSumEqZeroPred6 : convex_measure_eq_lem_1760 g (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) =
      fun ω => ![E 0, fun ω => E 0 ω + E 1 ω, E 1] v ω + (convexMeasureDef_740 q l₁ l₂ v ω : ZMod (p ^ n)) := by
    have h0 := hg 0
    have h1 := hg 1
    funext ω
    have a0 := congrFun h0 ω
    have a1 := congrFun h1 ω
    simp only [convex_measure_eq_lem_1760, Function.comp_apply, shift] at a0 a1
    fin_cases v <;> simp [convexMeasureDef_740, a0, a1]
    ring
  have artinGaloisDef_98 : ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] v =
      zeta ζ (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) := by fin_cases v <;> rfl
  rw [MatrixLinearNs370.convex_measure_eq_lem_3814, convex_measure_eq_of_zmod_lem_306, convex_measure_le_lem_3772 W g l h_step_hyp_58302, polynomial_rings_eq_lem_358, artinGaloisDef_98, core_arithmetic_eq_lem_11646 h hu g, IsSumEqZeroPred6]
  exact core_arithmetic_eq_of_zmod_lem_232 h hu ind fun s : ℕ => (s : ZMod (p ^ n))

private theorem log_le_of_zmod_lem (h : ZmodZmodStruct ζ κ κ₁ l) {E : Fin 2 → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂))) {δ : ℝ}
    (hδ : dist (primeDef_4 p (MatrixLinearNs1366 _) (fun v => matrixLinearDef_1552 ζ E v ⊞₂ IsMatrixLinearLePred W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) ≤ δ) :
    dist (tensorLiouvilleDef_20 ζ (shift E q l₁ l₂) ⊞₂ convexMeasureDef_374 W l q l₁ l₂) (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := log_sum_ne_zero_lem hE hi
  have sum_ne_zero_of_abs_lem : dist (primeDef_4 p (MatrixLinearNs1366 _) (fun v => matrixLinearDef_1552 ζ E v ⊞₂ convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
      (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) ≤ δ + l * √(Real.log 2) := by
    have IsSumZmodLePred8 := (sum_le_of_inj_lem_14 W.mass p inj_lt_lem_28 (fun v => matrixLinearDef_1552 ζ E v ⊞₂ convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v))
      (fun v => matrixLinearDef_1552 ζ E v ⊞₂ IsMatrixLinearLePred W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p))).1.trans
      (log_sum_le_lem_140 hq (matrixLinearDef_1552 ζ E))
    linarith [dist_triangle
      (primeDef_4 p (MatrixLinearNs1366 _) (fun v => matrixLinearDef_1552 ζ E v ⊞₂ convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
      (primeDef_4 p (MatrixLinearNs1366 _) (fun v => matrixLinearDef_1552 ζ E v ⊞₂ IsMatrixLinearLePred W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂)]
  have h_step_hyp_61650 : g • primeDef_4 p (MatrixLinearNs1366 _) (fun v => matrixLinearDef_1552 ζ E v ⊞₂ convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) =
      primeDef_4 p (MatrixLinearNs1366 _) (fun v => matrixLinearDef_1552 ζ E v ⊞₂ convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) := by
    rw [convex_measure_eq_of_inj_lem_32 p W g inj_lt_lem_28]
    congr 1
    funext v
    exact convex_measure_eq_lem_3424 h hE hi hg hW v
  have h_step_hyp_1890 : g • (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) = tensorLiouvilleDef_20 ζ (shift E q l₁ l₂) ⊞₂ convexMeasureDef_374 W l q l₁ l₂ := by
    rw [MatrixLinearNs370.convex_measure_eq_lem_3814, zmod_eq_lem_1080 (ζ := ζ) E, h.zmod_eq_lem_226 E _ g hE,
      show (fun α => convex_measure_eq_lem_1760 g (E α)) = shift E q l₁ l₂ from funext hg,
      ← zmod_eq_lem_1080 (ζ := ζ) (shift E q l₁ l₂), convex_measure_eq_lem_2608,
      convex_measure_le_lem_3772 W g _ (convex_measure_eq_lem_1462 q l₁ l₂), hW]
  rw [← h_step_hyp_1890]
  have det_eq_lem_342 := dist_triangle (g • (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂))
    (g • primeDef_4 p (MatrixLinearNs1366 _) (fun v => matrixLinearDef_1552 ζ E v ⊞₂ convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
    (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂)
  rw [_root_.dist_smul, h_step_hyp_61650] at det_eq_lem_342
  linarith [dist_comm (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂)
    (primeDef_4 p (MatrixLinearNs1366 _) (fun v => matrixLinearDef_1552 ζ E v ⊞₂ convexMeasureDef_462 W l (convexMeasureDef_740 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))]

private theorem card_ncard_le_lem_8 {Z : towerBound → ℕ × ℕ} {q : ℕ} (h : ∀ ω, (Z ω).1 < q ∧ (Z ω).2 < q) :
    (Set.range Z).ncard ≤ q * q := by
  have sub : Set.range Z ⊆ ((Finset.range q ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro _ ⟨ω, rfl⟩
    simp [h ω]
  calc (Set.range Z).ncard ≤ ((Finset.range q ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).ncard :=
        Set.ncard_le_ncard sub (Finset.finite_toSet _)
    _ = q * q := by rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_range]

private theorem log_le_lem_160 {π ε a : ℝ} {q : ℕ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε' : ε ≤ 1 / 2) (ha : 0 ≤ a)
    (hab : a ≤ 3 * Real.log q) : Real.binEntropy π + π * a ≤ Real.binEntropy ε + 3 * ε * Real.log q := by
  linarith [ConvexMeasureNs320.log_card_zmod_le_lem_10 h0 h hε' ha hab]

private theorem log_le_lem_1394 (h : ZmodZmodStruct ζ κ κ₁ l) {E : Fin 2 → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)))
    {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (zeta ζ (shift E q l₁ l₂ 0)) (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have linear_recurrence_lt_lem_2 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have core_arithmetic_eq_lem_19336 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have Npos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hN : p ^ n ≤ q := by
    have : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; nlinarith
    exact_mod_cast this
  have h_le_hyp_6186 : ((p ^ n : ℕ) : ℝ) / q ≤ ε := by rw [div_le_iff₀ linear_recurrence_lt_lem_2]; push_cast; linarith
  obtain ⟨Y, h_step_hyp_10548, hA, h_card_le_hyp_46, h_step_hyp_43178, hpr⟩ := ConvexMeasureNs320.abelian_heights_exists_lem_34 (N := p ^ n) hq hl hN hi
  have polynomial_rings_eq_lem_5946 := hpr.trans h_le_hyp_6186
  have h_eq_hyp_3260 := convex_measure_eq_lem_1462 q l₁ l₂
  have val_fld_3066 : MatrixLinearNs370.Loc (MatrixLinearNs370.mvpoly_poly_eq_lem_28 Y (IsMvpolyPolyLtPred22 q l₂)) := h_step_hyp_43178.2.1
  have hi' : Indep (fun ω α => E α ω) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun ω => (Y ω : ZMod (p ^ n)))
      (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun ω => Y ω / p ^ n) (IsMvpolyPolyLtPred22 q l₂))) :=
    h_step_hyp_43178.mono (MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      simp [e₁, e₂]
  have cc : ((3 / 2 * l : ℝ≥0) : ℝ) = 3 / 2 * (l : ℝ) := by push_cast; ring
  have exact := convex_measure_le_of_zmod_lem_78 h hE hA h_card_le_hyp_46 hi' (3 / 2 * l)
  rw [cc] at exact
  have u0 : MatrixLinearNs1134 (E 0) := (MatrixLinearNs370.convex_measure_iff_lem_316.1 hE).1 0
  have us : MatrixLinearNs1134 (shift E q l₁ l₂ 0) := (MatrixLinearNs370.convex_measure_iff_lem_316.1 (convex_measure_eq_lem_4406 hE hi).1).1 0
  have i0 : Indep (fun ω => (Y ω : ZMod (p ^ n))) (E 0) :=
    (hi'.mono (fun _ _ e => congrFun e 0) (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _)).symm
  have h_step_hyp_62106 : MatrixLinearNs1134 fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω :=
    (MatrixLinearNs370.convex_measure_iff_lem_102.1 (ConvexMeasureNs320.convex_measure_eq_lem_792 (MatrixLinearNs370.convex_measure_iff_lem_102.2 ⟨hA, u0, i0⟩))).1
  set B := Real.binEntropy ε + 3 * ε * Real.log q with hB
  have d₁ : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * √B := by
    refine (core_arithmetic_le_of_zmod_lem_6 h us h_step_hyp_62106).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    have e : (fun ω => shift E q l₁ l₂ 0 ω - ((Y ω : ZMod (p ^ n)) + E 0 ω)) =
        fun ω => ((IsMvpolyPolyLtPred22 q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) := by
      funext ω
      simp only [shift, Matrix.cons_val_zero]
      ring
    have finrank_cont_deriv_eq_lem : MatrixLinearNs370.Loc fun ω => ((IsMvpolyPolyLtPred22 q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) :=
      (h_eq_hyp_3260.mvpoly_poly_eq_lem_28 val_fld_3066).comp fun x => ((x.1.1 : ℕ) : ZMod (p ^ n)) - (x.2.1 : ZMod (p ^ n))
    have coeffDef_22 : (MatrixLinearNs370.card_abs_prod_le_lem fun ω => ((IsMvpolyPolyLtPred22 q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) ≠ 0) ≤ ε :=
      (ConvexMeasureNs320.convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem heq => coeff_ne_zero_of_val_lem (by rw [heq, sub_self])).trans polynomial_rings_eq_lem_5946
    rw [e]
    refine (MatrixLinearNs370.log_card_ne_lem_2 finrank_cont_deriv_eq_lem 0).trans (log_le_lem_160 (ConvexMeasureNs320.convex_measure_le_lem_3616 _) coeffDef_22 hε' ?_ ?_)
    · exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    · rw [ZMod.card]
      have : Real.log ((p ^ n : ℕ) : ℝ) ≤ Real.log q := Real.log_le_log (by exact_mod_cast Nat.pos_of_neZero _)
        (by exact_mod_cast hN)
      linarith

  have h_eq_hyp_302 := convex_measure_eq_of_zmod_lem_648 h hE
  have h_le_hyp_11736 : 0 ≤ (n : ℝ) * κ := by nlinarith [sq_nonneg (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (tensorLiouvilleDef_20 ζ E))]
  have sum_exists_of_lin_indep_lem := (log_eq_lem_192 W l hq hl).1
  have h_step_hyp_9846 := Real.sq_sqrt h_le_hyp_11736
  have sq := Real.sq_sqrt core_arithmetic_eq_lem_19336
  have IsPrimeCardLePred : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have det_eq_lem_342 : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) ≤ CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (tensorLiouvilleDef_20 ζ E) + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_374 W l q l₁ l₂) := by
      have := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (tensorLiouvilleDef_20 ζ E) (convexMeasureDef_374 W l q l₁ l₂) 0 0
      rwa [CoreArithmeticNs3666.convex_measure_eq_lem_2852] at this
    have a : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (tensorLiouvilleDef_20 ζ E) ≤ 3 * √(n * κ) := by
      refine (pow_le_pow_iff_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).1 ?_
      rw [h_eq_hyp_302, mul_pow, h_step_hyp_9846]
      linarith
    have b : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_374 W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := by
      refine (pow_le_pow_iff_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).1 ?_
      rw [sum_exists_of_lin_indep_lem, mul_pow, mul_pow, sq]
      have X := mul_nonneg (sq_nonneg (l : ℝ)) core_arithmetic_eq_lem_19336
      linarith
    linarith
  have h_step_hyp_53880 : convexMeasureDef_462 W (3 / 2 * l) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun ω => (Y ω : ZMod (p ^ n)))
      (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun ω => Y ω / p ^ n) (IsMvpolyPolyLtPred22 q l₂))) = convexMeasureDef_462 W (3 / 2 * l) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 Y (IsMvpolyPolyLtPred22 q l₂)) := by
    unfold convexMeasureDef_462
    refine congrArg _ (MatrixLinearNs370.convex_measure_eq_lem_5488 (fun ω ω' e => ?_) fun ω ω' e => ?_)
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      simp [e₁, e₂]
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      obtain ⟨e₃, e₄⟩ := Prod.mk.inj e₂
      have v : ((Y ω : ℕ) : ZMod (p ^ n)).val = ((Y ω' : ℕ) : ZMod (p ^ n)).val := congrArg ZMod.val e₁
      simp only [ZMod.val_natCast] at v
      simp only [MatrixLinearNs370.mvpoly_poly_eq_lem_28, Prod.mk.injEq]
      have e₅ : Y ω / p ^ n = Y ω' / p ^ n := e₃
      exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), ← Nat.div_add_mod (Y ω') (p ^ n), e₅, v], e₄⟩
  have h_ne_hyp_328 : (MatrixLinearNs370.card_abs_prod_le_lem fun ω => MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂) ω ≠ MatrixLinearNs370.mvpoly_poly_eq_lem_28 Y (IsMvpolyPolyLtPred22 q l₂) ω) ≤ ε :=
    (ConvexMeasureNs320.convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem heq => coeff_ne_zero_of_val_lem (by simp [MatrixLinearNs370.mvpoly_poly_eq_lem_28, heq])).trans polynomial_rings_eq_lem_5946
  have h_ne_hyp_222 : (MatrixLinearNs370.card_abs_prod_le_lem fun ω => MatrixLinearNs370.mvpoly_poly_eq_lem_28 Y (IsMvpolyPolyLtPred22 q l₂) ω ≠ MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂) ω) ≤ ε :=
    (ConvexMeasureNs320.convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem heq => coeff_ne_zero_of_val_lem (by simp [MatrixLinearNs370.mvpoly_poly_eq_lem_28, heq])).trans polynomial_rings_eq_lem_5946
  have lq : Real.log ((q * q : ℕ) : ℝ) ≤ 3 * Real.log q := by
    push_cast
    rw [Real.log_mul linear_recurrence_lt_lem_2.ne' linear_recurrence_lt_lem_2.ne']
    linarith
  have h_step_hyp_11422 : 0 ≤ Real.log ((q * q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
  have convexMeasureDef_68 := card_ncard_le_lem_8 (Z := MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)) fun ω =>
    ⟨ConvexMeasureNs320.zmod_lt_lem_14 hq l₁ ω, ConvexMeasureNs320.zmod_lt_lem_14 hq l₂ ω⟩
  have cardDef_120 := card_ncard_le_lem_8 (Z := MatrixLinearNs370.mvpoly_poly_eq_lem_28 Y (IsMvpolyPolyLtPred22 q l₂)) fun ω => ⟨h_step_hyp_10548 ω, ConvexMeasureNs320.zmod_lt_lem_14 hq l₂ ω⟩
  have swap : MatrixLinearNs370.H (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 Y (IsMvpolyPolyLtPred22 q l₂))) =
      MatrixLinearNs370.H (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 Y (IsMvpolyPolyLtPred22 q l₂)) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂))) :=
    le_antisymm (MatrixLinearNs370.log_card_sum_le_lem_82 (val_fld_3066.mvpoly_poly_eq_lem_28 h_eq_hyp_3260) fun _ _ e => by
        simp only [MatrixLinearNs370.mvpoly_poly_eq_lem_28] at e ⊢; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
      (MatrixLinearNs370.log_card_sum_le_lem_82 (h_eq_hyp_3260.mvpoly_poly_eq_lem_28 val_fld_3066) fun _ _ e => by
        simp only [MatrixLinearNs370.mvpoly_poly_eq_lem_28] at e ⊢; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
  have t₁ := (MatrixLinearNs370.log_ne_of_ncard_lem h_eq_hyp_3260 val_fld_3066 convexMeasureDef_68).trans (log_le_lem_160 (ConvexMeasureNs320.convex_measure_le_lem_3616 _) h_ne_hyp_328 hε' h_step_hyp_11422 lq)
  have t₂ := (MatrixLinearNs370.log_ne_of_ncard_lem val_fld_3066 h_eq_hyp_3260 cardDef_120).trans (log_le_lem_160 (ConvexMeasureNs320.convex_measure_le_lem_3616 _) h_ne_hyp_222 hε' h_step_hyp_11422 lq)
  rw [← swap] at t₂
  have coeffDef_30 : dist (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂)
      (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_462 W (3 / 2 * l) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun ω => (Y ω : ZMod (p ^ n)))
      (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun ω => Y ω / p ^ n) (IsMvpolyPolyLtPred22 q l₂)))) ≤ 3 * l * √B := by
    refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, zero_add, h_step_hyp_53880, convex_measure_eq_lem_2608]
    refine (convex_measure_le_lem_496 W _ h_eq_hyp_3260 val_fld_3066).trans ?_
    rw [cc]
    have s₁ := Real.sqrt_le_sqrt t₁
    have s₂ := Real.sqrt_le_sqrt t₂
    have : (0 : ℝ) ≤ 3 / 2 * l := by positivity
    calc 3 / 2 * (l : ℝ) * (_ + _) ≤ 3 / 2 * l * (√B + √B) := mul_le_mul_of_nonneg_left (add_le_add s₁ s₂) this
      _ = 3 * l * √B := by ring
  have q₁ := CoreArithmeticNs3666.convex_measure_le_lem_486 (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
    (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) 0
  have q₂ := CoreArithmeticNs3666.convex_measure_le_lem_486 (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) 0 (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂)
    (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_462 W (3 / 2 * l) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun ω => (Y ω : ZMod (p ^ n)))
      (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun ω => Y ω / p ^ n) (IsMvpolyPolyLtPred22 q l₂))))
  simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_128, CoreArithmeticNs3666.convex_measure_eq_zero_lem_578, sub_zero, add_zero] at q₁ q₂
  have IsCombinatoricsGraphLePred60 : dist (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) 0 = √(n * κ) := sqrt_eq_lem_10 h h_step_hyp_62106
  rw [IsCombinatoricsGraphLePred60] at q₂
  have m₁ := mul_le_mul d₁ IsPrimeCardLePred (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (by positivity)
  have m₂ := mul_le_mul_of_nonneg_left coeffDef_30 (Real.sqrt_nonneg (n * κ))
  have e₁ : 0 ≤ (l : ℝ) * √B * √(n * κ) := by positivity
  have e₂ : 0 ≤ (l : ℝ) * √B * (l * √(Real.log q)) := by positivity
  have hd : dist (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) 0 = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) := rfl
  rw [hd] at q₁
  have f₁ : CoreArithmeticNs3666.tensorLiouvilleDef_126 (zeta ζ (shift E q l₁ l₂ 0)) (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      4 * l * √B * (3 * (√(n * κ) + l * √(Real.log q))) + √(n * κ) * (3 * l * √B) := by
    linarith
  have f₂ : 4 * l * √B * (3 * (√(n * κ) + l * √(Real.log q))) + √(n * κ) * (3 * l * √B) ≤
      30 * l * √B * (√(n * κ) + l * √(Real.log q)) := by
    ring_nf
    ring_nf at e₁ e₂
    linarith
  linarith

theorem convex_measure_le_of_zmod_lem_162 (h : ZmodZmodStruct ζ κ κ₁ l) {E : Fin 2 → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (primeDef_4 p (MatrixLinearNs1366 _) (fun v => matrixLinearDef_1552 ζ E v ⊞₂ IsMatrixLinearLePred W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨hs, his⟩ := convex_measure_eq_lem_4406 hE hi
  have lower := convex_measure_eq_lem_1126 h hs his
  have upper := log_le_lem_1394 h hE hq hl hi hε hε'
  have four := log_le_of_zmod_lem h hE hq hi hδ
  have convexMeasureDef_116 := CoreArithmeticNs3666.convex_measure_le_lem_486 (zeta ζ (shift E q l₁ l₂ 0)) 0 (tensorLiouvilleDef_20 ζ (shift E q l₁ l₂) ⊞₂ convexMeasureDef_374 W l q l₁ l₂)
    (tensorLiouvilleDef_20 ζ E ⊞₂ convexMeasureDef_374 W l q l₁ l₂)
  simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_578, sub_zero, add_zero] at convexMeasureDef_116
  have IsCombinatoricsGraphLePred60 : dist (zeta ζ (shift E q l₁ l₂ 0)) 0 = √(n * κ) := sqrt_eq_lem_10 h ((MatrixLinearNs370.convex_measure_iff_lem_316.1 hs).1 0)
  rw [IsCombinatoricsGraphLePred60] at convexMeasureDef_116
  have m := mul_le_mul_of_nonneg_left four (Real.sqrt_nonneg (n * κ))
  linarith

end PlacedTensorLiouville.Heights
