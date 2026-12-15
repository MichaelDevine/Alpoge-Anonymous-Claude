module

public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEq
import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs3634
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ Θ Γ' Δ' : Type}

def ConvexMeasureNs250 [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x : (towerBound → Γ) → W.M.F) (Z : towerBound → Δ) (f : Δ → Γ)
    (y : W.M.F) : Prop :=
  ∀ E, MatrixLinearNs1134 E → Indep E Z → dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ
def IsConvexMeasureLePred118 [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x y : (towerBound → Γ) → W.M.F) : Prop :=
  ∀ E E', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') → dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ
def Le [Fintype Γ] [AddCommGroup Γ] (x y : (towerBound → Γ) → W.M.F) : Prop :=
  ∀ E E', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') → x (fun ω => E ω + E' ω) ⊞₂ y E' = x E ⊞₂ y E'
structure ConvexMeasureStruct116 [Fintype Γ] (x : (towerBound → Γ) → W.M.F) : Prop where
  eqv : Eqv x
  coreArithmeticDef_824 : ∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs14 (x E)

variable [W.IsDense]
private theorem convex_measure_eq_lem_2544 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x)
    (hy : ConvexMeasureConeNs2 Z' y) (hu : ConvexMeasureConeNs2 Z' u) : tensorLiouvilleDef_126 (x ⊞₂ y) u = tensorLiouvilleDef_126 y u := by
  have zero : ConvexMeasureConeNs14 (0 : W.M.F) := fun p _ => (convex_measure_eq_zero_lem_578 p).le
  simpa using (convex_measure_eq_lem_7626 h hN zero ((convex_measure_eq_lem_2852 x).symm ▸ hN) hx (closed_abs_eq_lem_2 Z).1.zero hy hu).2.1

private theorem convex_measure_le_of_disjoint_lem_8 {I I' : Finset CombinatoricsGraphNs16} (hd : Disjoint I I') {Z : towerBound → Γ} {Z' : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) (hZ' : DependsOn Z' (I' : Set CombinatoricsGraphNs16)) {x y u : W.M.F} (hx : ConvexMeasureConeNs26 I x)
    (hy : ConvexMeasureConeNs26 I' y) (hN : ConvexMeasureConeNs14 x) (hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z Z') u) :
    dist x (absDef_484 Z x) - norm_integral_eq_of_measurable_lem (absDef_564 y) ≤ dist (x ⊞₂ y) u := by
  have cc := (closed_abs_eq_lem_2 (X := W.M.F) Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2
  have IsSumZmodLePred8 := (convex_measure_exists_lem_332 ((closed_disjoint_abs_exists_lem (X := W.M.F) I).1.convex_measure_eq_of_closed_lem (closed_disjoint_abs_exists_lem I).2)).dist_le_mul (x ⊞₂ y) u
  change dist (absDef_310 I _) (absDef_310 I _) ≤ _ at IsSumZmodLePred8
  rw [core_arithmetic_eq_of_disjoint_lem_20 hd hN hx hy, convex_measure_eq_of_disjoint_lem_10 hd IsConvexMeasureExistsPred82 hZ' hu, NNReal.coe_one, one_mul] at IsSumZmodLePred8
  have sum_ne_zero_of_abs_lem : dist x (absDef_484 Z x) ≤ dist x (absDef_484 Z u) := convex_measure_le_lem_2912 cc x (abelian_heights_mem_of_submodule_lem_2 cc u)
  have det_eq_lem_342 := dist_triangle x (x ⊞₂ absDef_564 y) (absDef_484 Z u)
  rw [convex_measure_le_lem_3588] at det_eq_lem_342
  linarith

theorem convex_measure_le_of_disjoint_lem_10 {I I' : Finset CombinatoricsGraphNs16} (hd : Disjoint I I') {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16))
    (hZ' : DependsOn Z' (I' : Set CombinatoricsGraphNs16)) {x y : W.M.F} (hx : ConvexMeasureConeNs26 I x) (hy : ConvexMeasureConeNs26 I' y) (hN : ConvexMeasureConeNs14 x)
    (hN₀ : ConvexMeasureConeNs14 (absDef_484 Z x)) : dist (absDef_484 (mvpoly_poly_eq_lem_28 Z Z') (x ⊞₂ y)) (absDef_484 Z x ⊞₂ absDef_484 Z' y) ^ 2 ≤
      2 * dist x (absDef_484 Z x) * norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 Z' y)) := by
  obtain ⟨cone, closed⟩ := closed_abs_eq_lem_2 (X := W.M.F) (mvpoly_poly_eq_lem_28 Z Z')
  obtain ⟨fx, matrixLinearDef_1608, -⟩ := convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 x
  obtain ⟨polynomial_rings_eq_lem_7266, IsMatrixSumEqPred2, -⟩ := convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 Z').1 (closed_abs_eq_lem_2 Z').2 y
  have polynomialRingsDef_452 := core_arithmetic_eq_of_closed_lem (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 x
  change ConvexMeasureConeNs2 Z (absDef_484 Z x) at fx
  change ConvexMeasureConeNs2 Z' (absDef_484 Z' y) at polynomial_rings_eq_lem_7266
  change tensorLiouvilleDef_126 x (absDef_484 Z x) = norm_integral_eq_of_measurable_lem (absDef_484 Z x) ^ 2 at matrixLinearDef_1608
  change tensorLiouvilleDef_126 y (absDef_484 Z' y) = norm_integral_eq_of_measurable_lem (absDef_484 Z' y) ^ 2 at IsMatrixSumEqPred2
  change _ = norm_integral_eq_of_measurable_lem (absDef_484 Z x) ^ 2 + dist x (absDef_484 Z x) ^ 2 at polynomialRingsDef_452
  generalize hx₀ : absDef_484 Z x = x₀ at *
  generalize hy₀ : absDef_484 Z' y = y₀ at *
  have h_eq_hyp_5056 := fx.convex_measure_prop_lem_1182 IsConvexMeasureExistsPred82
  have artin_galois_eq_lem_1854 := polynomial_rings_eq_lem_7266.convex_measure_prop_lem_1182 hZ'
  have step₁ : norm_integral_eq_of_measurable_lem (absDef_484 (mvpoly_poly_eq_lem_28 Z Z') (x ⊞₂ y)) ≤ norm_integral_eq_of_measurable_lem (absDef_484 (mvpoly_poly_eq_lem_28 Z Z') (x ⊞₂ y₀)) :=
    core_arithmetic_le_of_closed_lem cone closed fun u hu => hy₀ ▸ core_arithmetic_le_of_disjoint_lem_10 hd hZ' hN hx hy fun g J hg r matrix_eq_zero_lem_168 =>
      hu g (funext fun ω => Prod.ext (congrFun (Renaming.combinatorics_graph_eq_of_disjoint_lem_20 r matrix_eq_zero_lem_168 IsConvexMeasureExistsPred82) ω) (congrFun hg ω))
  have log_eventually_lem_8 := convex_measure_le_of_disjoint_lem_8 hd IsConvexMeasureExistsPred82 hZ' hx artin_galois_eq_lem_1854 hN (abelian_heights_mem_of_submodule_lem_2 (cone.convex_measure_eq_of_closed_lem closed) (x ⊞₂ y₀))
  have polynomial_rings_eq_of_mvpoly_poly_lem_1356 := core_arithmetic_eq_of_closed_lem cone closed (x ⊞₂ y₀)
  rw [hx₀] at log_eventually_lem_8
  rw [convex_measure_le_lem_3988, convex_measure_eq_zero_of_disjoint_lem_2 hd hN hx artin_galois_eq_lem_1854] at polynomial_rings_eq_of_mvpoly_poly_lem_1356
  have step₂ : norm_integral_eq_of_measurable_lem (absDef_484 (mvpoly_poly_eq_lem_28 Z Z') (x ⊞₂ y₀)) ^ 2 ≤
      norm_integral_eq_of_measurable_lem x₀ ^ 2 + norm_integral_eq_of_measurable_lem y₀ ^ 2 + 2 * dist x x₀ * norm_integral_eq_of_measurable_lem (absDef_564 y₀) := by
    have a₀ : 0 ≤ dist x x₀ := dist_nonneg
    have b₀ := convex_measure_eq_zero_lem_728 (absDef_564 y₀)
    have d₀ : 0 ≤ dist (x ⊞₂ y₀) (proj {y | ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z Z') y} (x ⊞₂ y₀)) := dist_nonneg
    rw [absDef_484]
    rcases le_total (dist x x₀) (norm_integral_eq_of_measurable_lem (absDef_564 y₀)) with h | h <;> nlinarith
  have h_le_hyp_6930 : norm_integral_eq_of_measurable_lem x₀ ^ 2 + norm_integral_eq_of_measurable_lem y₀ ^ 2 ≤ tensorLiouvilleDef_126 (x ⊞₂ y) (x₀ ⊞₂ y₀) := by
    have h₁ := convex_measure_le_lem_3684 (x ⊞₂ y) x₀ y₀
    have h₂ := convex_measure_le_lem_3684 x₀ x y
    have h₃ := convex_measure_le_lem_3684 y₀ x y
    rw [convex_measure_eq_zero_of_disjoint_lem_2 hd hN₀ h_eq_hyp_5056 hy, convex_measure_eq_lem_500 x₀, convex_measure_eq_lem_500 x₀] at h₂
    rw [convex_measure_eq_lem_500 y₀, convex_measure_eq_lem_500 y₀, convex_measure_eq_lem_500 y₀, convex_measure_eq_zero_of_disjoint_lem_2 hd hN hx artin_galois_eq_lem_1854] at h₃
    linarith
  have mem : x₀ ⊞₂ y₀ ∈ {v : W.M.F | ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z Z') v} :=
    cone.box _ (fx.mono (convex_measure_eq_lem_7102 Z Z')) _ (polynomial_rings_eq_lem_7266.mono (inj_eq_lem_156 Z Z'))
  have sum_ne_zero_of_abs_lem := (convex_measure_le_of_closed_lem cone closed (x ⊞₂ y)).2.2.2.2 _ mem
  rw [convex_measure_le_lem_3988, convex_measure_eq_zero_of_disjoint_lem_2 hd hN₀ h_eq_hyp_5056 artin_galois_eq_lem_1854, dist_comm] at sum_ne_zero_of_abs_lem
  have sq := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) step₁ 2
  rw [absDef_484] at sq ⊢
  linarith
theorem convex_measure_le_lem_634 {Z₁ : towerBound → Γ'} {Z₂ : towerBound → Δ'} (h : Indep Z₁ Z₂) {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z Z₁)
    (hZ' : IsConvexMeasureEqPred184 Z' Z₂) {x y : W.M.F} (hx : ConvexMeasureConeNs2 Z₁ x) (hy : ConvexMeasureConeNs2 Z₂ y) (hN : ConvexMeasureConeNs14 x) (hN₀ : ConvexMeasureConeNs14 (absDef_484 Z x)) :
    dist (absDef_484 (mvpoly_poly_eq_lem_28 Z Z') (x ⊞₂ y)) (absDef_484 Z x ⊞₂ absDef_484 Z' y) ^ 2 ≤
      2 * dist x (absDef_484 Z x) * norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 Z' y)) := by
  obtain ⟨g, I, I', hd, h₁, h₂⟩ := disjoint_exists_lem_48 h
  have := convex_measure_le_of_disjoint_lem_10 hd (combinatorics_graph_prop_lem_972 h₁ (core_arithmetic_exists_lem_398 IsConvexMeasureExistsPred82 g)) (combinatorics_graph_prop_lem_972 h₂ (core_arithmetic_exists_lem_398 hZ' g))
    ((hx.smul g).convex_measure_prop_lem_1182 h₁) ((hy.smul g).convex_measure_prop_lem_1182 h₂) (hN.g g) (convex_measure_eq_lem_4778 g Z x ▸ hN₀.g g)
  rwa [← convex_measure_eq_lem_3814, ← convex_measure_eq_lem_4778, ← convex_measure_eq_lem_4778, ← convex_measure_eq_lem_3814, (convex_measure_eq_lem_3160 g _).1, _root_.dist_smul g,
    show mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g Z) (convex_measure_eq_lem_1760 g Z') = convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 Z Z') from rfl, ← convex_measure_eq_lem_4778, _root_.dist_smul g] at this
omit [W.IsDense] in
private theorem convex_measure_le_lem_3762 {Z : towerBound → Γ} {x : W.M.F} (h : ConvexMeasureConeNs2 Z x) : absDef_484 Z x = x :=
  convex_measure_mem_lem_500 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2) h
theorem convex_measure_eq_lem_5218 {Z₁ : towerBound → Γ} {Z₃ : towerBound → Θ} {Z : towerBound → Γ'} (h : Indep Z₁ Z₃) (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z Z₃) {x₁ u : W.M.F}
    (n₁ : ConvexMeasureConeNs14 x₁) (f₁ : ConvexMeasureConeNs2 Z₁ x₁) (hu : ConvexMeasureConeNs2 Z₃ u) : absDef_484 (mvpoly_poly_eq_lem_28 Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ absDef_484 Z u := by
  have := convex_measure_le_lem_634 h (core_arithmetic_eq_lem_17244 Z₁) IsConvexMeasureExistsPred82 f₁ hu n₁ ((convex_measure_le_lem_3762 f₁).symm ▸ n₁)
  rw [convex_measure_le_lem_3762 f₁, dist_self, mul_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
theorem convex_measure_eq_lem_982 {Z₂ : towerBound → Δ} {Z₃ : towerBound → Θ} {Z : towerBound → Γ'} (h : Indep Z₂ Z₃) (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z Z₃) {x₂ u : W.M.F}
    (n₂ : ConvexMeasureConeNs14 x₂) (f₂ : ConvexMeasureConeNs2 Z₂ x₂) (hu : ConvexMeasureConeNs2 Z₃ u) : absDef_484 Z (x₂ ⊞₂ u) = absDef_484 Z u :=
  convex_measure_eq_of_closed_lem_2 (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 fun _ core_arithmetic_eq_lem_15176 => convex_measure_eq_lem_2544 h n₂ f₂ hu (ConvexMeasureConeNs2.mono core_arithmetic_eq_lem_15176 IsConvexMeasureExistsPred82)
theorem convex_measure_eq_lem_1420 {Z₁ : towerBound → Γ} {Z₂ : towerBound → Δ} {Z₃ : towerBound → Θ} {Z : towerBound → Γ'} (h₁ : Indep Z₁ (mvpoly_poly_eq_lem_28 Z₂ Z₃)) (h₂ : Indep Z₂ Z₃)
    (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z Z₃) {x₁ x₂ u : W.M.F} (n₁ : ConvexMeasureConeNs14 x₁) (f₁ : ConvexMeasureConeNs2 Z₁ x₁) (n₂ : ConvexMeasureConeNs14 x₂) (f₂ : ConvexMeasureConeNs2 Z₂ x₂)
    (hu : ConvexMeasureConeNs2 Z₃ u) : absDef_484 (mvpoly_poly_eq_lem_28 Z₁ Z) (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ absDef_484 Z u := by
  rw [convex_measure_eq_lem_5218 h₁ (fun _ _ e => IsConvexMeasureExistsPred82 _ _ (congrArg Prod.snd e)) n₁ f₁
    ((closed_abs_eq_lem_2 _).1.box _ (f₂.mono (convex_measure_eq_lem_7102 Z₂ Z₃)) _ (hu.mono (inj_eq_lem_156 Z₂ Z₃))), convex_measure_eq_lem_982 h₂ IsConvexMeasureExistsPred82 n₂ f₂ hu]

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
theorem val_iff_lem {x y : (towerBound → Γ) → W.M.F} : Le x y ↔ IsConvexMeasureLePred118 0 x y := by simp only [Le, IsConvexMeasureLePred118, dist_le_zero]
omit [W.IsDense] in
theorem convex_measure_iff_lem_148 {δ : ℝ} {x y : (towerBound → Γ) → W.M.F} : IsConvexMeasureLePred118 δ x y ↔ ∀ E', MatrixLinearNs1134 E' → ConvexMeasureNs250 δ x E' id (y E') :=
  ⟨fun h E' h_exp_le_hyp_114 E hE hi => h E E' (convex_measure_iff_lem_102.2 ⟨hE, h_exp_le_hyp_114, hi⟩),
    fun h E E' hE => let ⟨a, b, c⟩ := convex_measure_iff_lem_102.1 hE; h E' b E a c⟩
omit [W.IsDense] in
theorem convex_measure_prop_lem_796 {δ : ℝ} {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {Z : towerBound → Δ} {f : Δ → Γ} {y : W.M.F}
    (hy : ConvexMeasureConeNs2 Z y) {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : ConvexMeasureNs250 δ x Z f y := by
  intro E' h_exp_le_hyp_114 hi'
  obtain ⟨g, rfl, keep⟩ := CoreArithmeticNs3634.convex_measure_eq_lem_6604 hE h_exp_le_hyp_114 hi hi'
  rw [← _root_.dist_smul g, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, hy g keep, hx g E hE, hx g _ (shift hE hi f).1] at h
  have IsSumEqZeroPred6 : convex_measure_eq_lem_1760 g (fun ω => E ω + f (Z ω)) = fun ω => convex_measure_eq_lem_1760 g E ω + f (convex_measure_eq_lem_1760 g Z ω) := rfl
  rwa [IsSumEqZeroPred6, keep] at h
omit [W.IsDense] in
theorem Le.smul {x y : (towerBound → Γ) → W.M.F} (h : Le x y) (c : ℝ≥0) : Le (fun E => c • x E) fun E => c • y E :=
  fun E E' hE => by rw [← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, h E E' hE]
omit [W.IsDense] in
theorem convex_measure_eq_lem_2336 : Le (IsMvpolyPolyIdealEqZeroPred12 W : (towerBound → Γ) → W.M.F) (IsMvpolyPolyIdealEqZeroPred12 W) := fun E E' hE => by
  obtain ⟨u, -, ind⟩ := convex_measure_iff_lem_102.1 hE
  rw [← (convex_measure_eq_zero_lem_1022 ind).1, ← (convex_measure_eq_zero_lem_1022 (shift u ind fun c => c).2).1]
  exact convex_measure_eq_lem_5488 (convex_measure_exists_lem_434 (fun p : Γ × Γ => (p.1 + p.2, p.2)) (mvpoly_poly_eq_lem_28 E E')) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂
set_option linter.unusedSectionVars false in
omit [W.IsDense] in
theorem convex_measure_eq_lem_1964 : ConvexMeasureStruct116 (IsMvpolyPolyIdealEqZeroPred12 W : (towerBound → Γ) → W.M.F) := ⟨convex_measure_eq_zero_lem_496, fun _ hE => convex_measure_eq_lem_3042 hE.1⟩
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.polynomial_rings_eq_zero_lem_4 {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : Le x y) (m : ℕ) {E E' : towerBound → Γ}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  obtain ⟨u, u', ind⟩ := convex_measure_iff_lem_102.1 hE
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨v, matrix_linear_ne_zero_lem_490⟩ := shift u ind (m • ·)
    simp only [succ_nsmul, ← add_assoc]
    exact (h _ E' (convex_measure_iff_lem_102.2 ⟨v, u', matrix_linear_ne_zero_lem_490⟩)).trans ih
theorem ConvexMeasureNs250.box {δ : ℝ} {x : (towerBound → Γ) → W.M.F} (hx : ConvexMeasureStruct116 x) {Z : towerBound → Δ} {f : Δ → Γ} {y y' : W.M.F}
    (hy : ConvexMeasureConeNs2 Z y) (hy' : ConvexMeasureConeNs2 Z y') (h : ConvexMeasureNs250 δ x Z f y) : ConvexMeasureNs250 δ x Z f (y ⊞₂ y') := by
  intro E hE hi
  obtain ⟨v, ind⟩ := shift hE hi f
  rw [(convex_measure_eq_lem_3186 hi (hx.coreArithmeticDef_824 E hE) (hx.eqv.polynomial_rings_exists_lem hE) hy hy').2,
    (convex_measure_eq_lem_3186 ind (hx.coreArithmeticDef_824 _ v) (hx.eqv.polynomial_rings_exists_lem v) hy hy').2]
  exact (convex_measure_eq_lem_7224 _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE hi)
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.convex_measure_eq_lem_996 {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ h_step_hyp_29182 : ℝ≥0} (h : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) (h_lt_hyp_82 : ϱ ≤ h_step_hyp_29182) :
    Le x fun E => h_step_hyp_29182 • IsMvpolyPolyIdealEqZeroPred12 W E := fun E E' hE => by
  obtain ⟨c, rfl⟩ := exists_add_of_le h_lt_hyp_82
  rw [← convex_measure_eq_zero_lem_602, ← convex_measure_eq_zero_lem_602, h E E' hE]
theorem convex_measure_le_lem_1746 {x : (towerBound → Γ) → W.M.F} (hx : ConvexMeasureStruct116 x) (hf : Le x x) {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) {u : W.M.F}
    (hu : ConvexMeasureNs956 u) : 0 ≤ tensorLiouvilleDef_126 (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, ind⟩ := sum_eq_zero_of_submodule_card_lem Γ (hE.1.mvpoly_poly_eq_lem_28 (discr_measurable_eq_lem I).1)
  obtain ⟨v, matrix_linear_ne_zero_lem_490⟩ := shift hD ind Prod.fst
  have matrixLinearDef_580 := hI.mono (inj_eq_lem_156 E (IsPrimeLePred116 I))
  have sum : (fun ω => D ω + E ω) = fun ω => E ω + D ω := funext fun _ => add_comm _ _
  have flat := hf E D (convex_measure_iff_lem_102.2 ⟨hE, hD, (core_arithmetic_eq_lem_12518 ind).symm⟩)
  have low := convex_measure_le_lem_3684 u (x fun ω => D ω + E ω) (x D)
  rw [convex_measure_eq_lem_500 u, convex_measure_eq_lem_500 u, convex_measure_eq_lem_500 u, convex_measure_eq_zero_lem_192 matrix_linear_ne_zero_lem_490 (hx.coreArithmeticDef_824 _ v) (hx.eqv.polynomial_rings_exists_lem v) matrixLinearDef_580,
    convex_measure_eq_zero_lem_192 ind (hx.coreArithmeticDef_824 _ hD) (hx.eqv.polynomial_rings_exists_lem hD) matrixLinearDef_580, sum, flat, convex_measure_eq_lem_5090,
    convex_measure_eq_lem_2544 ind (hx.coreArithmeticDef_824 _ hD) (hx.eqv.polynomial_rings_exists_lem hD) ((hx.eqv.polynomial_rings_exists_lem hE).mono (convex_measure_eq_lem_7102 E _)) matrixLinearDef_580] at low
  simpa using low

omit [W.IsDense] [Fintype Γ] [AddCommGroup Γ] in
private theorem convex_measure_eq_lem_2090 {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (ϱ : ℝ≥0) : ConvexMeasureConeNs2 Z (ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z) :=
  (closed_abs_eq_lem_2 Z).1.smul ϱ _ (convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82)
omit [Fintype Γ] [AddCommGroup Γ] in
private theorem convex_measure_eq_lem_576 {D : towerBound → Γ} {T : towerBound → Θ} {Z : towerBound → Δ} (h : Indep D T) (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z T) {a : W.M.F}
    (ha : ConvexMeasureConeNs2 T a) (ϱ : ℝ≥0) : a ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 D Z) = (a ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W D) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z ∧
      a ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 D Z) = ϱ • IsMvpolyPolyIdealEqZeroPred12 W D ⊞₂ (a ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z) := by
  have n := (convex_measure_eq_lem_3042 (W := W) h.1).smul ϱ
  have abelianHeightsDef_16 := (convex_measure_eq_lem_2090 (W := W) (h.2.1.convex_measure_eq_lem_7476 IsConvexMeasureExistsPred82) ϱ).mono IsConvexMeasureExistsPred82
  have e₁ := (convex_measure_eq_lem_3186 h n (convex_measure_eq_lem_2090 h.1 ϱ) ha abelianHeightsDef_16).2
  have e₂ := (convex_measure_eq_lem_3186 h n (convex_measure_eq_lem_2090 h.1 ϱ) abelianHeightsDef_16 ha).2
  rw [← convex_measure_eq_lem_5054, ← (convex_measure_eq_zero_lem_1022 (h.mono (core_arithmetic_eq_lem_17244 D) IsConvexMeasureExistsPred82)).1, convex_measure_eq_lem_5090 _ a, convex_measure_eq_lem_5090 _ a] at e₂
  exact ⟨by rw [← e₂, e₁, convex_measure_eq_lem_5090 _ a], e₂.symm⟩
private theorem convex_measure_le_lem_632 {δ : ℝ} {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : IsConvexMeasureLePred118 δ x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) {A D : towerBound → Γ} {Z : towerBound → Δ} (t : WittSubspaceNs64 A D Z) :
    dist (x (fun ω => A ω + D ω) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 D Z)) (x A ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 D Z)) ≤ δ := by
  have t' := t.left Prod.fst
  rw [(convex_measure_eq_lem_576 t.core_arithmetic_eq_lem_16774 (inj_eq_lem_156 _ Z) ((hx.polynomial_rings_exists_lem t.val_fld_2576).mono (convex_measure_eq_lem_7102 _ Z)) ϱ).1,
    (convex_measure_eq_lem_576 t'.core_arithmetic_eq_lem_16774 (inj_eq_lem_156 _ Z) ((hx.polynomial_rings_exists_lem t'.val_fld_2576).mono (convex_measure_eq_lem_7102 _ Z)) ϱ).1]
  exact (convex_measure_eq_lem_7224 _ _ _ _).trans (by rw [dist_self, add_zero]; exact h A D t.deriv_norm_eventually_lem)
theorem convex_measure_prop_lem_62 {δ : ℝ} {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : IsConvexMeasureLePred118 δ x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E)
    {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (κ : Δ → Γ) : ConvexMeasureNs250 (2 * δ) x Z κ (ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z) := by
  intro E hE hi
  obtain ⟨D, t⟩ := mvpoly_poly_eq_zero_lem_158 hE hi
  have h_step_hyp_50032 := convex_measure_le_lem_632 hx h t
  have move₂ := convex_measure_le_lem_632 hx h ((t.left fun p => κ p.2).right fun z => -κ z)
  have statement_type_bridge : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => D ω + -κ (Z ω)) Z) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 D Z) :=
    convex_measure_eq_lem_5488 (convex_measure_exists_lem_434 (fun p : Γ × Δ => (p.1 + -κ p.2, p.2)) (mvpoly_poly_eq_lem_28 D Z)) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext (add_right_cancel (e₁.trans (congrArg (fun z => D ω' + -κ z) e₂.symm))) e₂
  have sum : (fun ω => E ω + κ (Z ω) + (D ω + -κ (Z ω))) = fun ω => E ω + D ω := funext fun _ => by abel
  rw [statement_type_bridge, sum] at move₂
  have f₁ : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E Z) (x fun ω => E ω + κ (Z ω)) :=
    (hx.polynomial_rings_exists_lem (shift hE hi κ).1).mono (convex_measure_exists_lem_434 (fun p : Γ × Δ => p.1 + κ p.2) (mvpoly_poly_eq_lem_28 E Z))
  have f₂ : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E Z) (x E) := (hx.polynomial_rings_exists_lem hE).mono (convex_measure_eq_lem_7102 E Z)
  have abelianHeightsDef_16 := (convex_measure_eq_lem_2090 (W := W) IsConvexMeasureExistsPred82 ϱ).mono (inj_eq_lem_156 E Z)
  rw [← (convex_measure_eq_lem_3186 t.core_arithmetic_eq_lem_16774 ((convex_measure_eq_lem_3042 t.val_fld_6418.1).smul ϱ) (convex_measure_eq_lem_2090 t.val_fld_6418.1 ϱ)
      ((closed_abs_eq_lem_2 _).1.box _ f₁ _ abelianHeightsDef_16) ((closed_abs_eq_lem_2 _).1.box _ f₂ _ abelianHeightsDef_16)).1,
    ← (convex_measure_eq_lem_576 t.core_arithmetic_eq_lem_16774 (inj_eq_lem_156 E Z) f₁ ϱ).2, ← (convex_measure_eq_lem_576 t.core_arithmetic_eq_lem_16774 (inj_eq_lem_156 E Z) f₂ ϱ).2]
  exact (dist_triangle_left _ _ _).trans (by linarith)
theorem convex_measure_eq_lem_4232 {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) {E : towerBound → Γ}
    {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (hi : Indep E Z) (κ : Δ → Γ) :
    x (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z = x E ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z :=
  dist_le_zero.1 ((convex_measure_prop_lem_62 hx (val_iff_lem.1 h) hi.2.1 κ E hE hi).trans_eq (mul_zero 2))

omit [AddCommGroup Γ] in
private theorem convex_measure_eq_lem_196 {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : ConvexMeasureStruct116 y) {A D : towerBound → Γ} {Z : towerBound → Δ}
    {z : W.M.F} (hz : ConvexMeasureConeNs2 Z z) (t : WittSubspaceNs64 A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.polynomial_rings_exists_lem t.val_fld_2576).mono (convex_measure_eq_lem_7102 A Z)
  have abelianHeightsDef_16 := hz.mono (inj_eq_lem_156 A Z)
  have n := hy.coreArithmeticDef_824 D t.val_fld_6418
  have polynomial_rings_eq_lem_7266 := hy.eqv.polynomial_rings_exists_lem t.val_fld_6418
  exact ⟨by rw [(convex_measure_eq_lem_3186 t.core_arithmetic_eq_lem_16774 n polynomial_rings_eq_lem_7266 fx abelianHeightsDef_16).2, convex_measure_eq_lem_5090 (y D)],
    by rw [convex_measure_eq_lem_5090 (x A), (convex_measure_eq_lem_3186 t.core_arithmetic_eq_lem_16774 n polynomial_rings_eq_lem_7266 abelianHeightsDef_16 fx).2]⟩
set_option linter.unusedVariables false in
theorem SchemesCurvesNs116 {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : ConvexMeasureStruct116 y) (h : Le x y) {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) {f : Δ → Γ}
    {z : W.M.F} (hz : ConvexMeasureConeNs2 Z z) (h' : ConvexMeasureNs250 0 y Z f z) : ConvexMeasureNs250 0 x Z f z := by
  have h_step_hyp_50032 : ∀ {A D : towerBound → Γ}, WittSubspaceNs64 A D Z →
      y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(convex_measure_eq_lem_196 hx hy hz t).1, (convex_measure_eq_lem_196 hx hy hz (t.left Prod.fst)).1, h _ _ t.deriv_norm_eventually_lem]
  have move₂ : ∀ {A D : towerBound → Γ}, WittSubspaceNs64 A D Z →
      y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(convex_measure_eq_lem_196 hx hy hz t).2, (convex_measure_eq_lem_196 hx hy hz (t.right f)).2, dist_le_zero.1 (h' _ t.val_fld_6418 t.matrix_linear_eq_zero_of_sum_prod_lem)]
  intro E hE hi
  obtain ⟨D, t⟩ := mvpoly_poly_eq_zero_lem_158 hE hi
  have sum : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have comm : y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z) = y D ⊞₂ (x E ⊞₂ z) := by
    rw [← h_step_hyp_50032 (t.left fun p => f p.2), ← move₂ ((t.left fun p => f p.2).left Prod.fst), sum,
      h_step_hyp_50032 (t.right f), move₂ t]
  have f₁ : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.polynomial_rings_exists_lem (shift hE hi f).1).mono (convex_measure_exists_lem_434 (fun p : Γ × Δ => p.1 + f p.2) (mvpoly_poly_eq_lem_28 E Z))
  have abelianHeightsDef_16 := hz.mono (inj_eq_lem_156 E Z)
  rw [← (convex_measure_eq_lem_3186 t.core_arithmetic_eq_lem_16774 (hy.coreArithmeticDef_824 D t.val_fld_6418) (hy.eqv.polynomial_rings_exists_lem t.val_fld_6418) ((closed_abs_eq_lem_2 _).1.box _ f₁ _ abelianHeightsDef_16)
    ((closed_abs_eq_lem_2 _).1.box _ ((hx.polynomial_rings_exists_lem hE).mono (convex_measure_eq_lem_7102 E Z)) _ abelianHeightsDef_16)).1, comm, dist_self]
theorem Le.trans {x y z : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : ConvexMeasureStruct116 y) (hz : Eqv z) (h : Le x y) (h' : Le y z) :
    Le x z := val_iff_lem.2 (convex_measure_iff_lem_148.2 fun E hE => SchemesCurvesNs116 hx hy h hE.1 (hz.polynomial_rings_exists_lem hE) (convex_measure_iff_lem_148.1 (val_iff_lem.1 h') E hE))

omit [W.IsDense] in
private theorem convex_measure_le_lem_2820 {D V : towerBound → Γ} (hD : MatrixLinearNs1134 D) (hV : Loc V) (hD' : MatrixLinearNs1134 fun ω => D ω + V ω) :
    dist (IsMvpolyPolyIdealEqZeroPred12 W fun ω => D ω + V ω) (IsMvpolyPolyIdealEqZeroPred12 W D) ≤ 2 * √(H V) := by
  have coreArithmeticDef_2378 : H (mvpoly_poly_eq_lem_28 (fun ω => D ω + V ω) D) ≤ H D + H V :=
    (log_card_sum_le_lem_82 (hD.1.mvpoly_poly_eq_lem_28 hV) (convex_measure_exists_lem_434 (fun p : Γ × Γ => (p.1 + p.2, p.1)) (mvpoly_poly_eq_lem_28 D V))).trans (convex_measure_le_lem_106 hD.1 hV)
  have statement_type_bridge : H (fun ω => D ω + V ω) = H D := hD'.H.trans hD.H.symm
  have root : √(H (mvpoly_poly_eq_lem_28 (fun ω => D ω + V ω) D) - H D) ≤ √(H V) := Real.sqrt_le_sqrt (by linarith)
  have := convex_measure_le_lem_2762 (W := W) hD'.1 hD.1
  rw [statement_type_bridge] at this
  linarith
theorem TensorLiouvilleNs16 {δ : ℝ} {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : IsConvexMeasureLePred118 δ x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E)
    {E₁ E₂ : towerBound → Γ} (h₁ : MatrixLinearNs1134 E₁) (h₂ : MatrixLinearNs1134 E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  obtain ⟨D, hD, ind⟩ := sum_eq_zero_of_submodule_card_lem Γ (h₁.1.mvpoly_poly_eq_lem_28 h₂.1)
  obtain ⟨hD', matrix_linear_ne_zero_lem_490⟩ := shift hD ind fun p => p.1 - p.2
  have sum_ne_zero_of_abs_lem := convex_measure_le_lem_2820 (W := W) hD ((h₁.1.mvpoly_poly_eq_lem_28 h₂.1).comp fun p => p.1 - p.2) hD'
  have h_step_hyp_50032 := h E₁ D (convex_measure_iff_lem_102.2 ⟨h₁, hD, (core_arithmetic_eq_lem_12518 ind).symm⟩)
  have move₂ := h E₂ _ (convex_measure_iff_lem_102.2 ⟨h₂, hD', (disjoint_exists_lem_4 matrix_linear_ne_zero_lem_490).symm⟩)
  have sum : (fun ω => E₂ ω + (D ω + (E₁ ω - E₂ ω))) = fun ω => E₁ ω + D ω := funext fun _ => by abel
  have swap : ∀ a : W.M.F, dist (a ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W fun ω => D ω + (E₁ ω - E₂ ω)) (a ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W D) ≤
      ϱ * (2 * √(H fun ω => E₁ ω - E₂ ω)) := fun a =>
    (convex_measure_eq_lem_7224 _ _ _ _).trans (by
      rw [dist_self, zero_add, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      exact mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem ϱ.2)
  have cancel := (convex_measure_eq_lem_3186 ind ((convex_measure_eq_lem_3042 (W := W) hD.1).smul ϱ) (convex_measure_eq_lem_2090 hD.1 ϱ)
    ((hx.polynomial_rings_exists_lem h₁).mono (convex_measure_eq_lem_7102 E₁ E₂)) ((hx.polynomial_rings_exists_lem h₂).mono (inj_eq_lem_156 E₁ E₂))).1
  rw [sum] at move₂
  rw [← cancel, convex_measure_eq_lem_5090 _ (x E₁), convex_measure_eq_lem_5090 _ (x E₂)]
  have h_eq_hyp_5108 := dist_triangle_left (x E₁ ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W D) (x E₂ ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W D)
  have h_eq_hyp_360 := dist_triangle4 (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W fun ω => D ω + (E₁ ω - E₂ ω))
    (x E₂ ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W fun ω => D ω + (E₁ ω - E₂ ω)) (x E₂ ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W D)
  have h_eq_hyp_7648 := (dist_comm _ _).trans_le (swap (x fun ω => E₁ ω + D ω))
  have swap₂ := swap (x E₂)
  linarith
theorem convex_measure_le_lem_2224 {δ : ℝ} {q : (towerBound → Γ) → W.M.F} (hq : ConvexMeasureStruct116 q) {ϱ : ℝ≥0} (h : Le q fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : Loc Z) {f : Δ → Γ} (hf : MatrixLinearNs1134 (f ∘ Z)) {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y) (h' : ConvexMeasureNs250 δ q Z f y) :
    norm_integral_eq_of_measurable_lem (q (f ∘ Z)) ^ 2 - δ * norm_integral_eq_of_measurable_lem (q (f ∘ Z)) ≤ tensorLiouvilleDef_126 (q (f ∘ Z)) y := by
  obtain ⟨E, hE, ind⟩ := sum_eq_zero_of_submodule_card_lem Γ IsConvexMeasureExistsPred82
  obtain ⟨hS, matrix_linear_ne_zero_lem_490⟩ := shift hE ind f
  obtain ⟨B, hB, hB'⟩ := hE.core_arithmetic_ne_zero_lem_424 ind
  have matrixMatrixDef_222 : ConvexMeasureConeNs2 Z (q (f ∘ Z)) := (hq.eqv.polynomial_rings_exists_lem hf).mono (convex_measure_exists_lem_434 f Z)
  have flat := h (f ∘ Z) E (convex_measure_iff_lem_102.2 ⟨hf, hE, (ind.mono (core_arithmetic_eq_lem_17244 E) (convex_measure_exists_lem_434 f Z)).symm⟩)
  have sum : (fun ω => (f ∘ Z) ω + E ω) = fun ω => E ω + f (Z ω) := funext fun _ => add_comm _ _
  rw [sum] at flat
  beta_reduce at flat
  generalize hs : q (fun ω => E ω + f (Z ω)) = s at flat
  have norm : norm_integral_eq_of_measurable_lem s = norm_integral_eq_of_measurable_lem (q (f ∘ Z)) := hs ▸ core_arithmetic_eq_lem_25186 hq.eqv hS hf
  have low := convex_measure_le_lem_3684 s s y
  have matrix_linear_eq_zero_lem_1342 : tensorLiouvilleDef_126 s y = 0 := hs ▸ convex_measure_eq_zero_lem_192 matrix_linear_ne_zero_lem_490 (hq.coreArithmeticDef_824 _ hS) (hq.eqv.polynomial_rings_exists_lem hS) hy
  have IsSumZmodLePred8 := (convex_measure_le_lem_66 s (s ⊞₂ y) (q E ⊞₂ y)).trans
    (mul_le_mul_of_nonneg_left (hs ▸ h' E hE ind) (convex_measure_eq_zero_lem_728 s))
  rw [convex_measure_eq_zero_lem_266, matrix_linear_eq_zero_lem_1342, norm] at low
  rw [norm] at IsSumZmodLePred8
  have up := convex_measure_le_lem_3684 (q E ⊞₂ y) s (ϱ • IsMvpolyPolyIdealEqZeroPred12 W E)
  have off : ∀ v : W.M.F, ConvexMeasureConeNs2 Z v → ConvexMeasureNs1122 (B.top W) (B.mvpoly_poly_eq_lem_14 W) v := fun v core_arithmetic_eq_lem_15176 =>
    (B.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 v).1 (WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 (core_arithmetic_eq_lem_15176.IsTensorLiouvilleLtPred hB'))
  have abs_le_lem_984 : ConvexMeasureNs1122 (B.top W) (B.mvpoly_poly_eq_lem_14 W) (q E ⊞₂ y) :=
    ConvexMeasureNs1122.box B.matrix_linear_eq_lem_3368 ((B.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (WittSubspaceNs122.convex_measure_eq_lem_4804 ((hq.eqv.polynomial_rings_exists_lem hE).on hB.ge))) (off y hy)
  rw [flat, ← hB.top, ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 B.matrix_linear_eq_lem_3368 ϱ) ((off _ matrixMatrixDef_222).abs_eq_lem_10 ϱ) (abs_le_lem_984.abs_eq_lem_10 ϱ),
    convex_measure_eq_lem_2544 ind (hq.coreArithmeticDef_824 E hE) (hq.eqv.polynomial_rings_exists_lem hE) hy matrixMatrixDef_222, convex_measure_eq_lem_500 _ s, convex_measure_eq_lem_500 y] at up
  linarith
theorem convex_measure_le_lem_2856 {δ : ℝ} {y q : (towerBound → Γ) → W.M.F} (hy : Eqv y) (hq : ConvexMeasureStruct116 q) (h : IsConvexMeasureLePred118 δ y q) {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) :
    norm_integral_eq_of_measurable_lem (y E) ≤ norm_integral_eq_of_measurable_lem (q E) + norm_integral_eq_of_measurable_lem (absDef_564 (y E)) + δ := by
  obtain ⟨E', h_exp_le_hyp_114, ind⟩ := sum_eq_zero_of_submodule_card_lem Γ hE.1
  obtain ⟨hS, matrix_linear_eq_of_ideal_lem_84⟩ := shift hE ind.symm fun c => c
  have h_step_hyp_56542 : Indep E fun ω => E ω + E' ω := by
    simpa only [add_comm] using (shift h_exp_le_hyp_114 ind fun c => c).2.symm
  have n := hq.coreArithmeticDef_824 E' h_exp_le_hyp_114
  have matrixMatrixDef_222 := hq.eqv.polynomial_rings_exists_lem h_exp_le_hyp_114
  have polynomialRingsDef_124 : ∀ v : W.M.F, ConvexMeasureConeNs2 (fun ω => E ω + E' ω) v → ConvexMeasureConeNs18 (absDef_484 E v) := fun v core_arithmetic_eq_lem_15176 => by
    rw [disjoint_abs_eq_lem_4 h_step_hyp_56542 core_arithmetic_eq_lem_15176]
    exact fun g => (convex_measure_eq_lem_3160 g v).2
  have key := IsCoreArithmeticEqPred2 closed_abs_eq_lem.1 closed_abs_eq_lem.2 (closed_abs_eq_lem_2 E).1 (closed_abs_eq_lem_2 E).2 (closed_abs_eq_lem_2 fun ω => E ω + E' ω).1
    (closed_abs_eq_lem_2 _).2 polynomialRingsDef_124 (q E' ⊞₂ y E)
  change norm_integral_eq_of_measurable_lem (absDef_484 E _) ^ 2 + norm_integral_eq_of_measurable_lem (absDef_484 _ _) ^ 2 ≤ _ + norm_integral_eq_of_measurable_lem (absDef_564 _) ^ 2 at key
  rw [convex_measure_eq_lem_982 ind (core_arithmetic_eq_lem_17244 E) n matrixMatrixDef_222 (hy.polynomial_rings_exists_lem hE), convex_measure_le_lem_3762 (hy.polynomial_rings_exists_lem hE), (convex_measure_eq_lem_350 ind n matrixMatrixDef_222 (hy.polynomial_rings_exists_lem hE)).1,
    convex_measure_le_lem_3988, convex_measure_eq_zero_lem_192 ind n matrixMatrixDef_222 (hy.polynomial_rings_exists_lem hE), core_arithmetic_eq_lem_25186 hq.eqv h_exp_le_hyp_114 hE] at key
  have IsSumZmodLePred8 := (convex_measure_exists_lem_332 ((closed_abs_eq_lem_2 (X := W.M.F) fun ω => E ω + E' ω).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 _).2)).dist_le_mul
    (q E' ⊞₂ y fun ω => E ω + E' ω) (q E' ⊞₂ y E)
  change dist (absDef_484 _ _) (absDef_484 _ _) ≤ _ at IsSumZmodLePred8
  have sum_ne_zero_of_abs_lem := h E E' (convex_measure_iff_lem_102.2 ⟨hE, h_exp_le_hyp_114, ind.symm⟩)
  rw [convex_measure_eq_lem_5090 _ (q E'), convex_measure_eq_lem_5090 _ (q E')] at sum_ne_zero_of_abs_lem
  rw [convex_measure_eq_lem_982 matrix_linear_eq_of_ideal_lem_84.symm (core_arithmetic_eq_lem_17244 _) n matrixMatrixDef_222 (hy.polynomial_rings_exists_lem hS), convex_measure_le_lem_3762 (hy.polynomial_rings_exists_lem hS), NNReal.coe_one, one_mul] at IsSumZmodLePred8
  have det_eq_lem_342 := dist_triangle (y fun ω => E ω + E' ω) (absDef_484 (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) 0
  have statement_type_bridge := core_arithmetic_eq_lem_25186 hy hS hE
  have short : norm_integral_eq_of_measurable_lem (absDef_484 (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) ≤ norm_integral_eq_of_measurable_lem (q E) + norm_integral_eq_of_measurable_lem (absDef_564 (y E)) :=
    abs_le_of_sq_le_sq' (by nlinarith [mul_nonneg (convex_measure_eq_zero_lem_728 (q E)) (convex_measure_eq_zero_lem_728 (absDef_564 (y E)))])
      (add_nonneg (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)) |>.2
  change norm_integral_eq_of_measurable_lem _ ≤ _ + norm_integral_eq_of_measurable_lem _ at det_eq_lem_342
  linarith

end PlacedTensorLiouville.MatrixLinearNs370
