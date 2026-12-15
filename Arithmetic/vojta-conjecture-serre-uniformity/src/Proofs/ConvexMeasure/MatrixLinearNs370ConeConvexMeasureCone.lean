module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart44
import Proofs.CoreArithmetic.ConvexMeasureNs182SpaceCoreArithmeticMem
import Proofs.CoreArithmetic.ConvexMeasureNs182MonoDisjointAbs
import Proofs.CoreArithmetic.ConvexMeasureNs182DisjointExists10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]
structure ConvexMeasureConeNs22 (𝒦 : Set X) : Prop where
  zero : (0 : X) ∈ 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦
def abs_eq_zero_lem_246 (u : ℕ → X) : ℕ → X
  | 0 => 0
  | i + 1 => abs_eq_zero_lem_246 u i ⊞₂ u i
def convexMeasureDef_132 (u : ℕ → X) (N : ℕ) : X := (N : ℝ≥0)⁻¹ • abs_eq_zero_lem_246 u N
def core_arithmetic_prop_lem_1546 {σ : Type} (s : Finset σ) (u : σ → X) : X := (s.toList.map u).foldr (· ⊞₂ ·) 0
def IsPolynomialRingsExistsPred102 (u : ℕ → X) (N : ℕ) : X := convexMeasureDef_750 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u
def core_arithmetic_eq_of_matrix_lem_476 (n n' : X) (α : ℝ) : X := α.toNNReal • n ⊞₂ (-α).toNNReal • n'

private theorem abs_eq_lem_1542 (u : ℕ → X) (N : ℕ) : abs_eq_zero_lem_246 u N = CoreArithmeticNs3666.abs_eq_zero_lem_246 u N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [abs_eq_zero_lem_246, CoreArithmeticNs3666.abs_eq_zero_lem_246, ih]
private theorem closed_eq_lem_8 (u : ℕ → X) (n : ℕ) : convexMeasureDef_132 u (n + 1) = IsAbsPropPred60 u n := by
  rw [convexMeasureDef_132, abs_eq_lem_1542, sum_le_lem_972, Nat.cast_succ]

theorem ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem {𝒦 : Set X} (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) : ConvexMeasureNs650 𝒦 :=
  ⟨hc, convex_measure_prop_lem_108 h.smul h.box, 0, h.zero⟩
theorem ConvexMeasureConeNs22.convex_measure_eq_lem_122 {𝒦 : Set X} (h : ConvexMeasureConeNs22 𝒦) : ConvexMeasureConeNs22 (closure 𝒦) :=
  ⟨subset_closure h.zero,
    fun c _ hx => map_mem_closure (CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.comp (.prodMk_right c)) hx (h.smul c),
    fun _ hx _ hy => map_mem_closure₂ convex_measure_le_of_cont_lem_2 hx hy h.box⟩
theorem closed_abs_le_lem_2 (u : X) : ConvexMeasureConeNs22 {x | 0 ≤ tensorLiouvilleDef_126 u x} ∧ IsClosed {x | 0 ≤ tensorLiouvilleDef_126 u x} :=
  ⟨⟨(convex_measure_eq_zero_lem_128 u).ge, fun c x hx => (mul_nonneg c.2 hx).trans (convex_measure_eq_lem_5064 c u x).ge,
    fun x hx y hy => (add_nonneg hx hy).trans (convex_measure_le_lem_3684 u x y)⟩,
    isClosed_le continuous_const (cont_eq_lem_206.comp (.prodMk_right u))⟩
theorem convex_measure_le_of_closed_lem {𝒦 : Set X} (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ tensorLiouvilleDef_126 z (proj 𝒦 z) = norm_integral_eq_of_measurable_lem (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, tensorLiouvilleDef_126 z u ≤ tensorLiouvilleDef_126 (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, tensorLiouvilleDef_126 z u - norm_integral_eq_of_measurable_lem u ^ 2 / 2 ≤ norm_integral_eq_of_measurable_lem (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ norm_integral_eq_of_measurable_lem (proj 𝒦 z) ^ 2 - (2 * tensorLiouvilleDef_126 z u - norm_integral_eq_of_measurable_lem u ^ 2) := by
  obtain ⟨self, le⟩ := core_arithmetic_le_lem_2206 (h.convex_measure_eq_of_closed_lem hc) h.smul z
  have last : ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ norm_integral_eq_of_measurable_lem (proj 𝒦 z) ^ 2 - (2 * tensorLiouvilleDef_126 z u - norm_integral_eq_of_measurable_lem u ^ 2) := fun u hu => by
    rw [abs_le_lem_16, convex_measure_eq_lem_500 u]
    linarith [le u hu]
  exact ⟨abelian_heights_mem_of_submodule_lem_2 (h.convex_measure_eq_of_closed_lem hc) z, self, le, fun u hu => by linarith [last u hu, sq_nonneg (dist u (proj 𝒦 z))], last⟩
theorem convex_measure_eq_of_closed_lem_2 {𝒦 : Set X} (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, tensorLiouvilleDef_126 z u = tensorLiouvilleDef_126 z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  obtain ⟨mem, self, -, -, sum_ne_zero_of_abs_lem⟩ := convex_measure_le_of_closed_lem h hc z
  obtain ⟨mem', self', -, -, mvpoly_poly_val_iff_lem_2⟩ := convex_measure_le_of_closed_lem h hc z'
  have h₁ := sum_ne_zero_of_abs_lem _ mem'
  have h₂ := mvpoly_poly_val_iff_lem_2 _ mem
  rw [e _ mem', self', dist_comm] at h₁
  rw [← e _ mem, self] at h₂
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))
theorem convex_measure_le_of_sum_lem_12 (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), tensorLiouvilleDef_126 (u i) z) / (N + 1) ≤ tensorLiouvilleDef_126 (IsPolynomialRingsExistsPred102 u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (IsPolynomialRingsExistsPred102 u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), norm_integral_eq_of_measurable_lem (u i) ^ 2) / (N + 1) - norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (IsPolynomialRingsExistsPred102 u N) (IsPolynomialRingsExistsPred102 u' N) ≤ (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, ConvexMeasureNs650 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → IsPolynomialRingsExistsPred102 u N ∈ 𝒦 := by
  have w₀ : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have w₁ : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have mean : ∀ f : ℕ → ℝ, (∑ i ∈ Finset.range (N + 1), f i) / (N + 1) =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * f i := fun f => by rw [← Finset.mul_sum]; ring
  obtain ⟨low, self⟩ := sum_le_lem_246 _ _ u w₀ w₁
  refine ⟨fun z => mean _ ▸ low z, ?_, fun u' => mean _ ▸ sum_le_lem_1280 _ _ _ w₀ w₁ u',
    fun 𝒦 hK hu => core_arithmetic_mem_lem_402 _ _ _ w₀ w₁ hK fun i hi => hu i (by simpa [Nat.lt_succ_iff] using hi)⟩
  have expand : ∀ i, 1 / (N + 1 : ℝ) * dist (IsPolynomialRingsExistsPred102 u N) (u i) ^ 2 = 1 / (N + 1 : ℝ) * norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 u N) ^ 2 +
      1 / (N + 1 : ℝ) * norm_integral_eq_of_measurable_lem (u i) ^ 2 - 2 * (1 / (N + 1 : ℝ) * tensorLiouvilleDef_126 (u i) (IsPolynomialRingsExistsPred102 u N)) := fun i => by
    rw [abs_le_lem_16, convex_measure_eq_lem_500]; ring
  rw [mean, mean, Finset.sum_congr rfl fun i _ => expand i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, w₁, ← Finset.mul_sum _ _ 2]
  change _ = norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 u N) ^ 2 at self
  change 1 * _ + _ - 2 * (∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * tensorLiouvilleDef_126 (u i) (convexMeasureDef_750 _ _ u)) = _
  rw [self]; ring
theorem sum_le_lem_286 (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, tensorLiouvilleDef_126 z (u i) ≤ tensorLiouvilleDef_126 z (abs_eq_zero_lem_246 u N) :=
  abs_eq_lem_1542 u N ▸ CoreArithmeticNs3666.sum_le_lem_286 z u N
theorem abs_sum_le_lem_160 {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, tensorLiouvilleDef_126 z (u i) ≤ tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 s u) := by
  rw [← Finset.sum_map_toList, core_arithmetic_prop_lem_1546]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (add_le_add_right ih _).trans (convex_measure_le_lem_3684 z _ _)
theorem convex_measure_le_lem_846 (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (convexMeasureDef_132 u N) (convexMeasureDef_132 u' N) ≤ δ := by
  cases N with
  | zero => simpa [convexMeasureDef_132, abs_eq_zero_lem_246] using h0
  | succ n =>
    rw [closed_eq_lem_8, closed_eq_lem_8]
    exact convex_measure_le_lem_264 n fun i hi => h i (Nat.lt_succ_of_le hi)
theorem ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 {𝒦 : Set X} (h : ConvexMeasureConeNs22 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 s u ∈ 𝒦 := ConvexMeasureNs182.core_arithmetic_mem_lem_1108 h.zero h.box fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)
theorem sum_le_lem_206 {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  rw [← Finset.sum_map_toList, core_arithmetic_prop_lem_1546, core_arithmetic_prop_lem_1546]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add_right ih _)
theorem convex_measure_eq_lem_5106 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : core_arithmetic_prop_lem_1546 (insert a s) u = u a ⊞₂ core_arithmetic_prop_lem_1546 s u :=
  ConvexMeasureNs182.core_arithmetic_eq_lem_2768 h ((Finset.toList_insert ha).map u) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)
theorem IsCoreArithmeticEqPred2 {h_step_hyp_57338 h_step_hyp_62502 h_step_hyp_44094 : Set X} (h₀ : ConvexMeasureConeNs22 h_step_hyp_57338) (c₀ : IsClosed h_step_hyp_57338) (h₁ : ConvexMeasureConeNs22 h_step_hyp_62502) (c₁ : IsClosed h_step_hyp_62502)
    (h₂ : ConvexMeasureConeNs22 h_step_hyp_44094) (c₂ : IsClosed h_step_hyp_44094) (h : ∀ y ∈ h_step_hyp_44094, proj h_step_hyp_62502 y ∈ h_step_hyp_57338) (u : X) :
    norm_integral_eq_of_measurable_lem (proj h_step_hyp_62502 u) ^ 2 + norm_integral_eq_of_measurable_lem (proj h_step_hyp_44094 u) ^ 2 ≤ norm_integral_eq_of_measurable_lem u ^ 2 + norm_integral_eq_of_measurable_lem (proj h_step_hyp_57338 u) ^ 2 := by
  have four := convex_measure_le_lem_3612 (h₁.convex_measure_eq_of_closed_lem c₁) u (proj h_step_hyp_44094 u)
  have sum_ne_zero_of_abs_lem := pow_le_pow_left₀ dist_nonneg (convex_measure_le_lem_2912 (h₀.convex_measure_eq_of_closed_lem c₀) u (h _ (abelian_heights_mem_of_submodule_lem_2 (h₂.convex_measure_eq_of_closed_lem c₂) u))) 2
  rw [ConvexMeasureNs182.core_arithmetic_eq_lem_18992 (h₁.convex_measure_eq_of_closed_lem c₁) h₁.smul, ConvexMeasureNs182.core_arithmetic_eq_lem_18992 (h₂.convex_measure_eq_of_closed_lem c₂) h₂.smul] at four
  rw [ConvexMeasureNs182.core_arithmetic_eq_lem_18992 (h₀.convex_measure_eq_of_closed_lem c₀) h₀.smul] at sum_ne_zero_of_abs_lem
  linarith
end Cone

section G
variable {X : Type} [MulAction convexMeasureDef_312 X] {Γ Δ Θ : Type}
def ConvexMeasureConeNs2 (Z : towerBound → Γ) (y : X) : Prop := ∀ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z → g • y = y
def ConvexMeasureConeNs18 (y : X) : Prop := ∀ g : convexMeasureDef_312, g • y = y
def ConvexMeasureConeNs26 (I : Finset CombinatoricsGraphNs16) (y : X) : Prop :=
  ∀ (g : convexMeasureDef_312) (I' : Finset CombinatoricsGraphNs16), Renaming g.1 I' → Disjoint I I' → g • y = y
def WittSubspaceNs122.ArtinGaloisNs2186 (B : WittSubspaceNs122) (y : X) : Prop := ConvexMeasureConeNs26 B.I (B.g⁻¹ • y)
def IsConvexMeasureExistsPred128 (y : X) : Prop := ∃ I, ConvexMeasureConeNs26 I y
def ConvexMeasureNs956 (y : X) : Prop := ∃ I, ConvexMeasureConeNs2 (IsPrimeLePred116 I) y
def Eqv [Fintype Γ] (x : (towerBound → Γ) → X) : Prop := ∀ (g : convexMeasureDef_312) (E : towerBound → Γ), MatrixLinearNs1134 E → g • x E = x (convex_measure_eq_lem_1760 g E)
open Classical in
def IsConvexMeasureIffPred24 (E₀ : towerBound → Γ) (y : X) (E : towerBound → Γ) : X := if h : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E₀ = E then h.choose • y else y

private theorem ideal_iff_lem_104 (B : WittSubspaceNs122) (y : X) : B.ArtinGaloisNs2186 y ↔ ∀ g : convexMeasureDef_312, ConvexMeasureNs182.IsDisjointIffPred B.polynomialRingsDef_42 B.polynomial_rings_iff_lem_290 g → g • y = y := by
  constructor
  · intro h g hg
    obtain ⟨I', hI', hd⟩ := ConvexMeasureNs182.disjoint_iff_lem.1 ((ConvexMeasureNs182.combinatorics_graph_iff_lem_306 B.g g).1 hg)
    simpa using ConvexMeasureNs182.disjoint_mem_lem_10 (h _ I' hI' hd)
  · intro h g I' hg hd
    refine ConvexMeasureNs182.disjoint_mem_lem_10 (h _ ((ConvexMeasureNs182.combinatorics_graph_iff_lem_306 B.g _).2 (ConvexMeasureNs182.disjoint_iff_lem.2 ⟨I', ?_, hd⟩)))
    simpa [mul_assoc] using hg

theorem ConvexMeasureConeNs2.mono {Z : towerBound → Γ} {Z' : towerBound → Δ} {y : X} (h : ConvexMeasureConeNs2 Z y) (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z Z') : ConvexMeasureConeNs2 Z' y :=
  fun g hg => h g (ConvexMeasureNs182.combinatorics_graph_eq_lem_6082 IsConvexMeasureExistsPred82 hg)
theorem ConvexMeasureConeNs2.smul {Z : towerBound → Γ} {y : X} (h : ConvexMeasureConeNs2 Z y) (g : convexMeasureDef_312) : ConvexMeasureConeNs2 (convex_measure_eq_lem_1760 g Z) (g • y) :=
  fun k hk => ConvexMeasureNs182.disjoint_mem_lem_10 (h _ (by rw [ConvexMeasureNs182.witt_subspace_eq_lem_1874, ConvexMeasureNs182.witt_subspace_eq_lem_1874, hk, ConvexMeasureNs182.core_arithmetic_eq_lem_12090]))
theorem ConvexMeasureConeNs18.polynomial_rings_exists_lem {y : X} (h : ConvexMeasureConeNs18 y) (Z : towerBound → Γ) : ConvexMeasureConeNs2 Z y := fun g _ => h g
theorem ConvexMeasureConeNs2.convex_measure_eq_lem_7594 {Z : towerBound → Γ} {y : X} (h : ConvexMeasureConeNs2 Z y) (IsConvexMeasureExistsPred82 : Loc Z) : ConvexMeasureNs956 y :=
  IsConvexMeasureExistsPred82.imp fun _ hI => h.mono (ConvexMeasureNs182.combinatorics_graph_eq_lem_6060 hI)
theorem ConvexMeasureConeNs2.convex_measure_prop_lem_1182 {Z : towerBound → Γ} {y : X} (h : ConvexMeasureConeNs2 Z y) {I : Finset CombinatoricsGraphNs16} (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) :
    ConvexMeasureConeNs26 I y := fun g _ hg hd => h g (Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hg hd.symm IsConvexMeasureExistsPred82)
theorem ConvexMeasureConeNs2.on {Z : towerBound → Γ} {y : X} (h : ConvexMeasureConeNs2 Z y) {B : WittSubspaceNs122} (IsConvexMeasureExistsPred82 : B.IsConvexMeasureLePred136 Z) : B.ArtinGaloisNs2186 y :=
  (ideal_iff_lem_104 B y).2 fun g hg => h g (convex_measure_iff_lem_130.2 fun ω => IsConvexMeasureExistsPred82 (hg.1 ω))
theorem ConvexMeasureConeNs26.mono {I J : Finset CombinatoricsGraphNs16} {y : X} (h : ConvexMeasureConeNs26 I y) (matrix_eq_zero_lem_168 : I ⊆ J) : ConvexMeasureConeNs26 J y :=
  fun g I' hg hd => h g I' hg (hd.mono_left matrix_eq_zero_lem_168)
theorem ConvexMeasureConeNs26.convex_measure_eq_lem_6174 {I I₁ I₂ : Finset CombinatoricsGraphNs16} {y : X} (h : ConvexMeasureConeNs26 (I ∪ I₁) y) {g : convexMeasureDef_312} (hg : CombinatoricsGraphNs702 g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : ConvexMeasureConeNs26 (I ∪ I₂) (g • y) := fun k I' hk hI' => by
  obtain ⟨I'', hk', h₁, h₂⟩ := ConvexMeasureNs182.disjoint_exists_lem_34 hg hk
  rw [Finset.disjoint_union_left] at hI'
  exact ConvexMeasureNs182.disjoint_mem_lem_10 (h _ I'' hk' (Finset.disjoint_union_left.2 ⟨h₂ I hd hI'.1, (h₁ hI'.2.symm).symm⟩))
theorem ConvexMeasureConeNs26.renaming {I : Finset CombinatoricsGraphNs16} {y : X} (h : ConvexMeasureConeNs26 I y) {g : convexMeasureDef_312} (hg : Renaming g.1 I) :
    ConvexMeasureConeNs26 I (g • y) := fun k I' hk hd => by
  rw [← mul_smul, ← ConvexMeasureNs182.combinatorics_graph_eq_of_disjoint_lem_40 hg hk hd, mul_smul, h k I' hk hd]
theorem WittSubspaceNs122.ArtinGaloisNs2186.convex_measure_eq_lem_4508 {B : WittSubspaceNs122} {y : X} (h : B.ArtinGaloisNs2186 y) : IsConvexMeasureExistsPred128 y := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := B.g.2
  have := (ConvexMeasureConeNs26.mono h (Finset.subset_union_left (s₂ := J))).renaming (matrix_eq_zero_lem_168.mono Finset.subset_union_right)
  exact ⟨_, smul_inv_smul B.g y ▸ this⟩
theorem ConvexMeasureConeNs2.convex_measure_eq_lem_4508 {Z : towerBound → Γ} {y : X} (h : ConvexMeasureConeNs2 Z y) (IsConvexMeasureExistsPred82 : Loc Z) : IsConvexMeasureExistsPred128 y := IsConvexMeasureExistsPred82.imp fun _ hI => h.convex_measure_prop_lem_1182 hI
theorem WittSubspaceNs122.convex_measure_iff_lem_140 {B B' : WittSubspaceNs122} (h : B.polynomialRingsDef_42 = B'.polynomialRingsDef_42) (h' : B.polynomial_rings_iff_lem_290 = B'.polynomial_rings_iff_lem_290) (y : X) : B.ArtinGaloisNs2186 y ↔ B'.ArtinGaloisNs2186 y := by
  rw [ideal_iff_lem_104, ideal_iff_lem_104, h, h']
theorem Eqv.polynomial_rings_exists_lem [Fintype Γ] {x : (towerBound → Γ) → X} (h : Eqv x) {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs2 E (x E) :=
  fun g hg => by rw [h g E hE, hg]
theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (towerBound → Δ) → X} (h : Eqv x) {f : Γ → Δ} (hf : CoreArithmeticNs118 f) :
    Eqv fun E : towerBound → Γ => x (f ∘ E) := fun g E hE => h g (f ∘ E) (hE.comp hf)
theorem convex_measure_exists_lem_258 {E₀ : towerBound → Γ} {y : X} (h : ConvexMeasureConeNs2 E₀ y) (g : convexMeasureDef_312) : IsConvexMeasureIffPred24 E₀ y (convex_measure_eq_lem_1760 g E₀) = g • y := by
  have ex : ∃ k : convexMeasureDef_312, convex_measure_eq_lem_1760 k E₀ = convex_measure_eq_lem_1760 g E₀ := ⟨g, rfl⟩
  have keep : convex_measure_eq_lem_1760 (g⁻¹ * ex.choose) E₀ = E₀ := by rw [ConvexMeasureNs182.witt_subspace_eq_lem_1874, ex.choose_spec, ConvexMeasureNs182.core_arithmetic_eq_lem_12090]
  rw [IsConvexMeasureIffPred24, dite_eq_left ex, ← mul_inv_cancel_left g ex.choose, mul_smul, h _ keep]
theorem convex_measure_eq_lem_4758 [Fintype Γ] {E₀ : towerBound → Γ} {y : X} (h₀ : MatrixLinearNs1134 E₀) (h : ConvexMeasureConeNs2 E₀ y) :
    Eqv (IsConvexMeasureIffPred24 E₀ y) ∧ IsConvexMeasureIffPred24 E₀ y E₀ = y := by
  refine ⟨fun g E hE => ?_, (convex_measure_exists_lem_258 h 1).trans (one_smul _ y)⟩
  obtain ⟨k, rfl⟩ := conj' h₀.1 hE.1 fun c => (h₀.2 c).trans (hE.2 c).symm
  rw [← ConvexMeasureNs182.witt_subspace_eq_lem_1874, convex_measure_exists_lem_258 h, convex_measure_exists_lem_258 h, mul_smul]

variable [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]
def absDef_484 (Z : towerBound → Γ) (u : X) : X := proj {y | ConvexMeasureConeNs2 Z y} u
def absDef_564 (u : X) : X := proj {y | ConvexMeasureConeNs18 y} u
def absDef_310 (I : Finset CombinatoricsGraphNs16) (u : X) : X := proj {y | ConvexMeasureConeNs26 I y} u
def ConvexMeasureConeNs14 (x : X) : Prop := ∀ p : X, ConvexMeasureConeNs18 p → tensorLiouvilleDef_126 x p ≤ 0

variable [IsIsometricSMul convexMeasureDef_312 X] [SMulCommClass convexMeasureDef_312 ℝ≥0 X]
theorem convex_measure_eq_zero_lem_972 (g : convexMeasureDef_312) : g • (0 : X) = 0 := by
  rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 (0 : X), smul_comm, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
theorem convex_measure_eq_lem_3814 (g : convexMeasureDef_312) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  convex_measure_eq_lem_1658 (isometry_smul X g).lipschitzWith (fun a x => smul_comm g a x) (dist_smul g x y)
theorem convex_measure_eq_lem_3466 (g : convexMeasureDef_312) (x y : X) : tensorLiouvilleDef_126 (g • x) (g • y) = tensorLiouvilleDef_126 x y :=
  convex_measure_eq_lem_5552 (isometry_smul X g) (convex_measure_eq_zero_lem_972 g) x y
theorem abs_eq_lem_178 (g : convexMeasureDef_312) {σ : Type} (s : Finset σ) (u : σ → X) : g • core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s fun i => g • u i := by
  rw [core_arithmetic_prop_lem_1546, core_arithmetic_prop_lem_1546]
  induction s.toList with
  | nil => exact convex_measure_eq_zero_lem_972 g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, convex_measure_eq_lem_3814, ih]
theorem closed_abs_mem_lem_6 (g : convexMeasureDef_312) {𝒦 : Set X} (h : ConvexMeasureNs650 𝒦) (u : X) : g • proj 𝒦 u = proj ((g • ·) '' 𝒦) (g • u) :=
  convex_measure_eq_lem_1548 (isometry_smul X g) h u
theorem closed_abs_mem_lem_4 (S : Set convexMeasureDef_312) : ConvexMeasureConeNs22 {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed {y : X | ∀ g ∈ S, g • y = y} := by
  refine ⟨⟨fun g _ => convex_measure_eq_zero_lem_972 g, fun c x hx g hg => by rw [smul_comm, hx g hg],
    fun x hx y hy g hg => by rw [convex_measure_eq_lem_3814, hx g hg, hy g hg]⟩, ?_⟩
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
theorem closed_abs_eq_lem_2 (Z : towerBound → Γ) : ConvexMeasureConeNs22 {y : X | ConvexMeasureConeNs2 Z y} ∧ IsClosed {y : X | ConvexMeasureConeNs2 Z y} := closed_abs_mem_lem_4 {g | convex_measure_eq_lem_1760 g Z = Z}
theorem closed_abs_eq_lem : ConvexMeasureConeNs22 {y : X | ConvexMeasureConeNs18 y} ∧ IsClosed {y : X | ConvexMeasureConeNs18 y} := by
  simpa [ConvexMeasureConeNs18] using closed_abs_mem_lem_4 (X := X) Set.univ
theorem closed_disjoint_abs_exists_lem (I : Finset CombinatoricsGraphNs16) : ConvexMeasureConeNs22 {y : X | ConvexMeasureConeNs26 I y} ∧ IsClosed {y : X | ConvexMeasureConeNs26 I y} := by
  have e : {y : X | ConvexMeasureConeNs26 I y} = {y | ∀ g ∈ {g : convexMeasureDef_312 | ∃ I', Renaming g.1 I' ∧ Disjoint I I'}, g • y = y} :=
    Set.ext fun y => ⟨fun h g ⟨I', hg, hd⟩ => h g I' hg hd, fun h g I' hg hd => h g ⟨I', hg, hd⟩⟩
  exact e ▸ closed_abs_mem_lem_4 _
theorem closed_abs_eq_lem_8 (B : WittSubspaceNs122) : ConvexMeasureConeNs22 {y : X | B.ArtinGaloisNs2186 y} ∧ IsClosed {y : X | B.ArtinGaloisNs2186 y} := by
  simp only [ideal_iff_lem_104]
  exact closed_abs_mem_lem_4 {g | ConvexMeasureNs182.IsDisjointIffPred B.polynomialRingsDef_42 B.polynomial_rings_iff_lem_290 g}
private theorem convex_measure_prop_lem_1642 (Z : towerBound → Γ) : ConvexMeasureNs650 {y : X | ConvexMeasureConeNs2 Z y} := (closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2
private theorem abs_eq_lem_690 (I : Finset CombinatoricsGraphNs16) : ConvexMeasureNs650 {y : X | ConvexMeasureConeNs26 I y} :=
  (closed_disjoint_abs_exists_lem I).1.convex_measure_eq_of_closed_lem (closed_disjoint_abs_exists_lem I).2
private theorem convex_measure_mem_lem_478 (g : convexMeasureDef_312) (x : X) : norm_integral_eq_of_measurable_lem (g • x) = norm_integral_eq_of_measurable_lem x := by rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← dist_smul g x 0, convex_measure_eq_zero_lem_972]
private theorem convex_measure_eq_lem_5730 {g : convexMeasureDef_312} {𝒦 : Set X} (h : ConvexMeasureNs650 𝒦) (hg : ∀ y ∈ 𝒦, g • y ∈ 𝒦)
    (hg' : ∀ y ∈ 𝒦, g⁻¹ • y ∈ 𝒦) (u : X) : g • proj 𝒦 u = proj 𝒦 (g • u) := by
  refine (closed_abs_mem_lem_6 g h u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact hg x hx
  · exact ⟨_, hg' y hy, smul_inv_smul g y⟩
private theorem convex_measure_eq_lem_1256 {g : convexMeasureDef_312} {𝒦 : Set X} (h : ConvexMeasureNs650 𝒦) (hg : ∀ y ∈ 𝒦, g • y = y) (u : X) :
    proj 𝒦 (g • u) = proj 𝒦 u := by
  rw [← convex_measure_eq_lem_5730 h (fun y hy => (hg y hy).symm ▸ hy)
    (fun y hy => (inv_smul_eq_iff.2 (hg y hy).symm).symm ▸ hy), hg _ (abelian_heights_mem_of_submodule_lem_2 h u)]
theorem convex_measure_eq_lem_4778 (g : convexMeasureDef_312) (Z : towerBound → Γ) (u : X) : g • absDef_484 Z u = absDef_484 (convex_measure_eq_lem_1760 g Z) (g • u) := by
  refine (closed_abs_mem_lem_6 g (convex_measure_prop_lem_1642 Z) u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact ConvexMeasureConeNs2.smul hx g
  · exact ⟨g⁻¹ • y, ConvexMeasureNs182.core_arithmetic_eq_lem_12090 g Z ▸ ConvexMeasureConeNs2.smul hy g⁻¹, smul_inv_smul g y⟩
theorem convex_measure_eq_lem_3160 (g : convexMeasureDef_312) (u : X) : absDef_564 (g • u) = absDef_564 u ∧ g • absDef_564 u = absDef_564 u :=
  have cc := (closed_abs_eq_lem (X := X)).1.convex_measure_eq_of_closed_lem closed_abs_eq_lem.2
  ⟨convex_measure_eq_lem_1256 cc (fun _ hy => hy g) u, abelian_heights_mem_of_submodule_lem_2 cc u g⟩
theorem convex_measure_eq_lem_4194 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : IsConvexMeasureEqPred184 Z Z') (h' : IsConvexMeasureEqPred184 Z' Z) (u : X) : absDef_484 Z u = absDef_484 Z' u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy => ConvexMeasureConeNs2.mono hy h, fun hy => ConvexMeasureConeNs2.mono hy h'⟩)
theorem convex_measure_iff_lem_194 (c : Γ) (u : X) : absDef_484 (fun _ => c) u = absDef_564 u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => hy g rfl, fun hy => ConvexMeasureConeNs18.polynomial_rings_exists_lem hy _⟩)
theorem convex_measure_iff_lem_368 (x : X) : ConvexMeasureConeNs14 x ↔ absDef_564 x = 0 := by
  obtain ⟨mem, self, le, -⟩ := convex_measure_le_of_closed_lem (closed_abs_eq_lem (X := X)).1 closed_abs_eq_lem.2 x
  refine ⟨fun h => ?_, fun h p hp => by simpa [show proj {y | ConvexMeasureConeNs18 y} x = 0 from h] using le p hp⟩
  exact convex_measure_iff_lem_82.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (self ▸ h _ mem) (sq_nonneg _)))
theorem ConvexMeasureConeNs14.g {x : X} (h : ConvexMeasureConeNs14 x) (g : convexMeasureDef_312) : ConvexMeasureConeNs14 (g • x) :=
  fun p hp => by rw [← hp g, convex_measure_eq_lem_3466]; exact h p hp
theorem ConvexMeasureConeNs14.smul {x : X} (h : ConvexMeasureConeNs14 x) (c : ℝ≥0) : ConvexMeasureConeNs14 (c • x) :=
  fun p hp => (convex_measure_eq_lem_1146 c x p).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (h p hp))
theorem closed_abs_eq_lem_10 : IsClosed {x : X | ConvexMeasureConeNs14 x} := by
  simp only [ConvexMeasureConeNs14, Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_le (cont_eq_lem_206.comp (.prodMk_left p)) continuous_const

structure ConvexMeasureConeNs28 (I I₁ : Finset CombinatoricsGraphNs16) (σ : ℕ → convexMeasureDef_312) (J : ℕ → Finset CombinatoricsGraphNs16) : Prop where
  disjoint_fld : Disjoint I I₁
  convex_measure_eq_lem_6174 : ∀ i, CombinatoricsGraphNs702 (σ i) I₁ (J i)
  core_arithmetic_eq_lem_5888 : ∀ i, Disjoint (J i) (I ∪ I₁)
  lin_indep_submodule_disjoint_exists_lem : Pairwise fun i i' => Disjoint (J i) (J i')
theorem disjoint_exists_lem_14 {I I₁ : Finset CombinatoricsGraphNs16} (h : Disjoint I I₁) (I₀ : Finset CombinatoricsGraphNs16) :
    ∃ σ J, ConvexMeasureConeNs28 I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, convex_measure_eq_lem_6174, core_arithmetic_eq_lem_5888, lin_indep_submodule_disjoint_exists_lem⟩ := ConvexMeasureNs182.disjoint_exists_lem_10 I₁ (I ∪ I₀)
  simp only [Finset.disjoint_union_right] at core_arithmetic_eq_lem_5888
  exact ⟨σ, J, ⟨h, convex_measure_eq_lem_6174, fun i => Finset.disjoint_union_right.2 ⟨(core_arithmetic_eq_lem_5888 i).2.1, (core_arithmetic_eq_lem_5888 i).1⟩, lin_indep_submodule_disjoint_exists_lem⟩,
    fun i => (core_arithmetic_eq_lem_5888 i).2.2⟩
private theorem convex_measure_eq_lem_766 {g : convexMeasureDef_312} {I : Finset CombinatoricsGraphNs16} (hg : Renaming g.1 I) (u : X) :
    g • absDef_310 I u = absDef_310 I (g • u) :=
  convex_measure_eq_lem_5730 (abs_eq_lem_690 I) (fun _ hy => ConvexMeasureConeNs26.renaming hy hg)
    (fun _ hy => ConvexMeasureConeNs26.renaming (g := g⁻¹) hy hg.core_arithmetic_eq_lem_90) u
private theorem convex_measure_eq_of_disjoint_lem_56 {g : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (hg : Renaming g.1 I') (hd : Disjoint I I') (u : X) :
    absDef_310 I (g • u) = absDef_310 I u := convex_measure_eq_lem_1256 (abs_eq_lem_690 I) (fun _ hy => hy g I' hg hd) u
private theorem convex_measure_eq_of_disjoint_lem_40 {I I₁ I₂ : Finset CombinatoricsGraphNs16} {u : X} (hu : ConvexMeasureConeNs26 (I ∪ I₁) u)
    (h : Disjoint I₁ (I ∪ I₂)) : absDef_310 (I ∪ I₂) u = absDef_310 I u := by
  have schemes_curves_eq_lem_248 : ConvexMeasureNs182.IsDisjointSubsetPred (fun _ I' => Disjoint I I') (I ∪ I₁) :=
    fun _ _ _ _ _ _ _ hB => hB I Finset.subset_union_left
  have set : ∀ J, {y : X | ConvexMeasureConeNs26 (I ∪ J) y} = ConvexMeasureNs182.IsMonoDisjointAbsEqPred X (fun _ I' => Disjoint I I') (J \ I) := fun J => by
    rw [← Finset.union_sdiff_self_eq_union]
    exact Set.ext fun y => ⟨fun hy g I' h₁ hg h₂ => hy g I' hg (Finset.disjoint_union_left.2 ⟨h₁, h₂.symm⟩),
      fun hy g I' hg hd => hy g I' (hd.mono_left Finset.subset_union_left) hg
        (hd.mono_left Finset.subset_union_right).symm⟩
  have off : Disjoint (I₂ \ I) (I ∪ I₁) := Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (h.mono_right (Finset.sdiff_subset.trans Finset.subset_union_right)).symm⟩
  have := set ∅
  rw [Finset.union_empty, Finset.empty_sdiff] at this
  rw [absDef_310, absDef_310, set, this, ConvexMeasureNs182.core_arithmetic_eq_of_disjoint_lem_8 convex_measure_eq_zero_lem_972 schemes_curves_eq_lem_248 hu off]
private theorem ConvexMeasureConeNs28.IsMatrixLePred24 {I I₁ σ J} (h : ConvexMeasureConeNs28 I I₁ σ J) {u : X} (hu : ConvexMeasureConeNs26 (I ∪ I₁) u) :
    ConvexMeasureNs182.CoreArithmeticNs1634 (fun i => σ i • u) (absDef_310 I u) := fun N i => by
  have core_arithmetic_eq_lem_5888 := fun j => Finset.disjoint_union_right.1 (h.core_arithmetic_eq_lem_5888 j)
  have off : ∀ j, Disjoint I (I₁ ∪ J j) := fun j => Finset.disjoint_union_right.2 ⟨h.disjoint_fld, (core_arithmetic_eq_lem_5888 j).1.symm⟩
  have abs_eq_zero_fld : ∀ j, ConvexMeasureConeNs26 (I ∪ J j) (σ j • u) := fun j => hu.convex_measure_eq_lem_6174 (h.convex_measure_eq_lem_6174 j) (off j)
  let IsCombinatoricsGraphLtPred14 := ((Finset.range (N + 1)).erase i).biUnion J
  refine ⟨_, abs_eq_lem_690 (I ∪ IsCombinatoricsGraphLtPred14), (closed_disjoint_abs_exists_lem _).1.smul, fun j hj hji => (abs_eq_zero_fld j).mono
    (Finset.union_subset_union le_rfl (Finset.subset_biUnion_of_mem J (by simp [hji, hj]))), ?_⟩
  refine (convex_measure_eq_of_disjoint_lem_40 (abs_eq_zero_fld i) (Finset.disjoint_union_right.2 ⟨(core_arithmetic_eq_lem_5888 i).1, ?_⟩)).trans
    (convex_measure_eq_of_disjoint_lem_56 (h.convex_measure_eq_lem_6174 i).renaming.1 (off i) u)
  exact (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => h.lin_indep_submodule_disjoint_exists_lem (Finset.ne_of_mem_erase hj).symm
private theorem convex_measure_le_lem_1428 {x : ℕ → X} {p : X} {r : ℝ} (h : ConvexMeasureNs182.CoreArithmeticNs1634 x p) (hr : ∀ i, norm_integral_eq_of_measurable_lem (x i) ≤ r) {N : ℕ}
    (hN : 0 < N) : dist (convexMeasureDef_132 x N) p ^ 2 ≤ r ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [closed_eq_lem_8, Nat.cast_succ]
  exact h.integrable_integral_eq_of_tendsto_lem hr n
theorem convex_measure_eq_of_disjoint_lem_10 {I I₁ : Finset CombinatoricsGraphNs16} (hd : Disjoint I I₁) {Z : towerBound → Γ} {Z₁ : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) (h_step_hyp_40950 : DependsOn Z₁ (I₁ : Set CombinatoricsGraphNs16)) {u : X} (hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z Z₁) u) :
    absDef_310 I u = absDef_484 Z u := by
  refine (convex_measure_eq_lem_2110 (convex_measure_prop_lem_1642 Z) (abs_eq_lem_690 I) (fun _ hy => ConvexMeasureConeNs2.convex_measure_prop_lem_1182 hy IsConvexMeasureExistsPred82) fun g hg => ?_).symm
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := g.2
  obtain ⟨σ, I₁', core_arithmetic_eq_lem_5888, hσ⟩ := disjoint_exists_lem_6 I₁ (I ∪ J)
  simp only [Finset.disjoint_union_right] at core_arithmetic_eq_lem_5888
  have off : Disjoint I (I₁ ∪ I₁') := Finset.disjoint_union_right.2 ⟨hd, core_arithmetic_eq_lem_5888.2.1.symm⟩
  have IsSumEqZeroPred6 : DependsOn (convex_measure_eq_lem_1760 σ Z₁) (I₁' : Set CombinatoricsGraphNs16) := by
    simpa using hσ.combinatorics_graph_prop_of_disjoint_lem (Finset.disjoint_empty_left _) (Z := Z₁) (by simpa using h_step_hyp_40950)
  have fixed : g • σ • u = σ • u := hu.smul σ g (by
    rw [ConvexMeasureNs182.combinatorics_graph_eq_lem_3612 σ Z, ConvexMeasureNs182.combinatorics_graph_eq_lem_3612 g (convex_measure_eq_lem_1760 σ Z), Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hσ.renaming.1 off.symm IsConvexMeasureExistsPred82, hg,
      Renaming.combinatorics_graph_eq_of_disjoint_lem_20 matrix_eq_zero_lem_168 core_arithmetic_eq_lem_5888.2.2.symm IsSumEqZeroPred6])
  have abs_eq_zero_fld : ConvexMeasureConeNs26 (I ∪ I₁') (σ • u) := (hu.convex_measure_prop_lem_1182 (ConvexMeasureNs182.convex_measure_prop_lem_56 IsConvexMeasureExistsPred82 h_step_hyp_40950)).convex_measure_eq_lem_6174 hσ off
  have e : absDef_310 I u = absDef_310 (I ∪ J) (σ • u) := by
    rw [convex_measure_eq_of_disjoint_lem_40 abs_eq_zero_fld (Finset.disjoint_union_right.2 core_arithmetic_eq_lem_5888.2), convex_measure_eq_of_disjoint_lem_56 hσ.renaming.1 off]
  change g • absDef_310 I u = absDef_310 I u
  rw [e, convex_measure_eq_lem_766 (matrix_eq_zero_lem_168.mono Finset.subset_union_right), fixed]
theorem convex_measure_eq_lem_1872 {I₁ : Finset CombinatoricsGraphNs16} {u : X} (hu : ConvexMeasureConeNs26 I₁ u) : absDef_310 ∅ u = absDef_564 u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => g.2.elim fun I hI => hy g I hI (Finset.disjoint_empty_left I),
    fun hy g _ _ _ => hy g⟩)
theorem polynomialRingsDef_124 {Z : towerBound → Γ} {Z' : towerBound → Δ} {E : towerBound → Θ} (h : ConvexMeasureNs2060 Z Z' E) (hE : IsConvexMeasureEqPred184 E Z) {u : X}
    (hu : ConvexMeasureConeNs2 Z' u) : absDef_484 Z u = absDef_484 E u := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨g, I₁, hd, keep, fn⟩ := h.convex_measure_eq_lem_6604 hE hI
  have h_step_hyp_49036 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E (IsPrimeLePred116 I₁)) (g • u) := (hu.smul g).mono fn
  have h_step_hyp_46630 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z (IsPrimeLePred116 I₁)) (g • u) :=
    h_step_hyp_49036.mono fun _ _ e => Prod.ext (hE _ _ (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  refine smul_left_cancel g ?_
  rw [convex_measure_eq_lem_4778, convex_measure_eq_lem_4778, keep, ConvexMeasureNs182.combinatorics_graph_eq_lem_6082 hE keep, ← convex_measure_eq_of_disjoint_lem_10 hd hI (ConvexMeasureNs182.convex_measure_eq_lem_6710 I₁) h_step_hyp_46630,
    convex_measure_eq_of_disjoint_lem_10 hd (ConvexMeasureNs182.combinatorics_graph_prop_lem_972 hE hI) (ConvexMeasureNs182.convex_measure_eq_lem_6710 I₁) h_step_hyp_49036]
theorem disjoint_abs_eq_lem_4 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {u : X} (hu : ConvexMeasureConeNs2 Z' u) : absDef_484 Z u = absDef_564 u :=
  (polynomialRingsDef_124 (ConvexMeasureNs182.core_arithmetic_ne_lem_8 h) (fun _ _ _ => rfl) hu).trans (convex_measure_iff_lem_194 () u)
theorem disjoint_abs_eq_lem_2 {I I₀ : Finset CombinatoricsGraphNs16} (hd : Disjoint I I₀) {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) {u : X}
    (hu : ConvexMeasureConeNs26 I u) :
    proj {y : X | ∀ (g : convexMeasureDef_312) (I' : Finset CombinatoricsGraphNs16), convex_measure_eq_lem_1760 g Z = Z → Renaming g.1 I' → Disjoint I' I₀ → g • y = y} u =
      absDef_484 Z u := by
  have schemes_curves_eq_lem_248 : ConvexMeasureNs182.IsDisjointSubsetPred (fun g _ => convex_measure_eq_lem_1760 g Z = Z) I := fun σ g S _ _ hσ hS _ hg => by
    have keep := Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hσ hS.symm IsConvexMeasureExistsPred82
    change convex_measure_eq_lem_1760 σ⁻¹ (convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 σ Z)) = Z
    rw [keep, show convex_measure_eq_lem_1760 g Z = convex_measure_eq_lem_1760 σ Z from hg.trans keep.symm, ConvexMeasureNs182.core_arithmetic_eq_lem_12090]
  refine (ConvexMeasureNs182.core_arithmetic_eq_of_disjoint_lem_8 convex_measure_eq_zero_lem_972 schemes_curves_eq_lem_248 hu hd.symm).trans (congrArg (proj · u) (Set.ext fun y => ?_))
  exact ⟨fun hy g hg => g.2.elim fun I' hI' => hy g I' hg hI' (Finset.disjoint_empty_right I'),
    fun hy g _ hg _ _ => hy g hg⟩
theorem convex_measure_prop_lem_712 {I : Finset CombinatoricsGraphNs16} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) (u : X) :
    ConvexMeasureConeNs26 I (absDef_484 Z u) := (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 u).1.convex_measure_prop_lem_1182 IsConvexMeasureExistsPred82
theorem convex_measure_le_lem_3804 {I I₁ σ J} (h : ConvexMeasureConeNs28 I I₁ σ J) {u : X} (hu : ConvexMeasureConeNs26 (I ∪ I₁) u) {N : ℕ} (hN : 0 < N) :
    dist (convexMeasureDef_132 (fun i => σ i • u) N) (absDef_310 I u) ^ 2 ≤ norm_integral_eq_of_measurable_lem u ^ 2 / N :=
  convex_measure_le_lem_1428 (h.IsMatrixLePred24 hu) (fun i => (convex_measure_mem_lem_478 (σ i) u).le) hN
structure TendstoStruct2 (Z : towerBound → Γ) (MatrixLinearNs2518 : ℕ → towerBound → Δ) (g : ℕ → convexMeasureDef_312) : Prop where
  keep : ∀ i, convex_measure_eq_lem_1760 (g i) Z = Z
  move : ∀ i, convex_measure_eq_lem_1760 (g i) (MatrixLinearNs2518 0) = MatrixLinearNs2518 i
  ind : ∀ i, Indep (MatrixLinearNs2518 i) (mvpoly_poly_eq_lem_28 Z fun ω (l : Fin i) => MatrixLinearNs2518 l ω)
theorem tendsto_le_lem_42 {Z : towerBound → Γ} {MatrixLinearNs2518 : ℕ → towerBound → Δ} {g} (h : TendstoStruct2 Z MatrixLinearNs2518 g) {u : X} (hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z (MatrixLinearNs2518 0)) u) :
    (∀ N : ℕ, 0 < N → dist (convexMeasureDef_132 (fun i => g i • u) N) (absDef_484 Z u) ^ 2 ≤ norm_integral_eq_of_measurable_lem u ^ 2 / N) ∧
    Tendsto (IsPolynomialRingsExistsPred102 fun i => g i • u) atTop (𝓝 (absDef_484 Z u)) := by
  have IsMatrixLePred24 : ConvexMeasureNs182.CoreArithmeticNs1634 (fun i => g i • u) (absDef_484 Z u) := fun N i => by
    have fix : ∀ j, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z (MatrixLinearNs2518 j)) (g j • u) := fun j => by
      simpa only [ConvexMeasureNs182.combinatorics_graph_eq_lem_3612, h.keep, h.move] using hu.smul (g j)
    have fn : IsConvexMeasureEqPred184 Z (ConvexMeasureNs182.IsAbsNePred Z MatrixLinearNs2518 i (N + 1)) := fun _ _ e => congrArg Prod.fst e
    refine ⟨_, convex_measure_prop_lem_1642 (ConvexMeasureNs182.IsAbsNePred Z MatrixLinearNs2518 i (N + 1)), (closed_abs_eq_lem_2 _).1.smul,
      fun j hj hji => (fix j).mono (ConvexMeasureNs182.core_arithmetic_prop_lem_1326 (Nat.lt_succ_of_le hj) hji), ?_⟩
    refine (polynomialRingsDef_124 (ConvexMeasureNs182.core_arithmetic_prop_lem_2780 (ConvexMeasureNs182.core_arithmetic_prop_lem_454 h.ind i (N + 1)) fn) fn (fix i)).trans ?_
    exact convex_measure_eq_lem_1256 (convex_measure_prop_lem_1642 Z) (fun _ hy => hy _ (h.keep i)) u
  exact ⟨fun N hN => convex_measure_le_lem_1428 IsMatrixLePred24 (fun i => (convex_measure_mem_lem_478 (g i) u).le) hN,
    IsMatrixLePred24.tendsto_eq_lem_20 fun i => (convex_measure_mem_lem_478 (g i) u).le⟩
theorem card_abs_sum_le_lem_34 (S : Subgroup convexMeasureDef_312) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (convexMeasureDef_132 (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ norm_integral_eq_of_measurable_lem u ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have : IsIsometricSMul S X := ⟨fun s => isometry_smul X s.1⟩
  have e : {y : X | ∀ s ∈ S, s • y = y} = MulAction.fixedPoints S X :=
    Set.ext fun y => ⟨fun h s => h s.1 s.2, fun h s hs => h ⟨s, hs⟩⟩
  have cone := closed_abs_mem_lem_4 (X := X) (S : Set convexMeasureDef_312)
  have sum_ne_zero_of_abs_lem := convex_measure_le_lem_2912 (cone.1.convex_measure_eq_of_closed_lem cone.2) u cone.1.zero
  simp only [closed_eq_lem_8, e]
  refine (card_sum_le_lem_160 (G := S) u n).trans ?_
  rw [Nat.cast_succ, ← e]
  gcongr
  exact sum_ne_zero_of_abs_lem
theorem abs_exists_lem_102 {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) (I₀ : Finset CombinatoricsGraphNs16) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z → Renaming g.1 I' → g • y = y} u) (absDef_484 Z u) ≤ ε := by
  have cc : ∀ I : Finset CombinatoricsGraphNs16, ConvexMeasureNs650 {y : X | ∀ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z → Renaming g.1 I → g • y = y} := fun I => by
    have cone := closed_abs_mem_lem_4 (X := X) {g | convex_measure_eq_lem_1760 g Z = Z ∧ Renaming g.1 I}
    simpa only [Set.mem_ofPred_eq, and_imp] using cone.1.convex_measure_eq_of_closed_lem cone.2
  have e : ⋂ I : Finset CombinatoricsGraphNs16, {y : X | ∀ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z → Renaming g.1 I → g • y = y} = {y | ConvexMeasureConeNs2 Z y} :=
    Set.ext fun y => Set.mem_iInter.trans ⟨fun h g hg => g.2.elim fun I hI => h I g hg hI, fun h _ g hg _ => h g hg⟩
  have lim := tendsto_eq_lem_24 cc (fun _ _ hI _ hy g hg hr => hy g hg (hr.mono hI)) (e ▸ (convex_measure_prop_lem_1642 Z).ne) u
  rw [e] at lim
  obtain ⟨I, hI⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 lim ε hε)
  exact ⟨I ∪ I₀, Finset.subset_union_right, fun I' hI' => (hI I' (Finset.subset_union_left.trans hI')).le⟩
end G

end PlacedTensorLiouville.MatrixLinearNs370
