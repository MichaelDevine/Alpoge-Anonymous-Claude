module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart44

import Proofs.CoreArithmetic.ConvexMeasureNs182SpaceCoreArithmeticMemPart2

import Proofs.CoreArithmetic.ConvexMeasureNs182MonoDisjointAbsPart2

import Proofs.CoreArithmetic.ConvexMeasureNs182DisjointExists10Part2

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

theorem ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem {𝒦 : Set X} (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) : ConvexMeasureNs650 𝒦 :=
  ⟨hc, CoreArithmeticNs3666.convex_measure_prop_lem_108 h.smul h.box, ⟨0, h.zero⟩⟩

theorem ConvexMeasureConeNs22.convex_measure_eq_lem_122 {𝒦 : Set X} (h : ConvexMeasureConeNs22 𝒦) : ConvexMeasureConeNs22 (closure 𝒦) where
  zero := subset_closure h.zero
  smul c x hx := map_mem_closure (CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.comp (continuous_const.prodMk
    continuous_id)) hx fun y hy => h.smul c y hy
  box x hx y hy := map_mem_closure₂ (f := fun a b : X => CoreArithmeticNs3666.box a b)
    (CoreArithmeticNs3666.convex_measure_le_of_cont_lem_2.comp (continuous_fst.prodMk continuous_snd)) hx hy h.box

theorem closed_abs_le_lem_2 (u : X) : ConvexMeasureConeNs22 {x | 0 ≤ tensorLiouvilleDef_126 u x} ∧ IsClosed {x | 0 ≤ tensorLiouvilleDef_126 u x} := by
  refine ⟨⟨by simp, fun c x hx => ?_, fun x hx y hy => ?_⟩, isClosed_le
    continuous_const (CoreArithmeticNs3666.cont_eq_lem_206.comp (continuous_const.prodMk continuous_id))⟩
  · simp only [Set.mem_ofPred_eq, CoreArithmeticNs3666.convex_measure_eq_lem_5064] at hx ⊢; exact mul_nonneg c.2 hx
  · simp only [Set.mem_ofPred_eq] at hx hy ⊢; linarith [CoreArithmeticNs3666.convex_measure_le_lem_3684 u x y]

theorem convex_measure_le_of_closed_lem {𝒦 : Set X} (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ tensorLiouvilleDef_126 z (proj 𝒦 z) = norm_integral_eq_of_measurable_lem (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, tensorLiouvilleDef_126 z u ≤ tensorLiouvilleDef_126 (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, tensorLiouvilleDef_126 z u - norm_integral_eq_of_measurable_lem u ^ 2 / 2 ≤ norm_integral_eq_of_measurable_lem (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ norm_integral_eq_of_measurable_lem (proj 𝒦 z) ^ 2 - (2 * tensorLiouvilleDef_126 z u - norm_integral_eq_of_measurable_lem u ^ 2) := by
  obtain ⟨h₁, h₂⟩ := CoreArithmeticNs3666.core_arithmetic_le_lem_2206 (ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem h hc) h.smul z
  have hd : ∀ u ∈ 𝒦, dist u (CoreArithmeticNs176.proj 𝒦 z) ^ 2 ≤
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (CoreArithmeticNs176.proj 𝒦 z) ^ 2 - (2 * CoreArithmeticNs3666.tensorLiouvilleDef_126 z u - CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem u ^ 2) := fun u hu => by
    rw [CoreArithmeticNs3666.abs_le_lem_16, CoreArithmeticNs3666.convex_measure_eq_lem_500]; linarith [h₂ u hu]
  exact ⟨CoreArithmeticNs176.abelian_heights_mem_of_submodule_lem_2 (ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem h hc) z, h₁, h₂,
    fun u hu => by nlinarith [hd u hu, sq_nonneg (dist u (CoreArithmeticNs176.proj 𝒦 z))], hd⟩

private theorem abs_eq_zero_lem_40 (u u' : ℕ → X) {δ : ℝ} :
    ∀ N : ℕ, (∀ i < N, dist (u i) (u' i) ≤ δ) → dist (abs_eq_zero_lem_246 u N) (abs_eq_zero_lem_246 u' N) ≤ N * δ
  | 0, _ => by simp [show abs_eq_zero_lem_246 u 0 = 0 from rfl, show abs_eq_zero_lem_246 u' 0 = 0 from rfl]
  | N + 1, h => (CoreArithmeticNs3666.convex_measure_eq_lem_7224 (abs_eq_zero_lem_246 u N) (u N) (abs_eq_zero_lem_246 u' N) (u' N)).trans <| by
      push_cast
      linarith [abs_eq_zero_lem_40 u u' N fun i hi => h i (Nat.lt_succ_of_lt hi), h N N.lt_succ_self]

private theorem artin_galois_le_lem_704 {σ : Type} (u u' : σ → X) : ∀ l : List σ,
    dist ((l.map u).foldr CoreArithmeticNs3666.box 0) ((l.map u').foldr CoreArithmeticNs3666.box 0) ≤
      (l.map fun i => dist (u i) (u' i)).sum
  | [] => by simp
  | i :: l => (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl (artin_galois_le_lem_704 u u' l))

private theorem CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem_2 {𝒦 : Set X} (hK : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦)
    {z u : X} (hu : u ∈ 𝒦)
    (hle : ∀ v ∈ 𝒦, tensorLiouvilleDef_126 z v ≤ tensorLiouvilleDef_126 u v) (hn : norm_integral_eq_of_measurable_lem u ^ 2 ≤ tensorLiouvilleDef_126 z u) : proj 𝒦 z = u := by
  obtain ⟨hp, h₁, h₂, -⟩ := convex_measure_le_of_closed_lem hK hc z
  have hsq : dist (proj 𝒦 z) u ^ 2 ≤ 0 := by
    rw [CoreArithmeticNs3666.abs_le_lem_16]; linarith [hle _ hp, h₂ u hu, CoreArithmeticNs3666.convex_measure_eq_lem_500 (proj 𝒦 z) u]
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := proj 𝒦 z) (y := u)])

private theorem CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem {𝒦 : Set X} (hK : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) (z : X) :
    norm_integral_eq_of_measurable_lem z ^ 2 = norm_integral_eq_of_measurable_lem (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [CoreArithmeticNs3666.abs_le_lem_16]; linarith [(convex_measure_le_of_closed_lem hK hc z).2.1]

theorem convex_measure_eq_of_closed_lem_2 {𝒦 : Set X} (h : ConvexMeasureConeNs22 𝒦) (hc : IsClosed 𝒦) {z z' : X}
    (e : ∀ u ∈ 𝒦, tensorLiouvilleDef_126 z u = tensorLiouvilleDef_126 z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  obtain ⟨hp, h₁, h₂, -⟩ := convex_measure_le_of_closed_lem h hc z'
  exact CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem_2 h hc hp (fun v core_arithmetic_eq_lem_15176 => (e v core_arithmetic_eq_lem_15176).trans_le (h₂ v core_arithmetic_eq_lem_15176))
    (h₁.symm.trans (e _ hp).symm).le

open Finset in
theorem convex_measure_le_of_sum_lem_12 (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), tensorLiouvilleDef_126 (u i) z) / (N + 1) ≤ tensorLiouvilleDef_126 (IsPolynomialRingsExistsPred102 u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (IsPolynomialRingsExistsPred102 u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), norm_integral_eq_of_measurable_lem (u i) ^ 2) / (N + 1) - norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (IsPolynomialRingsExistsPred102 u N) (IsPolynomialRingsExistsPred102 u' N) ≤
        (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, ConvexMeasureNs650 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → IsPolynomialRingsExistsPred102 u N ∈ 𝒦 := by
  have h0 : ∀ i ∈ range (N + 1), (0 : ℝ) ≤ 1 / (N + 1) := fun _ _ => by positivity
  have h1 : ∑ _i ∈ range (N + 1), (1 / (N + 1 : ℝ)) = 1 := by simp; field_simp
  have hip := sum_le_lem_246 (range (N + 1)) _ u h0 h1
  refine ⟨fun z => ?_, ?_, fun u' => ?_, fun 𝒦 h_step_hyp_13302 hu => CoreArithmeticNs176.core_arithmetic_mem_lem_402 _ _ u h0 h1 h_step_hyp_13302
    fun i hi => hu i (Nat.lt_succ_iff.mp (mem_range.mp hi))⟩
  · simpa [← mul_sum, div_eq_inv_mul, MatrixLinearNs370.IsPolynomialRingsExistsPred102] using hip.1 z
  · unfold MatrixLinearNs370.IsPolynomialRingsExistsPred102
    set b := CoreArithmeticNs176.convexMeasureDef_750 (range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u
    have hS : ∑ i ∈ range (N + 1), tensorLiouvilleDef_126 b (u i) = (N + 1) * norm_integral_eq_of_measurable_lem b ^ 2 := by
      simp_rw [convex_measure_eq_lem_500 b]; rw [← mul_sum] at hip; rw [← hip.2]; field_simp
    simp_rw [abs_le_lem_16, sum_sub_distrib, sum_add_distrib, ← mul_sum, hS]
    simp; field_simp; ring
  · have := CoreArithmeticNs176.sum_le_lem_1280 _ _ u h0 h1 u'
    simpa [← mul_sum, div_eq_inv_mul, MatrixLinearNs370.IsPolynomialRingsExistsPred102] using this

theorem sum_le_lem_286 (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, tensorLiouvilleDef_126 z (u i) ≤ tensorLiouvilleDef_126 z
    (abs_eq_zero_lem_246 u N) := by
  convert CoreArithmeticNs3666.sum_le_lem_286 z u N using 2
  induction N with
  | zero => rfl
  | succ n ih => simp only [MatrixLinearNs370.abs_eq_zero_lem_246, CoreArithmeticNs3666.abs_eq_zero_lem_246, ih]

theorem abs_sum_le_lem_160 {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, tensorLiouvilleDef_126 z (u i) ≤ tensorLiouvilleDef_126 z
    (core_arithmetic_prop_lem_1546 s u) := by
  suffices ∀ l : List X, (l.map (tensorLiouvilleDef_126 z)).sum ≤ tensorLiouvilleDef_126 z (l.foldr (· ⊞₂ ·) 0) by
    have h := this (s.toList.map u); rwa [List.map_map, Finset.sum_map_toList] at h
  intro l
  induction l with
  | nil => simp [convex_measure_eq_zero_lem_128]
  | cons a l ih => simpa using by linarith [convex_measure_le_lem_3684 z a (l.foldr (· ⊞₂ ·) 0)]

theorem convex_measure_le_lem_846 (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (convexMeasureDef_132 u N) (convexMeasureDef_132 u' N) ≤ δ := by
  rw [convexMeasureDef_132, convexMeasureDef_132, PlacedTensorLiouville.CoreArithmeticNs3666.tensor_liouville_eq_lem_858]
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using h0
  · simpa using (inv_mul_le_iff₀ (by exact_mod_cast hN)).2 (abs_eq_zero_lem_40 u u' N h)

theorem ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 {𝒦 : Set X} (h : ConvexMeasureConeNs22 𝒦) {σ : Type} {s : Finset σ} {u : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 s u ∈ 𝒦 :=
  ConvexMeasureNs182.core_arithmetic_mem_lem_1108 h.zero h.box
    (by simpa only [List.forall_mem_map, Finset.mem_toList] using hu)

theorem sum_le_lem_206 {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  rw [← Finset.sum_map_toList]
  exact artin_galois_le_lem_704 u u' s.toList

theorem convex_measure_eq_lem_5106 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ}
    {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : core_arithmetic_prop_lem_1546 (insert a s) u = u a ⊞₂ core_arithmetic_prop_lem_1546 s u :=
  ConvexMeasureNs182.core_arithmetic_eq_lem_2768 h (l' := (a :: s.toList).map u)
    (((Finset.cons_eq_insert a s ha) ▸ Finset.toList_cons ha).map u)
    (by simpa only [List.forall_mem_map, Finset.mem_toList] using hu)

theorem IsCoreArithmeticEqPred2 {h_step_hyp_57338 h_step_hyp_62502 h_step_hyp_44094 : Set X} (h₀ : ConvexMeasureConeNs22 h_step_hyp_57338) (c₀ : IsClosed h_step_hyp_57338) (h₁ : ConvexMeasureConeNs22 h_step_hyp_62502)
    (c₁ : IsClosed h_step_hyp_62502)
    (h₂ : ConvexMeasureConeNs22 h_step_hyp_44094) (c₂ : IsClosed h_step_hyp_44094) (h : ∀ y ∈ h_step_hyp_44094, proj h_step_hyp_62502 y ∈ h_step_hyp_57338) (u : X) :
    norm_integral_eq_of_measurable_lem (proj h_step_hyp_62502 u) ^ 2 + norm_integral_eq_of_measurable_lem (proj h_step_hyp_44094 u) ^ 2 ≤ norm_integral_eq_of_measurable_lem u ^ 2 + norm_integral_eq_of_measurable_lem (proj h_step_hyp_57338 u) ^ 2 := by
  have : dist u (proj h_step_hyp_57338 u) ^ 2 ≤ dist u (proj h_step_hyp_62502 (proj h_step_hyp_44094 u)) ^ 2 := by
    gcongr; exact convex_measure_le_lem_2912 (ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem h₀ c₀) u (h _ (abelian_heights_mem_of_submodule_lem_2 (ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem h₂ c₂) u))
  linarith [convex_measure_le_lem_3612 (ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem h₁ c₁) u (proj h_step_hyp_44094 u), CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem h₀ c₀ u,
    CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem h₁ c₁ u, CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem h₂ c₂ u]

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

def Eqv [Fintype Γ] (x : (towerBound → Γ) → X) : Prop := ∀ (g : convexMeasureDef_312)
    (E : towerBound → Γ), MatrixLinearNs1134 E → g • x E = x (convex_measure_eq_lem_1760 g E)

open Classical in
def IsConvexMeasureIffPred24 (E₀ : towerBound → Γ) (y : X) (E : towerBound → Γ) : X := if h : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E₀ = E then
    h.choose • y else y

theorem ConvexMeasureConeNs2.mono {Z : towerBound → Γ} {Z' : towerBound → Δ} {y : X} (h : ConvexMeasureConeNs2 Z y) (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z Z') : ConvexMeasureConeNs2 Z' y :=
  fun g hg => h g (funext fun ω => IsConvexMeasureExistsPred82 _ _ (congrFun hg ω))

theorem ConvexMeasureConeNs2.smul {Z : towerBound → Γ} {y : X} (h : ConvexMeasureConeNs2 Z y) (g : convexMeasureDef_312) : ConvexMeasureConeNs2 (convex_measure_eq_lem_1760 g Z)
    (g • y) := fun k hh => by
  have hk := h (g⁻¹ * k * g) (funext fun ω => by
    have := congrFun hh (g.1 ω)
    simp only [convex_measure_eq_lem_1760, Function.comp_apply, Equiv.symm_apply_apply] at this
    exact this)
  nth_rw 2 [← hk]
  simp [smul_smul, mul_assoc]

theorem ConvexMeasureConeNs18.polynomial_rings_exists_lem {y : X} (h : ConvexMeasureConeNs18 y) (Z : towerBound → Γ) : ConvexMeasureConeNs2 Z y :=
  fun g _ => h g

theorem ConvexMeasureConeNs2.convex_measure_eq_lem_7594 {Z : towerBound → Γ} {y : X} (h : ConvexMeasureConeNs2 Z y) (IsConvexMeasureExistsPred82 : Loc Z) : ConvexMeasureNs956 y :=
  IsConvexMeasureExistsPred82.imp fun _ hI => ConvexMeasureConeNs2.mono h fun _ _ h => hI fun n hn => congrFun h ⟨n, hn⟩

theorem ConvexMeasureConeNs2.convex_measure_prop_lem_1182 {Z : towerBound → Γ} {y : X} (h : ConvexMeasureConeNs2 Z y) {I : Finset CombinatoricsGraphNs16}
    (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) :
    ConvexMeasureConeNs26 I y :=
  fun g _ hg hd => h g (Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hg hd.symm IsConvexMeasureExistsPred82)

theorem ConvexMeasureConeNs2.on {Z : towerBound → Γ} {y : X} (h : ConvexMeasureConeNs2 Z y) {B : WittSubspaceNs122} (IsConvexMeasureExistsPred82 : B.IsConvexMeasureLePred136 Z) : B.ArtinGaloisNs2186 y := by
  refine ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (h.smul B.g⁻¹) ?_
  rw [convex_measure_iff_lem_274, convex_measure_eq_lem_5010, PlacedTensorLiouville.ConvexMeasureNs106.ArtinGaloisNs2186, Setoid.le_def]
  exact fun hab => IsConvexMeasureExistsPred82 (show PlacedTensorLiouville.coreArithmeticDef_826 B.I _ _ by simpa [Equiv.Perm.inv_def] using hab)

theorem ConvexMeasureConeNs26.mono {I J : Finset CombinatoricsGraphNs16} {y : X} (h : ConvexMeasureConeNs26 I y) (matrix_eq_zero_lem_168 : I ⊆ J) : ConvexMeasureConeNs26 J y :=
  fun g I' hg hd => h g I' hg (Disjoint.mono_left matrix_eq_zero_lem_168 hd)

theorem ConvexMeasureConeNs26.convex_measure_eq_lem_6174 {I I₁ I₂ : Finset CombinatoricsGraphNs16} {y : X} (h : ConvexMeasureConeNs26 (I ∪ I₁) y) {g : convexMeasureDef_312}
    (hg : CombinatoricsGraphNs702 g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : ConvexMeasureConeNs26 (I ∪ I₂) (g • y) := by
  intro k I' hh hd'
  rw [Finset.disjoint_union_left] at hd'
  obtain ⟨I'', h_le_hyp_12442, h₁, h₂⟩ := ConvexMeasureNs182.disjoint_exists_lem_34 hg hh
  simpa [smul_smul, mul_assoc] using congrArg (g • ·) (h _ I'' h_le_hyp_12442
    (Finset.disjoint_union_left.2 ⟨h₂ I hd hd'.1, (h₁ hd'.2.symm).symm⟩))

private theorem combinatorics_graph_iff_lem_384 {I : Finset CombinatoricsGraphNs16} {a b : towerBound} : IsTensorLiouvilleLtPred I a b ↔ ∀ n, n ∉ I → a n = b n := by
  unfold IsTensorLiouvilleLtPred; rw [Setoid.ker_def, funext_iff]; simp

private theorem combinatorics_graph_iff_lem_488 {I : Finset CombinatoricsGraphNs16} {a b : towerBound} : coreArithmeticDef_826 I a b ↔ ∀ n ∈ I, a n = b n := by
  unfold coreArithmeticDef_826; rw [Setoid.ker_def, funext_iff]; simp

private theorem convex_measure_iff_lem_312 {Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16} {q : Equiv.Perm towerBound}
    (h : Y.move q = Y') (a b : towerBound) :
    Y a b ↔ Y' (q a) (q b) := by
  subst h; show _ ↔ Y (q.symm (q a)) (q.symm (q b)); simp

private theorem convex_measure_mem_lem_118 (A I : Finset CombinatoricsGraphNs16) : IsTensorLiouvilleLtPred (A \ I) = coreArithmeticDef_826 I ⊓ IsTensorLiouvilleLtPred A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, combinatorics_graph_iff_lem_488, combinatorics_graph_iff_lem_384, Finset.mem_sdiff]; grind

private theorem convex_measure_prop_lem_140 {g : Equiv.Perm towerBound} {I' : Finset CombinatoricsGraphNs16} (hg : Renaming g I')
    {u v : towerBound} (h : coreArithmeticDef_826 I' (g u) (g v)) : coreArithmeticDef_826 I' u v := by
  let w : towerBound := fun n => if n ∈ I' then u n else v n
  have hw := combinatorics_graph_iff_lem_488.1 (hg.2 u w (combinatorics_graph_iff_lem_488.2 fun n hn => by simp [w, hn]))
  have := combinatorics_graph_iff_lem_488.1 h; have := combinatorics_graph_iff_lem_384.1 (hg.1 w); have := combinatorics_graph_iff_lem_384.1 (hg.1 v)
  have hwv : w = v := g.injective (funext fun n => by grind)
  exact combinatorics_graph_iff_lem_488.2 fun n hn => by simpa [w, hn] using congrFun hwv n

private theorem convex_measure_iff_of_disjoint_lem {g : Equiv.Perm towerBound} {I I' : Finset CombinatoricsGraphNs16}
    (hg : Renaming g I') (hd : Disjoint I I') (u v : towerBound) : IsTensorLiouvilleLtPred I u v ↔ IsTensorLiouvilleLtPred I (g u) (g v) := by
  have := combinatorics_graph_iff_lem_384.1 (hg.1 u); have := combinatorics_graph_iff_lem_384.1 (hg.1 v); have hd' := Finset.disjoint_right.1 hd
  simp only [combinatorics_graph_iff_lem_384]; refine ⟨fun h => ?_, fun h => ?_⟩
  · have := combinatorics_graph_iff_lem_488.1 (hg.2 u v (combinatorics_graph_iff_lem_488.2 fun n hn => h n (hd' hn))); grind
  · have := combinatorics_graph_iff_lem_488.1 (convex_measure_prop_lem_140 hg (combinatorics_graph_iff_lem_488.2 fun n hn => h n (hd' hn))); grind

private theorem combinatorics_graph_eq_of_disjoint_lem_34 {g : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (hg : Renaming (↑g) I')
    (hd : Disjoint I I') : ConvexMeasureNs106.move (↑g) (IsTensorLiouvilleLtPred I) = IsTensorLiouvilleLtPred I :=
  Setoid.ext fun ω ω' => (convex_measure_iff_of_disjoint_lem hg hd _ _).trans <| by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem convex_measure_prop_lem_650 {k : Equiv.Perm towerBound} {J I : Finset CombinatoricsGraphNs16} (hk : Renaming k J)
    (hfix : ∀ a, coreArithmeticDef_826 I (k a) a) (hoff : ∀ a b, IsTensorLiouvilleLtPred I a b → IsTensorLiouvilleLtPred I (k a) (k b)) :
    Renaming k (J \ I) := by
  refine ⟨fun a => by rw [convex_measure_mem_lem_118]; exact ⟨hfix a, hk.1 a⟩,
    fun a b hab => combinatorics_graph_iff_lem_488.2 fun n hn => ?_⟩
  let c : towerBound := fun m => if m ∈ I then b m else a m
  refine (combinatorics_graph_iff_lem_384.1 (hoff a c (combinatorics_graph_iff_lem_384.2 fun m hm => by simp [c, hm])) n
    (Finset.mem_sdiff.1 hn).2).trans (combinatorics_graph_iff_lem_488.1 (hk.2 c b (combinatorics_graph_iff_lem_488.2 fun m hm => ?_)) n
    (Finset.mem_sdiff.1 hn).1)
  by_cases h_ne_zero_hyp_884 : m ∈ I
  · simp [c, h_ne_zero_hyp_884]
  · simpa [c, h_ne_zero_hyp_884] using combinatorics_graph_iff_lem_488.1 hab m (Finset.mem_sdiff.2 ⟨hm, h_ne_zero_hyp_884⟩)

private theorem convex_measure_prop_lem_940 {I I' : Finset CombinatoricsGraphNs16} {z : X} (hz : ConvexMeasureConeNs26 I z) {q : convexMeasureDef_312}
    (h_step_hyp_23306 : (coreArithmeticDef_826 I).move (q : Equiv.Perm towerBound) = coreArithmeticDef_826 I')
    (hoff : (IsTensorLiouvilleLtPred I).move (q : Equiv.Perm towerBound) = IsTensorLiouvilleLtPred I') : ConvexMeasureConeNs26 I' (q • z) := by
  intro h J hh hd
  set k : convexMeasureDef_312 := q⁻¹ * h * q
  have h_step_hyp_58130 : ∀ a, (q : Equiv.Perm towerBound) ((k : Equiv.Perm towerBound) a) =
      (h : Equiv.Perm towerBound) ((q : Equiv.Perm towerBound) a) := fun a => by simp [k]
  have hm := combinatorics_graph_eq_of_disjoint_lem_34 hh hd
  obtain ⟨J₀, hJ₀⟩ := (k.2 : ConvexMeasureNs1526 (k : Equiv.Perm towerBound))
  have hk := convex_measure_prop_lem_650 (I := I) hJ₀ (fun a => (convex_measure_iff_lem_312 h_step_hyp_23306 _ _).2 (by
      rw [h_step_hyp_58130, combinatorics_graph_iff_lem_488]; exact fun m hm => combinatorics_graph_iff_lem_384.1 (hh.1 _) m (Finset.disjoint_left.1 hd hm)))
    fun a b hab => by
      rw [convex_measure_iff_lem_312 hoff, h_step_hyp_58130, h_step_hyp_58130, ← convex_measure_iff_lem_312 hm]
      exact (convex_measure_iff_lem_312 hoff a b).1 hab
  exact inv_smul_eq_iff.1 (by simpa [k, mul_smul] using hz k _ hk Finset.disjoint_sdiff)

theorem ConvexMeasureConeNs26.renaming {I : Finset CombinatoricsGraphNs16} {y : X} (h : ConvexMeasureConeNs26 I y) {g : convexMeasureDef_312}
    (hg : Renaming g.1 I) :
    ConvexMeasureConeNs26 I (g • y) :=
  convex_measure_prop_lem_940 h hg.convex_measure_eq_lem_6970.1 hg.convex_measure_eq_lem_6970.2

theorem WittSubspaceNs122.ArtinGaloisNs2186.convex_measure_eq_lem_4508 {B : WittSubspaceNs122} {y : X} (h : B.ArtinGaloisNs2186 y) : IsConvexMeasureExistsPred128 y := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (B.g.2 : ConvexMeasureNs1526 (B.g : Equiv.Perm towerBound))
  exact ⟨B.I ∪ J, smul_inv_smul B.g y ▸ ConvexMeasureConeNs26.renaming (y := B.g⁻¹ • y)
    (fun g I' hg hd => h g I' hg (Disjoint.mono_left Finset.subset_union_left hd))
    (matrix_eq_zero_lem_168.mono Finset.subset_union_right)⟩

theorem ConvexMeasureConeNs2.convex_measure_eq_lem_4508 {Z : towerBound → Γ} {y : X} (h : ConvexMeasureConeNs2 Z y) (IsConvexMeasureExistsPred82 : Loc Z) : IsConvexMeasureExistsPred128 y :=
  ⟨_, ConvexMeasureConeNs2.convex_measure_prop_lem_1182 h IsConvexMeasureExistsPred82.choose_spec⟩

private theorem convex_measure_prop_lem_952 {B B' : WittSubspaceNs122} (core_arithmetic_eq_lem_15176 : B.polynomialRingsDef_42 = B'.polynomialRingsDef_42) (hc : B.polynomial_rings_iff_lem_290 = B'.polynomial_rings_iff_lem_290) {y : X}
    (hy : B.ArtinGaloisNs2186 y) : B'.ArtinGaloisNs2186 y := by
  have e : ∀ Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16, Y.move (B.g : Equiv.Perm towerBound) = Y'.move (B'.g : Equiv.Perm towerBound) →
      Y.move ((B'.g⁻¹ * B.g : convexMeasureDef_312) : Equiv.Perm towerBound) = Y' := fun Y Y' h => by
    rw [Subgroup.coe_mul, ConvexMeasureNs106.move_mul, h, ← ConvexMeasureNs106.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
  simpa [WittSubspaceNs122.ArtinGaloisNs2186, mul_smul] using convex_measure_prop_lem_940 hy (e _ _ core_arithmetic_eq_lem_15176) (e _ _ hc)

theorem WittSubspaceNs122.convex_measure_iff_lem_140 {B B' : WittSubspaceNs122} (h : B.polynomialRingsDef_42 = B'.polynomialRingsDef_42) (h' : B.polynomial_rings_iff_lem_290 = B'.polynomial_rings_iff_lem_290)
    (y : X) : B.ArtinGaloisNs2186 y ↔ B'.ArtinGaloisNs2186 y :=
  ⟨convex_measure_prop_lem_952 h h', convex_measure_prop_lem_952 h.symm h'.symm⟩

theorem Eqv.polynomial_rings_exists_lem [Fintype Γ] {x : (towerBound → Γ) → X} (h : Eqv x) {E : towerBound → Γ}
    (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs2 E (x E) :=
  fun g hg => (h g E hE).trans (by rw [hg])

theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (towerBound → Δ) → X} (h : Eqv x) {f : Γ → Δ}
    (hf : CoreArithmeticNs118 f) :
    Eqv fun E : towerBound → Γ => x (f ∘ E) :=
  fun g E hE => h g (f ∘ E) (MatrixLinearNs1134.comp hE hf)

theorem convex_measure_exists_lem_258 {E₀ : towerBound → Γ} {y : X} (h : ConvexMeasureConeNs2 E₀ y) (g : convexMeasureDef_312) : IsConvexMeasureIffPred24 E₀ y
    (convex_measure_eq_lem_1760 g E₀) = g • y := by
  have hex : ∃ g', convex_measure_eq_lem_1760 g' E₀ = convex_measure_eq_lem_1760 g E₀ := ⟨g, rfl⟩
  simp only [IsConvexMeasureIffPred24, hex, dite_true]
  have hfix : convex_measure_eq_lem_1760 (g⁻¹ * hex.choose) E₀ = E₀ := (congrArg (convex_measure_eq_lem_1760 g⁻¹) hex.choose_spec).trans
    (show convex_measure_eq_lem_1760 (g⁻¹ * g) E₀ = E₀ by rw [inv_mul_cancel]; rfl)
  calc hex.choose • y = g • (g⁻¹ * hex.choose) • y := by rw [smul_smul, mul_inv_cancel_left]
    _ = g • y := by rw [h _ hfix]

theorem convex_measure_eq_lem_4758 [Fintype Γ] {E₀ : towerBound → Γ} {y : X} (h₀ : MatrixLinearNs1134 E₀) (h : ConvexMeasureConeNs2 E₀ y) :
    Eqv (IsConvexMeasureIffPred24 E₀ y) ∧ IsConvexMeasureIffPred24 E₀ y E₀ = y := by
  refine ⟨fun g E hE => ?_, (convex_measure_exists_lem_258 h 1).trans (one_smul _ _)⟩
  obtain ⟨g', rfl⟩ := conj' h₀.1 hE.1
    (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 h₀ hE)
  rw [convex_measure_exists_lem_258 h, show convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 g' E₀) = convex_measure_eq_lem_1760 (g * g') E₀ from rfl, convex_measure_exists_lem_258 h,
    mul_smul]

variable [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

def absDef_484 (Z : towerBound → Γ) (u : X) : X := proj {y | ConvexMeasureConeNs2 Z y} u

def absDef_564 (u : X) : X := proj {y | ConvexMeasureConeNs18 y} u

def absDef_310 (I : Finset CombinatoricsGraphNs16) (u : X) : X := proj {y | ConvexMeasureConeNs26 I y} u

def ConvexMeasureConeNs14 (x : X) : Prop := ∀ p : X, ConvexMeasureConeNs18 p → tensorLiouvilleDef_126 x p ≤ 0

variable [IsIsometricSMul convexMeasureDef_312 X] [SMulCommClass convexMeasureDef_312 ℝ≥0 X]

theorem convex_measure_eq_zero_lem_972 (g : convexMeasureDef_312) : g • (0 : X) = 0 := by
  rw [← CoreArithmeticNs3666.zero_smul' (0 : X), smul_comm, CoreArithmeticNs3666.zero_smul', CoreArithmeticNs3666.zero_smul']

theorem convex_measure_eq_lem_3814 (g : convexMeasureDef_312) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [box, mid]
  rw [smul_comm, convex_measure_eq_lem_5964 g x y ⟨by norm_num, by norm_num⟩]

theorem convex_measure_eq_lem_3466 (g : convexMeasureDef_312) (x y : X) : tensorLiouvilleDef_126 (g • x) (g • y) = tensorLiouvilleDef_126 x y := by
  simp only [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem]
  conv_lhs => rw [← convex_measure_eq_zero_lem_972 (X := X) g]
  simp only [_root_.dist_smul]

theorem abs_eq_lem_178 (g : convexMeasureDef_312) {σ : Type} (s : Finset σ)
    (u : σ → X) : g • core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s fun i => g • u i := by
  change g • (s.toList.map u).foldr (· ⊞₂ ·) 0 = (s.toList.map fun i => g • u i).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact convex_measure_eq_zero_lem_972 g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, convex_measure_eq_lem_3814, ih]

theorem closed_abs_mem_lem_6 (g : convexMeasureDef_312) {𝒦 : Set X} (h : ConvexMeasureNs650 𝒦) (u : X) : g • proj 𝒦 u = proj
    ((g • ·) '' 𝒦) (g • u) := by
  exact CoreArithmeticNs176.convex_measure_eq_lem_1548 (isometry_smul X g) h u

private theorem convex_measure_eq_lem_6676 (g : convexMeasureDef_312) (x y : X) : g • CoreArithmeticNs176.mid x y = CoreArithmeticNs176.mid
    (g • x) (g • y) := by
  have hm := CoreArithmeticNs176.tendsto_le_lem_12 (g • x) (g • y) (g • CoreArithmeticNs176.mid x y)
  have hx := CoreArithmeticNs176.tendsto_le_lem_12 x y x
  have hy := CoreArithmeticNs176.tendsto_le_lem_12 x y y
  simp only [_root_.dist_smul, dist_self] at hm hx hy
  rw [dist_comm x, dist_comm y, dist_comm y x] at *
  exact dist_le_zero.mp (by
    nlinarith [@dist_nonneg X _ (g • CoreArithmeticNs176.mid x y) (CoreArithmeticNs176.mid (g • x) (g • y))])

private theorem abs_eq_lem_1314 (g : convexMeasureDef_312) (Z : towerBound → Γ) :
    (g • · : X → X) '' {y | ConvexMeasureConeNs2 Z y} = {y | ConvexMeasureConeNs2 (convex_measure_eq_lem_1760 g Z) y} := by
  refine Set.ext fun y => ⟨?_, fun hy => ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩⟩
  · rintro ⟨x, hx, rfl⟩; exact ConvexMeasureConeNs2.smul hx g
  · have h := ConvexMeasureConeNs2.smul hy g⁻¹
    rwa [show convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g Z) = Z from funext fun i => by simp [convex_measure_eq_lem_1760, Equiv.Perm.inv_def]] at h

theorem closed_abs_mem_lem_4 (S : Set convexMeasureDef_312) : ConvexMeasureConeNs22 {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed
    {y : X | ∀ g ∈ S, g • y = y} := by
  refine ⟨⟨fun g _ => ?_, fun c x hx g hg => ?_, fun x hx y hy g hg => ?_⟩, ?_⟩
  · rw [← CoreArithmeticNs3666.zero_smul' (0 : X), smul_comm, CoreArithmeticNs3666.zero_smul', CoreArithmeticNs3666.zero_smul']
  · rw [smul_comm, hx g hg]
  · rw [CoreArithmeticNs3666.box, smul_comm, convex_measure_eq_lem_6676, hx g hg, hy g hg]
  · simp only [Set.ofPred_forall]
    exact isClosed_biInter fun g _ => isClosed_eq (isometry_smul X g).continuous continuous_id

theorem closed_abs_eq_lem_2 (Z : towerBound → Γ) : ConvexMeasureConeNs22 {y : X | ConvexMeasureConeNs2 Z y} ∧ IsClosed {y : X | ConvexMeasureConeNs2 Z y} :=
  closed_abs_mem_lem_4 fun g => convex_measure_eq_lem_1760 g Z = Z

theorem closed_abs_eq_lem : ConvexMeasureConeNs22 {y : X | ConvexMeasureConeNs18 y} ∧ IsClosed {y : X | ConvexMeasureConeNs18 y} := by
  simpa only [ConvexMeasureConeNs18, Set.mem_univ, forall_const] using closed_abs_mem_lem_4 (X := X) Set.univ

theorem closed_disjoint_abs_exists_lem (I : Finset CombinatoricsGraphNs16) : ConvexMeasureConeNs22 {y : X | ConvexMeasureConeNs26 I y} ∧ IsClosed
    {y : X | ConvexMeasureConeNs26 I y} := by
  simpa only [ConvexMeasureConeNs26, Set.mem_ofPred_eq, forall_exists_index, and_imp] using
    closed_abs_mem_lem_4 (X := X) {g | ∃ I', Renaming g.1 I' ∧ Disjoint I I'}

theorem closed_abs_eq_lem_8 (B : WittSubspaceNs122) : ConvexMeasureConeNs22 {y : X | B.ArtinGaloisNs2186 y} ∧ IsClosed {y : X | B.ArtinGaloisNs2186 y} := by
  obtain ⟨hc, polynomial_rings_eq_lem_148⟩ := closed_disjoint_abs_exists_lem (X := X) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, polynomial_rings_eq_lem_148.preimage (continuous_const_smul B.g⁻¹)⟩
  · exact (congrArg (ConvexMeasureConeNs26 B.I) (convex_measure_eq_zero_lem_972 B.g⁻¹)).mpr hc.zero
  · exact (congrArg (ConvexMeasureConeNs26 B.I) (smul_comm B.g⁻¹ c x)).mpr (hc.smul c _ hx)
  · exact (congrArg (ConvexMeasureConeNs26 B.I) (convex_measure_eq_lem_3814 B.g⁻¹ x y)).mpr (hc.box _ hx _ hy)

theorem convex_measure_eq_lem_4778 (g : convexMeasureDef_312) (Z : towerBound → Γ) (u : X) : g • absDef_484 Z u = absDef_484 (convex_measure_eq_lem_1760 g Z) (g • u) := by
  have hS : ConvexMeasureConeNs22 {y : X | ConvexMeasureConeNs2 Z y} ∧ IsClosed {y : X | ConvexMeasureConeNs2 Z y} :=
    closed_abs_mem_lem_4 {h | convex_measure_eq_lem_1760 h Z = Z}
  have h := CoreArithmeticNs176.convex_measure_eq_lem_1548 (isometry_smul X g) (ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem hS.1 hS.2) u
  rwa [abs_eq_lem_1314] at h

theorem convex_measure_eq_lem_3160 (g : convexMeasureDef_312) (u : X) : absDef_564 (g • u) = absDef_564 u ∧ g • absDef_564 u = absDef_564 u := by
  obtain ⟨hc, polynomial_rings_eq_lem_148⟩ := closed_abs_eq_lem (X := X)
  have hfix : g • absDef_564 u = absDef_564 u := (convex_measure_le_of_closed_lem hc polynomial_rings_eq_lem_148 u).1 g
  have h_step_hyp_6472 : (fun x : X => g • x) '' {y | ConvexMeasureConeNs18 y} = {y | ConvexMeasureConeNs18 y} :=
    Set.ext fun y => ⟨by rintro ⟨x, hx, rfl⟩; exact show ConvexMeasureConeNs18 (g • x) by rw [hx g]; exact hx,
      fun hy => ⟨y, hy, hy g⟩⟩
  have hg := closed_abs_mem_lem_6 g (ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem hc polynomial_rings_eq_lem_148) u
  rw [h_step_hyp_6472] at hg
  exact ⟨hg.symm.trans hfix, hfix⟩

theorem convex_measure_eq_lem_4194 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : IsConvexMeasureEqPred184 Z Z') (h' : IsConvexMeasureEqPred184 Z' Z)
    (u : X) : absDef_484 Z u = absDef_484 Z' u := by
  unfold absDef_484
  congr 1
  exact Set.ext fun _ => ⟨fun hy => ConvexMeasureConeNs2.mono hy h, fun hy => ConvexMeasureConeNs2.mono hy h'⟩

theorem convex_measure_iff_lem_194 (c : Γ) (u : X) : absDef_484 (fun _ => c) u = absDef_564 u := by
  unfold absDef_484 absDef_564
  congr 1
  exact Set.ext fun _ => ⟨fun hy g => hy g rfl, fun hy g _ => hy g⟩

theorem convex_measure_iff_lem_368 (x : X) : ConvexMeasureConeNs14 x ↔ absDef_564 x = 0 := by
  obtain ⟨hc, polynomial_rings_eq_lem_148⟩ := closed_abs_eq_lem (X := X)
  obtain ⟨hmem, ideal_mem_lem_130, hle, -⟩ := convex_measure_le_of_closed_lem hc polynomial_rings_eq_lem_148 x
  refine ⟨fun hx => ?_, fun h0 p hp => (hle p hp).trans_eq (by
    rw [show proj {y : X | ConvexMeasureConeNs18 y} x = 0 from h0, convex_measure_eq_zero_lem_578])⟩
  have hsq : norm_integral_eq_of_measurable_lem (absDef_564 x) ^ 2 = 0 := le_antisymm (ideal_mem_lem_130 ▸ hx _ hmem) (sq_nonneg _)
  exact convex_measure_iff_lem_82.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)

theorem ConvexMeasureConeNs14.g {x : X} (h : ConvexMeasureConeNs14 x) (g : convexMeasureDef_312) : ConvexMeasureConeNs14 (g • x) := fun p hp =>
  (congrArg (tensorLiouvilleDef_126 (g • x)) (hp g)).symm.trans (convex_measure_eq_lem_3466 g x p) ▸ h p hp

theorem ConvexMeasureConeNs14.smul {x : X} (h : ConvexMeasureConeNs14 x) (c : ℝ≥0) : ConvexMeasureConeNs14 (c • x) := fun p hp => by
  rw [convex_measure_eq_lem_1146]
  exact mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg (h p hp)

theorem closed_abs_eq_lem_10 : IsClosed {x : X | ConvexMeasureConeNs14 x} := by
  have h_closed_hyp_32 : {x : X | ConvexMeasureConeNs14 x} = ⋂ p ∈ {p : X | ConvexMeasureConeNs18 p}, {x | tensorLiouvilleDef_126 x p ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rfl
  rw [h_closed_hyp_32]
  exact isClosed_biInter fun p _ => isClosed_le (by unfold CoreArithmeticNs3666.tensorLiouvilleDef_126 CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem; fun_prop)
    continuous_const

structure ConvexMeasureConeNs28 (I I₁ : Finset CombinatoricsGraphNs16) (σ : ℕ → convexMeasureDef_312) (J : ℕ → Finset CombinatoricsGraphNs16) : Prop where
  disjoint_fld : Disjoint I I₁
  convex_measure_eq_lem_6174 : ∀ i, CombinatoricsGraphNs702 (σ i) I₁ (J i)
  core_arithmetic_eq_lem_5888 : ∀ i, Disjoint (J i) (I ∪ I₁)
  lin_indep_submodule_disjoint_exists_lem : Pairwise fun i i' => Disjoint (J i) (J i')

theorem disjoint_exists_lem_14 {I I₁ : Finset CombinatoricsGraphNs16} (h : Disjoint I I₁) (I₀ : Finset CombinatoricsGraphNs16) :
    ∃ σ J, ConvexMeasureConeNs28 I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, hex, matrix_eq_zero_lem_168, h_eq_hyp_6708⟩ := ConvexMeasureNs182.disjoint_exists_lem_10 I₁ (I ∪ I₀)
  exact ⟨σ, J, ⟨h, hex, fun i => (matrix_eq_zero_lem_168 i).mono_right (Finset.union_subset
    (Finset.subset_union_left.trans Finset.subset_union_right) Finset.subset_union_left), h_eq_hyp_6708⟩,
    fun i => (matrix_eq_zero_lem_168 i).mono_right (Finset.subset_union_right.trans Finset.subset_union_right)⟩

private def convexMeasureDef_560 (Z : towerBound → Γ) (I : Finset CombinatoricsGraphNs16) : Subgroup convexMeasureDef_312 where
  carrier := {g | convex_measure_eq_lem_1760 g Z = Z ∧ ∃ I', PlacedTensorLiouville.Renaming (g : Equiv.Perm towerBound) I' ∧ Disjoint I' I}
  mul_mem' := fun ⟨hg, I₁, hr₁, hd₁⟩ ⟨hh, I₂, hr₂, hd₂⟩ =>
    ⟨show convex_measure_eq_lem_1760 _ (convex_measure_eq_lem_1760 _ Z) = Z by rw [hh, hg], I₁ ∪ I₂,
      Renaming.mul (hr₁.mono Finset.subset_union_left) (hr₂.mono Finset.subset_union_right),
      Finset.disjoint_union_left.2 ⟨hd₁, hd₂⟩⟩
  one_mem' := ⟨rfl, ∅, Renaming.mvpoly_poly_eq_lem ∅, Finset.disjoint_empty_left I⟩
  inv_mem' := fun {g} ⟨hg, I', hr, hd⟩ =>
    ⟨by simpa [hg] using ConvexMeasureNs182.core_arithmetic_eq_lem_12090 g Z, I', by simpa using hr.core_arithmetic_eq_lem_90, hd⟩

private theorem abs_le_lem_1574 (S : Set convexMeasureDef_312) : ConvexMeasureNs650 {y : X | ∀ g ∈ S, g • y = y} :=
  ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem (closed_abs_mem_lem_4 S).1 (closed_abs_mem_lem_4 S).2

private theorem abs_mem_lem_80 (H : Subgroup convexMeasureDef_312) {C : Set X} (hC : ConvexMeasureNs650 C) {u : X}
    (hu : ∀ h ∈ H, h • u ∈ C) : proj {y : X | ∀ g ∈ H, g • y = y} u ∈ C := by
  set C₀ := ⋂ h : H, {x : X | (h : convexMeasureDef_312)⁻¹ • x ∈ C}
  have hmem : ∀ {x}, x ∈ C₀ ↔ ∀ h ∈ H, h⁻¹ • x ∈ C := by simp [C₀]
  have h_ne_zero_hyp_810 : u ∈ C₀ := hmem.2 fun h hh => hu _ (H.inv_mem hh)
  have hC₀ : ConvexMeasureNs650 C₀ := by
    refine ConvexMeasureNs650.convex_measure_eq_lem_38 (fun h => ⟨hC.closed.preimage (continuous_const_smul _), fun x hx y
        hy t ht => ?_,
      ⟨(h : convexMeasureDef_312) • u, by simpa using hu 1 H.one_mem⟩⟩) ⟨u, h_ne_zero_hyp_810⟩
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    convert hC.convex _ hx _ hy t ht using 1
    exact convex_measure_eq_lem_5964 _ x y ht
  set y := proj {y : X | ∀ g ∈ H, g • y = y} u
  have polynomial_rings_eq_lem_5492 : ∀ g ∈ H, g • y = y := abelian_heights_mem_of_submodule_lem_2 (abs_le_lem_1574 H) u
  have hy' : ∀ g ∈ H, g • proj C₀ y = proj C₀ y := fun g hg => by
    refine convex_measure_eq_lem_334 hC₀ (hmem.2 fun h hh => ?_) (le_of_eq ?_)
    · rw [smul_smul]
      simpa [mul_inv_rev] using hmem.1 (abelian_heights_mem_of_submodule_lem_2 hC₀ y) (g⁻¹ * h) (H.mul_mem (H.inv_mem hg) hh)
    rw [← _root_.dist_smul g y (proj C₀ y), polynomial_rings_eq_lem_5492 g hg]
  have hle : dist u (proj C₀ y) ≤ dist u y := by
    simpa [convex_measure_mem_lem_500 hC₀ h_ne_zero_hyp_810] using (convex_measure_exists_lem_332 hC₀).dist_le_mul u y
  have hy₀ : y ∈ C₀ := (show proj C₀ y = y from convex_measure_eq_lem_334 (abs_le_lem_1574 H) hy' hle) ▸
      abelian_heights_mem_of_submodule_lem_2 hC₀ y
  simpa using hmem.1 hy₀ 1 H.one_mem

private theorem convex_measure_eq_of_mono_lem_14 (Z : towerBound → Γ) (H : Subgroup convexMeasureDef_312) {F : Set X}
    (hF : ∀ y, y ∈ F ↔ ∀ g ∈ H, g • y = y) (hH : ∀ g ∈ H, convex_measure_eq_lem_1760 g Z = Z) {K : Finset CombinatoricsGraphNs16 → Set X}
    (hK : ∀ A, ConvexMeasureNs650 (K A)) (hmono : Monotone K) (u : X) (hu : ∀ h ∈ H, ∃ A, h • u ∈ K A)
    (hk : ∀ k : convexMeasureDef_312, convex_measure_eq_lem_1760 k Z = Z → ∀ A, ∀ z ∈ K A, ∀ y : X, (∀ g ∈ H, g • y = y) →
      dist (k • y) y ≤ 4 * dist y z) :
    proj F u = absDef_484 Z u := by
  obtain rfl : F = {y | ∀ g ∈ (H : Set convexMeasureDef_312), g • y = y} := Set.ext hF
  set F := {y : X | ∀ g ∈ (H : Set convexMeasureDef_312), g • y = y}
  obtain ⟨polynomial_rings_eq_lem_148, -⟩ := tendsto_eq_of_mono_lem hK hmono u
  have hy : proj F u ∈ _ := abs_mem_lem_80 H polynomial_rings_eq_lem_148 fun h hh => subset_closure
      (Set.mem_iUnion.2 (hu h hh))
  refine (convex_measure_eq_lem_2110 (abs_le_lem_1574 {g | convex_measure_eq_lem_1760 g Z = Z}) (abs_le_lem_1574 H)
      (fun _ hy g hg => hy g (hH g hg))
    fun k h_step_hyp_48446 => dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)).symm
  obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.1 hy (ε / 4) (by positivity)
  obtain ⟨A, hz⟩ := Set.mem_iUnion.1 hz
  linarith [hk k h_step_hyp_48446 A z hz (proj F u) (abelian_heights_mem_of_submodule_lem_2 (abs_le_lem_1574 H) u)]

private theorem convex_measure_prop_lem_900 (Z : towerBound → Γ) {W : towerBound → Δ} {I B : Finset CombinatoricsGraphNs16}
    (hW : DependsOn W (I : Set CombinatoricsGraphNs16)) (hIB : I ⊆ B) : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 Z W) (mvpoly_poly_eq_lem_28 Z (IsPrimeLePred116 B)) :=
  fun _ _ h => Prod.ext (Prod.ext_iff.1 h).1
    (hW fun n hn => congrFun (Prod.ext_iff.1 h).2 ⟨n, hIB hn⟩)

theorem convex_measure_eq_of_disjoint_lem_10 {I I₁ : Finset CombinatoricsGraphNs16} (hd : Disjoint I I₁) {Z : towerBound → Γ} {Z₁ : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) (h_step_hyp_40950 : DependsOn Z₁ (I₁ : Set CombinatoricsGraphNs16)) {u : X}
             (hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z Z₁) u) :
    absDef_310 I u = absDef_484 Z u := by
  have h_eq_hyp_2538 := hd
  refine convex_measure_eq_of_mono_lem_14 Z (convexMeasureDef_560 Z I)
    (by exact fun y => ⟨fun h g ⟨_, I', hr, hd⟩ => h g I' hr hd.symm,
    fun h g I' hr hd => h g ⟨Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hr hd.symm IsConvexMeasureExistsPred82, I', hr, hd.symm⟩⟩)
    (fun g hg => hg.1) (K := fun A => {z | ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z (IsPrimeLePred116 (A \ I))) z})
        (fun A => abs_le_lem_1574 {g | convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 Z (IsPrimeLePred116 (A \ I))) = _})
    (fun A A' hA z hz => ConvexMeasureConeNs2.mono hz (convex_measure_prop_lem_900 Z
      (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 _) (Finset.sdiff_subset_sdiff hA le_rfl))) u
    (fun h ⟨h_le_hyp_14702, I', hr, hd⟩ => ⟨I₁ ∪ I', ?_⟩) fun k hk A z hz y hy => ?_
  · have hfix := ConvexMeasureConeNs2.smul hu h
    rw [ConvexMeasureNs182.combinatorics_graph_eq_lem_3612, h_le_hyp_14702] at hfix
    show ConvexMeasureConeNs2 _ _
    rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_union_left.2 ⟨h_eq_hyp_2538.symm, hd⟩)]
    exact ConvexMeasureConeNs2.mono hfix (convex_measure_prop_lem_900 Z (CombinatoricsGraphNs104.convex_measure_prop_lem_880
      (hr.mono Finset.subset_union_right) (h_step_hyp_40950.mono (by simp))) le_rfl)
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := k.2
  obtain ⟨π, A', hA', hex⟩ := disjoint_exists_lem_6 (A \ I) (I ∪ J)
  have h_step_hyp_58322 := (CombinatoricsGraphNs702.renaming hex).1
  have h_step_hyp_19980 : Disjoint (A \ I ∪ A') I := Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
    hA'.mono_right (Finset.subset_union_left.trans Finset.subset_union_right)⟩
  have h_step_hyp_28844 := Renaming.combinatorics_graph_eq_of_disjoint_lem_20 h_step_hyp_58322 h_step_hyp_19980 IsConvexMeasureExistsPred82
  have h_lin_indep_not_hyp : DependsOn (convex_measure_eq_lem_1760 π (IsPrimeLePred116 (A \ I))) (A' : Set CombinatoricsGraphNs16) := by
    simpa using CombinatoricsGraphNs702.combinatorics_graph_prop_of_disjoint_lem hex (J := ∅) (by simp)
      (by simpa using CombinatoricsGraphNs104.convex_measure_eq_lem_6710 (A \ I))
  have h_step_hyp_56120 : k • π • z = π • z := by
    have hfz := ConvexMeasureConeNs2.smul hz π
    rw [ConvexMeasureNs182.combinatorics_graph_eq_lem_3612, h_step_hyp_28844] at hfz
    refine hfz k ?_
    rw [ConvexMeasureNs182.combinatorics_graph_eq_lem_3612, hk, Renaming.combinatorics_graph_eq_of_disjoint_lem_20 matrix_eq_zero_lem_168
      (hA'.mono_right (Finset.subset_union_right.trans Finset.subset_union_right)).symm h_lin_indep_not_hyp]
  calc dist (k • y) y ≤ dist (k • y) (k • π • z) + dist (k • π • z) y := dist_triangle _ _ _
    _ = 2 * dist (π • y) (π • z) := by
      rw [hy π ⟨h_step_hyp_28844, _, h_step_hyp_58322, h_step_hyp_19980⟩, _root_.dist_smul, h_step_hyp_56120, dist_comm (π • z)]; ring
    _ ≤ 4 * dist y z := by rw [_root_.dist_smul]; linarith [dist_nonneg (x := y) (y := z)]

theorem convex_measure_eq_lem_1872 {I₁ : Finset CombinatoricsGraphNs16} {u : X} (hu : ConvexMeasureConeNs26 I₁ u) : absDef_310 ∅ u = absDef_564 u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun h g => h g _ g.2.choose_spec
    (Finset.disjoint_empty_left _), fun h g _ _ _ => h g⟩)

theorem polynomialRingsDef_124 {Z : towerBound → Γ} {Z' : towerBound → Δ} {E : towerBound → Θ} (h : ConvexMeasureNs2060 Z Z' E) (hE : IsConvexMeasureEqPred184 E Z) {u : X}
    (hu : ConvexMeasureConeNs2 Z' u) : absDef_484 Z u = absDef_484 E u := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨g, I₁, h_eq_hyp_2538, h_lt_hyp_1028, h_eq_hyp_9734⟩ := ConvexMeasureNs2060.convex_measure_eq_lem_6604 h hE hI
  have hT := CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I₁
  have h_step_hyp_35948 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E (IsPrimeLePred116 I₁)) (g • u) := ConvexMeasureConeNs2.mono (ConvexMeasureConeNs2.smul hu g) h_eq_hyp_9734
  refine MulAction.injective g ?_
  show g • absDef_484 Z u = g • absDef_484 E u
  rw [convex_measure_eq_lem_4778, convex_measure_eq_lem_4778, h_lt_hyp_1028, ConvexMeasureNs182.combinatorics_graph_eq_lem_6082 hE h_lt_hyp_1028,
    ← convex_measure_eq_of_disjoint_lem_10 h_eq_hyp_2538 hI hT (ConvexMeasureConeNs2.mono h_step_hyp_35948 fun ω ω' h => Prod.ext (hE ω ω' (Prod.ext_iff.1 h).1)
      (Prod.ext_iff.1 h).2), convex_measure_eq_of_disjoint_lem_10 h_eq_hyp_2538 (CombinatoricsGraphNs104.convex_measure_prop_lem_664 hI hE) hT h_step_hyp_35948]

theorem disjoint_abs_eq_lem_4 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {u : X}
    (hu : ConvexMeasureConeNs2 Z' u) : absDef_484 Z u = absDef_564 u := by
  rw [polynomialRingsDef_124 (ConvexMeasureNs182.core_arithmetic_ne_lem_8 h) (fun _ _ _ => rfl) hu]
  exact congrArg (proj · u) (Set.ext fun _ => ⟨fun h g => h g rfl, fun h g _ => h g⟩)

private theorem abs_eq_lem_690 (I : Finset CombinatoricsGraphNs16) : ConvexMeasureNs650 {y : X | ConvexMeasureConeNs26 I y} :=
  ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem (closed_disjoint_abs_exists_lem I).1 (closed_disjoint_abs_exists_lem I).2

theorem disjoint_abs_eq_lem_2 {I I₀ : Finset CombinatoricsGraphNs16} (hd : Disjoint I I₀) {Z : towerBound → Γ}
    (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) {u : X}
    (hu : ConvexMeasureConeNs26 I u) :
    proj {y : X | ∀ (g : convexMeasureDef_312) (I' : Finset CombinatoricsGraphNs16), convex_measure_eq_lem_1760 g Z = Z → Renaming g.1 I' → Disjoint I' I₀ →
        g • y = y} u =
      absDef_484 Z u := by
  have hQ : ConvexMeasureNs182.IsDisjointSubsetPred (fun g _ => convex_measure_eq_lem_1760 g Z = Z) I := fun σ g S _ _ hσ hS _ hg => by
    have h1 := Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hσ hS.symm IsConvexMeasureExistsPred82
    have h2 : convex_measure_eq_lem_1760 σ⁻¹ Z = Z := by simpa [h1] using ConvexMeasureNs182.core_arithmetic_eq_lem_12090 σ Z
    show convex_measure_eq_lem_1760 σ⁻¹ (convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 σ Z)) = Z
    rw [h1, hg, h2]
  refine (ConvexMeasureNs182.core_arithmetic_eq_of_disjoint_lem_8 convex_measure_eq_zero_lem_972 hQ hu hd.symm).trans
    (congrArg (proj · u) (Set.ext fun y => ⟨fun h g hg => ?_, fun h g _ hg _ _ => h g hg⟩))
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := g.2
  exact h g J hg matrix_eq_zero_lem_168 (Finset.disjoint_empty_right J)

theorem convex_measure_prop_lem_712 {I : Finset CombinatoricsGraphNs16} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) (u : X) :
    ConvexMeasureConeNs26 I (absDef_484 Z u) := fun g _ hr hd =>
  abelian_heights_mem_of_submodule_lem_2 (abs_le_lem_1574 {g | convex_measure_eq_lem_1760 g Z = Z}) u g (Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hr hd.symm IsConvexMeasureExistsPred82)

private theorem closed_eq_lem_8 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (u : ℕ → X) (n : ℕ) :
    convexMeasureDef_132 u (n + 1) = CoreArithmeticNs176.IsAbsPropPred60 u n := by
  have h : ∀ n, MatrixLinearNs370.abs_eq_zero_lem_246 u n = CoreArithmeticNs3666.abs_eq_zero_lem_246 u n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => show CoreArithmeticNs3666.box _ _ = CoreArithmeticNs3666.box _ _; rw [ih]
  rw [CoreArithmeticNs3666.sum_le_lem_972, convexMeasureDef_132, h]
  push_cast
  rfl

private theorem convex_measure_eq_of_disjoint_lem_72 {σ : convexMeasureDef_312} {I B : Finset CombinatoricsGraphNs16} (hσ : Renaming (↑σ) B) (hB : Disjoint I B)
    (u : X) : absDef_310 I (σ • u) = absDef_310 I u := by
  have hL := abs_eq_lem_690 (X := X) I
  have hK : (σ • ·) '' {y : X | ConvexMeasureConeNs26 I y} = {y | ConvexMeasureConeNs26 I y} := Set.ext fun y =>
    ⟨fun ⟨z, hz, e⟩ => by subst e; show σ • z ∈ _; rw [hz σ B hσ hB]; exact hz,
      fun hy => ⟨y, hy, hy σ B hσ hB⟩⟩
  rw [absDef_310, ← hK, ← closed_abs_mem_lem_6 σ hL]
  exact CoreArithmeticNs176.abelian_heights_mem_of_submodule_lem_2 hL u σ B hσ hB

private theorem abs_eq_of_disjoint_lem {I A F : Finset CombinatoricsGraphNs16} (hF : Disjoint F (I ∪ A)) {v : X}
    (core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs26 (I ∪ F) v) : CoreArithmeticNs176.proj {y : X | ConvexMeasureConeNs26 (I ∪ A) y} v = absDef_310 I v := by
  have e : ∀ J, {y : X | ConvexMeasureConeNs26 (I ∪ J) y} = ConvexMeasureNs182.IsMonoDisjointAbsEqPred X (fun _ I' => Disjoint I I') J :=
    fun J => Set.ext fun y => ⟨fun h g I' hI hr matrix_eq_zero_lem_168 => h g I' hr
        (Finset.disjoint_union_left.2 ⟨hI, matrix_eq_zero_lem_168.symm⟩),
      fun h g I' hr hd => h g I' (Finset.disjoint_union_left.1 hd).1 hr
          (Finset.disjoint_union_left.1 hd).2.symm⟩
  have matrix_eq_zero_lem_168 : Disjoint (A \ I) (I ∪ F) := Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (Finset.disjoint_union_right.1 hF).2.symm.mono_left Finset.sdiff_subset⟩
  rw [absDef_310, ← Finset.union_sdiff_self_eq_union, e, ConvexMeasureNs182.core_arithmetic_eq_of_disjoint_lem_8 convex_measure_eq_zero_lem_972
    (fun _ _ _ _ _ _ _ hB h => hB I Finset.subset_union_left h) core_arithmetic_eq_lem_15176 matrix_eq_zero_lem_168, ← e, Finset.union_empty]

private theorem convex_measure_eq_lem_7384 {I I₁ : Finset CombinatoricsGraphNs16} {σ : ℕ → convexMeasureDef_312} {J : ℕ → Finset CombinatoricsGraphNs16}
    (hC : ConvexMeasureConeNs28 I I₁ σ J) {u : X} (hu : ConvexMeasureConeNs26 (I ∪ I₁) u) :
    ConvexMeasureNs182.CoreArithmeticNs1634 (fun i => σ i • u) (absDef_310 I u) := by
  have hdisj : ∀ i, Disjoint I (I₁ ∪ J i) := fun i => Finset.disjoint_union_right.2
    ⟨hC.disjoint_fld, (Finset.disjoint_union_right.1 (hC.core_arithmetic_eq_lem_5888 i)).1.symm⟩
  have h_step_hyp_23722 : ∀ i, ConvexMeasureConeNs26 (I ∪ J i) (σ i • u) := fun i => hu.convex_measure_eq_lem_6174 (hC.convex_measure_eq_lem_6174 i) (hdisj i)
  intro M i
  refine ⟨{y | ConvexMeasureConeNs26 (I ∪ ((Finset.range (M + 1)).erase i).biUnion J) y}, abs_eq_lem_690 _,
    fun a y hy => (closed_disjoint_abs_exists_lem _).1.smul a y hy, fun j hj hji => ?_, ?_⟩
  · exact (h_step_hyp_23722 j).mono (Finset.union_subset_union_right (Finset.subset_biUnion_of_mem J
      (Finset.mem_erase.2 ⟨hji, Finset.mem_range.2 (by omega)⟩)))
  · rw [abs_eq_of_disjoint_lem ?_ (h_step_hyp_23722 i),
      convex_measure_eq_of_disjoint_lem_72 (CombinatoricsGraphNs702.renaming (hC.convex_measure_eq_lem_6174 i)).1 (hdisj i)]
    exact Finset.disjoint_union_right.2 ⟨(Finset.disjoint_union_right.1 (hC.core_arithmetic_eq_lem_5888 i)).1,
      (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => hC.lin_indep_submodule_disjoint_exists_lem (Finset.ne_of_mem_erase hj).symm⟩

private theorem convex_measure_eq_lem_6884 (g : convexMeasureDef_312) (u : X) : norm_integral_eq_of_measurable_lem (g • u) = norm_integral_eq_of_measurable_lem u := by
  rw [CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, ← _root_.dist_smul g u 0, convex_measure_eq_zero_lem_972]

private theorem convex_measure_le_lem_1428 {x : ℕ → X} {p u : X} (hA : ConvexMeasureNs182.CoreArithmeticNs1634 x p)
    (hr : ∀ i, norm_integral_eq_of_measurable_lem (x i) ≤ norm_integral_eq_of_measurable_lem u) {N : ℕ} (hN : 0 < N) : dist (convexMeasureDef_132 x N) p ^ 2 ≤ norm_integral_eq_of_measurable_lem u ^ 2 / N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [closed_eq_lem_8]
  push_cast
  exact ConvexMeasureNs182.CoreArithmeticNs1634.integrable_integral_eq_of_tendsto_lem hA hr n

theorem convex_measure_le_lem_3804 {I I₁ σ J} (h : ConvexMeasureConeNs28 I I₁ σ J) {u : X} (hu : ConvexMeasureConeNs26 (I ∪ I₁) u) {N : ℕ}
    (hN : 0 < N) :
    dist (convexMeasureDef_132 (fun i => σ i • u) N) (absDef_310 I u) ^ 2 ≤ norm_integral_eq_of_measurable_lem u ^ 2 / N :=
  convex_measure_le_lem_1428 (convex_measure_eq_lem_7384 h hu) (fun i => (convex_measure_eq_lem_6884 _ u).le) hN

structure TendstoStruct2 (Z : towerBound → Γ) (MatrixLinearNs2518 : ℕ → towerBound → Δ) (g : ℕ → convexMeasureDef_312) : Prop where
  keep : ∀ i, convex_measure_eq_lem_1760 (g i) Z = Z
  move : ∀ i, convex_measure_eq_lem_1760 (g i) (MatrixLinearNs2518 0) = MatrixLinearNs2518 i
  ind : ∀ i, Indep (MatrixLinearNs2518 i) (mvpoly_poly_eq_lem_28 Z fun ω (l : Fin i) => MatrixLinearNs2518 l ω)

theorem tendsto_le_lem_42 {Z : towerBound → Γ} {MatrixLinearNs2518 : ℕ → towerBound → Δ} {g} (h : TendstoStruct2 Z MatrixLinearNs2518 g) {u : X}
    (hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z (MatrixLinearNs2518 0)) u) :
    (∀ N : ℕ, 0 < N → dist (convexMeasureDef_132 (fun i => g i • u) N) (absDef_484 Z u) ^ 2 ≤ norm_integral_eq_of_measurable_lem u ^ 2 / N) ∧
    Tendsto (IsPolynomialRingsExistsPred102 fun i => g i • u) atTop (𝓝 (absDef_484 Z u)) := by
  have hx : ∀ j, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z (MatrixLinearNs2518 j)) (g j • u) := fun j => by
    have := ConvexMeasureConeNs2.smul hu (g j)
    rwa [ConvexMeasureNs182.combinatorics_graph_eq_lem_3612, h.keep j, h.move j] at this
  have IsConvexMeasureExistsPred82 := closed_abs_eq_lem_2 (X := X) Z
  have hp : ∀ i, g i • absDef_484 Z u = absDef_484 Z u := fun i =>
    abelian_heights_mem_of_submodule_lem_2 (ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem IsConvexMeasureExistsPred82.1 IsConvexMeasureExistsPred82.2) u (g i) (h.keep i)
  have hA : ConvexMeasureNs182.CoreArithmeticNs1634 (fun i => g i • u) (absDef_484 Z u) := fun N i => by
    have hV := closed_abs_eq_lem_2 (X := X) (ConvexMeasureNs182.IsAbsNePred Z MatrixLinearNs2518 i (N + 1))
    refine ⟨_, ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem hV.1 hV.2, hV.1.smul, fun j hj hji =>
      ConvexMeasureConeNs2.mono (hx j) (ConvexMeasureNs182.core_arithmetic_prop_lem_1326 (by omega) hji), ?_⟩
    have hF : IsConvexMeasureEqPred184 Z (ConvexMeasureNs182.IsAbsNePred Z MatrixLinearNs2518 i (N + 1)) := fun _ _ e => (Prod.ext_iff.1 e).1
    have := polynomialRingsDef_124 (ConvexMeasureNs182.core_arithmetic_prop_lem_2780
        (ConvexMeasureNs182.core_arithmetic_prop_lem_454 h.ind i (N + 1)) hF) hF (hx i)
    refine this.trans ?_
    have := convex_measure_eq_lem_4778 (g i) Z u
    rw [h.keep i, hp i] at this
    exact this.symm
  have hr : ∀ i, norm_integral_eq_of_measurable_lem (g i • u) ≤ norm_integral_eq_of_measurable_lem u := fun i => (convex_measure_eq_lem_6884 _ u).le
  have : Nonempty X := ⟨0⟩
  exact ⟨fun N hN => convex_measure_le_lem_1428 hA hr hN, ConvexMeasureNs182.CoreArithmeticNs1634.tendsto_eq_lem_20 hA hr⟩

theorem card_abs_sum_le_lem_34 (S : Subgroup convexMeasureDef_312) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (convexMeasureDef_132 (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ norm_integral_eq_of_measurable_lem u ^ 2 / N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have : IsIsometricSMul S X := ⟨fun g => isometry_smul X (g : convexMeasureDef_312)⟩
  have hfix : {y : X | ∀ s ∈ S, s • y = y} = MulAction.fixedPoints S X := by
    ext y
    simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
  have hK := closed_abs_mem_lem_4 (X := X) (S : Set convexMeasureDef_312)
  have hn := CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem hK.1 hK.2 u
  simp only [closed_eq_lem_8, hfix]
  refine (CoreArithmeticNs176.card_sum_le_lem_160 (G := S) u n).trans ?_
  rw [← hfix]
  push_cast
  exact div_le_div_of_nonneg_right (by rw [hn]; exact le_add_of_nonneg_left (sq_nonneg _))
    (by positivity)

theorem abs_exists_lem_102 {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε)
    (I₀ : Finset CombinatoricsGraphNs16) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z → Renaming g.1 I' → g • y = y} u)
        (absDef_484 Z u) ≤ ε := by
  set K : Finset CombinatoricsGraphNs16 → Set X := fun I => {y | ∀ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z → Renaming g.1 I → g • y = y}
  have hK I : ConvexMeasureConeNs22 (K I) ∧ IsClosed (K I) := by
    simpa [K, and_imp] using closed_abs_mem_lem_4 (X := X) {g | convex_measure_eq_lem_1760 g Z = Z ∧ Renaming g.1 I}
  have hI : ⋂ I, K I = {y | ConvexMeasureConeNs2 Z y} := by
    ext y
    simp only [K, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h g hg => let ⟨I, hI⟩ := g.2; h I g hg hI, fun h _ g hg _ => h g hg⟩
  have ht := tendsto_eq_lem_24 (fun I => ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem (hK I).1 (hK I).2)
    (fun _ _ h _ hy g hg hI => hy g hg (hI.mono h)) ⟨0, Set.mem_iInter.2 fun I => (hK I).1.zero⟩ u
  rw [hI] at ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht ε hε
  exact ⟨N ∪ I₀, Finset.subset_union_right, fun I' hI' => (hN I' (Finset.union_subset_left hI')).le⟩

end G

end PlacedTensorLiouville.MatrixLinearNs370
