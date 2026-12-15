module

public import Proofs.ConvexMeasure.WittSubspaceNs122ConvexMeasureEqPart4

import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (core_arithmetic_eq_lem_17486)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs (combinatorics_graph_eq_lem_4000)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (IsPolynomialRingsExistsPred102 convex_measure_eq_lem_5068 convex_measure_eq_zero_lem_830 convexMeasureDef_746 convex_measure_le_lem_3152 convex_measure_le_lem_3508)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_le_lem_1928 abs_exists_lem_396 convex_measure_le_lem_3434)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

section Cone

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type}

theorem convex_measure_eq_zero_lem_830 (u : σ → X) : core_arithmetic_prop_lem_1546 ∅ u = 0 := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_zero_lem_830 u

theorem convex_measure_eq_lem_5068 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s v :=
  PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_5068 h

theorem convex_measure_mem_lem_456 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) : ConvexMeasureConeNs22 𝒦 := h.abs_mem_lem_326

theorem convex_measure_eq_lem_4540 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) :=
  h.convex_measure_eq_lem_4540 ha hb hc hd

theorem convex_measure_eq_lem_5844 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (core_arithmetic_eq_lem_15176 : ∀ i ∈ s, v i ∈ 𝒦) : core_arithmetic_prop_lem_1546 s u ⊞₂ core_arithmetic_prop_lem_1546 s v = core_arithmetic_prop_lem_1546 s fun i => u i ⊞₂ v i :=
  (h.convex_measure_eq_lem_5844 hu core_arithmetic_eq_lem_15176).symm

theorem deriv_eq_lem_580 {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : IsPolynomialRingsExistsPred102 u N = IsPolynomialRingsExistsPred102 v N := by
  have e : ∀ z, ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (u i) ^ 2 =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (v i) ^ 2 := fun z =>
    Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi)]
  have s : ∀ (x : ℕ → X) z, dist z (IsPolynomialRingsExistsPred102 x N) ^ 2 + ∑ i ∈ Finset.range (N + 1),
      1 / (N + 1 : ℝ) * dist (IsPolynomialRingsExistsPred102 x N) (x i) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (x i) ^ 2 := fun x =>
    CoreArithmeticNs176.sum_le_lem_1230 _ _ x (fun _ _ => by positivity) (by simp; field_simp)
  have := s u (IsPolynomialRingsExistsPred102 v N); have := s v (IsPolynomialRingsExistsPred102 u N); rw [e, e] at *
  have := dist_comm (IsPolynomialRingsExistsPred102 u N) (IsPolynomialRingsExistsPred102 v N); have := @dist_nonneg _ _ (IsPolynomialRingsExistsPred102 u N) (IsPolynomialRingsExistsPred102 v N)
  exact dist_le_zero.1 (by nlinarith)

theorem convex_measure_eq_lem_4748 {x y : X} (h : norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem y) (h' : norm_integral_eq_of_measurable_lem y ^ 2 ≤ tensorLiouvilleDef_126 x y) : x = y :=
  CoreArithmeticNs2318.convex_measure_eq_lem_4748 (by nlinarith [pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 x) h 2])

end Cone

section FilteredRingGrading

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem convex_measure_eq_lem_6586 {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    core_arithmetic_prop_lem_1546 {a, b} u = u a ⊞₂ u b := by
  obtain ⟨p, q, hl⟩ := List.length_eq_two.1
    (by rw [Finset.length_toList, Finset.card_pair h] : ({a, b} : Finset σ).toList.length = 2)
  have ha : a ∈ [p, q] := hl ▸ Finset.mem_toList.2 (by simp)
  have hb : b ∈ [p, q] := hl ▸ Finset.mem_toList.2 (by simp)
  unfold core_arithmetic_prop_lem_1546; rw [hl]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, convex_measure_eq_lem_2852]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact absurd rfl h | rfl | exact convex_measure_eq_lem_5090 _ _

theorem convex_measure_eq_lem_4176 (u : Fin 2 → M.F) : core_arithmetic_prop_lem_1546 Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]; exact convex_measure_eq_lem_6586 (by decide) u

theorem tendsto_exists_lem_58 (x y : M.F) (c : ℝ≥0) : tensorLiouvilleDef_126 x (c • x ⊞₂ y) = c * norm_integral_eq_of_measurable_lem x ^ 2 + tensorLiouvilleDef_126 x y := by
  rw [(abs_exists_lem_396 x y).add (c • x) ⟨c, 0, by simp [convex_measure_eq_lem_2852]⟩ y ⟨0, 1, by simp [convex_measure_eq_lem_5090, convex_measure_eq_lem_2852]⟩
    x ⟨1, 0, by simp [convex_measure_eq_lem_2852]⟩, convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266]

theorem convex_measure_le_of_tendsto_lem_18 {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (IsPolynomialRingsExistsPred102 x) atTop (𝓝 x₀))
    (hy : Tendsto (IsPolynomialRingsExistsPred102 y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ h_step_hyp_61210 h_step_hyp_51016, FilteredRingGrading.ConvexMeasureShiftNs h_step_hyp_61210 h_step_hyp_51016 ∧ (∀ i ≤ N, FilteredRingGrading.WittSubspacePointsNs4 h_step_hyp_61210 h_step_hyp_51016 (y i) ∧ MatrixLinearExpansionNs h_step_hyp_61210 (x i) (y i)) ∧
      convexMeasureDef_746 Ξ x₀ y₀ ≤ convexMeasureDef_746 h_step_hyp_61210 x₀ y₀) : norm_integral_eq_of_measurable_lem x₀ ^ 2 + convexMeasureDef_746 Ξ x₀ y₀ ^ 2 ≤ norm_integral_eq_of_measurable_lem y₀ ^ 2 := by
  have key : ∀ N, norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 x N) ^ 2 +
      max (convexMeasureDef_746 Ξ x₀ y₀ - dist x₀ (IsPolynomialRingsExistsPred102 x N) - dist (IsPolynomialRingsExistsPred102 y N) y₀) 0 ^ 2 ≤ norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 y N) ^ 2 :=
      fun N => by
    obtain ⟨h_step_hyp_61210, h_step_hyp_51016, ho, hk, hle⟩ := h N
    have b := convex_measure_le_lem_3434 ho (fun i => (hk _ (min_le_right i N)).1)
      (fun i => (hk _ (min_le_right i N)).2) N
    have e : ∀ z : ℕ → M.F, IsPolynomialRingsExistsPred102 (fun i => z (min i N)) N = IsPolynomialRingsExistsPred102 z N := fun z =>
      deriv_eq_lem_580 fun i hi => by simp [min_eq_left hi]
    rw [e x, e y] at b
    have hm : max (convexMeasureDef_746 Ξ x₀ y₀ - dist x₀ (IsPolynomialRingsExistsPred102 x N) - dist (IsPolynomialRingsExistsPred102 y N) y₀) 0 ≤
        convexMeasureDef_746 h_step_hyp_61210 (IsPolynomialRingsExistsPred102 x N) (IsPolynomialRingsExistsPred102 y N) := max_le (by
          linarith [convex_measure_le_lem_1928 h_step_hyp_61210 x₀ (IsPolynomialRingsExistsPred102 x N) y₀, convex_measure_le_lem_1928 h_step_hyp_61210 (IsPolynomialRingsExistsPred102 x N) (IsPolynomialRingsExistsPred102 y N) y₀,
            convex_measure_le_lem_3152 h_step_hyp_61210 x₀ (IsPolynomialRingsExistsPred102 x N), convex_measure_le_lem_3152 h_step_hyp_61210 (IsPolynomialRingsExistsPred102 y N) y₀]) (convex_measure_le_lem_3508 _ _ _)
    nlinarith [pow_le_pow_left₀ (le_max_right _ _) hm 2]
  have := le_of_tendsto_of_tendsto' (((hx.dist tendsto_const_nhds).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2))
    ((hy.dist tendsto_const_nhds).pow 2) key
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (convex_measure_le_lem_3508 Ξ x₀ y₀)] at this

end FilteredRingGrading

section Vars

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem convex_measure_eq_lem_6604 {E E' : towerBound → Γ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E') : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = E' :=
  conj' h.1 h'.1 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 h h')

theorem convex_measure_eq_lem_4042 {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (e : Γ ≃ Δ) : MatrixLinearNs1134 (e ∘ E) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e

theorem convex_measure_eq_lem_6820 {E : towerBound → Γ} {E' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : Indep E E' :=
  (convex_measure_iff_lem_102.1 h).2.2

theorem convex_measure_eq_lem_6298 {E : towerBound → Γ} {E' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 E := (convex_measure_iff_lem_102.1 h).1

theorem convex_measure_eq_lem_7358 {E : towerBound → Γ} {E' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 E' :=
  (convex_measure_iff_lem_102.1 h).2.1

theorem core_arithmetic_eq_lem_4472 {E : towerBound → Γ} {E' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E' E) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.prodComm Γ Δ)

theorem convex_measure_eq_lem_792 [AddCommGroup Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E fun ω => E ω + E' ω) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h ((Equiv.refl Γ).prodShear Equiv.addLeft)

theorem convex_measure_eq_lem_2390 [AddCommGroup Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E' fun ω => E ω + E' ω) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h
    ((Equiv.prodComm Γ Γ).trans ((Equiv.refl Γ).prodShear Equiv.addRight))

theorem convex_measure_ne_lem_56 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → Γ}
    (h : MatrixLinearNs1134 fun ω α => E α ω) (a : σ) : Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  (convex_measure_iff_lem_102.1 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.piSplitAt a fun _ => Γ))).2.2

end Vars

section Model

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K}

theorem convex_measure_eq_lem_4702 (g : convexMeasureDef_312) (Ξ x y : W.M.F) : convexMeasureDef_746 (g • Ξ) (g • x) (g • y) = convexMeasureDef_746 Ξ x y := by
  simp only [convexMeasureDef_746, ConvexMeasureNs210.convex_measure_eq_lem_14]
  congr 1; funext t
  rw [← W.convex_measure_eq_lem_4068, ← W.convex_measure_eq_lem_4974, ← W.convex_measure_eq_lem_4974, (W.convex_measure_eq_lem_2734 g).dist_eq]

variable [W.IsDense] {Γ Δ : Type}

theorem convex_measure_eq_lem_2544 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : ConvexMeasureConeNs14 x)
    (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z' y) (hu : ConvexMeasureConeNs2 Z' u) : tensorLiouvilleDef_126 (x ⊞₂ y) u = tensorLiouvilleDef_126 y u :=
  CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 h hN hx hy hu

theorem convex_measure_eq_lem_7576 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z' Z) {Ξ h_step_hyp_16826 x y : W.M.F} (hN : ConvexMeasureConeNs14 h_step_hyp_16826)
    (h_step_hyp_14858 : ConvexMeasureConeNs2 Z' h_step_hyp_16826) (h_step_hyp_60028 : ConvexMeasureConeNs2 Z Ξ) (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z y) :
    convexMeasureDef_746 (Ξ ⊞₂ h_step_hyp_16826) x y = convexMeasureDef_746 Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have c := (closed_abs_eq_lem_2 (X := W.M.F) Z).1
  have ht : ConvexMeasureConeNs2 Z (t • Ξ) := c.smul t Ξ h_step_hyp_60028
  have ht' : ConvexMeasureConeNs2 Z' (t • h_step_hyp_16826) := (closed_abs_eq_lem_2 (X := W.M.F) Z').1.smul t h_step_hyp_16826 h_step_hyp_14858
  have hN' := hN.smul t
  have k : ∀ z : W.M.F, ConvexMeasureConeNs2 Z z → z ⊞₂ t • (Ξ ⊞₂ h_step_hyp_16826) = t • h_step_hyp_16826 ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [convex_measure_eq_lem_5054, convex_measure_eq_lem_5090 z, convex_measure_eq_lem_5090 (t • Ξ) (t • h_step_hyp_16826), ← (convex_measure_eq_lem_3186 h hN' ht' ht hz).2,
      convex_measure_eq_lem_5090 (t • Ξ) z]
  rw [k x hx, k y hy]
  exact (convex_measure_eq_lem_3186 h hN' ht' (c.box _ hx _ ht) (c.box _ hy _ ht)).1

end Model

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
