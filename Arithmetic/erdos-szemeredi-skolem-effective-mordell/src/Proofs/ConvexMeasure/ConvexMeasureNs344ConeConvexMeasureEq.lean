module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart22

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
open CoreArithmeticNs3666 CoreArithmeticNs176

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type}

theorem convex_measure_eq_zero_lem_830 (u : σ → X) : core_arithmetic_prop_lem_1546 ∅ u = 0 := by simp [core_arithmetic_prop_lem_1546]
theorem convex_measure_eq_lem_5068 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s v := by
  rw [core_arithmetic_prop_lem_1546, core_arithmetic_prop_lem_1546, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem convex_measure_mem_lem_456 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) : ConvexMeasureConeNs22 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem convex_measure_eq_lem_4540 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.convex_measure_eq_lem_18 ha hb (h.box _ hc _ hd), h.convex_measure_eq_lem_18 ha hc (h.box _ hb _ hd), ← h.convex_measure_eq_lem_18 hb hc hd, ← h.convex_measure_eq_lem_18 hc hb hd,
    convex_measure_eq_lem_5090 b c]
theorem convex_measure_eq_lem_5844 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (core_arithmetic_eq_lem_15176 : ∀ i ∈ s, v i ∈ 𝒦) : core_arithmetic_prop_lem_1546 s u ⊞₂ core_arithmetic_prop_lem_1546 s v = core_arithmetic_prop_lem_1546 s fun i => u i ⊞₂ v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [convex_measure_eq_zero_lem_830]
  | insert a s ha ih =>
    have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' : ∀ i ∈ s, v i ∈ 𝒦 := fun i hi => core_arithmetic_eq_lem_15176 i (Finset.mem_insert_of_mem hi)
    rw [convex_measure_eq_lem_5106 h ha hu, convex_measure_eq_lem_5106 h ha core_arithmetic_eq_lem_15176, convex_measure_eq_lem_5106 h ha fun i hi => h.box _ (hu i hi) _ (core_arithmetic_eq_lem_15176 i hi),
      ← ih hu' hv']
    exact convex_measure_eq_lem_4540 h (hu a (Finset.mem_insert_self a s)) ((convex_measure_mem_lem_456 h).core_arithmetic_prop_lem_1546 hu')
      (core_arithmetic_eq_lem_15176 a (Finset.mem_insert_self a s)) ((convex_measure_mem_lem_456 h).core_arithmetic_prop_lem_1546 hv')
theorem deriv_eq_lem_580 {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : IsPolynomialRingsExistsPred102 u N = IsPolynomialRingsExistsPred102 v N := by
  refine dist_le_zero.1 (((convex_measure_le_of_sum_lem_12 u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi), dist_self], zero_div]
theorem convex_measure_eq_lem_4748 {x y : X} (h : norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem y) (h' : norm_integral_eq_of_measurable_lem y ^ 2 ≤ tensorLiouvilleDef_126 x y) : x = y := by
  simpa using convex_measure_eq_lem_7478 (w := x) (x := y) (y := 0) (by simpa using h) (by simpa using h')
end Cone

section FilteredRingGrading
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}
theorem convex_measure_eq_lem_6586 {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    core_arithmetic_prop_lem_1546 {a, b} u = u a ⊞₂ u b := by
  have flat := abs_exists_lem_396 (u a) (u b)
  have ha : u a ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨1, 0, by simp⟩
  have hb : u b ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨0, 1, by simp⟩
  rw [convex_measure_eq_lem_5106 flat (by simpa using h) (by simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    using ⟨ha, hb⟩)]
  simp [core_arithmetic_prop_lem_1546]
theorem convex_measure_eq_lem_4176 (u : Fin 2 → M.F) : core_arithmetic_prop_lem_1546 Finset.univ u = u 0 ⊞₂ u 1 :=
  convex_measure_eq_lem_6586 (a := 0) (b := 1) (by decide) u
theorem tendsto_exists_lem_58 (x y : M.F) (c : ℝ≥0) : tensorLiouvilleDef_126 x (c • x ⊞₂ y) = c * norm_integral_eq_of_measurable_lem x ^ 2 + tensorLiouvilleDef_126 x y := by
  rw [(abs_exists_lem_396 x y).add _ ⟨c, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _ ⟨1, 0, by simp⟩, convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266]

theorem convex_measure_le_of_tendsto_lem_18 {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (IsPolynomialRingsExistsPred102 x) atTop (𝓝 x₀))
    (hy : Tendsto (IsPolynomialRingsExistsPred102 y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ h_step_hyp_61210 h_step_hyp_51016, FilteredRingGrading.ConvexMeasureShiftNs h_step_hyp_61210 h_step_hyp_51016 ∧ (∀ i ≤ N, FilteredRingGrading.WittSubspacePointsNs4 h_step_hyp_61210 h_step_hyp_51016 (y i) ∧ MatrixLinearExpansionNs h_step_hyp_61210 (x i) (y i)) ∧
      convexMeasureDef_746 Ξ x₀ y₀ ≤ convexMeasureDef_746 h_step_hyp_61210 x₀ y₀) : norm_integral_eq_of_measurable_lem x₀ ^ 2 + convexMeasureDef_746 Ξ x₀ y₀ ^ 2 ≤ norm_integral_eq_of_measurable_lem y₀ ^ 2 := by
  have artin_galois_mem_lem_714 : Continuous (norm_integral_eq_of_measurable_lem : M.F → ℝ) := by unfold norm_integral_eq_of_measurable_lem; fun_prop
  have step : ∀ N, norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 x N) ^ 2 + (max (convexMeasureDef_746 Ξ x₀ y₀ - dist x₀ (IsPolynomialRingsExistsPred102 x N) - dist (IsPolynomialRingsExistsPred102 y N) y₀) 0) ^ 2 ≤
      norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 y N) ^ 2 := fun N => by
    obtain ⟨h_step_hyp_61210, h_step_hyp_51016, matrix_linear_eq_lem_3368, sum_ne_zero_of_abs_lem, le⟩ := h N
    have d3 := convex_measure_le_lem_3434 matrix_linear_eq_lem_3368 (x := fun i => x (min i N)) (y := fun i => y (min i N))
      (fun i => (sum_ne_zero_of_abs_lem _ (min_le_right i N)).1) (fun i => (sum_ne_zero_of_abs_lem _ (min_le_right i N)).2) N
    have cut : ∀ z : ℕ → M.F, IsPolynomialRingsExistsPred102 (fun i => z (min i N)) N = IsPolynomialRingsExistsPred102 z N := fun z =>
      deriv_eq_lem_580 fun i hi => by rw [min_eq_left hi]
    rw [cut, cut] at d3
    have t₁ := convex_measure_le_lem_1928 h_step_hyp_61210 x₀ (IsPolynomialRingsExistsPred102 x N) y₀
    have t₂ := convex_measure_le_lem_1928 h_step_hyp_61210 (IsPolynomialRingsExistsPred102 x N) (IsPolynomialRingsExistsPred102 y N) y₀
    have l₁ := convex_measure_le_lem_3152 h_step_hyp_61210 x₀ (IsPolynomialRingsExistsPred102 x N)
    have l₂ := convex_measure_le_lem_3152 h_step_hyp_61210 (IsPolynomialRingsExistsPred102 y N) y₀
    refine le_trans (add_le_add le_rfl (pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) 2)) d3
    · linarith
    · exact convex_measure_le_lem_3508 _ _ _
  have lim := le_of_tendsto_of_tendsto' ((((artin_galois_mem_lem_714.tendsto _).comp hx).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2)) (((artin_galois_mem_lem_714.tendsto _).comp hy).pow 2) step
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (convex_measure_le_lem_3508 _ _ _)] at lim
end FilteredRingGrading

section Vars
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem convex_measure_eq_lem_6604 {E E' : towerBound → Γ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E') : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem convex_measure_eq_lem_4042 {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (e : Γ ≃ Δ) : MatrixLinearNs1134 (e ∘ E) := h.comp (convex_measure_eq_lem_4216 e)
theorem convex_measure_eq_lem_6820 {E : towerBound → Γ} {E' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : Indep E E' := (convex_measure_iff_lem_102.1 h).2.2
theorem convex_measure_eq_lem_6298 {E : towerBound → Γ} {E' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 E := (convex_measure_iff_lem_102.1 h).1
theorem convex_measure_eq_lem_7358 {E : towerBound → Γ} {E' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 E' := (convex_measure_iff_lem_102.1 h).2.1
theorem core_arithmetic_eq_lem_4472 {E : towerBound → Γ} {E' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E' E) :=
  convex_measure_eq_lem_4042 h (Equiv.prodComm _ _)
theorem convex_measure_eq_lem_792 [AddCommGroup Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E fun ω => E ω + E' ω) := convex_measure_eq_lem_4042 h (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
theorem convex_measure_eq_lem_2390 [AddCommGroup Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E' fun ω => E ω + E' ω) := by
  simpa only [add_comm] using convex_measure_eq_lem_792 (core_arithmetic_eq_lem_4472 h)
theorem convex_measure_ne_lem_56 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → Γ} (h : MatrixLinearNs1134 fun ω α => E α ω) (a : σ) :
    Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  convex_measure_eq_lem_6820 (convex_measure_eq_lem_4042 h (Equiv.funSplitAt a Γ))
end Vars

section Model
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K}
theorem convex_measure_eq_lem_4702 (g : convexMeasureDef_312) (Ξ x y : W.M.F) : convexMeasureDef_746 (g • Ξ) (g • x) (g • y) = convexMeasureDef_746 Ξ x y := by
  simp only [convexMeasureDef_746, ← smul_comm g, ← convex_measure_eq_lem_3814, _root_.dist_smul]
variable [W.IsDense] {Γ Δ : Type}
theorem convex_measure_eq_lem_2544 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x)
    (hy : ConvexMeasureConeNs2 Z' y) (hu : ConvexMeasureConeNs2 Z' u) : tensorLiouvilleDef_126 (x ⊞₂ y) u = tensorLiouvilleDef_126 y u := by
  simpa using (convex_measure_eq_lem_7626 h hN (x' := 0) (fun p _ => (convex_measure_eq_zero_lem_578 p).le) (by simpa using hN) hx
    (closed_abs_eq_lem_2 Z).1.zero hy hu).2.1
theorem convex_measure_eq_lem_7576 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z' Z) {Ξ h_step_hyp_16826 x y : W.M.F} (hN : ConvexMeasureConeNs14 h_step_hyp_16826) (h_step_hyp_14858 : ConvexMeasureConeNs2 Z' h_step_hyp_16826)
    (h_step_hyp_60028 : ConvexMeasureConeNs2 Z Ξ) (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z y) : convexMeasureDef_746 (Ξ ⊞₂ h_step_hyp_16826) x y = convexMeasureDef_746 Ξ x y := by
  refine iInf_congr fun t => ?_
  have cone := (closed_abs_eq_lem_2 (X := W.M.F) Z).1
  have hN' := hN.smul t
  have fix' := (closed_abs_eq_lem_2 (X := W.M.F) Z').1.smul t _ h_step_hyp_14858
  have assoc : ∀ z, ConvexMeasureConeNs2 Z z → z ⊞₂ t • (Ξ ⊞₂ h_step_hyp_16826) = t • h_step_hyp_16826 ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [convex_measure_eq_lem_5054, convex_measure_eq_lem_5090 z (t • Ξ), (convex_measure_eq_lem_3186 h hN' fix' (cone.smul t _ h_step_hyp_60028) hz).2, convex_measure_eq_lem_5090 z,
      convex_measure_eq_lem_5090 (t • Ξ)]
  rw [assoc x hx, assoc y hy]
  exact (convex_measure_eq_lem_3186 h hN' fix' (cone.box _ hx _ (cone.smul t _ h_step_hyp_60028)) (cone.box _ hy _ (cone.smul t _ h_step_hyp_60028))).1
end Model

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
