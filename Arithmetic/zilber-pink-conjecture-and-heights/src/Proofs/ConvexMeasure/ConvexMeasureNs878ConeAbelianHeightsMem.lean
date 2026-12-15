module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878

open CoreArithmeticNs3666 CoreArithmeticNs176

section Cone

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type}

private theorem abelian_heights_mem_lem_74 [DecidableEq σ] {a : σ} {l : List σ} (hl : l.Nodup) {u : σ → X}
    (hu : ∀ i ∈ l, i ≠ a → u i = 0) :
    (l.map u).foldr (· ⊞₂ ·) 0 = if a ∈ l then u a else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    rw [ih hl.2 fun i hi => hu i (List.mem_cons_of_mem b hi)]
    by_cases hb : b = a
    · subst hb; simp [hl.1]
    · rw [hu b (List.mem_cons_self) hb, convex_measure_eq_lem_2438]
      simp [Ne.symm hb]

theorem convex_measure_eq_lem_5068 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) :
    core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s v := by
  unfold core_arithmetic_prop_lem_1546
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem convex_measure_eq_lem_6586 [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) :
    core_arithmetic_prop_lem_1546 {a, b} u = u a ⊞₂ u b := by
  have hlen : ({a, b} : Finset σ).toList.length = 2 := by simp [Finset.card_pair h]
  have hnd := ({a, b} : Finset σ).nodup_toList
  have hmem : ∀ x, x ∈ ({a, b} : Finset σ).toList ↔ x = a ∨ x = b := by simp
  unfold core_arithmetic_prop_lem_1546
  match ({a, b} : Finset σ).toList, hlen, hnd, hmem with
  | [x, y], _, hnd, hmem =>
    have hxy : x ≠ y := by simpa using hnd
    have hx := (hmem x).1 (by simp)
    have hy := (hmem y).1 (by simp)
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, convex_measure_eq_lem_2852]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [convex_measure_eq_lem_5090]

theorem convex_measure_eq_lem_4176 (u : Fin 2 → X) : core_arithmetic_prop_lem_1546 Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  exact convex_measure_eq_lem_6586 (by decide) u

theorem convex_measure_eq_zero_lem_176 {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : core_arithmetic_prop_lem_1546 s u = 0 := by
  rw [convex_measure_eq_lem_5068 (v := fun _ => 0) h, core_arithmetic_prop_lem_1546]
  induction s.toList <;> simp_all [convex_measure_eq_lem_2852]

theorem convex_measure_eq_lem_1656 {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X}
    (hu : ∀ i ∈ s, i ≠ a → u i = 0) : core_arithmetic_prop_lem_1546 s u = u a := by
  classical
  rw [core_arithmetic_prop_lem_1546, abelian_heights_mem_lem_74 s.nodup_toList fun i hi => hu i (Finset.mem_toList.1 hi),
    if_pos (Finset.mem_toList.2 ha)]

theorem CoreArithmeticNs488.convex_measure_eq_lem_4402 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.convex_measure_eq_lem_18 ha hb (h.box c hc d hd), ← h.convex_measure_eq_lem_18 hb hc hd, convex_measure_eq_lem_5090 b c,
    h.convex_measure_eq_lem_18 hc hb hd, ← h.convex_measure_eq_lem_18 ha hc (h.box b hb d hd)]

theorem convex_measure_eq_lem_5844 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) {s : Finset σ} {u v : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) (core_arithmetic_eq_lem_15176 : ∀ i ∈ s, v i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 s u ⊞₂ core_arithmetic_prop_lem_1546 s v = core_arithmetic_prop_lem_1546 s fun i => u i ⊞₂ v i := by
  classical
  have hc : ConvexMeasureConeNs22 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [core_arithmetic_prop_lem_1546, convex_measure_eq_lem_2852]
  | insert a s ha ih =>
    have hs := fun {w : σ → X} (hw : ∀ i ∈ insert a s, w i ∈ 𝒦) i (hi : i ∈ s) =>
      hw i (Finset.mem_insert_of_mem hi)
    have ha' := Finset.mem_insert_self a s
    rw [convex_measure_eq_lem_5106 h ha hu, convex_measure_eq_lem_5106 h ha core_arithmetic_eq_lem_15176,
      convex_measure_eq_lem_5106 h ha fun i hi => h.box _ (hu i hi) _ (core_arithmetic_eq_lem_15176 i hi),
      CoreArithmeticNs488.convex_measure_eq_lem_4402 h (hu a ha') (hc.core_arithmetic_prop_lem_1546 (hs hu)) (core_arithmetic_eq_lem_15176 a ha') (hc.core_arithmetic_prop_lem_1546 (hs core_arithmetic_eq_lem_15176)),
      ih (hs hu) (hs core_arithmetic_eq_lem_15176)]

theorem convex_measure_eq_lem_2582 (ξ x : X) : tensorLiouvilleDef_126 ξ (x ⊞₂ ξ) = tensorLiouvilleDef_126 ξ x + norm_integral_eq_of_measurable_lem ξ ^ 2 := by
  rw [convex_measure_eq_lem_5090, tensorLiouvilleDef_126, convex_measure_le_lem_3988, convex_measure_le_lem_3588]
  ring

theorem convex_measure_eq_zero_lem_528 {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : tensorLiouvilleDef_126 x n = 0 ∧ tensorLiouvilleDef_126 x n' = 0)
    (hy : tensorLiouvilleDef_126 y n = 0 ∧ tensorLiouvilleDef_126 y n' = 0) : tensorLiouvilleDef_126 (x ⊞₂ y) n = 0 ∧ tensorLiouvilleDef_126 (x ⊞₂ y) n' = 0 := by
  have e1 := convex_measure_le_lem_3684 n x y; have e2 := convex_measure_le_lem_3684 n' x y; have matrix_linear_eq_lem_9940 := convex_measure_le_lem_3684 (x ⊞₂ y) n n'
  rw [h, convex_measure_eq_zero_lem_128] at matrix_linear_eq_lem_9940
  simp only [convex_measure_eq_lem_500 n, convex_measure_eq_lem_500 n'] at e1 e2
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem convex_measure_le_lem_506 (u : ℕ → X) (N : ℕ) : (N + 1) * norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 u N) ≤ norm_integral_eq_of_measurable_lem (abs_eq_zero_lem_246 u (N + 1)) := by
  have self := (sum_le_lem_246 _ _ u
    (fun _ _ => by positivity : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1))
    (by simp; field_simp : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1)).2
  change ∑ i ∈ _, 1 / (N + 1 : ℝ) * tensorLiouvilleDef_126 (u i) (IsPolynomialRingsExistsPred102 u N) = norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 u N) ^ 2 at self
  have up := (sum_le_lem_286 (IsPolynomialRingsExistsPred102 u N) u (N + 1)).trans ((le_abs_self _).trans (abs_le_lem_606 _ _))
  rw [← Finset.mul_sum, one_div, inv_mul_eq_iff_eq_mul₀ (by positivity)] at self
  simp only [convex_measure_eq_lem_500 (IsPolynomialRingsExistsPred102 u N), self] at up
  rcases (convex_measure_eq_zero_lem_728 (IsPolynomialRingsExistsPred102 u N)).eq_or_lt with z | z
  · rw [← z, mul_zero]; exact convex_measure_eq_zero_lem_728 _
  · nlinarith

theorem convex_measure_le_lem_3288 {ξ : X} {P N : ℕ → X} (matrix_linear_eq_lem_3368 : ∀ i, N i ⊞₂ P i = 0)
    (hξ : ∀ i, tensorLiouvilleDef_126 ξ (N i) = 0 ∧ tensorLiouvilleDef_126 ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → tensorLiouvilleDef_126 (N i') (N i) = 0 ∧ tensorLiouvilleDef_126 (N i') (P i) = 0) {C : ℝ}
    (hC : ∀ i, norm_integral_eq_of_measurable_lem (N i) ^ 2 = C) (n : ℕ) :
    norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ norm_integral_eq_of_measurable_lem ξ ^ 2 + C / (n + 1) ∧
      dist (IsPolynomialRingsExistsPred102 (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  set w : ℕ → X := fun i => ξ ⊞₂ N i with hw
  have par : ∀ {i x}, tensorLiouvilleDef_126 x (N i) = 0 ∧ tensorLiouvilleDef_126 x (P i) = 0 → CoreArithmeticNs3666.ConvexMeasureNs1122 (N i) (P i) x := fun hx => by
    rw [CoreArithmeticNs3666.ConvexMeasureNs1122, hx.1, hx.2, add_zero]
  have step : ∀ m, (∀ i, m ≤ i → tensorLiouvilleDef_126 (abs_eq_zero_lem_246 w m) (N i) = 0 ∧ tensorLiouvilleDef_126 (abs_eq_zero_lem_246 w m) (P i) = 0) ∧
      tensorLiouvilleDef_126 ξ (abs_eq_zero_lem_246 w m) = m * norm_integral_eq_of_measurable_lem ξ ^ 2 ∧ norm_integral_eq_of_measurable_lem (abs_eq_zero_lem_246 w m) ^ 2 = m ^ 2 * norm_integral_eq_of_measurable_lem ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [abs_eq_zero_lem_246]
    | succ m ih =>
      obtain ⟨o, a, b⟩ := ih
      have q := convex_measure_eq_zero_lem_528 (matrix_linear_eq_lem_3368 m) (o m le_rfl) (hξ m)
      have e : abs_eq_zero_lem_246 w (m + 1) = abs_eq_zero_lem_246 w m ⊞₂ ξ ⊞₂ N m := by
        rw [abs_eq_zero_lem_246, hw, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (matrix_linear_eq_lem_3368 m) (par (o m le_rfl)) (par (hξ m))]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [e]
        exact convex_measure_eq_zero_lem_528 (matrix_linear_eq_lem_3368 i) (convex_measure_eq_zero_lem_528 (matrix_linear_eq_lem_3368 i) (o i (by omega)) (hξ i)) (hN i m (by omega))
      rw [e, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 (matrix_linear_eq_lem_3368 m) (par q) (par (hξ m)), convex_measure_eq_lem_2582, (hξ m).1, convex_measure_le_lem_3988,
        convex_measure_le_lem_3988, q.1, hC, convex_measure_eq_lem_500 _ ξ, a, b]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 w n) ^ 2 ≤ norm_integral_eq_of_measurable_lem ξ ^ 2 + C / (n + 1) := by
    have sq := pow_le_pow_left₀ (mul_nonneg pos.le (convex_measure_eq_zero_lem_728 _)) (convex_measure_le_lem_506 w n) 2
    rw [(step (n + 1)).2.2, mul_pow] at sq
    push_cast at sq
    rw [add_div' _ _ _ pos.ne', le_div_iff₀ pos]
    nlinarith
  have low := (convex_measure_le_of_sum_lem_12 w n).1 ξ
  have artin_galois_eq_lem_548 : ∀ i, tensorLiouvilleDef_126 (w i) ξ = norm_integral_eq_of_measurable_lem ξ ^ 2 := fun i => by
    show tensorLiouvilleDef_126 (ξ ⊞₂ N i) ξ = _
    rw [convex_measure_eq_lem_500, convex_measure_eq_lem_5090, convex_measure_eq_lem_2582, (hξ i).1, zero_add]
  simp only [artin_galois_eq_lem_548, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ pos.ne'] at low
  exact ⟨h₁, by rw [abs_le_lem_16]; linarith⟩

theorem deriv_eq_lem_580 {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : IsPolynomialRingsExistsPred102 u N = IsPolynomialRingsExistsPred102 v N := by
  have := (convex_measure_le_of_sum_lem_12 u N).2.2.1 v
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)),
    dist_self], zero_div] at this
  exact dist_le_zero.1 this

end Cone

section Ray

variable {K : Type} [Field K] {M M' : ConvexMeasureNs826.{0} K}

theorem convex_measure_eq_lem_526 {a a' x : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') (hx : FilteredRingGrading.WittSubspacePointsNs4 a a' x) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 a a' x :=
  h.convex_measure_iff_lem_44.1 hx

theorem abs_eq_lem_516 {a a' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') : FilteredRingGrading.ConvexMeasureShiftNs a' a :=
  h.symm

theorem abs_prop_lem_42 {a a' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') : ConvexMeasureConeNs22 {x | FilteredRingGrading.WittSubspacePointsNs4 a a' x} :=
  ⟨by simpa using h.convex_measure_eq_lem_3316 h.convex_measure_eq_lem_3640 0, fun c x hx => h.convex_measure_eq_lem_3316 hx c,
    fun x hx y hy => h.convex_measure_eq_lem_6714 hx hy⟩

theorem convex_measure_eq_zero_lem_328 (Ξ x : M.F) : MatrixLinearExpansionNs Ξ x x :=
  convex_measure_iff_lem_332 (t := 0) rfl

theorem convex_measure_eq_lem_5956 {Ξ x y : M.F} (h : MatrixLinearExpansionNs Ξ x y) : MatrixLinearExpansionNs Ξ y x :=
  (convex_measure_le_lem_1056 Ξ y x).trans h

theorem convex_measure_eq_lem_3854 {Ξ x y z : M.F} (h : MatrixLinearExpansionNs Ξ x y) (h' : MatrixLinearExpansionNs Ξ y z) : MatrixLinearExpansionNs Ξ x z := by
  have := convex_measure_le_lem_1928 Ξ x y z
  rw [show convexMeasureDef_746 Ξ x y = 0 from h, show convexMeasureDef_746 Ξ y z = 0 from h', add_zero] at this
  exact le_antisymm this (convex_measure_le_lem_3508 Ξ x z)

theorem core_arithmetic_prop_of_prime_lem_38 {Ξ x y : M.F} (h : MatrixLinearExpansionNs Ξ x y) (c : ℝ≥0) : MatrixLinearExpansionNs Ξ (c • x) (c • y) := by
  show convexMeasureDef_746 Ξ (c • x) (c • y) = 0
  rw [convex_measure_eq_lem_4244, show convexMeasureDef_746 Ξ x y = 0 from h, mul_zero]

theorem convex_measure_le_lem_248 {Ξ x y : M.F} {h_step_hyp_16826 x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • h_step_hyp_16826) (y' ⊞₂ t • h_step_hyp_16826)) :
    convexMeasureDef_746 Ξ x y ≤ convexMeasureDef_746 h_step_hyp_16826 x' y' := by
  unfold convexMeasureDef_746
  exact le_ciInf fun t => (ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t).trans (h t)

end Ray

section Model

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ Θ : Type}

theorem convex_measure_iff_lem_40 {I : Finset CombinatoricsGraphNs16} {y : W.M.F} : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).ArtinGaloisNs2186 y ↔ ConvexMeasureConeNs26 I y := by
  simp [WittSubspaceNs122.ArtinGaloisNs2186, WittSubspaceNs122.core_arithmetic_le_lem_6]

theorem convex_measure_iff_lem_262 {I : Finset CombinatoricsGraphNs16} {y : W.M.F} : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).MatrixLinearNs2764 W y ↔ ConvexMeasureNs352 W I y := by
  simp [WittSubspaceNs122.MatrixLinearNs2764, WittSubspaceNs122.core_arithmetic_le_lem_6]

theorem disjoint_eq_lem_66 (I : Finset CombinatoricsGraphNs16) : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).mvpoly_poly_eq_lem_14 W = convexMeasureDef_424 W I := by
  simp [WittSubspaceNs122.mvpoly_poly_eq_lem_14, WittSubspaceNs122.core_arithmetic_le_lem_6]

theorem convex_measure_prop_of_disjoint_lem_22 (g : convexMeasureDef_312) {I J : Finset CombinatoricsGraphNs16} (h : Disjoint I J) :
    (WittSubspaceNs122.mk g (I ∪ J)).MatrixLinearNs30 ⟨g, I⟩ ⟨g, J⟩ :=
  ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem convex_measure_eq_lem_5144 {X : Type} [MulAction convexMeasureDef_312 X] {B : WittSubspaceNs122} {y : X} (hy : B.ArtinGaloisNs2186 y) {γ : convexMeasureDef_312}
    (h₁ : ∀ ω, B.polynomialRingsDef_42 (γ.1 ω) ω) (h₂ : ∀ a b, B.polynomial_rings_iff_lem_290 a b → B.polynomial_rings_iff_lem_290 (γ.1 a) (γ.1 b)) :
    γ • y = y := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (B.g⁻¹ * γ * B.g).2
  have core_arithmetic_eq_lem_22754 : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (matrix_eq_zero_lem_168.1 ω) ⟨n.1, fun matrix_eq_zero_lem_168 => n.2 (Finset.mem_sdiff.2 ⟨matrix_eq_zero_lem_168, hn⟩)⟩
    · obtain ⟨h_mem_hyp_1250, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : towerBound := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2]))
        ⟨n.1, hnI⟩
      have e₂ := congrFun (matrix_eq_zero_lem_168.2 ω₁ ω' (funext fun m => by
        by_cases hm : m.1 ∈ B.I
        · simp [ω₁, hm]
        · simpa [ω₁, hm] using congrFun e ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩)) ⟨n.1, h_mem_hyp_1250⟩
      exact e₁.trans e₂
  have := hy _ _ core_arithmetic_eq_lem_22754 Finset.disjoint_sdiff
  rw [mul_smul, mul_smul, smul_inv_smul] at this
  exact smul_left_cancel _ this

variable [W.IsDense]

theorem convex_measure_eq_zero_lem_62 {B : WittSubspaceNs122} {y : W.M.F} (h : B.ArtinGaloisNs2186 y) : CoreArithmeticNs3666.ConvexMeasureNs1122 (B.top W) (B.mvpoly_poly_eq_lem_14 W) y :=
  (WittSubspaceNs122.matrix_linear_eq_lem_3368 B).convex_measure_iff_lem_44.1 (WittSubspaceNs122.convex_measure_eq_lem_4804 h)

omit [W.IsDense] in
theorem convex_measure_eq_zero_lem_12 (B : WittSubspaceNs122) : B.mvpoly_poly_eq_lem_14 W ⊞₂ B.top W = 0 :=
  (convex_measure_eq_lem_5090 _ _).trans (WittSubspaceNs122.matrix_linear_eq_lem_3368 B)

omit [W.IsDense] in
private theorem convex_measure_eq_lem_3406 (x : W.M.F) : ConvexMeasureConeNs22 (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (convex_measure_mem_lem_142 a b x).symm⟩

theorem convex_measure_eq_lem_3396 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : ConvexMeasureConeNs14 x)
    (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z' y) (hu : ConvexMeasureConeNs2 Z' u) : tensorLiouvilleDef_126 (x ⊞₂ y) u = tensorLiouvilleDef_126 y u := by
  obtain ⟨B, hB, hB'⟩ := h.core_arithmetic_ne_zero_lem_424
  have := (convex_measure_eq_lem_2002 (convex_measure_eq_lem_3406 x) (WittSubspaceNs122.closed_abs_eq_lem_18 B).1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [convex_measure_eq_lem_1146, disjoint_eq_zero_lem_6 hN (hx.on hB) hz, mul_zero]) ⟨1, rfl⟩
    ⟨0, rfl⟩ (hy.IsTensorLiouvilleLtPred hB') (hu.IsTensorLiouvilleLtPred hB')).2.1
  simpa using this

theorem convex_measure_eq_of_disjoint_lem_48 {I J : Finset CombinatoricsGraphNs16} (hd : Disjoint J I) {Ξ h_step_hyp_51016 x y : W.M.F} (hN : ConvexMeasureConeNs14 h_step_hyp_51016)
    (h₂ : ConvexMeasureConeNs26 J h_step_hyp_51016) (h_step_hyp_60028 : ConvexMeasureConeNs26 I Ξ) (hx : ConvexMeasureConeNs26 I x) (hy : ConvexMeasureConeNs26 I y) :
    convexMeasureDef_746 (Ξ ⊞₂ h_step_hyp_51016) x y = convexMeasureDef_746 Ξ x y := by
  have c := fun (t : ℝ≥0) {z w : W.M.F} (hz : ConvexMeasureConeNs26 I z) (hw : ConvexMeasureConeNs26 I w) =>
    convex_measure_eq_lem_6892 (B := WittSubspaceNs122.core_arithmetic_le_lem_6 J) (hN.smul t) (convex_measure_iff_lem_40.2 ((closed_disjoint_abs_exists_lem J).1.smul t _ h₂))
      (convex_measure_iff_lem_262.2 (hz.IsTensorLiouvilleLtPred hd)) (convex_measure_iff_lem_262.2 (hw.IsTensorLiouvilleLtPred hd))
  have hI : ∀ (t : ℝ≥0) {z}, ConvexMeasureConeNs26 I z → ConvexMeasureConeNs26 I (z ⊞₂ t • Ξ) := fun t _ hz =>
    (closed_disjoint_abs_exists_lem I).1.box _ hz _ ((closed_disjoint_abs_exists_lem I).1.smul t _ h_step_hyp_60028)
  have key : ∀ (t : ℝ≥0) z, ConvexMeasureConeNs26 I z → z ⊞₂ t • (Ξ ⊞₂ h_step_hyp_51016) = t • h_step_hyp_51016 ⊞₂ (z ⊞₂ t • Ξ) :=
    fun t z hz => by
      rw [convex_measure_eq_lem_5054, convex_measure_eq_lem_5090 z, convex_measure_eq_lem_5090 (t • Ξ), ← (c t ((closed_disjoint_abs_exists_lem I).1.smul t _ h_step_hyp_60028) hz).2,
        convex_measure_eq_lem_5090 z]
  unfold convexMeasureDef_746
  exact iInf_congr fun t => by rw [key t x hx, key t y hy]; exact (c t (hI t hx) (hI t hy)).1

end Model

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
