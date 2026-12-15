module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open CoreArithmeticNs3666 CoreArithmeticNs176

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type}

theorem convex_measure_eq_lem_5068 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s v := by
  rw [core_arithmetic_prop_lem_1546, core_arithmetic_prop_lem_1546, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem convex_measure_eq_lem_6586 [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) : core_arithmetic_prop_lem_1546 {a, b} u = u a ⊞₂ u b := by
  have perm : ({a, b} : Finset σ).toList.Perm [a, b] := by
    simpa using Finset.toList_insert (s := {b}) (a := a) (by simpa using h)
  rcases List.perm_pair.1 perm with e | e <;> simp [core_arithmetic_prop_lem_1546, e, convex_measure_eq_lem_5090 (u b)]

theorem convex_measure_eq_lem_4176 (u : Fin 2 → X) : core_arithmetic_prop_lem_1546 Finset.univ u = u 0 ⊞₂ u 1 :=
  convex_measure_eq_lem_6586 (a := (0 : Fin 2)) (b := 1) (by simp) u

theorem convex_measure_eq_zero_lem_176 {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : core_arithmetic_prop_lem_1546 s u = 0 :=
  ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 (𝒦 := {0}) ⟨rfl, by simp, by simp⟩ h

theorem convex_measure_eq_lem_1656 {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i ∈ s, i ≠ a → u i = 0) :
    core_arithmetic_prop_lem_1546 s u = u a := by
  classical
  have flat : CoreArithmeticNs488 (Set.range fun c : ℝ≥0 => c • u a) := by
    refine ⟨⟨0, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 _⟩, ?_, ?_, ?_⟩
    · rintro c _ ⟨b, rfl⟩; exact ⟨c * b, mul_smul _ _ _⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩; exact ⟨b + c, (convex_measure_mem_lem_142 _ _ _).symm⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ z -
      rw [convex_measure_mem_lem_142, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, NNReal.coe_add, add_mul]
  rw [← Finset.insert_erase ha, convex_measure_eq_lem_5106 flat (Finset.notMem_erase a s),
    convex_measure_eq_zero_lem_176 fun i hi => hu i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi), convex_measure_eq_lem_2852]
  intro i hi
  rcases eq_or_ne i a with rfl | coeff_ne_zero_of_val_lem
  · exact ⟨1, one_smul _ _⟩
  · rw [hu i (by rwa [Finset.insert_erase ha] at hi) coeff_ne_zero_of_val_lem]; exact flat.zero

theorem CoreArithmeticNs488.convex_measure_eq_lem_4402 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.convex_measure_eq_lem_18 ha hb (h.box _ hc _ hd), ← h.convex_measure_eq_lem_18 hb hc hd, convex_measure_eq_lem_5090 b c, h.convex_measure_eq_lem_18 hc hb hd,
    ← h.convex_measure_eq_lem_18 ha hc (h.box _ hb _ hd)]

theorem convex_measure_eq_lem_5844 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (core_arithmetic_eq_lem_15176 : ∀ i ∈ s, v i ∈ 𝒦) : core_arithmetic_prop_lem_1546 s u ⊞₂ core_arithmetic_prop_lem_1546 s v = core_arithmetic_prop_lem_1546 s fun i => u i ⊞₂ v i := by
  classical
  have cone : ConvexMeasureConeNs22 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [core_arithmetic_prop_lem_1546]
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => core_arithmetic_eq_lem_15176 i (Finset.mem_insert_of_mem hi)
    rw [convex_measure_eq_lem_5106 h ha hu, convex_measure_eq_lem_5106 h ha core_arithmetic_eq_lem_15176, convex_measure_eq_lem_5106 h ha fun i hi => h.box _ (hu i hi) _ (core_arithmetic_eq_lem_15176 i hi),
      ← ih hu' hv', CoreArithmeticNs488.convex_measure_eq_lem_4402 h (hu a (by simp)) (cone.core_arithmetic_prop_lem_1546 hu') (core_arithmetic_eq_lem_15176 a (by simp)) (cone.core_arithmetic_prop_lem_1546 hv')]

theorem convex_measure_eq_lem_2582 (ξ x : X) : tensorLiouvilleDef_126 ξ (x ⊞₂ ξ) = tensorLiouvilleDef_126 ξ x + norm_integral_eq_of_measurable_lem ξ ^ 2 := by
  have h₁ := convex_measure_le_lem_3588 x ξ
  have h₂ := convex_measure_le_lem_3588 ξ x
  rw [convex_measure_eq_lem_5090 ξ x] at h₂
  rw [tensorLiouvilleDef_126, h₂, convex_measure_le_lem_3988, convex_measure_eq_lem_500 x]
  ring

theorem convex_measure_eq_zero_lem_528 {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : tensorLiouvilleDef_126 x n = 0 ∧ tensorLiouvilleDef_126 x n' = 0) (hy : tensorLiouvilleDef_126 y n = 0 ∧ tensorLiouvilleDef_126 y n' = 0) :
    tensorLiouvilleDef_126 (x ⊞₂ y) n = 0 ∧ tensorLiouvilleDef_126 (x ⊞₂ y) n' = 0 := by
  have h₁ := convex_measure_le_lem_3684 n x y
  have h₂ := convex_measure_le_lem_3684 n' x y
  have h₃ := convex_measure_le_lem_3018 h (x ⊞₂ y)
  simp only [convex_measure_eq_lem_500 n, convex_measure_eq_lem_500 n', hx.1, hx.2, hy.1, hy.2] at h₁ h₂
  constructor <;> linarith

theorem convex_measure_le_lem_506 (u : ℕ → X) (N : ℕ) : (N + 1) * norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 u N) ≤ norm_integral_eq_of_measurable_lem (abs_eq_zero_lem_246 u (N + 1)) := by
  have pos : (0 : ℝ) < N + 1 := by positivity
  have h₁ := (sum_le_lem_246 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u (fun _ _ => by positivity)
    (by simp; field_simp)).2
  rw [← Finset.mul_sum] at h₁
  change _ * ∑ i ∈ _, tensorLiouvilleDef_126 (u i) (IsPolynomialRingsExistsPred102 u N) = norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 u N) ^ 2 at h₁
  simp only [convex_measure_eq_lem_500 _ (IsPolynomialRingsExistsPred102 u N)] at h₁
  have h₂ := (sum_le_lem_286 (IsPolynomialRingsExistsPred102 u N) u (N + 1)).trans (le_abs_self _ |>.trans (abs_le_lem_606 _ _))
  rcases (convex_measure_eq_zero_lem_728 (IsPolynomialRingsExistsPred102 u N)).eq_or_lt with e | lt
  · rw [← e, mul_zero]; exact convex_measure_eq_zero_lem_728 _
  · refine le_of_mul_le_mul_left ?_ lt
    have : ∑ i ∈ Finset.range (N + 1), tensorLiouvilleDef_126 (IsPolynomialRingsExistsPred102 u N) (u i) = (N + 1) * norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 u N) ^ 2 := by
      rw [← h₁]; field_simp
    nlinarith

theorem convex_measure_le_lem_3288 {ξ : X} {P N : ℕ → X} (matrix_linear_eq_lem_3368 : ∀ i, N i ⊞₂ P i = 0) (hξ : ∀ i, tensorLiouvilleDef_126 ξ (N i) = 0 ∧ tensorLiouvilleDef_126 ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → tensorLiouvilleDef_126 (N i') (N i) = 0 ∧ tensorLiouvilleDef_126 (N i') (P i) = 0) {C : ℝ} (hC : ∀ i, norm_integral_eq_of_measurable_lem (N i) ^ 2 = C)
    (n : ℕ) : norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ norm_integral_eq_of_measurable_lem ξ ^ 2 + C / (n + 1) ∧
      dist (IsPolynomialRingsExistsPred102 (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  have par : ∀ {i x}, tensorLiouvilleDef_126 x (N i) = 0 ∧ tensorLiouvilleDef_126 x (P i) = 0 → CoreArithmeticNs3666.ConvexMeasureNs1122 (N i) (P i) x := fun hx => by
    rw [CoreArithmeticNs3666.ConvexMeasureNs1122, hx.1, hx.2, add_zero]
  have sum : ∀ m, (∀ i ≥ m, tensorLiouvilleDef_126 (abs_eq_zero_lem_246 (fun i => ξ ⊞₂ N i) m) (N i) = 0 ∧
      tensorLiouvilleDef_126 (abs_eq_zero_lem_246 (fun i => ξ ⊞₂ N i) m) (P i) = 0) ∧ tensorLiouvilleDef_126 ξ (abs_eq_zero_lem_246 (fun i => ξ ⊞₂ N i) m) = m * norm_integral_eq_of_measurable_lem ξ ^ 2 ∧
      norm_integral_eq_of_measurable_lem (abs_eq_zero_lem_246 (fun i => ξ ⊞₂ N i) m) ^ 2 = m ^ 2 * norm_integral_eq_of_measurable_lem ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [abs_eq_zero_lem_246]
    | succ m ih =>
      obtain ⟨i₁, i₂, i₃⟩ := ih
      have p₁ := convex_measure_eq_zero_lem_528 (matrix_linear_eq_lem_3368 m) (i₁ m le_rfl) (hξ m)
      refine ⟨fun i hi => convex_measure_eq_zero_lem_528 (matrix_linear_eq_lem_3368 i) (i₁ i (by omega)) (convex_measure_eq_zero_lem_528 (matrix_linear_eq_lem_3368 i) (hξ i) (hN i m (by omega))), ?_⟩
      rw [abs_eq_zero_lem_246, ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (matrix_linear_eq_lem_3368 m) (par (i₁ m le_rfl)) (par (hξ m)),
        CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 (matrix_linear_eq_lem_3368 m) (par p₁) (par (hξ m)), convex_measure_eq_lem_2582, convex_measure_le_lem_3988, convex_measure_le_lem_3988, p₁.1, (hξ m).1,
        convex_measure_eq_lem_500 _ ξ, i₂, i₃, hC]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ norm_integral_eq_of_measurable_lem ξ ^ 2 + C / (n + 1) := by
    have := pow_le_pow_left₀ (mul_nonneg pos.le (convex_measure_eq_zero_lem_728 _)) (convex_measure_le_lem_506 (fun i => ξ ⊞₂ N i) n) 2
    rw [(sum _).2.2, mul_pow] at this
    push_cast at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (pow_pos pos 2)
    field_simp
  have h₂ := (convex_measure_le_of_sum_lem_12 (fun i => ξ ⊞₂ N i) n).1 ξ
  simp only [convex_measure_eq_lem_500 _ ξ, convex_measure_eq_lem_5090 ξ, convex_measure_eq_lem_2582, (hξ _).1, zero_add, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h₂
  simp only [convex_measure_eq_lem_5090 _ ξ] at h₂
  push_cast at h₂
  rw [mul_div_cancel_left₀ _ pos.ne'] at h₂
  exact ⟨h₁, by rw [abs_le_lem_16, convex_measure_eq_lem_500]; linarith⟩

theorem deriv_eq_lem_580 {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : IsPolynomialRingsExistsPred102 u N = IsPolynomialRingsExistsPred102 v N := by
  refine dist_le_zero.1 (((convex_measure_le_of_sum_lem_12 u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self], zero_div]
end Cone

section Ray
variable {K : Type} [Field K] {M M' : ConvexMeasureNs826.{0} K}

theorem convex_measure_eq_lem_526 {a a' x : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') (hx : FilteredRingGrading.WittSubspacePointsNs4 a a' x) : CoreArithmeticNs3666.ConvexMeasureNs1122 a a' x :=
  (h.polynomial_rings_iff_lem_330 x).1 hx
theorem abs_eq_lem_516 {a a' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') : FilteredRingGrading.ConvexMeasureShiftNs a' a := (convex_measure_eq_lem_5090 a' a).trans h
theorem abs_prop_lem_42 {a a' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') : ConvexMeasureConeNs22 {x | FilteredRingGrading.WittSubspacePointsNs4 a a' x} where
  zero := (h.polynomial_rings_iff_lem_330 _).2 (convex_measure_eq_zero_lem_1000 a a')
  smul c _ hx := (h.polynomial_rings_iff_lem_330 _).2 ((convex_measure_eq_lem_526 h hx).smul c)
  box _ hx _ hy := (h.polynomial_rings_iff_lem_330 _).2 (CoreArithmeticNs3666.ConvexMeasureNs1122.box h (convex_measure_eq_lem_526 h hx) (convex_measure_eq_lem_526 h hy))

theorem convex_measure_eq_zero_lem_328 (Ξ x : M.F) : MatrixLinearExpansionNs Ξ x x := convex_measure_iff_lem_332 (t := 0) rfl
theorem convex_measure_eq_lem_5956 {Ξ x y : M.F} (h : MatrixLinearExpansionNs Ξ x y) : MatrixLinearExpansionNs Ξ y x := (convex_measure_le_lem_1056 Ξ y x).trans h
theorem convex_measure_eq_lem_3854 {Ξ x y z : M.F} (h : MatrixLinearExpansionNs Ξ x y) (h' : MatrixLinearExpansionNs Ξ y z) : MatrixLinearExpansionNs Ξ x z :=
  le_antisymm ((convex_measure_le_lem_1928 Ξ x y z).trans_eq (by rw [h, h', add_zero])) (convex_measure_le_lem_3508 Ξ x z)
theorem core_arithmetic_prop_of_prime_lem_38 {Ξ x y : M.F} (h : MatrixLinearExpansionNs Ξ x y) (c : ℝ≥0) : MatrixLinearExpansionNs Ξ (c • x) (c • y) := by
  rw [MatrixLinearExpansionNs, convex_measure_eq_lem_4244, h, mul_zero]
theorem convex_measure_le_lem_248 {Ξ x y : M.F} {h_step_hyp_16826 x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • h_step_hyp_16826) (y' ⊞₂ t • h_step_hyp_16826)) :
    convexMeasureDef_746 Ξ x y ≤ convexMeasureDef_746 h_step_hyp_16826 x' y' := ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ h
end Ray

section Model
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ Θ : Type}

theorem convex_measure_iff_lem_40 {I : Finset CombinatoricsGraphNs16} {y : W.M.F} : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).ArtinGaloisNs2186 y ↔ ConvexMeasureConeNs26 I y := by
  rw [WittSubspaceNs122.ArtinGaloisNs2186, WittSubspaceNs122.core_arithmetic_le_lem_6, inv_one, one_smul]
theorem convex_measure_iff_lem_262 {I : Finset CombinatoricsGraphNs16} {y : W.M.F} : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).MatrixLinearNs2764 W y ↔ ConvexMeasureNs352 W I y := by
  rw [WittSubspaceNs122.MatrixLinearNs2764, WittSubspaceNs122.core_arithmetic_le_lem_6, inv_one, one_smul]
theorem disjoint_eq_lem_66 (I : Finset CombinatoricsGraphNs16) : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).mvpoly_poly_eq_lem_14 W = convexMeasureDef_424 W I := one_smul _ _
theorem convex_measure_prop_of_disjoint_lem_22 (g : convexMeasureDef_312) {I J : Finset CombinatoricsGraphNs16} (h : Disjoint I J) :
    (WittSubspaceNs122.mk g (I ∪ J)).MatrixLinearNs30 ⟨g, I⟩ ⟨g, J⟩ := ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem convex_measure_eq_lem_5144 {X : Type} [MulAction convexMeasureDef_312 X] {B : WittSubspaceNs122} {y : X} (hy : B.ArtinGaloisNs2186 y) {γ : convexMeasureDef_312}
    (h₁ : ∀ ω, B.polynomialRingsDef_42 (γ.1 ω) ω) (h₂ : ∀ a b, B.polynomial_rings_iff_lem_290 a b → B.polynomial_rings_iff_lem_290 (γ.1 a) (γ.1 b)) : γ • y = y := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (B.g⁻¹ * γ * B.g).2
  have core_arithmetic_eq_lem_22754 : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (matrix_eq_zero_lem_168.1 ω) ⟨n.1, fun matrix_eq_zero_lem_168 => n.2 (Finset.mem_sdiff.2 ⟨matrix_eq_zero_lem_168, hn⟩)⟩
    · obtain ⟨h_mem_hyp_1250, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : towerBound := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2])) ⟨n.1, hnI⟩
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
  convex_measure_eq_lem_526 B.matrix_linear_eq_lem_3368 (WittSubspaceNs122.convex_measure_eq_lem_4804 h)
omit [W.IsDense] in
theorem convex_measure_eq_zero_lem_12 (B : WittSubspaceNs122) : B.mvpoly_poly_eq_lem_14 W ⊞₂ B.top W = 0 := abs_eq_lem_516 B.matrix_linear_eq_lem_3368

theorem convex_measure_eq_lem_3396 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x)
    (hy : ConvexMeasureConeNs2 Z' y) (hu : ConvexMeasureConeNs2 Z' u) : tensorLiouvilleDef_126 (x ⊞₂ y) u = tensorLiouvilleDef_126 y u := by
  simpa using (convex_measure_eq_lem_7626 h hN (x' := 0) (fun p _ => (convex_measure_eq_zero_lem_578 p).le) (by simpa using hN) hx
    (closed_abs_eq_lem_2 Z).1.zero hy hu).2.1

theorem convex_measure_eq_of_disjoint_lem_48 {I J : Finset CombinatoricsGraphNs16} (hd : Disjoint J I) {Ξ h_step_hyp_51016 x y : W.M.F} (hN : ConvexMeasureConeNs14 h_step_hyp_51016) (h₂ : ConvexMeasureConeNs26 J h_step_hyp_51016)
    (h_step_hyp_60028 : ConvexMeasureConeNs26 I Ξ) (hx : ConvexMeasureConeNs26 I x) (hy : ConvexMeasureConeNs26 I y) : convexMeasureDef_746 (Ξ ⊞₂ h_step_hyp_51016) x y = convexMeasureDef_746 Ξ x y := by
  refine iInf_congr fun t => ?_
  have on : (WittSubspaceNs122.core_arithmetic_le_lem_6 J).ArtinGaloisNs2186 (t • h_step_hyp_51016) := convex_measure_iff_lem_40.2 ((closed_disjoint_abs_exists_lem J).1.smul t _ h₂)
  have off : ∀ {z : W.M.F}, ConvexMeasureConeNs26 I z → (WittSubspaceNs122.core_arithmetic_le_lem_6 J).MatrixLinearNs2764 W z := fun hz => convex_measure_iff_lem_262.2 (hz.IsTensorLiouvilleLtPred hd)
  have h_step_hyp_14858 := (closed_disjoint_abs_exists_lem I).1.smul t _ h_step_hyp_60028
  have e : ∀ {z : W.M.F}, ConvexMeasureConeNs26 I z → z ⊞₂ t • (Ξ ⊞₂ h_step_hyp_51016) = t • h_step_hyp_51016 ⊞₂ (z ⊞₂ t • Ξ) := fun {z} hz => by
    rw [convex_measure_eq_lem_5090 z (t • Ξ), (convex_measure_eq_lem_6892 (hN.smul t) on (off h_step_hyp_14858) (off hz)).2, convex_measure_eq_lem_5054, convex_measure_eq_lem_5090 (t • Ξ), convex_measure_eq_lem_5090 z]
  rw [e hx, e hy]
  exact (convex_measure_eq_lem_6892 (hN.smul t) on (off ((closed_disjoint_abs_exists_lem I).1.box _ hx _ h_step_hyp_14858))
    (off ((closed_disjoint_abs_exists_lem I).1.box _ hy _ h_step_hyp_14858))).1
end Model

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
