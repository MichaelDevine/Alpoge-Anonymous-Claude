module

public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs
open CoreArithmeticNs3666 CoreArithmeticNs176

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} {𝒦 : Set X} {s : Finset σ} {u v : σ → X}

theorem abs_mem_lem_326 (h : CoreArithmeticNs488 𝒦) : ConvexMeasureConeNs22 𝒦 := ⟨h.zero, h.smul, h.box⟩
@[simp] theorem convex_measure_eq_zero_lem_830 (u : σ → X) : core_arithmetic_prop_lem_1546 ∅ u = 0 := by simp [core_arithmetic_prop_lem_1546]
theorem convex_measure_eq_lem_5068 (h : ∀ i ∈ s, u i = v i) : core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s v := by
  rw [core_arithmetic_prop_lem_1546, core_arithmetic_prop_lem_1546, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem convex_measure_eq_lem_336 (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s fun i => c • u i := by
  rw [core_arithmetic_prop_lem_1546, core_arithmetic_prop_lem_1546]
  induction s.toList with
  | nil => exact CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 c
  | cons a l ih => exact (convex_measure_eq_lem_5054 c _ _).trans (congrArg _ ih)

theorem convex_measure_eq_lem_5384 (h : CoreArithmeticNs488 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := by
  rw [h.convex_measure_eq_lem_18 hx hy (h.box _ hz _ hw), ← h.convex_measure_eq_lem_18 hy hz hw, convex_measure_eq_lem_5090 y z, h.convex_measure_eq_lem_18 hz hy hw,
    ← h.convex_measure_eq_lem_18 hx hz (h.box _ hy _ hw)]

theorem convex_measure_eq_lem_5844 (h : CoreArithmeticNs488 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (core_arithmetic_eq_lem_15176 : ∀ i ∈ s, v i ∈ 𝒦) :
    (core_arithmetic_prop_lem_1546 s fun i => u i ⊞₂ v i) = core_arithmetic_prop_lem_1546 s u ⊞₂ core_arithmetic_prop_lem_1546 s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => core_arithmetic_eq_lem_15176 i (Finset.mem_insert_of_mem hi)
    rw [convex_measure_eq_lem_5106 h ha fun i hi => h.box _ (hu i hi) _ (core_arithmetic_eq_lem_15176 i hi), convex_measure_eq_lem_5106 h ha hu, convex_measure_eq_lem_5106 h ha core_arithmetic_eq_lem_15176,
      ih hu' hv', convex_measure_eq_lem_5384 h (hu a (by simp)) (core_arithmetic_eq_lem_15176 a (by simp)) ((abs_mem_lem_326 h).core_arithmetic_prop_lem_1546 hu') ((abs_mem_lem_326 h).core_arithmetic_prop_lem_1546 hv')]

theorem card_eq_lem_654 (h : CoreArithmeticNs488 𝒦) {x : X} (hx : x ∈ 𝒦) (s : Finset σ) :
    (core_arithmetic_prop_lem_1546 s fun _ => x) = (s.card : ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [convex_measure_eq_lem_5106 h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_comm,
      ← convex_measure_mem_lem_142, one_smul]

theorem sum_mem_lem_1902 (h : CoreArithmeticNs488 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 s u) = ∑ i ∈ s, tensorLiouvilleDef_126 z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [convex_measure_eq_lem_5106 h ha hu, h.add _ (hu a (by simp)) _ ((abs_mem_lem_326 h).core_arithmetic_prop_lem_1546 hu') _ hz, ih hu', Finset.sum_insert ha]

theorem core_arithmetic_eq_lem_5520 (h : CoreArithmeticNs488 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 (t.map f) u = core_arithmetic_prop_lem_1546 t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.map_insert, convex_measure_eq_lem_5106 h (by simpa using ha) (by simpa using hu), convex_measure_eq_lem_5106 h ha hu,
      ih fun i hi => hu i (Finset.mem_insert_of_mem hi)]

variable {u : ℕ → X} {n : ℕ}
theorem combinatorics_graph_eq_lem_2848 (h : CoreArithmeticNs488 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) u = core_arithmetic_prop_lem_1546 (Finset.range n) u ⊞₂ u n := by
  rw [Finset.range_add_one, convex_measure_eq_lem_5106 h Finset.notMem_range_self (by simpa [← Finset.range_add_one] using hu),
    convex_measure_eq_lem_5090]
theorem combinatorics_graph_eq_lem_1084 (h : CoreArithmeticNs488 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) u = u 0 ⊞₂ core_arithmetic_prop_lem_1546 (Finset.range n) fun i => u (i + 1) := by
  rw [Finset.range_add_one', convex_measure_eq_lem_5106 h (by simp) (by simpa [← Finset.range_add_one'] using hu),
    core_arithmetic_eq_lem_5520 h _ fun i hi => hu (i + 1) (by simpa using hi)]
  rfl
theorem combinatorics_graph_eq_lem_3778 (h : CoreArithmeticNs488 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 (Finset.range n) u = core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin n => u i := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, core_arithmetic_eq_lem_5520 h _ fun i _ => hu _ i.2]
  rfl
theorem combinatorics_graph_eq_lem_394 (h : CoreArithmeticNs488 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : core_arithmetic_prop_lem_1546 (Finset.range n) u = core_arithmetic_prop_lem_1546 (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ n hj ih =>
    have mem : ∀ i < n + 1, u i ∈ 𝒦 := fun i hi =>
      (lt_or_ge i j).elim (hu i) fun hji => (h0 i hji hi).symm ▸ h.zero
    rw [combinatorics_graph_eq_lem_2848 h mem, h0 n hj n.lt_succ_self, convex_measure_eq_lem_2852, ih fun i hi hi' => h0 i hi (hi'.trans n.lt_succ_self)]

theorem abs_eq_zero_lem_236 {n n' : X} (h : n ⊞₂ n' = 0) : ConvexMeasureConeNs22 {z | ConvexMeasureNs1122 n n' z} :=
  ⟨convex_measure_eq_zero_lem_1000 n n', fun c _ hx => ConvexMeasureNs1122.smul hx c, fun _ hx _ hy => ConvexMeasureNs1122.box h hx hy⟩
end Cone

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense]
theorem combinatorics_graph_eq_zero_lem_420 {σ : Type} (s : Finset σ) {n n' : σ → W.M.F} (matrix_linear_eq_lem_3368 : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, ConvexMeasureNs1122 (n i) (n' i) (n l) ∧ ConvexMeasureNs1122 (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, ConvexMeasureConeNs14 (n i) ∧ IsConvexMeasureExistsPred128 (n i)) (hn' : ∀ i ∈ s, ConvexMeasureConeNs14 (n' i) ∧ IsConvexMeasureExistsPred128 (n' i)) :
    core_arithmetic_prop_lem_1546 s n ⊞₂ core_arithmetic_prop_lem_1546 s n' = 0 ∧ ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s n) ∧ ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s n') ∧
      ∀ z, (∀ i ∈ s, ConvexMeasureNs1122 (n i) (n' i) z) → ConvexMeasureNs1122 (core_arithmetic_prop_lem_1546 s n) (core_arithmetic_prop_lem_1546 s n') z := by
  simp only [← Finset.mem_toList] at matrix_linear_eq_lem_3368 comm hn hn' ⊢
  unfold core_arithmetic_prop_lem_1546
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s.toList) →
      (∀ i ∈ s.toList, ConvexMeasureNs1122 (n i) (n' i) ((l.map n).foldr (· ⊞₂ ·) 0) ∧
        ConvexMeasureNs1122 (n i) (n' i) ((l.map n').foldr (· ⊞₂ ·) 0)) ∧
      (l.map n).foldr (· ⊞₂ ·) 0 ⊞₂ (l.map n').foldr (· ⊞₂ ·) 0 = 0 ∧ ConvexMeasureConeNs14 ((l.map n).foldr (· ⊞₂ ·) 0) ∧
      ConvexMeasureConeNs14 ((l.map n').foldr (· ⊞₂ ·) 0) ∧ ∀ z, (∀ i ∈ s.toList, ConvexMeasureNs1122 (n i) (n' i) z) →
        ConvexMeasureNs1122 ((l.map n).foldr (· ⊞₂ ·) 0) ((l.map n').foldr (· ⊞₂ ·) 0) z from (this _ fun _ hi => hi).2
  intro l hl
  induction l with
  | nil => exact ⟨fun _ _ => ⟨convex_measure_eq_zero_lem_1000 _ _, convex_measure_eq_zero_lem_1000 _ _⟩, convex_measure_eq_lem_2852 _, fun q _ => (convex_measure_eq_zero_lem_578 q).le,
      fun q _ => (convex_measure_eq_zero_lem_578 q).le, fun z _ => by simp [ConvexMeasureNs1122]⟩
  | cons a l ih =>
    obtain ⟨abs_le_lem_984, matrix_linear_eq_zero_lem_88, coreArithmeticDef_824, val_fld_2454, polynomial_rings_prop_lem_2038⟩ := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    have ha := hl a List.mem_cons_self
    obtain ⟨sum, both⟩ := convex_measure_eq_zero_lem_826 (matrix_linear_eq_lem_3368 a ha) matrix_linear_eq_zero_lem_88 (abs_le_lem_984 a ha).1 (abs_le_lem_984 a ha).2
    have shift := fun {x : W.M.F} (hx : ConvexMeasureConeNs14 x) (k : ConvexMeasureNs1122 (n a) (n' a) x) =>
      convex_measure_prop_lem_938 (matrix_linear_eq_lem_3368 a ha) (hn a ha) (hn' a ha) hx ((FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 (matrix_linear_eq_lem_3368 a ha) x).2 k) 1
    simp only [one_smul] at shift
    simp only [List.map_cons, List.foldr_cons]
    refine ⟨fun i hi => ⟨ConvexMeasureNs1122.box (matrix_linear_eq_lem_3368 i hi) (comm i hi a ha).1 (abs_le_lem_984 i hi).1,
      ConvexMeasureNs1122.box (matrix_linear_eq_lem_3368 i hi) (comm i hi a ha).2 (abs_le_lem_984 i hi).2⟩, ?_⟩
    rw [convex_measure_eq_lem_5090 (n a), convex_measure_eq_lem_5090 (n' a)]
    exact ⟨sum, (shift coreArithmeticDef_824 (abs_le_lem_984 a ha).1).1, (shift val_fld_2454 (abs_le_lem_984 a ha).2).2, fun z hz => both z (hz a ha) (polynomial_rings_prop_lem_2038 z hz)⟩

variable {Γ Δ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ}
omit [W.IsDense] in
theorem combinatorics_graph_eq_lem_170 : ConvexMeasureConeNs14 (0 : W.M.F) := fun q _ => (convex_measure_eq_zero_lem_578 q).le
theorem combinatorics_graph_eq_lem_4000 (h : Indep Z Z') {x y u : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z' y) (hu : ConvexMeasureConeNs2 Z' u) :
    tensorLiouvilleDef_126 (x ⊞₂ y) u = tensorLiouvilleDef_126 y u := by
  simpa using (convex_measure_eq_lem_7626 h hN combinatorics_graph_eq_lem_170 (by simpa using hN) hx (closed_abs_eq_lem_2 Z).1.zero hy hu).2.1
theorem convex_measure_eq_lem_2958 (h : Indep Z Z') {x y y' : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z' y) (hy' : ConvexMeasureConeNs2 Z' y')
    (a b : ℝ≥0) : tensorLiouvilleDef_126 (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * norm_integral_eq_of_measurable_lem x ^ 2 + tensorLiouvilleDef_126 y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := (convex_measure_eq_lem_7626 h (hN.smul a) (hN.smul b) (convex_measure_mem_lem_142 a b x ▸ hN.smul _) ((closed_abs_eq_lem_2 Z).1.smul a _ hx)
    ((closed_abs_eq_lem_2 Z).1.smul b _ hx) hy hy').2
  rwa [convex_measure_le_lem_1476, convex_measure_eq_zero_lem_266, convex_measure_mem_lem_142] at this
theorem convex_measure_prop_lem_824 (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : ConvexMeasureConeNs14 F) (hF : ConvexMeasureConeNs2 Z F) (h_step_hyp_60028 : ConvexMeasureConeNs2 Z' Ξ) (hx : ConvexMeasureConeNs2 Z' x)
    (hy : ConvexMeasureConeNs2 Z' y) (c : ℝ≥0) (hn : MatrixLinearExpansionNs Ξ x y) : MatrixLinearExpansionNs (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have cone := (closed_abs_eq_lem_2 (X := W.M.F) Z').1
  have split : ∀ (t : ℝ≥0) {z : W.M.F}, ConvexMeasureConeNs2 Z' z →
      (F ⊞₂ z) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (z ⊞₂ t • Ξ) := fun t z hz => by
    rw [convex_measure_eq_lem_5054, ← mul_smul, ← (convex_measure_eq_lem_2958 h hN hF hz (cone.smul t _ h_step_hyp_60028) 1 (t * c)).2, one_smul]
  rw [MatrixLinearExpansionNs, convexMeasureDef_746, ← hn, convexMeasureDef_746]
  refine congrArg iInf (funext fun t => ?_)
  rw [split t hx, split t hy]
  exact (convex_measure_eq_lem_3186 h (hN.smul _) ((closed_abs_eq_lem_2 Z).1.smul _ _ hF) (cone.box _ hx _ (cone.smul t _ h_step_hyp_60028))
    (cone.box _ hy _ (cone.smul t _ h_step_hyp_60028))).1

end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs
