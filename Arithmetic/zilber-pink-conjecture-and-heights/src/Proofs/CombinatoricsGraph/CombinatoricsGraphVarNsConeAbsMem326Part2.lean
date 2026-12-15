module

public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs
open CoreArithmeticNs3666 CoreArithmeticNs176
section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} {𝒦 : Set X} {s : Finset σ}
  {u v : σ → X}
theorem abs_mem_lem_326 (h : CoreArithmeticNs488 𝒦) : ConvexMeasureConeNs22 𝒦 := ⟨h.zero, h.smul, h.box⟩
@[simp] theorem convex_measure_eq_zero_lem_830 (u : σ → X) : core_arithmetic_prop_lem_1546 ∅ u = 0 := by simp [core_arithmetic_prop_lem_1546]
theorem convex_measure_eq_lem_5068 (h : ∀ i ∈ s, u i = v i) : core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s v := by
  rw [core_arithmetic_prop_lem_1546, core_arithmetic_prop_lem_1546, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem convex_measure_eq_lem_336 (c : ℝ≥0) (s : Finset σ) (u : σ → X) :
    c • core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s fun i => c • u i := by
  simp only [core_arithmetic_prop_lem_1546]
  induction s.toList with
  | nil => simp
  | cons a l ih => simp [convex_measure_eq_lem_5054, ih]
theorem convex_measure_eq_lem_5384 (h : CoreArithmeticNs488 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦)
    (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := by
  rw [← h.convex_measure_eq_lem_18 (h.box _ hx _ hy) hz hw, h.convex_measure_eq_lem_18 hx hy hz, convex_measure_eq_lem_5090 y z, ← h.convex_measure_eq_lem_18 hx hz hy,
    h.convex_measure_eq_lem_18 (h.box _ hx _ hz) hy hw]
theorem convex_measure_eq_lem_5844 (h : CoreArithmeticNs488 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (core_arithmetic_eq_lem_15176 : ∀ i ∈ s, v i ∈ 𝒦) :
    (core_arithmetic_prop_lem_1546 s fun i => u i ⊞₂ v i) = core_arithmetic_prop_lem_1546 s u ⊞₂ core_arithmetic_prop_lem_1546 s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨matrixLinearDef_96, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    obtain ⟨va, core_arithmetic_eq_lem_9548⟩ := (Finset.forall_mem_insert _ _ _).1 core_arithmetic_eq_lem_15176
    rw [convex_measure_eq_lem_5106 h ha fun i hi => h.box _ (hu i hi) _ (core_arithmetic_eq_lem_15176 i hi), convex_measure_eq_lem_5106 h ha hu,
      convex_measure_eq_lem_5106 h ha core_arithmetic_eq_lem_15176, ih us core_arithmetic_eq_lem_9548, convex_measure_eq_lem_5384 h matrixLinearDef_96 va ((abs_mem_lem_326 h).core_arithmetic_prop_lem_1546 us) ((abs_mem_lem_326 h).core_arithmetic_prop_lem_1546 core_arithmetic_eq_lem_9548)]
theorem card_eq_lem_654 (h : CoreArithmeticNs488 𝒦) {x : X} (hx : x ∈ 𝒦) (s : Finset σ) :
    (core_arithmetic_prop_lem_1546 s fun _ => x) = (s.card : ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [convex_measure_eq_lem_5106 h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ,
      add_comm, ← convex_measure_mem_lem_142, one_smul]
theorem sum_mem_lem_1902 (h : CoreArithmeticNs488 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 s u) = ∑ i ∈ s, tensorLiouvilleDef_126 z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨matrixLinearDef_96, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    rw [convex_measure_eq_lem_5106 h ha hu, h.add _ matrixLinearDef_96 _ ((abs_mem_lem_326 h).core_arithmetic_prop_lem_1546 us) _ hz, ih us, Finset.sum_insert ha]
theorem core_arithmetic_eq_lem_5520 (h : CoreArithmeticNs488 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ}
    (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) : core_arithmetic_prop_lem_1546 (t.map f) u = core_arithmetic_prop_lem_1546 t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    obtain ⟨matrixLinearDef_96, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    rw [Finset.map_insert, convex_measure_eq_lem_5106 h (by simpa using ha), convex_measure_eq_lem_5106 h ha hu, ih us]
    simpa using ⟨matrixLinearDef_96, us⟩
variable {u : ℕ → X} {n : ℕ}
theorem combinatorics_graph_eq_lem_2848 (h : CoreArithmeticNs488 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) u = core_arithmetic_prop_lem_1546 (Finset.range n) u ⊞₂ u n := by
  have hu' : ∀ i ∈ Finset.range (n + 1), u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_range.1 hi)
  rw [Finset.range_add_one] at hu' ⊢
  rw [convex_measure_eq_lem_5106 h Finset.notMem_range_self hu', convex_measure_eq_lem_5090]
theorem combinatorics_graph_eq_lem_1084 (h : CoreArithmeticNs488 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) u = u 0 ⊞₂ core_arithmetic_prop_lem_1546 (Finset.range n) fun i => u (i + 1) := by
  have hu' : ∀ i ∈ Finset.range (n + 1), u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_range.1 hi)
  rw [Finset.range_add_one'] at hu' ⊢
  rw [convex_measure_eq_lem_5106 h (by simp) hu']
  exact congrArg (u 0 ⊞₂ ·) (core_arithmetic_eq_lem_5520 h _ fun i hi => hu (i + 1) (by simp at hi; omega))
theorem combinatorics_graph_eq_lem_3778 (h : CoreArithmeticNs488 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 (Finset.range n) u = core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin n => u i := by
  rw [show Finset.range n = (Finset.univ : Finset (Fin n)).map Fin.valEmbedding by ext; simp]
  exact core_arithmetic_eq_lem_5520 h _ fun i _ => hu i i.isLt
theorem combinatorics_graph_eq_lem_394 (h : CoreArithmeticNs488 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : core_arithmetic_prop_lem_1546 (Finset.range n) u = core_arithmetic_prop_lem_1546 (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ m hjm ih =>
    have hK : ∀ i < m + 1, u i ∈ 𝒦 := fun i hi => (lt_or_ge i j).elim (hu i) fun hji => by
      rw [h0 i hji hi]; exact h.zero
    rw [combinatorics_graph_eq_lem_2848 h hK, h0 m hjm (by omega), convex_measure_eq_lem_2852, ih fun i hi hi' => h0 i hi (by omega)]
theorem abs_eq_zero_lem_236 {n n' : X} (h : n ⊞₂ n' = 0) : ConvexMeasureConeNs22 {z | ConvexMeasureNs1122 n n' z} :=
  ⟨convex_measure_eq_zero_lem_1000 n n', fun c _ hz => hz.smul c, fun _ hx _ hy => hx.box h hy⟩
end Cone
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense]
omit [W.IsDense] in
theorem combinatorics_graph_eq_lem_170 : ConvexMeasureConeNs14 (0 : W.M.F) := fun p _ => (convex_measure_eq_zero_lem_578 p).le
theorem combinatorics_graph_eq_zero_lem_420 {σ : Type} (s : Finset σ) {n n' : σ → W.M.F}
    (matrix_linear_eq_lem_3368 : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, ConvexMeasureNs1122 (n i) (n' i) (n l) ∧ ConvexMeasureNs1122 (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, ConvexMeasureConeNs14 (n i) ∧ IsConvexMeasureExistsPred128 (n i)) (hn' : ∀ i ∈ s, ConvexMeasureConeNs14 (n' i) ∧ IsConvexMeasureExistsPred128 (n' i)) :
    core_arithmetic_prop_lem_1546 s n ⊞₂ core_arithmetic_prop_lem_1546 s n' = 0 ∧ ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s n) ∧ ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s n') ∧
      ∀ z, (∀ i ∈ s, ConvexMeasureNs1122 (n i) (n' i) z) → ConvexMeasureNs1122 (core_arithmetic_prop_lem_1546 s n) (core_arithmetic_prop_lem_1546 s n') z := by
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s) → let x := (l.map n).foldr (· ⊞₂ ·) 0
      let x' := (l.map n').foldr (· ⊞₂ ·) 0
      x ⊞₂ x' = 0 ∧ ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs14 x' ∧ (∀ b ∈ s, ConvexMeasureNs1122 (n b) (n' b) x ∧ ConvexMeasureNs1122 (n b) (n' b) x') ∧
        ∀ z, (∀ i ∈ s, ConvexMeasureNs1122 (n i) (n' i) z) → ConvexMeasureNs1122 x x' z by
    obtain ⟨h1, h2, h3, -, h5⟩ := this s.toList fun i => Finset.mem_toList.1
    exact ⟨h1, h2, h3, h5⟩
  intro l hl
  induction l with
  | nil => exact ⟨convex_measure_eq_lem_2852 0, combinatorics_graph_eq_lem_170, combinatorics_graph_eq_lem_170, fun _ _ => ⟨convex_measure_eq_zero_lem_1000 _ _, convex_measure_eq_zero_lem_1000 _ _⟩,
      fun z _ => by simp [ConvexMeasureNs1122]⟩
  | cons a l ih =>
    obtain ⟨o, hN, hN', hp, hz⟩ := ih fun i hi => hl i (.tail _ hi)
    have ha := hl a (.head _)
    obtain ⟨e, complexAnalyticDef_58⟩ := convex_measure_eq_zero_lem_826 (matrix_linear_eq_lem_3368 a ha) o (hp a ha).1 (hp a ha).2
    have sh := fun {x} (hx : ConvexMeasureConeNs14 x) (k : ConvexMeasureNs1122 (n a) (n' a) x) =>
      convex_measure_prop_lem_938 (matrix_linear_eq_lem_3368 a ha) (hn a ha) (hn' a ha) hx ((FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 (matrix_linear_eq_lem_3368 a ha)).2 k) 1
    simp only [List.map_cons, List.foldr_cons, convex_measure_eq_lem_5090 (n a), convex_measure_eq_lem_5090 (n' a)]
    exact ⟨e, by simpa using (sh hN (hp a ha).1).1, by simpa using (sh hN' (hp a ha).2).2,
      fun b hb => ⟨(hp b hb).1.box (matrix_linear_eq_lem_3368 b hb) (comm b hb a ha).1,
        (hp b hb).2.box (matrix_linear_eq_lem_3368 b hb) (comm b hb a ha).2⟩, fun z hz' => complexAnalyticDef_58 z (hz' a ha) (hz z hz')⟩
variable {Γ Δ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ}
theorem combinatorics_graph_eq_lem_4000 (h : Indep Z Z') {x y u : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z' y)
    (hu : ConvexMeasureConeNs2 Z' u) : tensorLiouvilleDef_126 (x ⊞₂ y) u = tensorLiouvilleDef_126 y u := by
  have := (convex_measure_eq_lem_7626 h hN combinatorics_graph_eq_lem_170 (by rwa [convex_measure_eq_lem_2852]) hx (closed_abs_eq_lem_2 Z).1.zero hy hu).2.1
  rwa [convex_measure_eq_lem_2438, convex_measure_eq_zero_lem_128, zero_add] at this
theorem convex_measure_eq_lem_2958 (h : Indep Z Z') {x y y' : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z' y)
    (hy' : ConvexMeasureConeNs2 Z' y') (a b : ℝ≥0) : tensorLiouvilleDef_126 (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * norm_integral_eq_of_measurable_lem x ^ 2 + tensorLiouvilleDef_126 y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := convex_measure_eq_lem_7626 h (hN.smul a) (hN.smul b) (by rw [convex_measure_mem_lem_142]; exact hN.smul _)
    ((closed_abs_eq_lem_2 Z).1.smul a x hx) ((closed_abs_eq_lem_2 Z).1.smul b x hx) hy hy'
  rw [convex_measure_le_lem_1476, convex_measure_eq_zero_lem_266, convex_measure_mem_lem_142] at this
  exact this.2
theorem convex_measure_prop_lem_824 (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : ConvexMeasureConeNs14 F) (hF : ConvexMeasureConeNs2 Z F) (h_step_hyp_60028 : ConvexMeasureConeNs2 Z' Ξ)
    (hx : ConvexMeasureConeNs2 Z' x) (hy : ConvexMeasureConeNs2 Z' y) (c : ℝ≥0) (hn : MatrixLinearExpansionNs Ξ x y) :
    MatrixLinearExpansionNs (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have ht := fun t : ℝ≥0 => (closed_abs_eq_lem_2 Z').1.smul t Ξ h_step_hyp_60028
  have key : ∀ (t : ℝ≥0) {w}, ConvexMeasureConeNs2 Z' w →
      (F ⊞₂ w) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (w ⊞₂ t • Ξ) := fun t w hw => by
    rw [convex_measure_eq_lem_5054, smul_smul, ← (convex_measure_eq_lem_2958 h hN hF hw (ht t) 1 (t * c)).2, one_smul]
  unfold MatrixLinearExpansionNs convexMeasureDef_746 at hn ⊢
  simp only [key _ hx, key _ hy, (convex_measure_eq_lem_3186 h (hN.smul _) ((closed_abs_eq_lem_2 Z).1.smul _ F hF)
    ((closed_abs_eq_lem_2 Z').1.box _ hx _ (ht _)) ((closed_abs_eq_lem_2 Z').1.box _ hy _ (ht _))).1]
  exact hn
end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs
