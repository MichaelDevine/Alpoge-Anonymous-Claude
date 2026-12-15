module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106
public import Proofs.TensorLiouville.TensorLiouvilleNs136TensorLiouvilleNs58

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs136
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset matrixDef_658} {E : Finset ℝ}

theorem tendsto_eventually_lem_2 : ∀ᶠ p in core_arithmetic_prop_lem_2590, (2 : ℝ) ≤ p.1 ∧ #I ≤ p.2 := by
  rw [core_arithmetic_prop_lem_2590, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with L hL
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  exact ⟨by exact_mod_cast hL, hj⟩

theorem tendsto_le_lem_50 : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) core_arithmetic_prop_lem_2590 atTop := by
  refine tendsto_atTop.2 fun a => ?_
  rw [core_arithmetic_prop_lem_2590, eventually_curry_iff]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with L hL
  exact Eventually.of_forall fun _ => hL

theorem tendsto_le_lem_60 : (tensorLiouvilleDef_106 : Filter (ℕ × ℕ)) ≤ core_arithmetic_prop_lem_2590 := Ultrafilter.of_le _

theorem tendsto_eq_lem_248 (K : ℝ) : Tendsto (fun p : ℕ × ℕ => K / (p.1 : ℝ)) tensorLiouvilleDef_106 (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_le_lem_50.mono_left tendsto_le_lem_60)

omit [Fintype ρ] [Fintype κ] in
theorem tensor_liouville_prop_lem_158 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {Q : ConvexMeasureNs406 matrixDef_658 → Prop} (hs : s.CoreArithmeticModelNs Q) (β : κ → ℝ) :
    (s.convexMeasureDef_232 β).CoreArithmeticModelNs Q := hs

theorem tensor_liouville_prop_lem_162 {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) (τ : ∀ v, Λ v → ℕ) :
    Integral (poly_tot_deg_mem_of_mvpoly_lem c T n τ) := by
  intro z
  unfold poly_tot_deg_mem_of_mvpoly_lem
  split_ifs
  · exact hT.tensorPower n z
  · exact ⟨0, by simp⟩

omit [DecidableEq ρ] in
theorem tensor_liouville_eq_zero_lem_28 [IsEmpty ρ] (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (j : ℕ) (L : ℝ) :
    combinatoricsGraphDef_650 φ s I j L = 0 := by simp [combinatoricsGraphDef_650]

theorem tensor_liouville_le_lem_228 {φ ψ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)} {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {Q : ConvexMeasureNs406 matrixDef_658 → Prop} (hs : s.CoreArithmeticModelNs Q) {j : ℕ}
    (hj : #I ≤ j) (L : ℝ) (h : ∀ {X : CombinatoricsGraphStruct42 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : combinatoricsGraphDef_650 φ s I j L ≤ combinatoricsGraphDef_650 ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [tensor_liouville_eq_zero_lem_28]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (Nat.cast_nonneg _)
  exact φ.core_arithmetic_le_lem_682 ψ (tensor_liouville_ne_zero_lem_6 hs hj) _ fun n τ hτ =>
    h _ (tensor_liouville_prop_lem_162 _ (sum_ne_zero_lem_26 s j) n τ) hτ

omit [DecidableEq ρ] in
theorem tensor_liouville_prop_lem_202 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (j : ℕ) (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) :
    IsSumEqPred24 (Λ := fun _ => κ ⊕ ρ) (absDef_160 s I E j) τ =
      ∑ i, coreArithmeticDef_958 τ i * s.β i - ∑ i, coreArithmeticDef_958 τ i * integralDef_22 (s.x i) I j := by
  simp [IsSumEqPred24, Fintype.sum_sum_type, absDef_160, ← sum_sub_distrib, mul_sub, mul_comm]

def tensorLiouvilleDef_138 (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) : ℝ :=
  (φ.val (coreArithmeticDef_476 s I E j n τ) - ∑ i, coreArithmeticDef_958 τ i * integralDef_22 (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + MatrixLinearNs596 I j)

theorem card_sum_le_lem_98 (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) {j n : ℕ} (L : ℝ) {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ} (hn : 0 < n)
    (h : coreArithmeticDef_476 s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (tensorLiouvilleDef_138 φ s I j L n τ + ∑ i, coreArithmeticDef_958 τ i / n * β i) ≤ combinatoricsGraphDef_650 φ (s.convexMeasureDef_232 β) I j L := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := φ.core_arithmetic_le_lem_1916 (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (absDef_160 (s.convexMeasureDef_232 β) I E j) (absDef_114 s I E j) n τ h
  rw [tensor_liouville_prop_lem_202, ← abs_ne_zero_lem_218, ← div_le_iff₀' hn'] at h1
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [tensorLiouvilleDef_138, div_mul_eq_mul_div, ← sum_div]
  change (_ + (∑ i, coreArithmeticDef_958 τ i * β i - ∑ i, coreArithmeticDef_958 τ i * integralDef_22 (s.x i) I j)) / _ ≤
    φ.IsAbsExistsPred88 (absDef_114 (s.convexMeasureDef_232 β) I E j) _ at h1
  rw [add_div, sub_div] at h1
  rw [sub_div]
  linarith

theorem tendsto_log_le_lem_16 (C : ℝ) {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, 0 < n ∧ C * Real.log (n + 1) ≤ η * n := by
  have h1 : Tendsto (fun n : ℕ => C * (Real.log ((n : ℝ) + 1) / n)) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C ?_
    have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) ^ 1 / (1 * ((n : ℝ) + 1) + -1)) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using h2
  obtain ⟨n, hn, core_arithmetic_le_lem_1142⟩ := ((h1.eventually (gt_mem_nhds (by simpa using hη))).and (eventually_gt_atTop 0)).exists
  refine ⟨n, core_arithmetic_le_lem_1142, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast core_arithmetic_le_lem_1142)] at hn
  exact hn.le

structure CoreArithmeticNs54 (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : coreArithmeticDef_476 s I E j n τ ≠ 0
  top : combinatoricsGraphDef_650 φ s I j L ≤ Fintype.card ρ * (tensorLiouvilleDef_138 φ s I j L n τ + ∑ i, coreArithmeticDef_958 τ i / n * s.β i + 1 / L)

theorem log_exists_lem_48 [Nonempty ρ] (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {Q : ConvexMeasureNs406 matrixDef_658 → Prop} (hs : s.CoreArithmeticModelNs Q)
    {j : ℕ} (hj : #I ≤ j) {L : ℝ} (hL : 0 < L) (C : ℝ) :
    ∃ n τ, CoreArithmeticNs54 φ s I j L n τ ∧ C * Real.log (n + 1) ≤ n / L := by
  classical
  set G := φ.G * ∑ _v : CombinatoricsGraphStruct42 E, (Fintype.card (κ ⊕ ρ) : ℝ)
  obtain ⟨n, hn, diff_on_diff_exists_lem_8⟩ := tendsto_log_le_lem_16 (max C G) (one_div_pos.2 hL)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  obtain ⟨τ, hτ, htop⟩ := φ.matrix_linear_exists_lem_8 (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (absDef_160 s I E j) (tensor_liouville_ne_zero_lem_6 hs hj) n
  refine ⟨n, τ, ⟨hn, hτ, mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)⟩, ?_⟩
  · rw [tensor_liouville_prop_lem_202, ← abs_ne_zero_lem_218, ← mul_assoc] at htop
    have h1 := htop.trans (add_le_add_right ((mul_le_mul_of_nonneg_right (le_max_right C G) hl).trans diff_on_diff_exists_lem_8) _)
    rw [← le_div_iff₀' hn', add_div, mul_div_cancel_right₀ _ hn'.ne', add_div, sub_div] at h1
    simp only [tensorLiouvilleDef_138, div_mul_eq_mul_div, ← sum_div, sub_div]
    linarith
  · rw [div_eq_mul_one_div, mul_comm (n : ℝ)]
    exact (mul_le_mul_of_nonneg_right (le_max_left C G) hl).trans diff_on_diff_exists_lem_8

structure TensorLiouvilleNs72 (v : Matrix ρ κ ℤ) (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = coreArithmeticDef_404 τ r
  col : ∀ i, ∑ r, π r i = coreArithmeticDef_958 τ i

theorem tensor_liouville_exists_lem_12 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {j n : ℕ} {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ} (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    ∃ π, TensorLiouvilleNs72 s.v τ π := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  simp only [poly_tot_deg_mem_of_mvpoly_lem, Pi.zero_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
  obtain ⟨hτ, hz⟩ := hz
  have hm (m : Fin n) : ∃ r i ω, (fun v => z v m) = absDef_214 s I E j r i ω ∧ s.v r i ≠ 0 := by
    obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero (prod_ne_zero_iff.1 hz m (mem_univ m))
    obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
    exact ⟨r, i, ω, by simpa using h3⟩
  choose r i ω h_step_hyp_29726 core_arithmetic_eq_lem_15176 using hm
  have hr (m : Fin n) : (z (.inl true) m).1 = .inr (r m) := congrArg Prod.fst (congrFun (h_step_hyp_29726 m) _)
  have hi (m : Fin n) : (z (.inl false) m).1 = .inl (i m) := congrArg Prod.fst (congrFun (h_step_hyp_29726 m) _)
  refine ⟨fun a c => #{m | r m = a ∧ i m = c}, fun a c h0 => ?_, fun a => ?_, fun c => ?_⟩
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun m _ hm => core_arithmetic_eq_lem_15176 m ?_)
    rw [hm.1, hm.2, h0]
  · rw [coreArithmeticDef_404, ← hτ, card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun c _ => congrArg card (by ext m; simp [hr])
  · rw [coreArithmeticDef_958, ← hτ, card_eq_sum_card_fiberwise (f := r) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun a _ => congrArg card (by ext m; simp [hi, and_comm])

def sumDef_184 (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i => π r i / n

section sumDef_184
variable {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {j n : ℕ} {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem TensorLiouvilleNs72.sum_eq_lem_1620 (h : TensorLiouvilleNs72 s.v τ π) (r : ρ) : ∑ i, sumDef_184 π n r i = coreArithmeticDef_404 τ r / n := by
  simp only [sumDef_184, ← sum_div, ← h.row, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem TensorLiouvilleNs72.sum_eq_lem_2312 (h : TensorLiouvilleNs72 s.v τ π) (i : κ) : ∑ r, sumDef_184 π n r i = coreArithmeticDef_958 τ i / n := by
  simp only [sumDef_184, ← sum_div, ← h.col, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem TensorLiouvilleNs72.sum_eq_lem_2142 (h : TensorLiouvilleNs72 s.v τ π) :
    IsMatrixSumLePred (sumDef_184 π n) = ∑ r, Real.negMulLog (coreArithmeticDef_404 τ r / n) := by
  simp only [IsMatrixSumLePred, h.sum_eq_lem_1620]

theorem TensorLiouvilleNs72.tensor_liouville_prop_lem_218 (h : TensorLiouvilleNs72 s.v τ π) (hn : 0 < n) (h0 : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    TensorLiouvilleNs58 s.v (sumDef_184 π n) := by
  classical
  refine ⟨fun r i => by unfold sumDef_184; positivity, fun r i core_arithmetic_eq_lem_15176 => by simp [sumDef_184, h.supp r i core_arithmetic_eq_lem_15176], ?_⟩
  simp only [h.sum_eq_lem_1620, ← sum_div]
  rw [← Nat.cast_sum, (sum_eq_lem_2054 h0).2, div_self (by exact_mod_cast hn.ne')]
end sumDef_184

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs136
