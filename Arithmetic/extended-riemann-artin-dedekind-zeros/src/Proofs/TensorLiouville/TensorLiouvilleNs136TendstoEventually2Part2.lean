module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106Part2
public import Proofs.TensorLiouville.TensorLiouvilleNs136TensorLiouvilleNs58Part2
import Proofs.CoreArithmetic.CombinatoricsGraphNs770CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs700ExpAbsLePart2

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

theorem tendsto_le_lem_50 : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) core_arithmetic_prop_lem_2590 atTop :=
  (tendsto_natCast_atTop_atTop.comp tendsto_fst).mono_left curry_le_prod

theorem tendsto_le_lem_60 : (tensorLiouvilleDef_106 : Filter (ℕ × ℕ)) ≤ core_arithmetic_prop_lem_2590 := Ultrafilter.of_le _

theorem tendsto_eq_lem_248 (K : ℝ) :
    Tendsto (fun p : ℕ × ℕ => K / (p.1 : ℝ)) tensorLiouvilleDef_106 (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_le_lem_50.mono_left tendsto_le_lem_60)

omit [Fintype ρ] [Fintype κ] in
theorem tensor_liouville_prop_lem_158 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {Q : ConvexMeasureNs406 matrixDef_658 → Prop} (hs : s.CoreArithmeticModelNs Q) (β : κ → ℝ) :
    (s.convexMeasureDef_232 β).CoreArithmeticModelNs Q := hs

theorem tensor_liouville_prop_lem_162 {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ)
    (τ : ∀ v, Λ v → ℕ) : Integral (poly_tot_deg_mem_of_mvpoly_lem c T n τ) := fun z => by
  choose f hf using fun i => hT fun v => z v i
  unfold poly_tot_deg_mem_of_mvpoly_lem; split_ifs
  exacts [⟨∏ i, f i, by simp [tensorPower, hf]⟩, ⟨0, by simp⟩]

omit [DecidableEq ρ] in
theorem tensor_liouville_eq_zero_lem_28 [IsEmpty ρ] (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (j : ℕ)
    (L : ℝ) : combinatoricsGraphDef_650 φ s I j L = 0 := by
  simp [combinatoricsGraphDef_650]

theorem tensor_liouville_le_lem_228 {φ ψ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)} {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {Q : ConvexMeasureNs406 matrixDef_658 → Prop}
    (hs : s.CoreArithmeticModelNs Q) {j : ℕ} (hj : #I ≤ j) (L : ℝ)
    (h : ∀ {X : CombinatoricsGraphStruct42 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : combinatoricsGraphDef_650 φ s I j L ≤ combinatoricsGraphDef_650 ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [combinatoricsGraphDef_650]
  unfold combinatoricsGraphDef_650
  gcongr
  exact φ.core_arithmetic_le_lem_682 ψ (tensor_liouville_ne_zero_lem_6 hs hj) _ fun n τ hp =>
    h _ (tensor_liouville_prop_lem_162 _ (sum_ne_zero_lem_26 s j) n τ) hp

omit [DecidableEq ρ] in
theorem tensor_liouville_prop_lem_202 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (j : ℕ) (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) :
    IsSumEqPred24 (Λ := fun _ => κ ⊕ ρ) (absDef_160 s I E j) τ =
      ∑ i, coreArithmeticDef_958 τ i * s.β i - ∑ i, coreArithmeticDef_958 τ i * integralDef_22 (s.x i) I j := by
  simp [IsSumEqPred24, absDef_160, Fintype.sum_sum_type, mul_sub, sum_sub_distrib, mul_comm]

def tensorLiouvilleDef_138 (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) : ℝ :=
  (φ.val (coreArithmeticDef_476 s I E j n τ) - ∑ i, coreArithmeticDef_958 τ i * integralDef_22 (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + MatrixLinearNs596 I j)

theorem card_sum_le_lem_98 (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) {j n : ℕ} (L : ℝ)
    {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ} (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (tensorLiouvilleDef_138 φ s I j L n τ + ∑ i, coreArithmeticDef_958 τ i / n * β i) ≤
      combinatoricsGraphDef_650 φ (s.convexMeasureDef_232 β) I j L := by
  replace h : coreArithmeticDef_476 (s.convexMeasureDef_232 β) I E j n τ ≠ 0 := h
  show (Fintype.card ρ : ℝ) * (tensorLiouvilleDef_138 φ (s.convexMeasureDef_232 β) I j L n τ +
    ∑ i, (coreArithmeticDef_958 τ i : ℝ) / n * (s.convexMeasureDef_232 β).β i) ≤ _
  generalize s.convexMeasureDef_232 β = t at h ⊢
  have key := φ.core_arithmetic_le_lem_1916 _ (absDef_160 t I E j) _ n τ h
  rw [tensor_liouville_prop_lem_202] at key
  unfold combinatoricsGraphDef_650 tensorLiouvilleDef_138
  rw [abs_ne_zero_lem_218]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [div_mul_eq_mul_div, ← sum_div]
  rw [sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
    div_le_iff₀' (by exact_mod_cast hn)]
  linarith

structure CoreArithmeticNs54 (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : coreArithmeticDef_476 s I E j n τ ≠ 0
  top : combinatoricsGraphDef_650 φ s I j L ≤
    Fintype.card ρ * (tensorLiouvilleDef_138 φ s I j L n τ + ∑ i, coreArithmeticDef_958 τ i / n * s.β i + 1 / L)

theorem log_exists_lem_48 [Nonempty ρ] (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) {s : WittSubspaceNs1120 matrixDef_658 ρ κ}
    {Q : ConvexMeasureNs406 matrixDef_658 → Prop} (hs : s.CoreArithmeticModelNs Q) {j : ℕ} (hj : #I ≤ j) {L : ℝ} (hL : 0 < L) (C : ℝ) :
    ∃ n τ, CoreArithmeticNs54 φ s I j L n τ ∧ C * Real.log (n + 1) ≤ n / L := by
  classical
  obtain ⟨n, -, hn, -, hl⟩ := CoreArithmeticNs700.log_le_lem_350
    (max C (φ.G * ∑ _v : CombinatoricsGraphStruct42 E, (Fintype.card (κ ⊕ ρ) : ℝ))) (one_div_pos.2 hL) one_pos 0
  obtain ⟨τ, coeff_ne_zero_of_val_lem, ht⟩ := φ.matrix_linear_exists_lem_8 (fun _ a => a.1) (absDef_160 s I E j) (tensor_liouville_ne_zero_lem_6 hs hj) n
  rw [tensor_liouville_prop_lem_202] at ht
  have h_ne_zero_hyp_608 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by simp)
  have hm := hl n le_rfl
  refine ⟨n, τ, ⟨hn, coeff_ne_zero_of_val_lem, ?_⟩, ?_⟩
  · unfold combinatoricsGraphDef_650 tensorLiouvilleDef_138
    rw [abs_ne_zero_lem_218]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [div_mul_eq_mul_div, ← sum_div]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
      ← sub_le_iff_le_add, le_div_iff₀' (by exact_mod_cast hn)]
    linarith [(mul_le_mul_of_nonneg_right (le_max_right _ _) h_ne_zero_hyp_608).trans hm]
  · rw [div_eq_mul_one_div]
    linarith [(mul_le_mul_of_nonneg_right (le_max_left _ _) h_ne_zero_hyp_608).trans hm]

structure TensorLiouvilleNs72 (v : Matrix ρ κ ℤ) (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = coreArithmeticDef_404 τ r
  col : ∀ i, ∑ r, π r i = coreArithmeticDef_958 τ i

theorem tensor_liouville_exists_lem_12 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {j n : ℕ} {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ}
    (h : coreArithmeticDef_476 s I E j n τ ≠ 0) : ∃ π, TensorLiouvilleNs72 s.v τ π := by
  obtain ⟨r, i, -, ho⟩ := CombinatoricsGraphNs770.core_arithmetic_exists_lem_798 h
  exact ⟨CombinatoricsGraphNs770.coreArithmeticDef_2378 r i, fun a c h0 =>
    CombinatoricsGraphNs770.combinatorics_graph_iff_lem_106.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]),
    fun a => (CombinatoricsGraphNs770.sum_eq_lem_98 r i a).trans (congrFun ho.row a),
    fun c => (CombinatoricsGraphNs770.sum_eq_lem_106 r i c).trans (congrFun ho.suppSumDef c)⟩

def sumDef_184 (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i => π r i / n

section sumDef_184
variable {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {j n : ℕ} {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem TensorLiouvilleNs72.sum_eq_lem_1620 (h : TensorLiouvilleNs72 s.v τ π) (r : ρ) :
    ∑ i, sumDef_184 π n r i = coreArithmeticDef_404 τ r / n := by
  simp only [sumDef_184, ← sum_div, ← Nat.cast_sum, h.row]

omit [DecidableEq ρ] in
theorem TensorLiouvilleNs72.sum_eq_lem_2312 (h : TensorLiouvilleNs72 s.v τ π) (i : κ) :
    ∑ r, sumDef_184 π n r i = coreArithmeticDef_958 τ i / n := by
  simp only [sumDef_184, ← sum_div, ← Nat.cast_sum, h.col]

omit [DecidableEq ρ] in
theorem TensorLiouvilleNs72.sum_eq_lem_2142 (h : TensorLiouvilleNs72 s.v τ π) :
    IsMatrixSumLePred (sumDef_184 π n) = ∑ r, Real.negMulLog (coreArithmeticDef_404 τ r / n) := by
  simp only [IsMatrixSumLePred, h.sum_eq_lem_1620]

theorem TensorLiouvilleNs72.tensor_liouville_prop_lem_218 (h : TensorLiouvilleNs72 s.v τ π) (hn : 0 < n)
    (h0 : coreArithmeticDef_476 s I E j n τ ≠ 0) : TensorLiouvilleNs58 s.v (sumDef_184 π n) where
  nonneg r i := by unfold sumDef_184; positivity
  supp r i core_arithmetic_eq_lem_15176 := by simp [sumDef_184, h.supp r i core_arithmetic_eq_lem_15176]
  total := by
    classical
    simp only [h.sum_eq_lem_1620, ← sum_div, ← Nat.cast_sum, (sum_eq_lem_2054 h0).2]
    exact div_self (Nat.cast_pos.2 hn).ne'
end sumDef_184

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs136
