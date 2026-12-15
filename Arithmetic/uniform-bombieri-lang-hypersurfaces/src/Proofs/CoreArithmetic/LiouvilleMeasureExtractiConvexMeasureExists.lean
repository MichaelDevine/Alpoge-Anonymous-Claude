module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106
import Proofs.CoreArithmetic.TensorLiouvilleNs136AbsSumLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open TensorLiouvilleNs136
variable {F : Flat} {I : Finset matrixDef_658} {E : Finset ℝ}

private theorem TensorLiouvilleAuxNs.convex_measure_exists_of_card_sum_lem (Φ : TensorLiouvilleAuxNs F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs (Local2 I E)) : ∃ sh w, MatrixStruct68 s.v sh w ∧ IsSumLePred8 Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : Φ.q (s.convexMeasureDef_232 β) = 0 :=
      tendsto_nhds_unique (Φ.tendsto_eq_lem_118 (tensor_liouville_prop_lem_158 hs β)) (by simp only [tensor_liouville_eq_zero_lem_28, tendsto_const_nhds])
    have hs0 : Φ.q s = 0 := h0 s.β
    exact ⟨0, 0, ⟨by simp, by simp, by simp, by simp⟩, fun β => by simp [h0, hs0]⟩
  have h : ∀ᶠ p in tensorLiouvilleDef_106, ∃ x : ℕ × (CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      CoreArithmeticNs54 (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ TensorLiouvilleNs72 s.v x.2.1 x.2.2 := by
    filter_upwards [tendsto_le_lem_60 (tendsto_eventually_lem_2 (I := I))] with p ⟨hL, hj⟩
    obtain ⟨n, τ, ht, -⟩ := log_exists_lem_48 (Φ.Φ p) hs hj (L := p.1) (by linarith) 0
    obtain ⟨π, hπ⟩ := tensor_liouville_exists_lem_12 ht.ne
    exact ⟨(n, τ, π), ht, hπ⟩
  obtain ⟨x, hx⟩ := h.choice
  obtain ⟨w, hw, h_coeff_eq_hyp_48, -⟩ := log_prime_le_of_coprime_lem F hs Φ.Φ Φ.le Φ.q (fun β => Φ.tendsto_eq_lem_118 (tensor_liouville_prop_lem_158 hs β)) hx
  exact ⟨_, w, hw, h_coeff_eq_hyp_48⟩

private theorem convex_measure_prop_lem_1378 {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : ConvexMeasureNs406 matrixDef_658 → Prop}
    {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (hs : s.CoreArithmeticModelNs Q) (hs' : s'.CoreArithmeticModelNs Q) : (s.core_arithmetic_prop_lem_8 s').CoreArithmeticModelNs Q := by
  refine ⟨by rintro (i | i); exacts [hs.1 i, hs'.1 i], ?_⟩
  rintro (r | r)
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩

private theorem card_sum_eq_lem_52 {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} {sh w} (h : MatrixStruct68 (s.core_arithmetic_prop_lem_8 s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 (r : ρ') (i : κ) : w (.inr r) (.inl i) = 0 := h.supp _ _ rfl
  have h2 (r : ρ) (i : κ') : w (.inl r) (.inr i) = 0 := h.supp _ _ rfl
  have h3 (r : ρ) : ∑ i, w (.inl r) (.inl i) = 1 := by simpa [h2] using h.row (.inl r)
  simp only [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  simp [h3]

private theorem TensorLiouvilleAuxNs.card_le_lem_106 (Φ : TensorLiouvilleAuxNs F I E) {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (c : ℝ)
    (hs : s.CoreArithmeticModelNs (Local2 I E)) (hs' : s'.CoreArithmeticModelNs (Local2 I E)) :
    Φ.q (s.core_arithmetic_prop_lem_8 s') + Fintype.card ρ * c ≤ Φ.q ((s.convexMeasureDef_232 fun i => s.β i + c).core_arithmetic_prop_lem_8 s') := by
  obtain ⟨sh, w, hw, h_coeff_eq_hyp_48⟩ := Φ.convex_measure_exists_of_card_sum_lem (convex_measure_prop_lem_1378 hs hs')
  refine le_of_eq_of_le ?_ (h_coeff_eq_hyp_48 (Sum.elim (fun i => s.β i + c) s'.β))
  simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, ← sum_mul, card_sum_eq_lem_52 hw]

theorem TensorLiouvilleAuxNs.core_arithmetic_eq_lem_4006 (Φ : TensorLiouvilleAuxNs F I E) : IsCardEqPred6 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' c hs hs'
  refine le_antisymm ?_ (Φ.card_le_lem_106 c hs hs')
  have h := Φ.card_le_lem_106 (-c) (tensor_liouville_prop_lem_158 hs fun i => s.β i + c) hs'
  have e : ((s.convexMeasureDef_232 fun i => s.β i + c).convexMeasureDef_232 fun i => (s.convexMeasureDef_232 fun i => s.β i + c).β i + -c) = s := by
    simp [WittSubspaceNs1120.convexMeasureDef_232]
  rw [e] at h
  linarith

theorem TensorLiouvilleAuxNs.core_arithmetic_eq_lem_5852 (Φ : TensorLiouvilleAuxNs F I E) (Z : TensorLiouvilleNs128 F) : TensorLiouvilleStruct4 I E Φ.q (convexMeasureDef_412 Z.F) := by
  intro ρ κ _ _ _ s hs
  refine le_of_tendsto_of_tendsto (Φ.tendsto_eq_lem_118 hs) ((Z.link s I E hs).mono_left tendsto_le_lem_60) ?_
  filter_upwards [tendsto_le_lem_60 (tendsto_eventually_lem_2 (I := I))] with p hp
  exact tensor_liouville_le_lem_228 hs hp.2 _ (Φ.le p)

variable (C : MinimalFlatLiouvilleBundle) {ℓ : ℕ} (hℓ : ℓ.Prime)

def IsCoreArithmeticLtPred42 (E : Finset ℝ) (p : ℕ × ℕ) : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E) :=
  if h : 0 < Flat.PolynomialRingsNs1990 (absDef_260 E p.2 p.1) then C.primeDef_236 hℓ _ h else coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E p.2 p.1)

theorem core_arithmetic_eq_lem_13436 (p : ℕ × ℕ) : (IsCoreArithmeticLtPred42 C hℓ E p).G = Flat.PolynomialRingsNs1990 (absDef_260 E p.2 p.1) := by
  unfold IsCoreArithmeticLtPred42; split_ifs
  · rfl
  · exact C.F.convex_measure_eq_lem_3028 _

theorem core_arithmetic_eq_lem_16670 (p : ℕ × ℕ) (S : Finset (CombinatoricsGraphStruct42 E)) :
    (IsCoreArithmeticLtPred42 C hℓ E p).g S = C.F.g fun v : S => absDef_260 E p.2 p.1 v := by
  unfold IsCoreArithmeticLtPred42; split_ifs <;> rfl

theorem core_arithmetic_le_lem_882 (p : ℕ × ℕ) {X : CombinatoricsGraphStruct42 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) (hT : Integral T)
    (h0 : T ≠ 0) : (IsCoreArithmeticLtPred42 C hℓ E p).val T ≤ C.F.val (core_arithmetic_eq_lem_4396 T (absDef_260 E p.2 p.1)) := by
  unfold IsCoreArithmeticLtPred42; split_ifs with h
  · exact witt_subspace_le_lem_1074 hℓ (C.F.convex_measure_eq_lem_3028 _).le h (core_arithmetic_prop_of_prime_lem_8 C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem core_arithmetic_le_lem_828 (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) : 0 < Flat.PolynomialRingsNs1990 (absDef_260 E j L) := by
  have h1 : F.g ![(0 : EuclideanPlaneR2), !₂[0, L]] ≤ F.g (absDef_260 E j L) := F.tensor_liouville_le_lem_202 <| by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, rfl⟩, ⟨.inl true, rfl⟩]
  have h2 : 0 < dist (0 : EuclideanPlaneR2) !₂[0, L] := dist_pos.2 fun h => hL.ne (by simpa using congrArg (· 1) h)
  exact (F.prop_fld_1792 _ _ ▸ h2).trans_le (h1.trans_eq (F.convex_measure_eq_lem_3028 _))

private theorem core_arithmetic_eq_lem_25724 (p : ℕ × ℕ) (hp : 0 < p.1) {X : CombinatoricsGraphStruct42 E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) : (IsCoreArithmeticLtPred42 C hℓ E p).val T =
      IsAbsExistsPred324 C.F.toLogPlacedTensorCost ℓ (Flat.PolynomialRingsNs1990 (absDef_260 E p.2 p.1)) T (absDef_260 E p.2 p.1) := by
  rw [IsCoreArithmeticLtPred42, dite_eq_left (core_arithmetic_le_lem_828 C.F p.2 (Nat.cast_pos.2 hp))]
  rfl

theorem core_arithmetic_eq_lem_15820 (p : ℕ × ℕ) (hp : 0 < p.1) {X : CombinatoricsGraphStruct42 E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (IsCoreArithmeticLtPred42 C hℓ E p).val ((ℓ : ℚ) • T) = (IsCoreArithmeticLtPred42 C hℓ E p).val T - 1 := by
  have h := core_arithmetic_le_lem_828 (E := E) C.F p.2 (L := p.1) (Nat.cast_pos.2 hp)
  rw [core_arithmetic_eq_lem_25724 C hℓ p hp, core_arithmetic_eq_lem_25724 C hℓ p hp]
  exact witt_subspace_ne_zero_lem_110 hℓ (C.F.convex_measure_eq_lem_3028 _).le h (core_arithmetic_prop_of_prime_lem_8 C hℓ _ le_rfl h) h0

private theorem sum_mem_of_prime_lem_50 (Z : TensorLiouvilleNs128 C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Nonempty ρ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs (Local2 I E)) {P : Finset ℕ} (hP : ∀ ℓ ∈ P, ℓ.Prime)
    (ψ : ℕ → ℕ × ℕ → CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = IsCoreArithmeticLtPred42 C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in core_arithmetic_prop_lem_2590, ∃ x : ℕ × (CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      (CoreArithmeticNs54 (coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧ TensorLiouvilleNs72 s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (combinatoricsGraphDef_650 (coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E p.2 p.1)) s I p.2 p.1 -
          combinatoricsGraphDef_650 (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (matrixDef_120 s.v (sumDef_184 x.2.2 x.1) - IsMatrixSumLePred (sumDef_184 x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := prime_exists_lem_44 C hs (1 - convexMeasureDef_412 Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [tendsto_eventually_lem_2 (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))]
    with p ⟨hL, hj⟩ polynomial_rings_le_of_mvpoly_poly_lem_152
  obtain ⟨n, τ, π, ht, hπ, h⟩ := hK p.2 p.1 hj hL (by linarith)
  refine ⟨(n, τ, π), ⟨ht, hπ⟩, h P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  rw [hψ ℓ hℓ, core_arithmetic_eq_lem_25724 C _ p (Nat.cast_pos.1 (zero_lt_two.trans_le hL))]

theorem abs_eventually_lem_58 (Z : TensorLiouvilleNs128 C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 matrixDef_658 ρ κ)
    (hs : s.CoreArithmeticModelNs (Local2 I E)) : ∃ K : ℝ, ∀ᶠ p in core_arithmetic_prop_lem_2590, |combinatoricsGraphDef_650 (IsCoreArithmeticLtPred42 C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, by simp [tensor_liouville_eq_zero_lem_28]⟩
  obtain ⟨K, hK⟩ := sum_mem_of_prime_lem_50 C Z hs (P := {ℓ}) (by simpa using hℓ) (fun _ => IsCoreArithmeticLtPred42 C hℓ E)
    fun val_fld_2370 h => by obtain rfl := mem_singleton.1 h; rfl
  have diff_on_diff_exists_lem_8 : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  set B : ℝ := Fintype.card ρ * ∑ r, ∑ i, (abs (Real.log |(s.v r i : ℝ)|) + 1) + |K|
  refine ⟨|convexMeasureDef_412 Z.F s| + 1 + |B / Real.log ℓ|, ?_⟩
  filter_upwards [hK, tendsto_eventually_lem_2 (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _)),
    (Z.link s I E hs).eventually (gt_mem_nhds (lt_add_one _))] with p ⟨x, ⟨ht, hπ⟩, h⟩ ⟨hL, hj⟩ polynomial_rings_le_of_mvpoly_poly_lem_152 mvpoly_poly_ideal_exists_lem_42
  have h1 := tensor_liouville_le_lem_228 (ψ := coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E p.2 p.1)) hs hj p.1 (core_arithmetic_le_lem_882 C hℓ p)
  have h2 := mul_le_mul_of_nonneg_left (hπ.tensor_liouville_prop_lem_218 ht.pos ht.ne).sum_le_lem_1490 (Nat.cast_nonneg (Fintype.card ρ))
  have h3 : K / p.1 ≤ |K| :=
    (div_le_div_of_nonneg_right (le_abs_self K) (by linarith)).trans (div_le_self (abs_nonneg K) (by linarith))
  rw [sum_singleton] at h
  have h4 := (le_div_iff₀' diff_on_diff_exists_lem_8).2 (h.trans (add_le_add h2 h3))
  rw [abs_le]
  constructor <;>
    linarith [le_abs_self (B / Real.log ℓ), abs_nonneg (B / Real.log ℓ), le_abs_self (convexMeasureDef_412 Z.F s),
      neg_abs_le (convexMeasureDef_412 Z.F s)]

def coreArithmeticDef_2292 (Z : TensorLiouvilleNs128 C.F) (I : Finset matrixDef_658) (E : Finset ℝ) : TensorLiouvilleAuxNs C.F I E where
  Φ := IsCoreArithmeticLtPred42 C hℓ E
  sum_eq_lem_1440 p _ := core_arithmetic_eq_lem_13436 C hℓ p
  combinatorics_graph_le_lem_808 := core_arithmetic_eq_lem_16670 C hℓ
  le := core_arithmetic_le_lem_882 C hℓ
  bdd := abs_eventually_lem_58 C hℓ Z

open Classical in
def primeDef_42 (Z : TensorLiouvilleNs128 C.F) (I : Finset matrixDef_658) (E : Finset ℝ) (ℓ : ℕ) : MatrixStruct66 matrixDef_658 :=
  if h : ℓ.Prime then (coreArithmeticDef_2292 C h Z I E).q else fun _ => 0

theorem prime_mem_lem_26 (Z : TensorLiouvilleNs128 C.F) : @primeDef_42 C Z I E ℓ = @TensorLiouvilleAuxNs.q _ _ _ (coreArithmeticDef_2292 C hℓ Z I E) := by
  funext ρ κ s
  simp only [primeDef_42, hℓ, dite_true]

theorem core_arithmetic_prop_of_prime_lem (Z : TensorLiouvilleNs128 C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    LogSumStruct8 I E (convexMeasureDef_412 Z.F) P (primeDef_42 C Z I E) := by
  classical
  intro ρ κ _ _ _ s hs ε hε
  set ψ : ℕ → ℕ × ℕ → CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E) := fun ℓ p =>
    if h : ℓ.Prime then IsCoreArithmeticLtPred42 C h E p else coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E p.2 p.1)
  have hψ (ℓ : ℕ) (h : ℓ ∈ P) : ψ ℓ = IsCoreArithmeticLtPred42 C (hP ℓ h) E := funext fun p => dite_eq_left (hP ℓ h)
  have matrix_eq_zero_lem_168 (β : κ → ℝ) := (Z.link _ I E (tensor_liouville_prop_lem_158 hs β)).mono_left tendsto_le_lem_60
  have hlim : Tendsto (fun p : ℕ × ℕ => ∑ ℓ ∈ P, Real.log ℓ *
      (combinatoricsGraphDef_650 (coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E p.2 p.1)) s I p.2 p.1 - combinatoricsGraphDef_650 (ψ ℓ p) s I p.2 p.1)) tensorLiouvilleDef_106
      (𝓝 (∑ ℓ ∈ P, Real.log ℓ * (convexMeasureDef_412 Z.F s - primeDef_42 C Z I E ℓ s))) := by
    refine tendsto_finsetSum _ fun ℓ h => ((matrix_eq_zero_lem_168 s.β).sub ?_).const_mul _
    rw [hψ ℓ h, prime_mem_lem_26 C (hP ℓ h)]
    exact (coreArithmeticDef_2292 C (hP ℓ h) Z I E).tendsto_eq_lem_118 hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : convexMeasureDef_412 Z.F (s.convexMeasureDef_232 β) = 0 :=
      tendsto_nhds_unique (matrix_eq_zero_lem_168 β) (by simp only [tensor_liouville_eq_zero_lem_28, tendsto_const_nhds])
    have hs0 : convexMeasureDef_412 Z.F s = 0 := h0 s.β
    refine ⟨0, 0, fun β => by simp [h0, hs0], ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    rw [tendsto_nhds_unique hlim (b := 0) (by simp [tensor_liouville_eq_zero_lem_28])]
    simpa [matrixDef_120] using hε.le
  obtain ⟨K, hK⟩ := sum_mem_of_prime_lem_50 C Z hs hP ψ hψ
  obtain ⟨x, hx⟩ := (hK.filter_mono tendsto_le_lem_60).choice
  obtain ⟨w, hw, h_coeff_eq_hyp_48, h_tendsto_hyp_12⟩ := log_prime_le_of_coprime_lem C.F hs (fun p => coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E p.2 p.1))
    (fun _ _ _ _ _ _ => le_rfl) (convexMeasureDef_412 Z.F) matrix_eq_zero_lem_168 (hx.mono fun _ h => h.1)
  refine ⟨_, w, h_coeff_eq_hyp_48, hw, ?_⟩
  have h := le_of_tendsto_of_tendsto hlim (h_tendsto_hyp_12.add (tendsto_eq_lem_248 K)) (hx.mono fun _ h => h.2)
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction
