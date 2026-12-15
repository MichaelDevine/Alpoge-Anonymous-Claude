module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106Part2
import Proofs.CoreArithmetic.TensorLiouvilleNs136AbsSumLePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open TensorLiouvilleNs136
variable {F : Flat} {I : Finset matrixDef_658} {E : Finset ℝ}

private theorem tensor_liouville_eq_zero_of_tendsto_lem {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {l : Filter (ℕ × ℕ)}
    [l.NeBot] {φ : ℕ × ℕ → CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)} {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {a : ℝ}
    (h : Tendsto (fun p => combinatoricsGraphDef_650 (φ p) s I p.2 p.1) l (𝓝 a)) : a = 0 :=
  tendsto_nhds_unique h (by simp only [tensor_liouville_eq_zero_lem_28]; exact tendsto_const_nhds)

private theorem tensor_liouville_prop_lem_74 {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ}
    {J : MatrixStruct66 matrixDef_658} (matrix_eq_zero_lem_168 : ∀ β, J (s.convexMeasureDef_232 β) = J s) : MatrixStruct68 s.v 0 0 ∧ IsSumLePred8 J s 0 :=
  ⟨⟨fun _ _ => le_rfl, fun _ _ _ => rfl, isEmptyElim, fun _ => by simp⟩, fun β => by simp [matrix_eq_zero_lem_168]⟩

private theorem TensorLiouvilleAuxNs.convex_measure_exists_of_card_sum_lem (Φ : TensorLiouvilleAuxNs F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs (Local2 I E)) :
    ∃ sh w, MatrixStruct68 s.v sh w ∧ IsSumLePred8 Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, 0, tensor_liouville_prop_lem_74 fun β =>
      (tensor_liouville_eq_zero_of_tendsto_lem (Φ.tendsto_eq_lem_118 (tensor_liouville_prop_lem_158 hs β))).trans (tensor_liouville_eq_zero_of_tendsto_lem (Φ.tendsto_eq_lem_118 hs)).symm⟩
  have h : ∀ᶠ p in core_arithmetic_prop_lem_2590, ∃ x : ℕ × _ × _,
      CoreArithmeticNs54 (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ TensorLiouvilleNs72 s.v x.2.1 x.2.2 :=
    (tendsto_eventually_lem_2 (I := I)).mono fun p hp => by
      obtain ⟨n, τ, h1, -⟩ := log_exists_lem_48 (Φ.Φ p) hs hp.2 (L := p.1) (by linarith [hp.1]) 0
      obtain ⟨π, h2⟩ := tensor_liouville_exists_lem_12 h1.ne
      exact ⟨(n, τ, π), h1, h2⟩
  obtain ⟨f, hf⟩ := h.choice
  obtain ⟨w, hw, h_coeff_eq_hyp_48, -⟩ := log_prime_le_of_coprime_lem (π := fun p => (f p).2.2) F hs Φ.Φ
    Φ.le Φ.q (fun β => Φ.tendsto_eq_lem_118 (tensor_liouville_prop_lem_158 hs β))
    (hf.filter_mono tendsto_le_lem_60)
  exact ⟨_, w, hw, h_coeff_eq_hyp_48⟩

private theorem convex_measure_prop_lem_1378 {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ']
    {Q : ConvexMeasureNs406 matrixDef_658 → Prop} {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (hs : s.CoreArithmeticModelNs Q)
    (hs' : s'.CoreArithmeticModelNs Q) : (s.core_arithmetic_prop_lem_8 s').CoreArithmeticModelNs Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · cases i <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hs.1 _, hs'.1 _]
  · rcases j with j | j
    · obtain ⟨i, hi⟩ := hs.2 j
      exact ⟨.inl i, fun j' => by cases j' <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 j
      exact ⟨.inr i, fun j' => by cases j' <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩

private theorem card_sum_eq_lem_52 {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} {sh w} (h : MatrixStruct68 (s.core_arithmetic_prop_lem_8 s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ (by simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem])
  have h2 : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ (by simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem])
  simp_rw [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  have h3 := fun j => h.row (.inl j)
  simp only [Fintype.sum_sum_type, h2, sum_const_zero, add_zero] at h3
  simp [h3]

private theorem TensorLiouvilleAuxNs.card_le_lem_106 (Φ : TensorLiouvilleAuxNs F I E) {ρ κ ρ' κ' : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : WittSubspaceNs1120 matrixDef_658 ρ κ}
    {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (c : ℝ) (hs : s.CoreArithmeticModelNs (Local2 I E)) (hs' : s'.CoreArithmeticModelNs (Local2 I E)) :
    Φ.q (s.core_arithmetic_prop_lem_8 s') + Fintype.card ρ * c ≤ Φ.q ((s.convexMeasureDef_232 fun i => s.β i + c).core_arithmetic_prop_lem_8 s') := by
  obtain ⟨sh, w, hw, h_coeff_eq_hyp_48⟩ := Φ.convex_measure_exists_of_card_sum_lem (convex_measure_prop_lem_1378 hs hs')
  have h : ∑ i, sh i * (Sum.elim (fun i => s.β i + c) s'.β i - (s.core_arithmetic_prop_lem_8 s').β i) =
      Fintype.card ρ * c := by
    rw [Fintype.sum_sum_type, ← card_sum_eq_lem_52 hw, sum_mul]
    simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem]
  rw [← h]
  exact h_coeff_eq_hyp_48 _

theorem TensorLiouvilleAuxNs.core_arithmetic_eq_lem_4006 (Φ : TensorLiouvilleAuxNs F I E) : IsCardEqPred6 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ ⟨v, x, β⟩ s' c hs hs'
  have h := Φ.card_le_lem_106 (s := ⟨v, x, fun i => β i + c⟩) (-c) hs hs'
  have := Φ.card_le_lem_106 c hs hs'
  simp only [WittSubspaceNs1120.convexMeasureDef_232, add_neg_cancel_right] at h this ⊢
  linarith

theorem TensorLiouvilleAuxNs.core_arithmetic_eq_lem_5852 (Φ : TensorLiouvilleAuxNs F I E) (Z : TensorLiouvilleNs128 F) : TensorLiouvilleStruct4 I E Φ.q (convexMeasureDef_412 Z.F) := by
  intro ρ κ _ _ _ s hs
  exact le_of_tendsto_of_tendsto (Φ.tendsto_eq_lem_118 hs) ((Z.link s I E hs).mono_left tendsto_le_lem_60)
    (((tendsto_eventually_lem_2 (I := I)).filter_mono tendsto_le_lem_60).mono fun p hp =>
      tensor_liouville_le_lem_228 hs hp.2 _ (Φ.le p))

variable (C : MinimalFlatLiouvilleBundle) {ℓ : ℕ} (hℓ : ℓ.Prime)

def IsCoreArithmeticLtPred42 (E : Finset ℝ) (p : ℕ × ℕ) : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E) :=
  if h : 0 < Flat.PolynomialRingsNs1990 (absDef_260 E p.2 p.1) then C.primeDef_236 hℓ _ h
  else coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E p.2 p.1)

theorem core_arithmetic_eq_lem_13436 (p : ℕ × ℕ) : (IsCoreArithmeticLtPred42 C hℓ E p).G = Flat.PolynomialRingsNs1990 (absDef_260 E p.2 p.1) := by
  unfold IsCoreArithmeticLtPred42
  split_ifs
  · rfl
  · exact C.F.convex_measure_eq_lem_3028 _

theorem core_arithmetic_eq_lem_16670 (p : ℕ × ℕ) (S : Finset (CombinatoricsGraphStruct42 E)) :
    (IsCoreArithmeticLtPred42 C hℓ E p).g S = C.F.g fun v : S => absDef_260 E p.2 p.1 v := by
  unfold IsCoreArithmeticLtPred42
  split_ifs <;> rfl

theorem core_arithmetic_le_lem_882 (p : ℕ × ℕ) {X : CombinatoricsGraphStruct42 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (hT : Integral T) (h0 : T ≠ 0) :
    (IsCoreArithmeticLtPred42 C hℓ E p).val T ≤ C.F.val (core_arithmetic_eq_lem_4396 T (absDef_260 E p.2 p.1)) := by
  unfold IsCoreArithmeticLtPred42
  split_ifs with h
  · exact witt_subspace_le_lem_1074 hℓ (C.F.convex_measure_eq_lem_3028 _).le h (core_arithmetic_prop_of_prime_lem_8 C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem core_arithmetic_le_lem_828 (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) :
    0 < Flat.PolynomialRingsNs1990 (absDef_260 E j L) := by
  rw [← F.convex_measure_eq_lem_3028]
  refine lt_of_lt_of_le ?_
    (F.tensor_liouville_le_lem_202 (y := ![0, !₂[0, L]]) ?_)
  · change 0 < F.toLogPlacedTensorCost.d _ _
    rw [F.prop_fld_1792]
    simp [absDef_260, EuclideanSpace.dist_eq, abs_of_pos hL, hL]
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, by simp [absDef_260]⟩, ⟨.inl true, by simp [absDef_260]⟩]

theorem core_arithmetic_eq_lem_15820 (p : ℕ × ℕ) (hp : 0 < p.1) {X : CombinatoricsGraphStruct42 E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (IsCoreArithmeticLtPred42 C hℓ E p).val ((ℓ : ℚ) • T) = (IsCoreArithmeticLtPred42 C hℓ E p).val T - 1 := by
  have h := core_arithmetic_le_lem_828 (E := E) C.F p.2 (Nat.cast_pos.2 hp)
  rw [IsCoreArithmeticLtPred42, dif_pos h]
  exact witt_subspace_ne_zero_lem_110 hℓ (C.F.convex_measure_eq_lem_3028 _).le h (core_arithmetic_prop_of_prime_lem_8 C hℓ _ le_rfl h) h0

private theorem sum_mem_of_prime_lem_50 (Z : TensorLiouvilleNs128 C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] [Nonempty ρ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs (Local2 I E)) {P : Finset ℕ}
    (hP : ∀ ℓ ∈ P, ℓ.Prime) (ψ : ℕ → ℕ × ℕ → CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E))
    (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = IsCoreArithmeticLtPred42 C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in core_arithmetic_prop_lem_2590, ∃ x : ℕ × _ × _,
      (CoreArithmeticNs54 (coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧
        TensorLiouvilleNs72 s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (combinatoricsGraphDef_650 (coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E p.2 p.1)) s I p.2 p.1 -
          combinatoricsGraphDef_650 (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (matrixDef_120 s.v (sumDef_184 x.2.2 x.1) - IsMatrixSumLePred (sumDef_184 x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := prime_exists_lem_44 C hs (1 - convexMeasureDef_412 Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [tendsto_eventually_lem_2 (I := I),
    (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))] with p hp hlt
  obtain ⟨n, τ, π, h1, h2, h3⟩ := hK p.2 p.1 hp.2 hp.1 ((neg_sub _ _).le.trans hlt.le)
  refine ⟨(n, τ, π), ⟨h1, h2⟩, h3 P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  show (ψ ℓ p).val T = _
  rw [hψ ℓ hℓ, IsCoreArithmeticLtPred42, dif_pos (core_arithmetic_le_lem_828 C.F _ (L := p.1) (by linarith [hp.1]))]
  rfl

theorem abs_eventually_lem_58 (Z : TensorLiouvilleNs128 C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (hs : s.CoreArithmeticModelNs (Local2 I E)) :
    ∃ K : ℝ, ∀ᶠ p in core_arithmetic_prop_lem_2590, |combinatoricsGraphDef_650 (IsCoreArithmeticLtPred42 C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, Eventually.of_forall fun p => by simp [tensor_liouville_eq_zero_lem_28]⟩
  obtain ⟨K, hK⟩ := sum_mem_of_prime_lem_50 C Z hs (P := {ℓ}) (fun _ h => mem_singleton.1 h ▸ hℓ)
    (fun _ => IsCoreArithmeticLtPred42 C hℓ E) fun _ h => by obtain rfl := mem_singleton.1 h; rfl
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ π (a : ℝ), TensorLiouvilleNs58 s.v π →
      Real.log ℓ * a ≤ Fintype.card ρ * (matrixDef_120 s.v π - IsMatrixSumLePred π) + 1 → a ≤ M :=
    ⟨_, fun π a hπ h => (le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))).2
      (h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hπ.sum_le_lem_1490 (Nat.cast_nonneg _)) 1))⟩
  refine ⟨|convexMeasureDef_412 Z.F s| + 1 + |M|, ?_⟩
  filter_upwards [hK, tendsto_eventually_lem_2 (I := I),
    (Tendsto.div_atTop (a := K) tendsto_const_nhds tendsto_le_lem_50).eventually (gt_mem_nhds one_pos),
    (Z.link s I E hs).eventually (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _))]
    with p ⟨x, ⟨h1, h2⟩, h3⟩ hp hK1 ⟨hd, hu⟩
  simp only [sum_singleton] at h3
  have h4 := hM _ _ (h2.tensor_liouville_prop_lem_218 h1.pos h1.ne) (h3.trans (by linarith))
  have := tensor_liouville_le_lem_228 (φ := IsCoreArithmeticLtPred42 C hℓ E p) (ψ := coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E p.2 p.1))
    hs hp.2 p.1 (core_arithmetic_le_lem_882 C hℓ p)
  exact abs_le.2 ⟨by linarith [le_abs_self M, neg_abs_le (convexMeasureDef_412 Z.F s)],
    by linarith [le_abs_self (convexMeasureDef_412 Z.F s), abs_nonneg M]⟩

def coreArithmeticDef_2292 (Z : TensorLiouvilleNs128 C.F) (I : Finset matrixDef_658) (E : Finset ℝ) : TensorLiouvilleAuxNs C.F I E where
  Φ := IsCoreArithmeticLtPred42 C hℓ E
  sum_eq_lem_1440 p _ := core_arithmetic_eq_lem_13436 C hℓ p
  combinatorics_graph_le_lem_808 := core_arithmetic_eq_lem_16670 C hℓ
  le := core_arithmetic_le_lem_882 C hℓ
  bdd := abs_eventually_lem_58 C hℓ Z

open Classical in
def primeDef_42 (Z : TensorLiouvilleNs128 C.F) (I : Finset matrixDef_658) (E : Finset ℝ) (ℓ : ℕ) : MatrixStruct66 matrixDef_658 :=
  if h : ℓ.Prime then (coreArithmeticDef_2292 C h Z I E).q else fun _ => 0

theorem prime_mem_lem_26 (Z : TensorLiouvilleNs128 C.F) :
    @primeDef_42 C Z I E ℓ = @TensorLiouvilleAuxNs.q _ _ _ (coreArithmeticDef_2292 C hℓ Z I E) := by
  delta primeDef_42
  simp [hℓ]

theorem core_arithmetic_prop_of_prime_lem (Z : TensorLiouvilleNs128 C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    LogSumStruct8 I E (convexMeasureDef_412 Z.F) P (primeDef_42 C Z I E) := by
  intro ρ κ _ _ _ s hs ε hε
  beta_reduce
  let ψ := fun ℓ => if h : Nat.Prime ℓ then IsCoreArithmeticLtPred42 C h E else IsCoreArithmeticLtPred42 C Nat.prime_two E
  have hq : ∀ ℓ ∈ P, Tendsto (fun p => combinatoricsGraphDef_650 (ψ ℓ p) s I p.2 p.1) tensorLiouvilleDef_106
      (𝓝 (primeDef_42 C Z I E ℓ s)) := fun ℓ h => by
    rw [prime_mem_lem_26 C (hP ℓ h)]
    simpa [ψ, dif_pos (hP ℓ h), coreArithmeticDef_2292] using (coreArithmeticDef_2292 C (hP ℓ h) Z I E).tendsto_eq_lem_118 hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 := tensor_liouville_eq_zero_of_tendsto_lem (Z.link s I E hs)
    obtain ⟨h1, h2⟩ := tensor_liouville_prop_lem_74 (s := s) (J := convexMeasureDef_412 Z.F) fun β =>
      (tensor_liouville_eq_zero_of_tendsto_lem (Z.link _ I E (tensor_liouville_prop_lem_158 hs β))).trans h0.symm
    refine ⟨0, 0, h2, h1, ?_⟩
    refine (sum_eq_zero fun ℓ h => ?_).trans_le (by simp [matrixDef_120, hε.le])
    simp [tensor_liouville_eq_zero_of_tendsto_lem (hq ℓ h), h0]
  obtain ⟨K, hK⟩ := sum_mem_of_prime_lem_50 C Z hs hP ψ fun ℓ h => dif_pos (hP ℓ h)
  obtain ⟨f, hf⟩ := hK.choice
  obtain ⟨w, hw, h_coeff_eq_hyp_48, hc⟩ := log_prime_le_of_coprime_lem (π := fun p => (f p).2.2) C.F hs
    (fun p => coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E p.2 p.1)) (fun _ _ _ _ _ _ => le_rfl) (convexMeasureDef_412 Z.F)
    (fun β => (Z.link _ I E (tensor_liouville_prop_lem_158 hs β)).mono_left tendsto_le_lem_60)
    ((hf.filter_mono tendsto_le_lem_60).mono fun _ h => h.1)
  refine ⟨_, w, h_coeff_eq_hyp_48, hw, ?_⟩
  have := le_of_tendsto_of_tendsto (tendsto_finsetSum P fun ℓ h =>
    (((Z.link s I E hs).mono_left tendsto_le_lem_60).sub (hq ℓ h)).const_mul (Real.log ℓ))
    (hc.add (tendsto_eq_lem_248 K)) ((hf.filter_mono tendsto_le_lem_60).mono fun _ h => h.2)
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction
