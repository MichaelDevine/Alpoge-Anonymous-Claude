import Proofs.CoreArithmetic.CoreArithmeticNs3364LawsCardStruct94
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart20

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] [Fintype ι] in
private theorem core_arithmetic_le_lem_836 {l : ι} (hτ : τ l ≤ 1) : absDef_128 K τ l ≤ K.Q ^ 13 + 1 := by
  have h : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h)

omit [DecidableEq ι] in
theorem core_arithmetic_le_lem_4324 (hs : CardStruct94 K dep τ) (l : ι) :
    1 ≤ absDef_128 K τ l ∧ absDef_128 K τ l ≤ K.Q ^ 13 + 1 ∧
      τ l * (K.Q : ℝ) ^ 13 + 1 ≤ absDef_128 K τ l ∧ absDef_128 K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, core_arithmetic_le_lem_836 (hs.prop_fld_1948 l), ?_, ?_⟩ <;>
    simp only [absDef_128, Nat.cast_add, Nat.cast_one]
  · linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · linarith [Nat.ceil_lt_add_one hx]

omit [DecidableEq ι] [Fintype ι] in
private theorem core_arithmetic_eq_lem_12606 (β : WittSubspaceNs122 dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    IsConvexMeasureEqZeroPred14 K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  simp only [IsConvexMeasureEqZeroPred14, Sum.inl.injEq, Prod.mk.injEq, true_and]
  exact Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi))

omit [DecidableEq ι] [Fintype ι] in
theorem core_arithmetic_eq_lem_23774 {β β' : WittSubspaceNs122 dep} {i i' : ℕ} (hi : i ≤ K.Q ^ 13 + 1) (hi' : i' ≤ K.Q ^ 13 + 1)
    (he : IsConvexMeasureEqZeroPred14 K dep β i = IsConvexMeasureEqZeroPred14 K dep β' i') : β = β' ∧ i = i' := by
  rcases i with _ | i <;> rcases i' with _ | i'
  · simpa [IsConvexMeasureEqZeroPred14] using he
  · simp [IsConvexMeasureEqZeroPred14] at he
  · simp [IsConvexMeasureEqZeroPred14] at he
  · rw [core_arithmetic_eq_lem_12606 β (by omega), core_arithmetic_eq_lem_12606 β' (by omega)] at he
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at he
    exact ⟨he.1, by rw [he.2]⟩

omit [DecidableEq ι] [Fintype ι] in
theorem core_arithmetic_ne_lem_102 (β β' : WittSubspaceNs122 dep) (i : ℕ) : IsConvexMeasureEqZeroPred14 K dep β i ≠ .inr (β', true) := by
  cases i <;> simp [IsConvexMeasureEqZeroPred14]

omit [DecidableEq ι] [Fintype ι] in
theorem core_arithmetic_le_lem_5084 (x : CoreArithmeticStruct266 K dep) : IsConvexMeasureEqZeroPred14 K dep x.1 ((x.2 : ℕ) + 1) = .inl x :=
  core_arithmetic_eq_lem_12606 x.1 (Nat.le_of_lt_succ x.2.2)

omit [DecidableEq ι] [Fintype ι] in
theorem core_arithmetic_eq_lem_5420 (β : WittSubspaceNs122 dep) {i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    absDef_426 K dep (IsConvexMeasureEqZeroPred14 K dep β i) = K.val_fld_486 + i * K.coreArithmeticDef_2540 := by
  cases i with
  | zero => simp [IsConvexMeasureEqZeroPred14, absDef_426]
  | succ i =>
    rw [core_arithmetic_eq_lem_12606 β (by omega)]
    rfl

omit [DecidableEq ι] in
theorem core_arithmetic_eq_lem_23522 (hs : CardStruct94 K dep τ) (β : WittSubspaceNs122 dep) {i : ℕ}
    (hi : i ≤ absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) (j : Fin n) :
    absAbsDef_18 K dep τ (IsConvexMeasureEqZeroPred14 K dep β i, j) = coreArithmeticDef_1952 (G.WittSubspaceNs122.coreArithmeticDef_96 β) i j := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [core_arithmetic_eq_lem_12606 β (Nat.le_of_succ_le_succ (hi.trans (core_arithmetic_le_lem_836 (hs.prop_fld_1948 _))))]
    exact ite_eq_left hi

omit [DecidableEq ι] [Fintype ι] in
private theorem core_arithmetic_eq_lem_22132 (hτ : ∀ l, τ l ≤ 1) (β : WittSubspaceNs122 dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = (i : ℕ) + 1 ∧
      absAbsDef_20 K dep τ (β, false) = .inl (β, i) := by
  have h := core_arithmetic_le_lem_836 (K := K) (hτ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β))
  exact ⟨⟨_, Nat.lt_of_succ_le h⟩, rfl, core_arithmetic_eq_lem_12606 β (Nat.le_of_succ_le_succ h)⟩

omit [DecidableEq ι] [Fintype ι] in
@[simp] private theorem core_arithmetic_eq_lem_4086 (β : WittSubspaceNs122 dep) :
    absAbsDef_20 K dep τ (β, true) = .inr (β, true) := rfl

omit [DecidableEq ι] in
theorem core_arithmetic_eq_lem_9858 (hs : CardStruct94 K dep τ) (β : WittSubspaceNs122 dep) (j : Fin n) :
    absDef_320 K dep τ (absAbsDef_20 K dep τ (β, false), j) =
      coreArithmeticDef_1952 (G.WittSubspaceNs122.coreArithmeticDef_96 β) (absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) j := by
  obtain ⟨i, hi, hf⟩ := core_arithmetic_eq_lem_22132 (K := K) hs.prop_fld_1948 β
  rw [hf, hi]
  exact ite_eq_left hi.ge

omit [DecidableEq ι] [Fintype ι] in
private theorem core_arithmetic_prop_lem_3854 {o : ℕ} (ho : o < n) (i : ℕ) :
    (coreArithmeticDef_1952 (n := n) o i : Fin n → ℝ≥0) = IsConvexMeasureLtPred16 ⟨o, ho⟩ i := by
  funext j
  unfold coreArithmeticDef_1952 IsConvexMeasureLtPred16
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;>
    simp [h1, h2, Fin.ext_iff, Fin.lt_def]

omit [DecidableEq ι] in
theorem core_arithmetic_prop_lem_220 (hs : CardStruct94 K dep τ) (β : WittSubspaceNs122 dep) (i : ℕ) :
    IsConvexMeasureLePred8 (coreArithmeticDef_1952 (n := n) (G.WittSubspaceNs122.coreArithmeticDef_96 β) (i + 1)) (coreArithmeticDef_1952 (G.WittSubspaceNs122.coreArithmeticDef_96 β) i) := by
  have ho : G.WittSubspaceNs122.coreArithmeticDef_96 β < n := lt_of_lt_of_le β.2 (hs.prop_fld_90 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2
  rw [core_arithmetic_prop_lem_3854 ho, core_arithmetic_prop_lem_3854 ho]
  exact convex_measure_le_lem_3828 _ i

omit [DecidableEq ι] in
theorem inj_eq_lem_442 (hs : CardStruct94 K dep τ) : Function.Injective (absAbsDef_20 K dep τ) := by
  have hr := fun l => core_arithmetic_le_lem_836 (K := K) (hs.prop_fld_1948 l)
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · rw [(core_arithmetic_eq_lem_23774 (hr _) (hr _) h).1]
  · exact (core_arithmetic_ne_lem_102 β β' (absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) h).elim
  · exact (core_arithmetic_ne_lem_102 β' β (absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β')) h.symm).elim
  · simp only [core_arithmetic_eq_lem_4086, Sum.inr.injEq, Prod.mk.injEq, and_true] at h
    rw [h]

omit [DecidableEq ι] [Fintype ι] in
theorem core_arithmetic_eq_zero_lem_412 (ω : ι → ℝ≥0) :
    (∀ α j, absSumDef_16 K dep τ ω (absAbsDef_20 K dep τ α, j) = IsAbsAbsLePred6 K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (absAbsDef_20 K dep τ) → absSumDef_16 K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j <;> rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx ⟨(β, true), rfl⟩).elim

omit [DecidableEq ι] in
private theorem card_le_lem_172 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) :
    Fintype.card (CoreArithmeticStruct32 K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (CoreArithmeticStruct266 K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (MatrixLinearNs1586 dep) ≤ 2 * K.Q ^ 14 := by
  have h13 : K.Q ^ 13 + 3 ≤ 2 * K.Q ^ 13 := by
    have := h.core_arithmetic_le_lem_5590 (i := 0) (j := 13) (by norm_num)
    rw [pow_zero] at this
    omega
  have key : Fintype.card (WittSubspaceNs122 dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (WittSubspaceNs122 dep) * (K.Q ^ 13 + 3) ≤ K.Q * (2 * K.Q ^ 13) :=
          Nat.mul_le_mul hs.card_le_fld_12 h13
      _ = 2 * K.Q ^ 14 := by ring
  simp only [CoreArithmeticStruct32, CoreArithmeticStruct266, MatrixLinearNs1586, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [key, Nat.zero_le (Fintype.card (WittSubspaceNs122 dep))]

omit [DecidableEq ι] in
theorem card_le_lem_654 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) :
    Fintype.card (CoreArithmeticStruct32 K dep) ≤ K.Q ^ 15 ∧ Fintype.card (CoreArithmeticStruct266 K dep) ≤ K.Q ^ 15 ∧
      Fintype.card (MatrixLinearNs1586 dep) ≤ K.Q ^ 15 := by
  obtain ⟨h1, h2, h3⟩ := card_le_lem_172 h hs
  have h_norm_lt_hyp_10 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 :=
    calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [h.prop_fld_278])
      _ = K.Q ^ 15 := by ring
  exact ⟨h1.trans h_norm_lt_hyp_10, h2.trans h_norm_lt_hyp_10, h3.trans h_norm_lt_hyp_10⟩

omit [DecidableEq ι] [Fintype ι] in
theorem core_arithmetic_le_lem_182 (h : K.CombinatoricsGraphNs1010) (x : CoreArithmeticStruct32 K dep) :
    absDef_426 K dep x ∈ K.level.sizes ∧ K.val_fld_3760 ≤ absDef_426 K dep x := by
  obtain ⟨hX, -, -, hW, -⟩ := h.abelian_heights_le_lem_248
  have matrix_eq_zero_lem_168 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg h.core_arithmetic_le_lem_4924.le (h.core_arithmetic_le_lem_914 12).le
  have h_le_hyp_4652 : K.val_fld_3760 ≤ K.val_fld_486 := by linarith
  rcases x with y | ⟨β, _ | _⟩
  · refine ⟨h.abs_lt_lem_514.2 _ (Nat.succ_le_of_lt y.2.2), ?_⟩
    have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.coreArithmeticDef_2540 :=
      mul_nonneg (Nat.cast_nonneg _) h.core_arithmetic_lt_lem_26.le
    exact h_le_hyp_4652.trans (le_add_of_nonneg_right this)
  · refine ⟨?_, h_le_hyp_4652⟩
    simpa [absDef_426] using h.abs_lt_lem_514.2 0 (Nat.zero_le _)
  · exact ⟨h.abs_lt_lem_514.1, le_rfl⟩

private theorem core_arithmetic_le_lem_3156 (o i : ℕ) (j : Fin n) :
    (coreArithmeticDef_1952 o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold coreArithmeticDef_1952
  split_ifs <;> simp

private theorem card_sum_le_lem_58 (o i : ℕ) : ∑ j : Fin n, (coreArithmeticDef_1952 o i j : ℝ) ≤ i + n :=
  calc ∑ j : Fin n, (coreArithmeticDef_1952 o i j : ℝ)
      ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => core_arithmetic_le_lem_3156 o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ)
          else 0) n, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

private theorem core_arithmetic_le_of_sum_lem_22 (h : K.CombinatoricsGraphNs1010) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (coreArithmeticDef_1952 o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := card_sum_le_lem_58 (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using h.core_arithmetic_le_lem_2596 (i := 1) (j := 13) (by norm_num)
  linarith [h.core_arithmetic_le_lem_3926, h.core_arithmetic_le_lem_3050 13]

private theorem card_sum_le_lem_64 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  simpa using Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h y

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_le_lem_442 (h : K.CombinatoricsGraphNs1010) (y : CoreArithmeticStruct266 K dep) :
    ∑ j, (IsAbsLePred112 K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 y.1)
  · simpa only [IsAbsLePred112, hc, ↓reduceIte] using
      core_arithmetic_le_of_sum_lem_22 h (Nat.succ_le_of_lt y.2.2)
  · simp [IsAbsLePred112, hc]

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_le_lem_650 (h : K.CombinatoricsGraphNs1010) (x : CoreArithmeticStruct32 K dep) :
    ∑ j, (absAbsDef_18 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  rcases x with y | ⟨β, _ | _⟩
  · exact sum_le_lem_442 h y
  · exact core_arithmetic_le_of_sum_lem_22 h (Nat.zero_le _)
  · simp [absAbsDef_18]

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_le_lem_1478 (h : K.CombinatoricsGraphNs1010) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0)
    (x : MatrixLinearNs1586 dep) : ∑ j, (IsAbsAbsLePred6 K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  rcases x with ⟨β, _ | _⟩
  · simp [IsAbsAbsLePred6]
  · by_cases hc : ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
    · simpa only [IsAbsAbsLePred6, hc, ↓reduceIte] using
        core_arithmetic_le_of_sum_lem_22 h (core_arithmetic_le_lem_836 (hτ _))
    · simp [IsAbsAbsLePred6, hc]

private theorem combinatorics_graph_le_lem_22 (h : K.CombinatoricsGraphNs1010) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) :
    (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 := by
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) := by gcongr
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := by gcongr; linarith [h.core_arithmetic_le_lem_5358]
    _ = (K.Q : ℝ) ^ 28 := by ring

omit [DecidableEq ι] in
theorem sum_le_lem_644 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) :
    ∑ x, (IsAbsLePred112 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∑ x, (absAbsDef_18 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∀ ω, ∑ x, (IsAbsAbsLePred6 K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
  obtain ⟨hI, hY, hN⟩ := card_le_lem_172 h hs
  exact ⟨(card_sum_le_lem_64 _ _ (sum_le_lem_442 h)).trans (combinatorics_graph_le_lem_22 h hY),
    (card_sum_le_lem_64 _ _ (sum_le_lem_650 h)).trans (combinatorics_graph_le_lem_22 h hI),
    fun ω => (card_sum_le_lem_64 _ _ (sum_le_lem_1478 h hs.prop_fld_1948 ω)).trans
      (combinatorics_graph_le_lem_22 h hN)⟩

private theorem core_arithmetic_eq_lem_2334 (y : ι → ℤ) (v : CoreArithmeticStruct32 K dep → ℤ) (β : WittSubspaceNs122 dep) :
    coreArithmeticDef_2176 K dep y v (.inr (β, false)) =
      v (.inr (β, false)) + y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * v (.inr (β, true)) := by
  simp [coreArithmeticDef_2176, coreArithmeticDef_1782]

theorem core_arithmetic_eq_lem_2782 (hs : CardStruct94 K dep τ) (z : ι → ℤ)
    (v : CoreArithmeticStruct32 K dep → ℤ) :
    coreArithmeticDef_1618 K dep τ z v ∘ absAbsDef_20 K dep τ = G.matrix_linear_exists_lem dep z (v ∘ absAbsDef_20 K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : WittSubspaceNs122 dep, absAbsDef_20 K dep τ (b, false) = absAbsDef_20 K dep τ (β, false) ↔ b = β :=
      fun b => ⟨fun h => by simpa using inj_eq_lem_442 hs h, fun h => h ▸ rfl⟩
    simp [coreArithmeticDef_1618, coreArithmeticDef_1782, hinj, G.matrix_linear_exists_lem]
  · have coeff_ne_zero_of_val_lem : ∀ b : WittSubspaceNs122 dep, absAbsDef_20 K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := core_arithmetic_eq_lem_22132 (K := K) hs.prop_fld_1948 b
      rw [hb]
      exact Sum.inl_ne_inr
    simp [coreArithmeticDef_1618, coreArithmeticDef_1782, G.matrix_linear_exists_lem, coeff_ne_zero_of_val_lem]

theorem core_arithmetic_eq_lem_11570 (y : ι → ℤ) (v : CoreArithmeticStruct32 K dep → ℤ) (x : CoreArithmeticStruct266 K dep) :
    coreArithmeticDef_2176 K dep y v (.inl x) = v (.inl x) := by
  simp [coreArithmeticDef_2176, coreArithmeticDef_1782]

theorem core_arithmetic_eq_lem_4240 (hs : CardStruct94 K dep τ) (u : ℤ) (y : ι → ℤ)
    (v : CoreArithmeticStruct32 K dep → ℤ) :
    IsConvexMeasureLePred18 K dep τ u (coreArithmeticDef_2176 K dep y v) ∘ absAbsDef_20 K dep τ =
      G.matrix_linear_exists_lem dep (fun l => y l * u ^ absDef_128 K τ l) (IsConvexMeasureLePred18 K dep τ u v ∘ absAbsDef_20 K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, hi, hb⟩ := core_arithmetic_eq_lem_22132 (K := K) hs.prop_fld_1948 β
    simp only [Function.comp_apply, G.matrix_linear_exists_lem, smul_eq_mul, hb, core_arithmetic_eq_lem_4086, IsConvexMeasureLePred18, hi, le_refl,
      ↓reduceIte, Finset.sum_range_succ', IsConvexMeasureEqZeroPred14, core_arithmetic_eq_lem_11570, core_arithmetic_eq_lem_2334, Nat.sub_zero]
    ring
  · simp [IsConvexMeasureLePred18, coreArithmeticDef_2176, coreArithmeticDef_1782, G.matrix_linear_exists_lem]

omit [DecidableEq ι] in
theorem core_arithmetic_eq_lem_21902 (hs : CardStruct94 K dep τ) (u : ℤ) (β : WittSubspaceNs122 dep) :
    ∃ f : (CoreArithmeticStruct266 K dep → ℤ) → ℤ, ∀ v, IsConvexMeasureLePred18 K dep τ u v (absAbsDef_20 K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * v (.inr (β, false)) := by
  obtain ⟨i, hi, hb⟩ := core_arithmetic_eq_lem_22132 (K := K) hs.prop_fld_1948 β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  simp only [hb, IsConvexMeasureLePred18, hi, le_refl, ↓reduceIte, Finset.sum_range_succ', IsConvexMeasureEqZeroPred14, Nat.sub_zero,
    Function.comp_apply]

end ExplicitBounds.CoreArithmeticNs3364
