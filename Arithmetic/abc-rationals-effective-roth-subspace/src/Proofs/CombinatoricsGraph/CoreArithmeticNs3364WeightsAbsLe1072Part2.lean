import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart20

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

section CoreArithmeticNs920
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
private theorem abs_le_lem_1072 {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |matrixMatrixDef_4 σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
    exact_mod_cast (min_le_left _ _).trans_lt x.2.isLt
  unfold matrixMatrixDef_4
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm) hκ
  · simp

private theorem abs_sum_le_lem_60 (S : CoreArithmeticNs1672 d n) (v : σ × Fin n → ℝ) :
    CoreArithmeticNs3958.sumDef_54 S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  calc CoreArithmeticNs3958.sumDef_54 S v v = ∑ x, ∑ y, v x * matrixMatrixDef_4 σ n S.κ x y * v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n * S.κ) * |v y| else 0) := by
        gcongr with x _ y _
        calc v x * matrixMatrixDef_4 σ n S.κ x y * v y ≤ |v x| * |matrixMatrixDef_4 σ n S.κ x y| * |v y| := by
              rw [← abs_mul, ← abs_mul]; exact le_abs_self _
          _ ≤ |v x| * (if x.1 = y.1 then (n : ℝ) * S.κ else 0) * |v y| := by
              gcongr; exact abs_le_lem_1072 S.prop_fld_2326 x y
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n * S.κ) * |v (α, k)| := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp
    _ = n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
        simp_rw [Finset.mul_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

private theorem combinatorics_graph_le_of_abs_sum_lem (S : CoreArithmeticNs1672 d n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : CoreArithmeticNs3958.coreArithmeticDef_1642 S a b ≤ c := by
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 := by
    gcongr with α; exact hB α
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg n.cast_nonneg S.prop_fld_2326
  rw [CoreArithmeticNs3958.coreArithmeticDef_1642, ← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt ((abs_sum_le_lem_60 S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))

end CoreArithmeticNs920

section Weights
variable {n : ℕ}

private theorem combinatorics_graph_le_of_sum_lem_6 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  exact mul_le_of_le_one_left hc (by exact_mod_cast h1)

private theorem sum_le_lem_448 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) := by gcongr with j; exact hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact combinatorics_graph_le_of_sum_lem_6 hc o

private theorem combinatorics_graph_le_lem_2636 (o i : ℕ) (j : Fin n) :
    (coreArithmeticDef_1952 o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold coreArithmeticDef_1952
  split_ifs <;> simp

private theorem card_sum_le_lem_58 (o i : ℕ) : ∑ j : Fin n, (coreArithmeticDef_1952 o i j : ℝ) ≤ i + n :=
  sum_le_lem_448 i.cast_nonneg o _ (combinatorics_graph_le_lem_2636 o i)

end Weights

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem card_eq_of_sum_lem {β : Type} [Fintype β] (M : ℝ) :
    ∑ x : β × Bool, (if x.2 then M else 0) ^ 2 = Fintype.card β * M ^ 2 := by
  simp [Fintype.sum_prod_type]

private theorem combinatorics_graph_le_lem_850 (h : K.CombinatoricsGraphNs1010) :
    (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h1 := h.core_arithmetic_le_lem_3370 (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h1
  linarith [h.core_arithmetic_le_lem_3718]

omit [Fintype ι] [DecidableEq ι] in
private theorem combinatorics_graph_le_lem_2846 {s t : WittSubspaceNs122 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : WittSubspaceNs122 dep)
    (b : Bool) (j : Fin n) :
    (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.WittSubspaceNs122.coreArithmeticDef_96 β then 1 else 0 := by
  unfold G.wt
  split_ifs <;> simp [(hst β).1, (hst β).2]

theorem combinatorics_graph_le_lem_742 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) :
    CoreArithmeticNs3958.coreArithmeticDef_1642 K.level (absDef_320 K dep τ) (absAbsDef_18 K dep τ) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152 := by
  have hc : (Fintype.card (WittSubspaceNs122 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.card_le_fld_12
  refine combinatorics_graph_le_of_abs_sum_lem K.level _ _
    (Sum.elim (fun _ => 0) fun x : MatrixLinearNs1586 dep => if x.2 then 0 else (n : ℝ)) ?_
    (by have := h.core_arithmetic_le_lem_2562; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [absDef_320, absAbsDef_18]
    · calc ∑ j, |(absDef_320 K dep τ (.inr (β, false), j) : ℝ) -
              absAbsDef_18 K dep τ (.inr (β, false), j)|
            ≤ ∑ j : Fin n, (1 : ℝ) := by
              gcongr with j
              simpa [absDef_320, absAbsDef_18] using combinatorics_graph_le_lem_2636 (n := n) (G.WittSubspaceNs122.coreArithmeticDef_96 β) 0 j
        _ = _ := by simp
    · simp [absDef_320, absAbsDef_18]
  · have hsum : ∑ α : CoreArithmeticStruct32 K dep,
        (Sum.elim (fun _ => (0 : ℝ)) (fun x : MatrixLinearNs1586 dep => if x.2 then 0 else (n : ℝ)) α) ^ 2 =
        Fintype.card (WittSubspaceNs122 dep) * (n : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [hsum]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.coreArithmeticDef_152 ^ 2 := by positivity
    calc n * K.level.κ * (Fintype.card (WittSubspaceNs122 dep) * (n : ℝ) ^ 2)
        ≤ (2 / 5 * K.Q * K.coreArithmeticDef_152 ^ 2) * (K.Q * (K.Q : ℝ) ^ 2) := by
          refine mul_le_mul h.core_arithmetic_le_lem_2000 ?_ (by positivity) (by positivity)
          have := h.core_arithmetic_le_lem_3926
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152) ^ 2 := by nlinarith [h4]

theorem combinatorics_graph_le_lem_1258 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) :
    K.coreArithmeticDef_2540 * CoreArithmeticNs3958.coreArithmeticDef_1642 K.level (absDef_320 K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 *
        K.coreArithmeticDef_152 * K.J / 2 := by
  have hc : (Fintype.card (WittSubspaceNs122 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.card_le_fld_12
  have hM := combinatorics_graph_le_lem_850 h
  have polynomial_rings_eq_lem_774 : (K.Q : ℝ) ^ 13 + 1 ≤ 2 * (K.Q : ℝ) ^ 13 := by linarith [h.core_arithmetic_le_lem_3050 13]
  have hgd : CoreArithmeticNs3958.coreArithmeticDef_1642 K.level (absDef_320 K dep τ) 0 ≤ (K.Q : ℝ) ^ 21 * K.coreArithmeticDef_152
      / 2 := by
    refine combinatorics_graph_le_of_abs_sum_lem K.level _ _
      (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) fun _ => 0) ?_
      (by have := h.core_arithmetic_le_lem_2562; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi : ((i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
        calc ∑ j, |(absDef_320 K dep τ (.inl (β, i), j) : ℝ) - (0 : ℝ≥0)|
              ≤ ∑ j : Fin n, (coreArithmeticDef_1952 (G.WittSubspaceNs122.coreArithmeticDef_96 β) ((i : ℕ) + 1) j : ℝ) := by
                gcongr with j
                rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [absDef_320, IsAbsLePred112]
                split_ifs <;> simp
          _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) + n := card_sum_le_lem_58 _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith [h.core_arithmetic_le_lem_3926]
      · simp [absDef_320]
    · have hsum : ∑ α : CoreArithmeticStruct32 K dep,
          (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) (fun _ : MatrixLinearNs1586 dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (WittSubspaceNs122 dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod]
      rw [hsum]
      have h_le_hyp_6364 : 0 ≤ (K.Q : ℝ) ^ 41 * K.coreArithmeticDef_152 ^ 2 := by positivity
      calc n * K.level.κ * (Fintype.card (WittSubspaceNs122 dep) * ((K.Q : ℝ) ^ 13 + 1) *
            ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
          ≤ (2 / 5 * K.Q * K.coreArithmeticDef_152 ^ 2) *
              (K.Q * (2 * (K.Q : ℝ) ^ 13) * (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2) := by
            refine mul_le_mul h.core_arithmetic_le_lem_2000 ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((K.Q : ℝ) ^ 21 * K.coreArithmeticDef_152 / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 h.core_arithmetic_le_lem_5358) h_le_hyp_6364]
  calc K.coreArithmeticDef_2540 * CoreArithmeticNs3958.coreArithmeticDef_1642 K.level (absDef_320 K dep τ) 0
      ≤ K.coreArithmeticDef_2540 * ((K.Q : ℝ) ^ 21 * K.coreArithmeticDef_152 / 2) := by
        gcongr; exact h.core_arithmetic_lt_lem_26.le
    _ = (K.Q : ℝ) ^ 13 * K.coreArithmeticDef_2540 * ((K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 / 2) := by ring
    _ = _ := by rw [h.core_arithmetic_le_lem_3482]; ring

theorem combinatorics_graph_le_lem_490 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (ω : ι → ℝ≥0) :
    CoreArithmeticNs3958.coreArithmeticDef_1642 K.level (IsAbsAbsLePred6 K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 *
        K.coreArithmeticDef_152 := by
  have hc : (Fintype.card (WittSubspaceNs122 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.card_le_fld_12
  have hM := combinatorics_graph_le_lem_850 h
  refine combinatorics_graph_le_of_abs_sum_lem K.level _ _ (fun x : MatrixLinearNs1586 dep => if x.2 then (K.Q : ℝ) ^ 13 + K.Q + 1 else 0)
    ?_ (by have := h.core_arithmetic_le_lem_2562; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [IsAbsAbsLePred6]
    · have hr : (absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
        exact_mod_cast (core_arithmetic_le_lem_4324 hs (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2.1
      calc ∑ j, |(IsAbsAbsLePred6 K dep τ ω ((β, true), j) : ℝ) - (0 : ℝ≥0)|
            ≤ ∑ j : Fin n, (coreArithmeticDef_1952 (G.WittSubspaceNs122.coreArithmeticDef_96 β) (absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) j : ℝ) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
              simp only [IsAbsAbsLePred6]
              split_ifs <;> simp
        _ ≤ (absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ) + n := card_sum_le_lem_58 _ _
        _ ≤ _ := by simp only [↓reduceIte]; linarith [h.core_arithmetic_le_lem_3926]
  · rw [card_eq_of_sum_lem]
    have h_eq_hyp_7938 : 0 ≤ (K.Q : ℝ) ^ 28 * K.coreArithmeticDef_152 ^ 2 := by positivity
    calc n * K.level.κ * (Fintype.card (WittSubspaceNs122 dep) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.coreArithmeticDef_152 ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2) := by
          refine mul_le_mul h.core_arithmetic_le_lem_2000 ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.coreArithmeticDef_152) ^ 2 := by nlinarith [h_eq_hyp_7938]

theorem combinatorics_graph_le_lem_304 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (ω : ι → ℝ≥0)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    CoreArithmeticNs3958.coreArithmeticDef_1642 K.level (IsAbsAbsLePred6 K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0
        fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152 := by
  have hc : (Fintype.card (WittSubspaceNs122 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.card_le_fld_12
  refine combinatorics_graph_le_of_abs_sum_lem K.level _ _ (fun x : MatrixLinearNs1586 dep => if x.2 then 2 + (n : ℝ) else 0) ?_
    (by have := h.core_arithmetic_le_lem_2562; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [IsAbsAbsLePred6, G.wt]
    · refine sum_le_lem_448 (by norm_num) (G.WittSubspaceNs122.coreArithmeticDef_96 β) _ fun j => ?_
      simp only [IsAbsAbsLePred6, G.wt, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
      by_cases hτ : ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
      · obtain ⟨-, -, h1, h2⟩ := core_arithmetic_le_lem_4324 hs (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
        by_cases hj : (j : ℕ) = G.WittSubspaceNs122.coreArithmeticDef_96 β
        · simp only [hτ, hj, coreArithmeticDef_1952, ↓reduceIte]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, coreArithmeticDef_1952, ↓reduceIte, mul_zero]
          split_ifs <;> simp
      · simp only [hτ, ↓reduceIte]
        rw [(hω _).resolve_left hτ]
        split_ifs <;> norm_num
  · rw [card_eq_of_sum_lem]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.coreArithmeticDef_152 ^ 2 := by positivity
    have hn2 : 2 + (n : ℝ) ≤ 11 / 10 * K.Q := by linarith [h.core_arithmetic_le_lem_3926, h.core_arithmetic_le_lem_5358]
    calc n * K.level.κ * (Fintype.card (WittSubspaceNs122 dep) * (2 + (n : ℝ)) ^ 2)
        ≤ (2 / 5 * K.Q * K.coreArithmeticDef_152 ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ)) ^ 2) := by
          refine mul_le_mul h.core_arithmetic_le_lem_2000 ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152) ^ 2 := by nlinarith [h4]

theorem sum_le_lem_398 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (N : ℕ) (s t : WittSubspaceNs122 dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    CoreArithmeticNs3958.coreArithmeticDef_1642 K.level ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.coreArithmeticDef_152)
        ∧
      ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := by
  have hc : (Fintype.card (WittSubspaceNs122 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.card_le_fld_12
  have hcard : ∑ _x : MatrixLinearNs1586 dep, (1 : ℝ) = 2 * Fintype.card (WittSubspaceNs122 dep) := by
    simp [Fintype.card_prod]
    ring
  constructor
  · refine combinatorics_graph_le_of_abs_sum_lem K.level _ _ (fun _ : MatrixLinearNs1586 dep => (N : ℝ)) ?_
      (by have := h.core_arithmetic_le_lem_2562; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : ℝ≥0)|
            ≤ ∑ j : Fin n, (N : ℝ) * (if (j : ℕ) = G.WittSubspaceNs122.coreArithmeticDef_96 β then 1 else 0) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply, smul_eq_mul,
                NNReal.coe_mul, NNReal.coe_natCast]
              gcongr
              exact combinatorics_graph_le_lem_2846 hst β b j
        _ ≤ N := by simpa using combinatorics_graph_le_of_sum_lem_6 (n := n) N.cast_nonneg (G.WittSubspaceNs122.coreArithmeticDef_96 β)
    · have hsum : ∑ _x : MatrixLinearNs1586 dep, (N : ℝ) ^ 2 = 2 * Fintype.card (WittSubspaceNs122 dep) * (N : ℝ) ^ 2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hsum]
      have h2 : 0 ≤ (N : ℝ) ^ 2 * (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152 ^ 2 := by positivity
      calc n * K.level.κ * (2 * Fintype.card (WittSubspaceNs122 dep) * (N : ℝ) ^ 2)
          ≤ (2 / 5 * K.Q * K.coreArithmeticDef_152 ^ 2) * (2 * K.Q * (N : ℝ) ^ 2) := by
            refine mul_le_mul h.core_arithmetic_le_lem_2000 ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((N : ℝ) * (9 / 10 * K.Q * K.coreArithmeticDef_152)) ^ 2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x : ℝ)
          = ∑ α : MatrixLinearNs1586 dep, ∑ j : Fin n, (G.wt dep s t (α, j) : ℝ) := Fintype.sum_prod_type _
      _ ≤ ∑ _α : MatrixLinearNs1586 dep, (1 : ℝ) := by
          gcongr with α
          exact (Finset.sum_le_sum fun j _ => combinatorics_graph_le_lem_2846 hst α.1 α.2 j).trans
            (combinatorics_graph_le_of_sum_lem_6 zero_le_one _)
      _ = 2 * Fintype.card (WittSubspaceNs122 dep) := hcard
      _ ≤ 2 * K.Q := by linarith

end ExplicitBounds.CoreArithmeticNs3364
