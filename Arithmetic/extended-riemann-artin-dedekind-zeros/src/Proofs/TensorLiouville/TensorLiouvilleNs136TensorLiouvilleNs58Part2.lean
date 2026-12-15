module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureTypeclass

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs136
variable {ρ κ α : Type} [Fintype ρ] [Fintype κ]

structure TensorLiouvilleNs58 (v : Matrix ρ κ ℤ) (π : ρ → κ → ℝ) : Prop where
  nonneg : ∀ r i, 0 ≤ π r i
  supp : ∀ r i, v r i = 0 → π r i = 0
  total : ∑ r, ∑ i, π r i = 1

def IsMatrixSumLePred (π : ρ → κ → ℝ) : ℝ := ∑ r, Real.negMulLog (∑ i, π r i)

variable {v : Matrix ρ κ ℤ} {π : ρ → κ → ℝ}

theorem TensorLiouvilleNs58.sum_le_lem_638 (h : TensorLiouvilleNs58 v π) (r : ρ) : 0 ≤ ∑ i, π r i :=
  sum_nonneg fun i _ => h.nonneg r i

theorem TensorLiouvilleNs58.sum_le_lem_1256 (h : TensorLiouvilleNs58 v π) (r : ρ) : ∑ i, π r i ≤ 1 :=
  (single_le_sum (f := fun r => ∑ i, π r i) (fun r _ => h.sum_le_lem_638 r) (mem_univ r)).trans
    h.total.le

theorem TensorLiouvilleNs58.matrix_linear_le_lem_42 (h : TensorLiouvilleNs58 v π) (r : ρ) (i : κ) : π r i ≤ 1 :=
  (single_le_sum (fun i _ => h.nonneg r i) (mem_univ i)).trans (h.sum_le_lem_1256 r)

theorem TensorLiouvilleNs58.abs_sum_le_lem_152 (h : TensorLiouvilleNs58 v π) (β : κ → ℝ) :
    ∑ i, (∑ r, π r i) * β i ≤ ∑ i, |β i| := by
  refine sum_le_sum fun i _ => ?_
  have h0 : 0 ≤ ∑ r, π r i := sum_nonneg fun r _ => h.nonneg r i
  have h1 : ∑ r, π r i ≤ 1 :=
    (sum_le_sum fun r _ => single_le_sum (fun i _ => h.nonneg r i) (mem_univ i)).trans h.total.le
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (β i)) h0,
    mul_le_of_le_one_left (abs_nonneg (β i)) h1]

theorem TensorLiouvilleNs58.sum_le_lem_1490 (h : TensorLiouvilleNs58 v π) :
    matrixDef_120 v π - IsMatrixSumLePred π ≤ ∑ r, ∑ i, (abs (Real.log |(v r i : ℝ)|) + 1) := by
  unfold matrixDef_120 IsMatrixSumLePred
  rw [← sum_sub_distrib]
  refine sum_le_sum fun r _ => ?_
  have := Real.negMulLog_nonneg (h.sum_le_lem_638 r) (h.sum_le_lem_1256 r)
  have key : ∀ i (x : ℝ), π r i * x + Real.negMulLog (π r i) ≤ |x| + 1 := fun i x => by
    have := Real.negMulLog_le_one_sub_self (h.nonneg r i)
    have := mul_le_mul_of_nonneg_left (le_abs_self x) (h.nonneg r i)
    have := mul_le_of_le_one_left (abs_nonneg x) (h.matrix_linear_le_lem_42 r i)
    linarith [h.nonneg r i]
  linarith [sum_le_sum fun i (_ : i ∈ univ) => key i (Real.log |(v r i : ℝ)|)]

theorem card_eq_of_log_lem {ν : ρ → ℝ} (h0 : ∀ r, 0 ≤ ν r) (h1 : ∑ r, ν r = 1)
    (h : Real.log (Fintype.card ρ) ≤ ∑ r, Real.negMulLog (ν r)) (r : ρ) :
    Fintype.card ρ * ν r = 1 := by
  by_contra coeff_ne_zero_of_val_lem
  have hb : (0 : ℝ) < Fintype.card ρ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨r⟩)
  have e : Real.negMulLog (Fintype.card ρ) = -Fintype.card ρ * Real.log (Fintype.card ρ) := rfl
  have hlt := sum_lt_sum
    (fun r _ => Real.negMulLog_le_one_sub_self (mul_nonneg hb.le (h0 r)))
    ⟨r, mem_univ r, Real.negMulLog_lt_one_sub_self (mul_nonneg hb.le (h0 r)) coeff_ne_zero_of_val_lem⟩
  simp only [Real.negMulLog_mul, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h1,
    sum_const, card_univ, nsmul_eq_mul] at hlt
  linarith [mul_le_mul_of_nonneg_left h hb.le]

theorem log_eq_lem_172 (h : TensorLiouvilleNs58 v π) (b : ℝ) :
    matrixDef_120 v (fun r i => b * π r i) = b * (matrixDef_120 v π - Real.log b) := by
  simp only [matrixDef_120, Real.negMulLog_mul]
  simp only [Real.negMulLog, mul_assoc, sum_add_distrib, ← sum_mul, ← mul_sum, h.total]
  ring

theorem tendsto_exists_lem_32 (u : Ultrafilter α) {π : α → ρ → κ → ℝ}
    (h : ∀ᶠ p in u, TensorLiouvilleNs58 v (π p)) : ∃ π₀, TensorLiouvilleNs58 v π₀ ∧ Tendsto π u (𝓝 π₀) := by
  have hI : ∀ᶠ p in u, π p ∈ Set.Icc 0 1 :=
    h.mono fun p hp => ⟨fun r i => hp.nonneg r i, fun r i => hp.matrix_linear_le_lem_42 r i⟩
  obtain ⟨x, hx, ht⟩ :=
    (isCompact_Icc (a := (0 : ρ → κ → ℝ)) (b := 1)).ultrafilter_le_nhds' (u.map π) hI
  have hc : ∀ r i, Tendsto (fun p => π p r i) u (𝓝 (x r i)) := fun r i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ht r) i
  refine ⟨x, ⟨hx.1, fun r i core_arithmetic_eq_lem_15176 => tendsto_nhds_unique (hc r i)
    (tendsto_const_nhds.congr' (h.mono fun p hp => (hp.supp r i core_arithmetic_eq_lem_15176).symm)), tendsto_nhds_unique
    (tendsto_finsetSum univ fun r _ => tendsto_finsetSum univ fun i _ => hc r i)
    (tendsto_const_nhds.congr' (h.mono fun p hp => hp.total.symm))⟩, ht⟩

theorem matrix_tendsto_eq_of_log_lem (u : Ultrafilter α) {π : α → ρ → κ → ℝ} {L : α → ℝ}
    (hL : Tendsto L u atTop) {K : ℝ}
    (h : ∀ᶠ p in u, TensorLiouvilleNs58 v (π p) ∧ L p * (Real.log (Fintype.card ρ) - IsMatrixSumLePred (π p)) ≤ K) :
    ∃ w : Matrix ρ κ ℝ, MatrixStruct68 v (fun i => ∑ r, w r i) w ∧
      (∀ i, Tendsto (fun p => (Fintype.card ρ : ℝ) * ∑ r, π p r i) u (𝓝 (∑ r, w r i))) ∧
      Tendsto (fun p => Fintype.card ρ * (matrixDef_120 v (π p) - IsMatrixSumLePred (π p))) u
        (𝓝 (matrixDef_120 v w)) := by
  obtain ⟨π₀, hj, ht⟩ := tendsto_exists_lem_32 u (h.mono fun p hp => hp.1)
  have hb : (0 : ℝ) ≤ Fintype.card ρ := Nat.cast_nonneg _
  have hle : Real.log (Fintype.card ρ) ≤ IsMatrixSumLePred π₀ := by
    have := le_of_tendsto_of_tendsto (((by unfold IsMatrixSumLePred; fun_prop : Continuous
      fun f : ρ → κ → ℝ => Real.log (Fintype.card ρ) - IsMatrixSumLePred f).tendsto π₀).comp ht)
      ((tendsto_const_nhds (x := K)).div_atTop hL)
      ((h.and (hL.eventually_gt_atTop 0)).mono fun p hp => (le_div_iff₀' hp.2).2 hp.1.2)
    exact sub_nonpos.1 this
  have artin_galois_le_lem_3434 := card_eq_of_log_lem hj.sum_le_lem_638 hj.total hle
  generalize hbc : (Fintype.card ρ : ℝ) = b at hb hle artin_galois_le_lem_3434 ⊢
  have h_step_hyp_1538 : b * IsMatrixSumLePred π₀ = b * Real.log b := by
    rw [IsMatrixSumLePred, mul_sum]
    calc _ = ∑ r : ρ, Real.log b := sum_congr rfl fun r _ => by
          have := Real.negMulLog_mul b (∑ i, π₀ r i)
          have e : Real.negMulLog b = -b * Real.log b := rfl
          rw [artin_galois_le_lem_3434 r, Real.negMulLog_one] at this
          linear_combination -this - (∑ i, π₀ r i) * e + Real.log b * artin_galois_le_lem_3434 r
      _ = _ := by simp [hbc]
  refine ⟨fun r i => b * π₀ r i, ⟨fun r i => mul_nonneg hb (hj.nonneg r i),
    fun r i core_arithmetic_eq_lem_15176 => by simp [hj.supp r i core_arithmetic_eq_lem_15176], fun r => by simp only [← mul_sum]; exact artin_galois_le_lem_3434 r,
    fun i => rfl⟩,
    fun i => ?_, ?_⟩
  · simp only [← mul_sum]
    exact ((by fun_prop : Continuous fun f : ρ → κ → ℝ => b * ∑ r, f r i).tendsto π₀).comp ht
  · rw [log_eq_lem_172 hj, mul_sub, ← h_step_hyp_1538, ← mul_sub]
    exact ((by unfold matrixDef_120 IsMatrixSumLePred; fun_prop : Continuous
      fun f : ρ → κ → ℝ => b * (matrixDef_120 v f - IsMatrixSumLePred f)).tendsto π₀).comp ht

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs136
