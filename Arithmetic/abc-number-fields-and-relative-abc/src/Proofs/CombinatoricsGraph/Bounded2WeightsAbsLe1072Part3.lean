import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open Arithmetic2.E.CoreArithmeticNs3364 (IsWittSubspaceLePred124 matrix_linear_exists_lem_20)
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90)
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

section CoreArithmeticNs920
variable {A : ConvexMeasureReductionNs} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem abs_le_lem_1072 {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |matrixMatrixDef_4 σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : min (x.2 : ℕ) (y.2 : ℕ) + 1 ≤ n := by have := x.2.isLt; omega
  have hm' : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hm
  unfold matrixMatrixDef_4
  split_ifs
  · rw [abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm') hκ
  · simp

theorem sum_eq_lem_1838 (f : σ × Fin n → σ × Fin n → ℝ) :
    ∑ x, ∑ y, (if x.1 = y.1 then f x y else 0) = ∑ α, ∑ j, ∑ k, f (α, j) (α, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp

theorem abs_sum_le_lem_60 (S : CoreArithmeticNs106 A n) (v : σ × Fin n → ℝ) :
    polynomialRingsDef_1168 S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  have hκ := S.prop_fld_2326
  calc polynomialRingsDef_1168 S v v = ∑ x, ∑ y, v x * matrixMatrixDef_4 σ n S.κ x y * v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n * S.κ) * |v y| else 0) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        calc v x * matrixMatrixDef_4 σ n S.κ x y * v y ≤ |v x * matrixMatrixDef_4 σ n S.κ x y * v y| := le_abs_self _
          _ = |v x| * |matrixMatrixDef_4 σ n S.κ x y| * |v y| := by rw [abs_mul, abs_mul]
          _ ≤ |v x| * (if x.1 = y.1 then (n : ℝ) * S.κ else 0) * |v y| :=
              mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (abs_le_lem_1072 hκ x y) (abs_nonneg _))
                (abs_nonneg _)
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n * S.κ) * |v (α, k)| := sum_eq_lem_1838 _
    _ = n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

theorem combinatorics_graph_le_of_abs_sum_lem (S : CoreArithmeticNs106 A n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : tac_step_4 S a b ≤ c := by
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg (Nat.cast_nonneg n) S.prop_fld_2326
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 :=
    Finset.sum_le_sum fun α _ =>
      pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => abs_nonneg _) (hB α) 2
  unfold tac_step_4
  calc √(polynomialRingsDef_1168 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x) ≤ √(c ^ 2) :=
        Real.sqrt_le_sqrt ((abs_sum_le_lem_60 S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))
    _ = c := Real.sqrt_sq hc

end CoreArithmeticNs920

section Weights
variable {n : ℕ}

theorem combinatorics_graph_le_of_sum_lem_6 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  calc ((Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card : ℝ) * c ≤ 1 * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hc
    _ = c := one_mul c

theorem sum_le_lem_448 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) :=
        Finset.sum_le_sum fun j _ => hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact combinatorics_graph_le_of_sum_lem_6 hc o

theorem sum_le_lem_1488 (o i : ℕ) (j : Fin n) : (IsWittSubspaceLePred124 o i j : ℝ) ≤
    (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold IsWittSubspaceLePred124
  split_ifs <;> simp

theorem sum_le_lem_1252 (o i : ℕ) : ∑ j : Fin n, (IsWittSubspaceLePred124 o i j : ℝ) ≤ i + n :=
  sum_le_lem_448 (Nat.cast_nonneg i) o _ (sum_le_lem_1488 o i)

end Weights

section Laws
variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (K : CoreArithmeticNs104 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

theorem card_eq_of_sum_lem (M : ℝ) :
    ∑ x : MatrixLinearNs1586 dep, (if x.2 then M else 0) ^ 2 = Fintype.card (WittSubspaceNs122 dep) * M ^ 2 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool]

theorem combinatorics_graph_le_lem_2026 (hN : K.CoreArithmeticNs1444) (hS : WittSubspaceNs8 K dep τ) :
    tac_step_4 K.S (absDef_20 K dep τ) (absAbsDef_14 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam := by
  have hQ := hN.core_arithmetic_le_lem_6550
  have hc : (Fintype.card (WittSubspaceNs122 dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  refine combinatorics_graph_le_of_abs_sum_lem K.S _ _ (Sum.elim (fun _ => 0) fun x : MatrixLinearNs1586 dep =>
      if x.2 then 0 else (n : ℝ)) ?_
    (by have := hN.tendsto_eventually_lem_46; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [absDef_20, absAbsDef_14]
    · calc ∑ j, |(absDef_20 K dep τ (.inr (β, false), j) : ℝ) - absAbsDef_14 K dep τ (.inr (β, false), j)|
            ≤ ∑ j : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => by simpa [absDef_20, absAbsDef_14] using sum_le_lem_1488 (n := n) (G.WittSubspaceNs122.coreArithmeticDef_96 β) 0 j
        _ = _ := by simp
    · simp [absDef_20, absAbsDef_14]
  · have hs : ∑ α : MatrixLinearNs1568 K dep, (Sum.elim (fun _ : CoreArithmeticStruct12 K dep => (0 : ℝ))
        (fun x : MatrixLinearNs1586 dep => if x.2 then 0 else (n : ℝ)) α) ^ 2 =
        Fintype.card (WittSubspaceNs122 dep) * (n : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hs]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam ^ 2 := by positivity
    calc n * K.S.κ * (Fintype.card (WittSubspaceNs122 dep) * (n : ℝ) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * (K.Q : ℝ) ^ 2) :=
          mul_le_mul hN.core_arithmetic_le_lem_758
            (mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg n) hN.core_arithmetic_le_lem_5030 2) (by positivity) hQ.le)
            (by positivity) (by positivity)
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam) ^ 2 := by nlinarith [h4]

theorem combinatorics_graph_le_lem_628 (hN : K.CoreArithmeticNs1444) : (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h := hN.witt_subspace_le_of_submodule_lem_4 (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h
  linarith [hN.core_arithmetic_le_lem_3718]

theorem combinatorics_graph_le_lem_276 (hN : K.CoreArithmeticNs1444) (hS : WittSubspaceNs8 K dep τ) :
    K.L * tac_step_4 K.S (absDef_20 K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 := by
  have hQ := hN.core_arithmetic_le_lem_6550
  have hc : (Fintype.card (WittSubspaceNs122 dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hM := combinatorics_graph_le_lem_628 K hN
  have polynomial_rings_eq_lem_774 : (K.Q : ℝ) ^ 13 + 1 ≤ 2 * (K.Q : ℝ) ^ 13 := by linarith [hN.convex_measure_le_lem_26 13]
  have hgd : tac_step_4 K.S (absDef_20 K dep τ) 0 ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine combinatorics_graph_le_of_abs_sum_lem K.S _ _
      (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) fun _ => 0) ?_
          (by have := hN.tendsto_eventually_lem_46; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi : ((i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
          have := Nat.lt_succ_iff.mp i.isLt
          exact_mod_cast this
        calc ∑ j, |(absDef_20 K dep τ (.inl (β, i), j) : ℝ) - (0 : MatrixLinearNs1568 K dep × Fin n → ℝ≥0)
              (.inl (β, i), j)|
              ≤ ∑ j : Fin n, (IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) ((i : ℕ) + 1) j : ℝ) :=
                  Finset.sum_le_sum fun j _ => by
                rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [absDef_20, IsAbsLePred194]
                split_ifs
                · exact le_rfl
                · simp
          _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) + n := sum_le_lem_1252 _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith [hN.core_arithmetic_le_lem_5030]
      · simp [absDef_20]
    · have hs : ∑ α : MatrixLinearNs1568 K dep, (Sum.elim (fun _ : CoreArithmeticStruct12 K dep => (K.Q : ℝ) ^ 13 + K.Q + 1)
          (fun _ : MatrixLinearNs1586 dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (WittSubspaceNs122 dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod] <;> ring
      rw [hs]
      have h0 : 0 ≤ (K.Q : ℝ) ^ 13 + K.Q + 1 := by positivity
      have h_le_hyp_6364 : 0 ≤ (K.Q : ℝ) ^ 41 * K.lam ^ 2 := by positivity
      calc n * K.S.κ * (Fintype.card (WittSubspaceNs122 dep) * ((K.Q : ℝ) ^ 13 + 1) *
            ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * (2 * (K.Q : ℝ) ^ 13) *
              ((11 / 10) ^ 2 * ((K.Q : ℝ) ^ 13) ^ 2)) := by
            refine mul_le_mul hN.core_arithmetic_le_lem_758
                (mul_le_mul (mul_le_mul hc polynomial_rings_eq_lem_774 (by positivity) hQ.le) ?_
              (by positivity) (by positivity)) (by positivity) (by positivity)
            calc ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 ≤ (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2 :=
                  pow_le_pow_left₀ h0 hM 2
              _ = _ := by ring
        _ ≤ ((K.Q : ℝ) ^ 21 * K.lam / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 hN.core_arithmetic_le_lem_2252) h_le_hyp_6364]
  calc K.L * tac_step_4 K.S (absDef_20 K dep τ) 0 ≤ K.L * ((K.Q : ℝ) ^ 21 * K.lam / 2) :=
        mul_le_mul_of_nonneg_left hgd hN.core_arithmetic_lt_lem_774.le
    _ = (K.Q : ℝ) ^ 13 * K.L * ((K.Q : ℝ) ^ 8 * K.lam / 2) := by ring
    _ = _ := by rw [hN.core_arithmetic_eq_lem_2562]; ring

theorem combinatorics_graph_le_lem_2146 (hN : K.CoreArithmeticNs1444) (hS : WittSubspaceNs8 K dep τ) (matrix_linear_iff_lem_120 : CombinatoricsGraphNs294 K dep τ) (ω : ι → ℝ≥0) :
    tac_step_4 K.S (mvpolyPolyDef_720 K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam := by
  have hQ := hN.core_arithmetic_le_lem_6550
  have hc : (Fintype.card (WittSubspaceNs122 dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hM := combinatorics_graph_le_lem_628 K hN
  refine combinatorics_graph_le_of_abs_sum_lem K.S _ _ (fun x : MatrixLinearNs1586 dep => if x.2 then (K.Q : ℝ) ^ 13 + K.Q + 1 else 0) ?_
    (by have := hN.tendsto_eventually_lem_46; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [mvpolyPolyDef_720]
    · have hr : ((core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
        exact_mod_cast (matrix_linear_iff_lem_120.combinatorics_graph_mem_of_ideal_lem_6 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2.1
      calc ∑ j, |(mvpolyPolyDef_720 K dep τ ω ((β, true), j) : ℝ) - (0 : MatrixLinearNs1586 dep × Fin n → ℝ≥0) ((β, true), j)|
            ≤ ∑ j : Fin n, (IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) j : ℝ) :=
                Finset.sum_le_sum fun j _ => by
              rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
              simp only [mvpolyPolyDef_720]
              split_ifs
              · exact le_rfl
              · simp
        _ ≤ ((core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℕ) : ℝ) + n := sum_le_lem_1252 _ _
        _ ≤ _ := by simp only [if_true]; linarith [hN.core_arithmetic_le_lem_5030]
  · rw [card_eq_of_sum_lem]
    have h0 : 0 ≤ (K.Q : ℝ) ^ 13 + K.Q + 1 := by positivity
    have h_eq_hyp_7938 : 0 ≤ (K.Q : ℝ) ^ 28 * K.lam ^ 2 := by positivity
    calc n * K.S.κ * (Fintype.card (WittSubspaceNs122 dep) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * ((11 / 10) ^ 2 * ((K.Q : ℝ) ^ 13) ^ 2)) := by
          refine mul_le_mul hN.core_arithmetic_le_lem_758 (mul_le_mul hc ?_ (by positivity) hQ.le) (by positivity)
            (by positivity)
          calc ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 ≤ (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2 :=
                pow_le_pow_left₀ h0 hM 2
            _ = _ := by ring
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.lam) ^ 2 := by nlinarith [h_eq_hyp_7938]

theorem combinatorics_graph_le_lem_3028 (hN : K.CoreArithmeticNs1444) (hS : WittSubspaceNs8 K dep τ) (matrix_linear_iff_lem_120 : CombinatoricsGraphNs294 K dep τ) (ω : ι → ℝ≥0)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    tac_step_4 K.S (mvpolyPolyDef_720 K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.lam := by
  have hQ := hN.core_arithmetic_le_lem_6550
  have hc : (Fintype.card (WittSubspaceNs122 dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  refine combinatorics_graph_le_of_abs_sum_lem K.S _ _ (fun x : MatrixLinearNs1586 dep => if x.2 then 2 + (n : ℝ) else 0) ?_
    (by have := hN.tendsto_eventually_lem_46; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [mvpolyPolyDef_720, G.wt]
    · refine sum_le_lem_448 (by norm_num) (G.WittSubspaceNs122.coreArithmeticDef_96 β) _ fun j => ?_
      simp only [mvpolyPolyDef_720, G.wt, Pi.smul_apply, smul_eq_mul, if_true]
      by_cases hτ : ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
      · obtain ⟨-, -, h1, h2⟩ := matrix_linear_iff_lem_120.combinatorics_graph_mem_of_ideal_lem_6 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
        by_cases hj : (j : ℕ) = G.WittSubspaceNs122.coreArithmeticDef_96 β
        · simp only [hτ, hj, IsWittSubspaceLePred124, if_true]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, IsWittSubspaceLePred124, if_true, if_false, mul_zero]
          split_ifs <;> simp
      · have h0 : ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = 0 := (hω _).resolve_left hτ
        rw [if_neg hτ, h0]
        split_ifs <;> norm_num
  · rw [card_eq_of_sum_lem]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam ^ 2 := by positivity
    have hn2 : 2 + (n : ℝ) ≤ 11 / 10 * K.Q := by linarith [hN.core_arithmetic_le_lem_5030, hN.core_arithmetic_le_lem_2252]
    calc n * K.S.κ * (Fintype.card (WittSubspaceNs122 dep) * (2 + (n : ℝ)) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * ((11 / 10) ^ 2 * (K.Q : ℝ) ^ 2)) := by
          refine mul_le_mul hN.core_arithmetic_le_lem_758 (mul_le_mul hc ?_ (by positivity) hQ.le) (by positivity)
            (by positivity)
          calc (2 + (n : ℝ)) ^ 2 ≤ (11 / 10 * (K.Q : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hn2 2
            _ = _ := by ring
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam) ^ 2 := by nlinarith [h4]

theorem combinatorics_graph_le_lem_2846 {s t : WittSubspaceNs122 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : WittSubspaceNs122 dep) (b : Bool)
    (j : Fin n) : (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.WittSubspaceNs122.coreArithmeticDef_96 β then 1 else 0 := by
  unfold G.wt
  dsimp only
  split_ifs <;> simp [(hst β).1, (hst β).2]

theorem sum_le_lem_398 (hN : K.CoreArithmeticNs1444) (hS : WittSubspaceNs8 K dep τ) (N : ℕ) (s t : WittSubspaceNs122 dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    tac_step_4 K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧
      ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := by
  have hQ := hN.core_arithmetic_le_lem_6550
  have hc : (Fintype.card (WittSubspaceNs122 dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hcard : ∑ _x : MatrixLinearNs1586 dep, (1 : ℝ) = 2 * Fintype.card (WittSubspaceNs122 dep) := by
    simp [Fintype.card_prod] <;> ring
  constructor
  · refine combinatorics_graph_le_of_abs_sum_lem K.S _ _ (fun _ : MatrixLinearNs1586 dep => (N : ℝ)) ?_
        (by have := hN.tendsto_eventually_lem_46; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : MatrixLinearNs1586 dep × Fin n → ℝ≥0)
            ((β, b), j)|
            ≤ ∑ j : Fin n, if (j : ℕ) = G.WittSubspaceNs122.coreArithmeticDef_96 β then (N : ℝ) else 0 :=
                Finset.sum_le_sum fun j _ => by
              rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply,
                  smul_eq_mul,
                NNReal.coe_mul, NNReal.coe_natCast]
              calc (N : ℝ) * (G.wt dep s t ((β, b), j) : ℝ) ≤
                    N * (if (j : ℕ) = G.WittSubspaceNs122.coreArithmeticDef_96 β then 1 else 0) :=
                    mul_le_mul_of_nonneg_left (combinatorics_graph_le_lem_2846 dep hst β b j) (Nat.cast_nonneg N)
                _ = _ := by split_ifs <;> simp
        _ ≤ N := combinatorics_graph_le_of_sum_lem_6 (Nat.cast_nonneg N) _
    · have hs : ∑ _x : MatrixLinearNs1586 dep, (N : ℝ) ^ 2 = 2 * Fintype.card (WittSubspaceNs122 dep) * (N : ℝ) ^ 2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hs]
      have h2 : 0 ≤ (N : ℝ) ^ 2 * (K.Q : ℝ) ^ 2 * K.lam ^ 2 := by positivity
      calc n * K.S.κ * (2 * Fintype.card (WittSubspaceNs122 dep) * (N : ℝ) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam ^ 2) * (2 * K.Q * (N : ℝ) ^ 2) :=
            mul_le_mul hN.core_arithmetic_le_lem_758 (by gcongr) (by positivity) (by positivity)
        _ ≤ ((N : ℝ) * (9 / 10 * K.Q * K.lam)) ^ 2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x : ℝ) = ∑ α : MatrixLinearNs1586 dep, ∑ j : Fin n,
          (G.wt dep s t (α, j) : ℝ) :=
          Fintype.sum_prod_type _
      _ ≤ ∑ _α : MatrixLinearNs1586 dep, (1 : ℝ) := Finset.sum_le_sum fun α _ =>
          (Finset.sum_le_sum fun j _ => combinatorics_graph_le_lem_2846 dep hst α.1 α.2 j).trans
              (combinatorics_graph_le_of_sum_lem_6 zero_le_one _)
      _ = 2 * Fintype.card (WittSubspaceNs122 dep) := hcard
      _ ≤ 2 * K.Q := by linarith

end Laws

theorem combinatorics_graph_eq_lem_5568 : IsCoreArithmeticEqPred2186 := by
  intro _ h_lt_hyp_570 A n ι _ _ K dep τ hN hS
  have matrix_linear_iff_lem_120 := h_lt_hyp_570 K dep τ hN hS
  exact ⟨combinatorics_graph_le_lem_2026 K dep τ hN hS, combinatorics_graph_le_lem_276 K dep τ hN hS, combinatorics_graph_le_lem_2146 K dep τ hN hS matrix_linear_iff_lem_120,
    combinatorics_graph_le_lem_3028 K dep τ hN hS matrix_linear_iff_lem_120, fun N s t hst => sum_le_lem_398 K dep τ hN hS N s t hst⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
