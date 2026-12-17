module
public import Proofs.Measure.MeasureIntegralFilter9
public import Proofs.Measure.MeasureMatrixTendsto12
import Proofs.Matrix.MatrixSubmoduleEnnrealEq7

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs2098
open aux_sym_279
variable {A : aux_sym_279} {σ : AuxNs4239}

theorem exp_log_eq_lem_16 {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  have hx' : 0 < |(x : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2 hx)
  rw [Rat.cast_zpow, abs_zpow, ← Real.log_zpow, Real.exp_log (zpow_pos hx' i)]

def matrixDef_238 (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem exp_log_lem_6 {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    matrixDef_16 (matrixDef_238 x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun k _ => by
  have hx₀ : x ≠ 0 := abs_pos.1 (one_pos.trans_le hx)
  have hL : 0 ≤ Real.log |(x : ℝ)| := Real.log_nonneg (by exact_mod_cast hx)
  simp only [matrixDef_238, Matrix.of_apply]
  split_ifs with h
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Rat.cast_mul, abs_mul, exp_log_eq_lem_16 hx₀, abs_of_pos hN',
      show Real.log N - a * Real.log |(x : ℝ)| = Real.log N + -a * Real.log |(x : ℝ)| by ring,
      Real.exp_add, Real.exp_log hN']
    gcongr
    have ha : a ≤ ((((k : ℕ) : ℤ) - r : ℤ) : ℝ) := by
      rw [h]
      exact (Int.le_ceil a).trans (by exact_mod_cast le_max_left _ _)
    have := mul_le_mul_of_nonneg_right ha hL
    push_cast at this ha ⊢
    linarith
  · rw [Rat.cast_zero, abs_zero]
    positivity

theorem aux_lem_27990 {z : A.M.F} {r : ℕ} (hz : aux_sym_10033.AuxNs2652 z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    aux_sym_9908 (matrixDef_238 x r a N) S (N • 1) (auxDef_3996 z r) (matrixDef_321 x r) := by
  rcases le_or_gt ⌈a⌉ (r : ℤ) with ha | ha
  swap
  ·
    have hbot : S ≤ ⊥ := by
      refine hS.trans (le_of_eq ?_)
      rw [hz.1 a]
      refine le_bot_iff.1 ((z.anti ?_).trans hz.2.2.le)
      exact_mod_cast Int.add_one_le_iff.2 ha
    exact aux_iff_lem_425.2 ⟨AuxStruct26.Sub.iff_of_matrix_lem_7.2 (hbot.trans bot_le), hbot.trans bot_le⟩
  refine aux_iff_lem_425.2 ⟨?_, ?_⟩
  · rw [auxDef_3996, aux_sym_10033.aux_sym_3244]
    refine le_iInf fun j => ?_
    rw [AuxStruct26.Sub.iff_of_matrix_lem_7]
    erw [AuxStruct26.Sub.aux_eq_lem_255]
    have e : @HMul.hMul (Matrix Unit (Fin (2 * r + 1)) ℚ) (Matrix (Fin (2 * r + 1)) Unit ℚ) (Matrix Unit Unit ℚ) _
        (fun _ i => @ite ℚ (i = j) (Classical.propDecidable _) 1 0) (matrixDef_238 x r a N) =
        (if ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-(r : ℤ)) then N * x ^ (-(((j : ℕ) : ℤ) - r)) else 0) • 1 := by
      ext u v
      erw [Matrix.mul_apply, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp [matrixDef_238]
    rw [e]
    split_ifs with hj
    ·
      have hle : z.step a ≤ z.step (((j : ℕ) : ℝ) - r) := by
        have key : ((j : ℕ) : ℝ) - r = ((max ⌈a⌉ (-(r : ℤ)) : ℤ) : ℝ) := by exact_mod_cast hj
        rcases le_total (-(r : ℤ)) ⌈a⌉ with h1 | h1
        · rw [key, max_eq_left h1, ← hz.1 a]
        · rw [key, max_eq_right h1, Int.cast_neg, Int.cast_natCast, hz.2.1]
          exact le_top
      refine AuxStruct26.Sub.aux_iff_lem_969.2 fun y hy => ?_
      rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_eq_lem_12521, aux_sym_324]
      exact (z.step _).1.smul_mem _ (AuxStruct26.Sub.aux_iff_lem_969.1 (hS.trans hle) y hy)
    · rw [zero_smul, AuxStruct26.Sub.matrix_eq_lem]
      exact le_top
  · have e : matrixDef_321 x r * matrixDef_238 x r a N = N • 1 := by
      ext u v
      have hi : (((max ⌈a⌉ (-(r : ℤ)) + r).toNat : ℕ) : ℤ) - r = max ⌈a⌉ (-(r : ℤ)) := by omega
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(max ⌈a⌉ (-(r : ℤ)) + r).toNat, by omega⟩]
      · simp only [matrixDef_321, matrixDef_238, Matrix.of_apply, hi, ite_true, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one]
        rw [zpow_neg, mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ hx), mul_one]
      · intro i _ aux_sym_8036
        simp only [matrixDef_238, Matrix.of_apply]
        rw [ite_eq_right fun h => aux_sym_8036 (Fin.ext (by simp only; omega)), mul_zero]
      · simp
    rw [e, sub_self, AuxStruct26.Sub.matrix_eq_lem]
    exact le_top

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem aux_lem_7901 (hl : σ.AuxNs322 lam) (hr : ∀ J, r J ≤ c * lam J) : σ.AuxNs322 fun J => 2 * r J + 1 :=
  (((hl.aux_lem_188 c).aux_lem_188 2).add (AuxNs4239.aux_lem_29520 σ)).mono fun J => by
    have := hr J
    omega

theorem eventually_filter_exists_of_tendsto_lem (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrixDef_16 (matrixDef_321 (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (|ξ| + 1), ?_⟩
  filter_upwards [hx.eventually (gt_mem_nhds (lt_add_one ξ)), σ.eventually_filter_lt_lem_2] with J aux_sym_5952 hu _ i
  have hL : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  rw [div_lt_iff₀ hu] at aux_sym_5952
  show |((x J ^ (((i : ℕ) : ℤ) - r J) : ℚ) : ℝ)| ≤ _
  rw [exp_log_eq_lem_16 (abs_pos.1 (one_pos.trans_le (h₁ J)))]
  refine Real.exp_le_exp.2 ?_
  have hi : (((i : ℕ) : ℤ) - r J : ℝ) ≤ r J := by
    have : ((i : ℕ) : ℝ) ≤ 2 * r J := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    push_cast
    linarith
  have hrc : (r J : ℝ) ≤ c * lam J := by exact_mod_cast hr J
  have hξ : ξ + 1 ≤ |ξ| + 1 := by linarith [le_abs_self ξ]
  push_cast
  calc (((i : ℕ) : ℝ) - r J) * Real.log |(x J : ℝ)| ≤ r J * Real.log |(x J : ℝ)| :=
        mul_le_mul_of_nonneg_right hi hL
    _ ≤ c * (lam J * Real.log |(x J : ℝ)|) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hrc hL
    _ ≤ c * ((|ξ| + 1) * σ.u J) :=
        mul_le_mul_of_nonneg_left (aux_sym_5952.le.trans (mul_le_mul_of_nonneg_right hξ hu.le)) c.cast_nonneg
    _ = c * (|ξ| + 1) * σ.u J := by ring

structure AuxNs6909 (σ : AuxNs4239) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  aux_sym_7777 : σ.AuxNs322 lam
  fin : ∀ J, A.AuxNs1526 (z J)
  int : ∀ J, aux_sym_10033.AuxNs2652 (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)

namespace AuxNs6909
variable (h : AuxNs6909 σ lam c z r x ξ)
def aux_sym_40 : AuxNs2098 A σ :=
  ⟨fun J => 2 * r J + 1, fun J => auxDef_3996 (z J) (r J), fun J => matrixDef_321 (x J) (r J),
    fun J => aux_lem_21374 (h.fin J) _, aux_lem_7901 h.aux_sym_7777 h.range, eventually_filter_exists_of_tendsto_lem h.range h.one_le h.lim⟩

theorem aux_le_lem_2612 (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.AuxNs457 (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : aux_sym_76 (ξ * b) (aux_sym_60 S hS) ≤ h.aux_sym_40 := by
  rw [aux_iff_lem_2019]
  refine ⟨fun J => matrixDef_238 (x J) (r J) (b * lam J) (expDef_84 (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => aux_lem_27990 (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim : Tendsto (fun J => Real.log 2 / σ.u J + b * (ξ - lam J * Real.log |(x J : ℝ)| / σ.u J))
      σ.𝒰 (𝓝 0) := by
    have := ((tendsto_const_nhds (x := Real.log 2)).div_atTop σ.aux_sym_6638).add
      (((tendsto_const_nhds (x := ξ)).sub h.lim).const_mul b)
    rwa [sub_self, mul_zero, add_zero] at this
  filter_upwards [lim.eventually (gt_mem_nhds hε), σ.eventually_filter_lt_lem_2] with J aux_sym_5952 hu k i
  refine (exp_log_lem_6 (h.one_le J) _ _ (aux_lt_lem_1351 _ _) k i).trans (Real.exp_le_exp.2 ?_)
  have hN := (abs_le.1 (log_le_lem_356 hu.le (ξ * b))).2
  have e : (Real.log 2 / σ.u J + b * (ξ - lam J * Real.log |(x J : ℝ)| / σ.u J)) * σ.u J =
      Real.log 2 + b * (ξ * σ.u J - lam J * Real.log |(x J : ℝ)|) := by
    field_simp
  have key := mul_lt_mul_of_pos_right aux_sym_5952 hu
  rw [e] at key
  linarith

theorem aux_le_lem_4444 : aux_sym_76 (ξ * -c) o ≤ h.aux_sym_40 :=
  h.aux_le_lem_2612 (-c) (fun _ => aux_sym_5968) fun J => by
    rw [← (h.int J).2.1]
    refine (z J).anti ?_
    have : (r J : ℝ) ≤ c * lam J := by exact_mod_cast h.range J
    linarith

theorem aux_sym_9527 : h.aux_sym_40.AuxNs6333 := ⟨ξ * c, by rw [← mul_neg]; exact h.aux_le_lem_4444⟩

theorem aux_le_lem_2273 {d : AuxNs273 A} (R : (aux_sym_376 d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).aux_sym_181 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toAuxStruct262.aux_sym_10069 (R.U h.aux_sym_40) ≤ μ := by
  obtain ⟨C, C0, hC⟩ := d.log_le_lem_195
  have bound : ∀ J, |C * (r J : ℝ) ^ 2 * Real.log (2 * r J)| ≤
      C * (((2 * r J + 1 : ℕ) : ℝ) * aux_sym_9945 (2 * r J + 1)) := fun J => by
    have l₀ : 0 ≤ Real.log (2 * (r J : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * r J)
    have hm : (r J : ℝ) ≤ ((2 * r J + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [(r J).cast_nonneg (α := ℝ)]
    have l₁ : Real.log (2 * (r J : ℝ)) ≤ Real.log (2 * ((2 * r J + 1 : ℕ) : ℝ)) := by
      rcases Nat.eq_zero_or_pos (r J) with e | e
      · rw [e, Nat.cast_zero, mul_zero, Real.log_zero]
        exact Real.log_nonneg (by push_cast; linarith)
      · exact Real.log_le_log (by positivity) (by linarith)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg C0 (sq_nonneg _)) l₀), mul_assoc, aux_sym_9945]
    refine mul_le_mul_of_nonneg_left ?_ C0
    calc (r J : ℝ) ^ 2 * Real.log (2 * r J)
        ≤ ((2 * r J + 1 : ℕ) : ℝ) ^ 2 * Real.log (2 * ((2 * r J + 1 : ℕ) : ℝ)) := by gcongr
      _ = _ := by ring
  have lim := hμ.add ((aux_lem_7901 h.aux_sym_7777 h.range).tendsto_nhds_lem_10 (.of_forall bound))
  rw [add_zero] at lim
  refine le_of_tendsto_of_tendsto ((h.aux_sym_9527.U R).2.2) lim ?_
  filter_upwards [σ.eventually_filter_lt_lem_2] with J hu
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hC _ _ _ (h.fin J) (h.int J) (h.one_le J)) hu.le
end AuxNs6909

end AuxNs2098
end aux_sym_4249
