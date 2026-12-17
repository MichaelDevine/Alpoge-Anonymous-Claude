module

public import Proofs.Measure.MeasureIntegralFilter2
public import Proofs.Measure.MeasureMatrixTendsto4
import Proofs.Matrix.MatrixSubmoduleEnnrealEq2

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
  rw [← Real.log_zpow, Real.exp_log (zpow_pos (by positivity) i), Rat.cast_zpow, abs_zpow]

def matrixDef_238 (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem exp_log_lem_6 {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    matrixDef_16 (matrixDef_238 x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun i _ => by
  have hx' : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [matrixDef_238, Matrix.of_apply]
  split_ifs with h
  · rw [Rat.cast_mul, abs_mul, exp_log_eq_lem_16 (abs_pos.1 (one_pos.trans_le hx)), abs_of_pos hN',
      sub_eq_add_neg (Real.log N), Real.exp_add, Real.exp_log hN', ← neg_mul]
    gcongr
    · exact Real.log_nonneg hx'
    · rw [h, Int.cast_neg, neg_le_neg_iff]
      exact (Int.le_ceil a).trans (Int.cast_le.2 (le_max_left _ _))
  · simpa using (Real.exp_pos _).le

theorem aux_lem_27990 {z : A.M.F} {r : ℕ} (hz : aux_sym_10033.AuxNs2652 z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    aux_sym_9908 (matrixDef_238 x r a N) S (N • 1) (auxDef_3996 z r) (matrixDef_321 x r) := fun w hw => by
  have col : ∀ i, aux_sym_47 A.M.W (matrixDef_238 x r a N) w i = matrixDef_238 x r a N i () • w () := fun i => by simp [aux_sym_9294]
  constructor
  · refine aux_sym_10005.aux_iff_lem_857.2 fun i => ?_
    rw [col, matrixDef_238, Matrix.of_apply]
    split_ifs with h
    · have le : z.step a ≤ z.step (((i : ℕ) : ℝ) - r) := by
        have e : ((i : ℕ) : ℝ) - r = (max ⌈a⌉ (-r) : ℤ) := by exact_mod_cast h
        rcases max_choice ⌈a⌉ (-r) with h' | h' <;> rw [e, h']
        · exact (hz.1 a).le
        · exact_mod_cast hz.2.1.ge.trans' le_top
      exact Submodule.smul_mem _ _ (le (hS hw))
    · rw [zero_smul]
      exact Submodule.zero_mem _
  · rcases le_or_gt a r with h | h
    · have h' : ⌈a⌉ ≤ r := Int.ceil_le.2 (by exact_mod_cast h)
      let j : Fin (2 * r + 1) := ⟨(max ⌈a⌉ (-r) + r).toNat, by omega⟩
      have hj : ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-r) := by simp only [j]; omega
      funext u
      rw [aux_eq_lem_12521, aux_sym_324, aux_sym_9294, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), col, smul_smul, matrixDef_238,
        Matrix.of_apply, ite_eq_left hj, matrixDef_321, mul_left_comm, ← zpow_add₀ hx, add_neg_cancel, zpow_zero, mul_one]
      · rfl
      · rw [col, matrixDef_238, Matrix.of_apply, ite_eq_right fun e => hi (Fin.ext (by omega)), zero_smul, _root_.smul_zero]
    · rw [aux_sym_10005.aux_sym_334.1 ((hz.aux_sym_7862.high a h).le (hS hw)), map_zero, map_zero, map_zero]

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem aux_lem_7901 (hl : σ.AuxNs322 lam) (hr : ∀ J, r J ≤ c * lam J) : σ.AuxNs322 fun J => 2 * r J + 1 :=
  (((hl.aux_lem_188 c).mono hr).aux_lem_188 2).add σ.aux_lem_29520

theorem eventually_filter_exists_of_tendsto_lem (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrixDef_16 (matrixDef_321 (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (ξ + 1), ?_⟩
  filter_upwards [hx.eventually_le_const (lt_add_one ξ), σ.eventually_filter_lt_lem_2] with J aux_sym_5952 hu k i
  have log : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  have le : ((((i : ℕ) : ℤ) - r J : ℤ) : ℝ) ≤ c * lam J := by
    have := i.2
    have := hr J
    exact_mod_cast (by omega : ((i : ℕ) : ℤ) - r J ≤ (c * lam J : ℕ))
  rw [matrixDef_321, exp_log_eq_lem_16 (abs_pos.1 (one_pos.trans_le (h₁ J))), Real.exp_le_exp]
  rw [div_le_iff₀ hu] at aux_sym_5952
  refine (mul_le_mul_of_nonneg_right le log).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left aux_sym_5952 c.cast_nonneg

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
  refine aux_iff_lem_2019.2 ⟨fun J => matrixDef_238 (x J) (r J) (b * lam J) (expDef_84 (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => aux_lem_27990 (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim := (σ.tendsto_nhds_lem_148 (ξ * b)).sub (h.lim.const_mul b)
  rw [mul_comm b ξ, sub_self] at lim
  filter_upwards [lim.eventually_le_const hε, σ.eventually_filter_lt_lem_2] with J aux_sym_5952 hu k i
  refine (exp_log_lem_6 (h.one_le J) _ _ (aux_lt_lem_1351 _ _) k i).trans (Real.exp_le_exp.2 ?_)
  rwa [← mul_div_assoc, ← sub_div, div_le_iff₀ hu, ← mul_assoc] at aux_sym_5952

theorem aux_le_lem_4444 : aux_sym_76 (ξ * -c) o ≤ h.aux_sym_40 :=
  h.aux_le_lem_2612 (-c) _ fun J => ((h.int J).aux_sym_7862.low _ (by
    rw [neg_mul, neg_le_neg_iff]
    exact_mod_cast h.range J)).ge

theorem aux_sym_9527 : h.aux_sym_40.AuxNs6333 := ⟨ξ * c, by simpa only [mul_neg] using h.aux_le_lem_4444⟩

theorem aux_le_lem_2273 {d : AuxNs273 A} (R : (aux_sym_376 d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).aux_sym_181 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toAuxStruct262.aux_sym_10069 (R.U h.aux_sym_40) ≤ μ := by
  obtain ⟨C, hC, h_step_27921⟩ := d.log_le_lem_195
  have err : Tendsto (fun J => C * (r J : ℝ) ^ 2 * Real.log (2 * r J) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine ((h.aux_sym_7777.aux_lem_188 c).mono h.range).tendsto_nhds_lem_10 (C := C) (.of_forall fun J => le_of_eq ?_)
    rw [show C * (r J : ℝ) ^ 2 * Real.log (2 * r J) = C * (r J * aux_sym_9945 (r J)) by rw [aux_sym_9945]; ring]
    exact abs_of_nonneg (mul_nonneg hC (mul_nonneg (r J).cast_nonneg (aux_le_lem_949 _)))
  refine le_of_tendsto_of_tendsto (h.aux_sym_9527.U R).2.2 (add_zero μ ▸ hμ.add err) ?_
  filter_upwards [σ.eventually_filter_lt_lem_2] with J hu
  rw [← add_div]
  gcongr
  exact h_step_27921 _ _ _ (h.fin J) (h.int J) (h.one_le J)
end AuxNs6909

end AuxNs2098
end aux_sym_4249
