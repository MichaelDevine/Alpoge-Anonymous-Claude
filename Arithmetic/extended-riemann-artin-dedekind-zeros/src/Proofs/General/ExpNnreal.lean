module

public import Proofs.Measure.MeasureZmodDistDefs2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.ExpNnrealNs3

open aux_sym_9833

def auxDef_10031 (Hn : ℝ) {k : ℕ} (u : Fin k) : ℤ := ⌊Hn⌋ + 1 + (u : ℕ)

theorem aux_injective_lem_183 (Hn : ℝ) {k : ℕ} : Function.Injective (auxDef_10031 Hn (k := k)) := by
  intro u v huv
  unfold auxDef_10031 at huv
  exact Fin.ext (by omega)

theorem aux_lt_lem_404 (Hn : ℝ) {k : ℕ} (u : Fin k) : Hn < (auxDef_10031 Hn u : ℝ) := by
  unfold auxDef_10031
  have h1 := Int.lt_floor_add_one Hn
  have h2 : (0 : ℝ) ≤ ((u : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast
  linarith

theorem aux_le_lem_199 {Hn : ℝ} (h_step_38948 : 1 ≤ Hn) {k : ℕ} (u : Fin k) : 2 ≤ auxDef_10031 Hn u := by
  unfold auxDef_10031
  have : (1 : ℤ) ≤ ⌊Hn⌋ := Int.le_floor.2 (by exact_mod_cast h_step_38948)
  omega

theorem aux_le_lem_4248 {Hn : ℝ} (h_step_38948 : 1 ≤ Hn) {k : ℕ} (u : Fin k) :
    |((auxDef_10031 Hn u : ℤ) : ℝ)| ≤ Hn + k := by
  have h2 := aux_le_lem_199 h_step_38948 u
  have hpos : (0 : ℝ) ≤ ((auxDef_10031 Hn u : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ auxDef_10031 Hn u)
  rw [abs_of_nonneg hpos]
  unfold auxDef_10031
  have h1 := Int.floor_le Hn
  have hu : ((u : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast u.isLt
  push_cast
  linarith

theorem le_of_exp_lem_13 {g : aux_sym_6503} {K : ℤ} (hr : Real.exp (K * g.η) ≤ 1.9) {i : ℕ} (hi : i < K.toNat)
    {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i) : g.β ≤ μ ∧ μ ≤ 19 / 10 * g.β := by
  have hβ := g.fld_2271
  have hη := g.fld_2681
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hμ
  constructor
  · have h1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le)
    nlinarith
  · have h_step_47289 : ((i : ℝ) + 1) ≤ (K : ℝ) := by
      have : ((i : ℤ) + 1) ≤ K := by omega
      exact_mod_cast this
    have h2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (K * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h_step_47289 hη.le)
    have h3 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * 1.9 :=
      mul_le_mul_of_nonneg_left (h2.trans hr) hβ.le
    have h4 : μ ≤ g.β * 1.9 := by
      have := hμ.2
      push_cast at this
      linarith
    norm_num at h4 ⊢
    linarith

theorem aux_sym_6813 {c c₀ : ℕ} {Θ : ℝ} (hΘ : 12 ≤ Θ) (hc : 2 * c + 2 ≤ c₀) (M k : ℕ) {h hi ϖ T : ℝ} (t : ℝ≥0)
    (h_step_5248 : 0 ≤ hi) (hhi : hi ≤ 2 * h) (hϖ : 0 ≤ ϖ) (hT : 0 < T) :
    (12 * Θ) ^ c * M * (k * hi * t * ϖ + hi ^ 2 + M * k ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k ^ 2 * (t : ℝ) ^ 2 / T) ≤
      Θ ^ c₀ * M * (k * h * t * ϖ + h ^ 2 + M * k ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k ^ 2 * (t : ℝ) ^ 2 / T) := by
  have hh : 0 ≤ h := by linarith
  have a1 : 0 ≤ (k : ℝ) * h * t * ϖ := by positivity
  have h_step_17768 : (k : ℝ) * hi * t * ϖ ≤ 2 * ((k : ℝ) * h * t * ϖ) := by
    have : (k : ℝ) * hi * t * ϖ = hi * ((k : ℝ) * t * ϖ) := by ring
    have h2 : (k : ℝ) * h * t * ϖ = h * ((k : ℝ) * t * ϖ) := by ring
    have h0 : 0 ≤ (k : ℝ) * t * ϖ := by positivity
    rw [this, h2]
    nlinarith
  have a2 : hi ^ 2 ≤ 4 * h ^ 2 := by nlinarith
  have a3 : 0 ≤ (M : ℝ) * k ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have aux_sym_6438 : 0 ≤ (k : ℝ) ^ 2 * (t : ℝ) ^ 2 / T := div_nonneg (by positivity) hT.le
  set S := (k : ℝ) * h * t * ϖ + h ^ 2 + M * k ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k ^ 2 * (t : ℝ) ^ 2 / T with hS
  have hS0 : 0 ≤ S := by positivity
  have aux_sym_7472 : (k : ℝ) * hi * t * ϖ + hi ^ 2 + M * k ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k ^ 2 * (t : ℝ) ^ 2 / T ≤ 4 * S := by
    rw [hS]
    nlinarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have hp1 : (12 : ℝ) ^ c ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
  have hp2 : Θ ^ (2 * c + 2) ≤ Θ ^ c₀ := pow_le_pow_right₀ h_step_36657 hc
  have hp3 : (4 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have aux_sym_5406 : 4 * (12 * Θ) ^ c ≤ Θ ^ c₀ := by
    have e : Θ ^ (2 * c + 2) = Θ ^ 2 * Θ ^ c * Θ ^ c := by ring
    rw [mul_pow]
    have h_step_41210 : 0 ≤ Θ ^ c := by positivity
    calc 4 * ((12 : ℝ) ^ c * Θ ^ c) ≤ Θ ^ 2 * (Θ ^ c * Θ ^ c) := by
          have : (12 : ℝ) ^ c * Θ ^ c ≤ Θ ^ c * Θ ^ c := mul_le_mul_of_nonneg_right hp1 h_step_41210
          have h12 : 0 ≤ (12 : ℝ) ^ c * Θ ^ c := by positivity
          nlinarith
      _ = Θ ^ (2 * c + 2) := by rw [e]; ring
      _ ≤ Θ ^ c₀ := hp2
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ (12 * Θ) ^ c * M := by positivity
  calc (12 * Θ) ^ c * M * ((k : ℝ) * hi * t * ϖ + hi ^ 2 + M * k ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k ^ 2 * (t : ℝ) ^ 2 / T)
      ≤ (12 * Θ) ^ c * M * (4 * S) := mul_le_mul_of_nonneg_left aux_sym_7472 hX
    _ = (4 * (12 * Θ) ^ c) * M * S := by ring
    _ ≤ Θ ^ c₀ * M * S := by
        apply mul_le_mul_of_nonneg_right _ hS0
        exact mul_le_mul_of_nonneg_right aux_sym_5406 hM

end aux_sym_10207.aux_sym_5838.ExpNnrealNs3
