module

public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureExpNnreal

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs5409

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem log_nnreal_le_lem_10 (hH : expNnrealDef_4) (a : ℕ) :
    ∃ cF : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_4585 cF sc g sc.T →
      (g.β * sc.T) ^ cF ≤ sc.G → sc.e = (sc.T ^ a)⁻¹ → g.β⁻¹ ≤ sc.τ →
      ∀ (b : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], AuxNs5949 sc.n b → g.AuxNs4445 b → (∀ m μ, b m μ ≤ 1) →
        sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q → Real.log q ≤ sc.T → Nonempty (w.AuxNs3805 sc q b) := by
  obtain ⟨cH, hS⟩ := hH a
  refine ⟨cH + 40, ?_⟩
  intro w sc g hW hG he h_step_37521 b q _ hb h_step_23016 hle aux_sym_903 h_step_7959
  have h_step_49552 : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have aux_sym_4786 : 0 < sc.T := by linarith
  obtain ⟨-, h_step_27655, h_step_54648, hlo, -, -, -, -⟩ := id hW
  have h_step_10953 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < sc.T) (by omega)).trans_le h_step_54648
  have h_step_45884 : 1 < g.β * sc.T := by nlinarith
  have h_step_16801 : 0 < g.β * sc.T := by linarith
  have h_step_46027 : (g.β * sc.T) ^ cH ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ h_step_45884.le (by omega)
  have aux_sym_5665 : sc.T ^ cH ≤ sc.T ^ (cH + 40) := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_12965 : sc.T ^ (cH + 40) ≤ (g.β * sc.T) ^ (cH + 40) :=
    pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_10953.le) _
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.aux_sym_7862 P hP).2
  have hW' : aux_sym_4585 cH sc g sc.T := aux_sym_4585.aux_lem_21635 hW aux_sym_9572 (by omega)
  have h_step_9610 : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left h_step_46027 (pow_nonneg hY _)).trans aux_sym_903
  have aux_sym_2439 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq' : (q : ℝ) ≤ Real.exp sc.T := (Real.log_le_iff_le_exp aux_sym_2439).1 h_step_7959
  obtain ⟨J⟩ := hS w sc g hW' b q hb h_step_23016 hle h_step_9610 hq'
  have hR : sc.T ^ cH ≤ sc.G := aux_sym_5665.trans (h_step_12965.trans hG)
  have hB : g.β * sc.T ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ h_step_10953.le (by omega)) aux_sym_5665 (by positivity) (by positivity)
  have aux_sym_7719 : (sc.T ^ a)⁻¹ ≤ sc.e := he.ge
  have hτ : sc.τ ≤ (sc.T ^ (4 * a + 4))⁻¹ := by
    have h1 := sc.fld_2523
    rw [he] at h1
    have h2 : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * a + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
      congr 2
      ring
    rwa [h2] at h1
  obtain ⟨J', -⟩ := AuxNs1686.AuxStruct96.mono w J hR hB aux_sym_7719 hτ aux_sym_7719
  refine ⟨{ toAuxStruct96 := J', aux_sym_3831 := hb, le_one := hle, supp := ?_, hat := ?_, log_fld_15 := h_step_7959 }⟩
  · intro m μ hμ
    obtain ⟨i, hi, h_step_27829⟩ : ∃ i < g.K, μ ∈ g.aux_sym_2084 i := by
      by_contra aux_sym_8036
      push_neg at aux_sym_8036
      exact hμ (h_step_23016.2 m μ aux_sym_8036)
    obtain ⟨h_step_19882, h_step_33373⟩ := h_step_27829
    have hη := g.fld_2681
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_step_33373
      _ ≤ g.β * sc.T := by gcongr; exact e2.trans h_step_27655
      _ < (g.β * sc.T) ^ (cH + 40) := lt_self_pow₀ h_step_45884 (by omega)
      _ ≤ sc.lo := hlo
  · have h2 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ h_step_45884.le (by omega)
    have h_step_45916 : 0 < g.β := by linarith
    have h_step_42554 : 10 * g.β ≤ (g.β * sc.T) ^ (cH + 40) := by
      refine le_trans ?_ h2
      have h_step_23329 : (10 : ℝ) ≤ sc.T * sc.T := by nlinarith
      calc 10 * g.β = g.β * 10 := by ring
        _ ≤ g.β * (sc.T * sc.T) := mul_le_mul_of_nonneg_left h_step_23329 h_step_45916.le
        _ ≤ (g.β * g.β) * (sc.T * sc.T) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h_step_45916.le h_step_10953.le) (by positivity)
        _ = (g.β * sc.T) ^ 2 := by ring
    calc 10 * sc.Y ^ sc.n = g.β⁻¹ * (10 * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * sc.T) ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul h_step_37521 aux_sym_903 (by positivity) sc.aux_sym_3445.le

end aux_sym_10207.aux_sym_5838.AuxNs5409
