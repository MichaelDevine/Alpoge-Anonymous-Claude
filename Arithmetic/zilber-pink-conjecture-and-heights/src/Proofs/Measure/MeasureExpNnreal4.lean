module
public import Proofs.Measure.MeasurableMeasureZmod67
public import Proofs.Metric.ZmodDistNnreal13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem aux_sym_4585.aux_lem_21635 {c c' : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {T' : ℝ} (hW : aux_sym_4585 c sc g T') (hT : 1 ≤ T')
    (hc : c' ≤ c) : aux_sym_4585 c' sc g T' := by
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := hW
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have h_step_45884 : 1 ≤ g.β * T' := one_le_mul_of_one_le_of_one_le hβ hT
  have p1 : T' ^ c' ≤ T' ^ c := pow_le_pow_right₀ hT hc
  have p2 : (g.β * T') ^ c' ≤ (g.β * T') ^ c := pow_le_pow_right₀ h_step_45884 hc
  refine ⟨h1, h2, p1.trans h3, p2.trans h4, p2.trans h5, aux_sym_10106, fun P hP => ?_, h_step_21241⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (T' ^ c)⁻¹ ≤ (T' ^ c')⁻¹ := inv_anti₀ (by positivity) p1
  gcongr

theorem nnreal_le_lem_23 (h : expNnrealDef_4) : ∃ c : ℕ, ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → aux_sym_4585 c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], AuxNs5949 sc.n a → g.AuxNs4445 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.AuxNs3805 sc q a) := by
  obtain ⟨cH, hH⟩ := h 1
  refine ⟨cH + 40, ?_⟩
  intro w sc g T' hT h_step_14050 hW hG hτ h_step_37521 a q _ ha h_step_23016 hle aux_sym_903 hq
  have h_step_49552 : 100 ≤ T' := sc.aux_sym_5686.trans hT
  have aux_sym_9572 : 1 ≤ T' := by linarith
  have aux_sym_4786 : 0 < T' := by linarith
  obtain ⟨hK, h_step_27655, h_step_54648, hlo, hΛ, -, -, -⟩ := id hW
  have h_step_10953 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < T') (by omega)).trans_le h_step_54648
  have h_step_45884 : 1 < g.β * T' := by nlinarith
  have h_step_16801 : 0 < g.β * T' := by linarith
  have h_step_46027 : (g.β * T') ^ cH ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ h_step_45884.le (by omega)
  have aux_sym_5665 : T' ^ cH ≤ T' ^ (cH + 40) := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_12965 : T' ^ (cH + 40) ≤ (g.β * T') ^ (cH + 40) :=
    pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_10953.le) _
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.aux_sym_7862 P hP).2
  have h_step_46660 : (T' / T'⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc T' ^ (2 * 20) ≤ (g.β * T') ^ (2 * 20) :=
          pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_10953.le) _
      _ ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ h_step_45884.le (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let sc' : AuxStruct286 :=
    { ω := sc.ω, n := sc.n, T := T', e := T'⁻¹, τ := (T'⁻¹ / T') ^ 4, G := T', lo := sc.lo, Y := sc.Y,
      aux_sym_7862 := sc.aux_sym_7862, aux_sym_1418 := sc.aux_sym_1418, log_fld_46 := sc.log_fld_46.trans hT, aux_sym_5686 := h_step_49552,
      aux_sym_10381 := le_rfl, aux_sym_1729 := inv_pos.2 aux_sym_4786, aux_sym_2272 := (one_div T').ge, aux_sym_3445 := by positivity,
      fld_2523 := le_rfl, fld_1990 := h_step_46660 }
  have hW' : aux_sym_4585 cH sc' g sc'.T := (aux_sym_4585.aux_lem_21635 hW aux_sym_9572 (by omega) : aux_sym_4585 cH sc g T')
  have h_step_9610 : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left h_step_46027 (pow_nonneg hY _)).trans aux_sym_903
  have hq' : (q : ℝ) ≤ Real.exp sc'.T := hq.trans (Real.exp_le_exp.2 hT)
  obtain ⟨J⟩ := hH w sc' g hW' a q ha h_step_23016 hle h_step_9610 hq'
  have hR : T' ^ cH ≤ sc.G := aux_sym_5665.trans (h_step_12965.trans hG)
  have hB : g.β * T' ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ h_step_10953.le (by omega)) (aux_sym_5665) (by positivity) (by positivity)
  have he : (T' ^ 1)⁻¹ ≤ sc.e := by rwa [pow_one]
  have hτ' : sc.τ ≤ (T' ^ (4 * 1 + 4))⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  obtain ⟨J', -⟩ := AuxNs1686.AuxStruct96.mono w J hR hB he hτ' he
  refine ⟨{ toAuxStruct96 := J', aux_sym_3831 := ha, le_one := hle, supp := ?_, hat := ?_, log_fld_15 := ?_ }⟩
  · intro m μ hμ
    obtain ⟨i, hi, h_step_27829⟩ : ∃ i < g.K, μ ∈ g.aux_sym_2084 i := by
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      exact hμ (h_step_23016.2 m μ aux_sym_8036)
    obtain ⟨h_step_19882, h_step_33373⟩ := h_step_27829
    have hη := g.fld_2681
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_step_33373
      _ ≤ g.β * T' := by gcongr; exact e2.trans h_step_27655
      _ < (g.β * T') ^ (cH + 40) := lt_self_pow₀ h_step_45884 (by omega)
      _ ≤ sc.lo := hlo
  · have h2 : (g.β * T') ^ 2 ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ h_step_45884.le (by omega)
    have h_step_45916 : 0 < g.β := by linarith
    have h_step_42554 : 10 * g.β ≤ (g.β * T') ^ (cH + 40) := by
      refine le_trans ?_ h2
      have h_step_23329 : (10 : ℝ) ≤ T' * T' := by nlinarith
      calc 10 * g.β = g.β * 10 := by ring
        _ ≤ g.β * (T' * T') := mul_le_mul_of_nonneg_left h_step_23329 h_step_45916.le
        _ ≤ (g.β * g.β) * (T' * T') :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h_step_45916.le h_step_10953.le) (by positivity)
        _ = (g.β * T') ^ 2 := by ring
    calc 10 * sc.Y ^ sc.n = g.β⁻¹ * (10 * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * T') ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * T') ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul h_step_37521 aux_sym_903 (by positivity) sc.aux_sym_3445.le
  · have aux_sym_2439 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    exact (Real.log_le_iff_le_exp aux_sym_2439).2 hq

end aux_sym_9833
