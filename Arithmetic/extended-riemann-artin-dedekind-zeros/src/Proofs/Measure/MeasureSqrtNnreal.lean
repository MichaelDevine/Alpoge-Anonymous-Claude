module

public import Proofs.Measure.MeasureExpLogDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureSqrtNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

def sqrtCardDef : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {S' : ℝ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 → 1 ≤ (Fintype.card (aux_sym_4585 Φ β r) : ℝ) → 0 ≤ S' →
    S' ≤ Fintype.card (aux_sym_4585 Φ β r) * sc.T ^ (1 / 1000 : ℝ) →
    2 / (aux_sym_9400 h * aux_sym_3513 β r) + 2 * aux_sym_9833.aux_sym_406 (Fintype.card (aux_sym_4585 Φ β r) * sc.T ^ (-10 : ℝ)) S' ≤
      C * aux_sym_7357.aux_decl_302 sc 8 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))

theorem aux_lem_12713 : sqrtCardDef := by
  refine ⟨1, 6, by norm_num, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc S' h_step_48821 hR hM1 hS0 hS
  set M : ℝ := (Fintype.card (aux_sym_4585 Φ β r) : ℝ) with h_step_20107
  set T := sc.T with h_step_53689
  have h_step_49552 : (100 : ℝ) ≤ T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_7333 : 0 ≤ M := by linarith
  have h_step_26114 : M ≤ T ^ (1 : ℝ) :=
    hR.card_le.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  have h_step_6216 : T ≤ h := by simpa using hR.env.aux_sym_10381
  have ha : 2 / (aux_sym_9400 h * aux_sym_3513 β r) ≤ 2 / T := by
    rcases Nat.eq_zero_or_pos (aux_sym_3513 β r) with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero, div_zero]
      positivity
    · have hρ : (1 : ℝ) ≤ (aux_sym_3513 β r : ℝ) := by exact_mod_cast hpos
      have hle : T ≤ aux_sym_9400 h * aux_sym_3513 β r := by
        unfold aux_sym_9400
        nlinarith [mul_nonneg (le_trans aux_sym_4786.le h_step_6216) (sub_nonneg.2 hρ)]
      exact div_le_div_of_nonneg_left (by norm_num) aux_sym_4786 hle
  have h_step_31128 : 0 ≤ M * T ^ (-10 : ℝ) := mul_nonneg aux_sym_7333 (Real.rpow_nonneg aux_sym_4786.le _)
  have hτ : M * T ^ (-10 : ℝ) ≤ T ^ (-9 : ℝ) := by
    calc M * T ^ (-10 : ℝ) ≤ T ^ (1 : ℝ) * T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right h_step_26114 (Real.rpow_nonneg aux_sym_4786.le _)
      _ = T ^ (-9 : ℝ) := by rw [← Real.rpow_add aux_sym_4786]; norm_num
  have aux_sym_4030 : (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ T ^ (-6 : ℝ) := by
    calc (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_step_31128 hτ (by norm_num)
      _ = T ^ (-27 / 4 : ℝ) := by rw [← Real.rpow_mul aux_sym_4786.le]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hS2 : S' ≤ T ^ (2 : ℝ) := by
    calc S' ≤ M * T ^ (1 / 1000 : ℝ) := hS
      _ ≤ T ^ (1 : ℝ) * T ^ (1 : ℝ) :=
          mul_le_mul h_step_26114 (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)) (Real.rpow_nonneg aux_sym_4786.le _)
            (Real.rpow_nonneg aux_sym_4786.le _)
      _ = T ^ (2 : ℝ) := by rw [← Real.rpow_add aux_sym_4786]; norm_num
  have h_step_24743 : M * T ^ (-10 : ℝ) * S' ≤ T ^ (-6 : ℝ) := by
    calc M * T ^ (-10 : ℝ) * S' ≤ T ^ (-9 : ℝ) * T ^ (2 : ℝ) :=
          mul_le_mul hτ hS2 hS0 (Real.rpow_nonneg aux_sym_4786.le _)
      _ = T ^ (-7 : ℝ) := by rw [← Real.rpow_add aux_sym_4786]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)), ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have hk : aux_sym_9833.aux_sym_406 (M * T ^ (-10 : ℝ)) S' ≤ 2 * T ^ (-3 : ℝ) := by
    unfold aux_sym_9833.aux_sym_406
    calc Real.sqrt (3 * (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) + M * T ^ (-10 : ℝ) * S')
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := by
          apply Real.sqrt_le_sqrt; rw [hsq]; linarith
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq (by positivity)
  have h3 : T ^ (-3 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hinv : T ^ (-1 : ℝ) = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have he : T ^ (-1 : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 8 := by
    show T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 8))
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have he0 : 0 ≤ aux_sym_7357.aux_decl_302 sc 8 := le_trans (Real.rpow_nonneg aux_sym_4786.le _) he
  have h_step_35520 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM1
  have h_step_44630 : 2 / T = 2 * T ^ (-1 : ℝ) := by rw [hinv]; ring
  calc 2 / (aux_sym_9400 h * aux_sym_3513 β r) + 2 * aux_sym_9833.aux_sym_406 (M * T ^ (-10 : ℝ)) S'
      ≤ 2 / T + 2 * (2 * T ^ (-3 : ℝ)) := add_le_add ha (by linarith [hk])
    _ ≤ 6 * aux_sym_7357.aux_decl_302 sc 8 := by rw [h_step_44630]; nlinarith
    _ = 6 * aux_sym_7357.aux_decl_302 sc 8 * 1 := by ring
    _ ≤ 6 * aux_sym_7357.aux_decl_302 sc 8 * Real.sqrt M := mul_le_mul_of_nonneg_left h_step_35520 (by positivity)

end aux_sym_10207.AuxNs200.MeasureSqrtNs
