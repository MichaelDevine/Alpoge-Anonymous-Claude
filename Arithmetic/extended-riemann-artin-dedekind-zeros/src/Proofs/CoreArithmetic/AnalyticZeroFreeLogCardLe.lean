module

public import Proofs.CoreArithmetic.AnalyticZeroFreeArtinGaloisNs2076

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville

variable {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → WittSubspaceNs8 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (S α).convex_measure_eq_lem_2594} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

theorem log_card_le_lem_282 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS) (hq : ∀ α, Real.log (q α) ≤ sc.T) :
    4 * (sc.T ^ 40)⁻¹ ≤ 1 / 4 ∧ 1 / (ST.h : ℝ) ≤ 4 * (sc.T ^ 40)⁻¹ ∧ 2 / (ST.h : ℝ) ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      (∀ α, Real.log (Fintype.card (ZMod (ST.h * ST.D α))) ≤ ST.val_fld_3164.T) ∧
      ∀ α (d : ZMod (ST.h * ST.D α)), |(((-((P : ℤ) * (d.val : ℤ))) : ℤ) : ℝ)| ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have h_lt_hyp_1052 : 0 < sc.T ^ 40 := pow_pos val_fld_2864 40
  have hh : sc.T ^ 40 ≤ (ST.h : ℝ) := ST.prop_fld_1688
  have hinv : (ST.h : ℝ)⁻¹ ≤ (sc.T ^ 40)⁻¹ := inv_anti₀ h_lt_hyp_1052 hh
  have h_eq_hyp_1090 : 0 ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.mpr h_lt_hyp_1052.le
  have hP : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
  have h_eq_hyp_2530 : (sc.T ^ 40)⁻¹ * sc.T ^ 41 = sc.T := by
    rw [show sc.T ^ 41 = sc.T ^ 40 * sc.T by ring, ← mul_assoc, inv_mul_cancel₀ h_lt_hyp_1052.ne', one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h_norm_lt_hyp_22 : (16 : ℝ) ≤ sc.T ^ 40 :=
      calc (16 : ℝ) ≤ sc.T := by linarith
        _ ≤ sc.T ^ 40 := le_self_pow₀ val_fld_5822 (by norm_num)
    have : (sc.T ^ 40)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_norm_lt_hyp_22
    linarith
  · rw [one_div]; linarith
  · rw [div_eq_mul_inv]; linarith
  · intro α
    rw [ZMod.card, ST.val_fld_3396.2.2.2.2]
    have hpos : (0 : ℝ) < ((ST.h * ST.D α : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.h * ST.D α))
    have hle : ((ST.h * ST.D α : ℕ) : ℝ) ≤ (q α : ℝ) := by
      have h1 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ val_fld_5822
      have h2 : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
      calc ((ST.h * ST.D α : ℕ) : ℝ) = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by push_cast; ring
        _ ≤ (P : ℝ) * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
        _ = (P : ℝ) * ST.h * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.prop_fld_600 α
    have diff_on_diff_exists_lem_8 : Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤ Real.log (q α) := Real.log_le_log hpos hle
    linarith [hq α]
  · intro α d
    have core_arithmetic_eq_lem_15176 : (d.val : ℝ) ≤ (ST.h : ℝ) * ST.D α := by
      have := (ZMod.val_lt d).le
      exact_mod_cast this
    have hX : (0 : ℝ) ≤ (P : ℝ) * ST.h * ST.D α := by positivity
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    calc (P : ℝ) * (d.val : ℝ) ≤ (P : ℝ) * ((ST.h : ℝ) * ST.D α) := by gcongr
      _ = (P : ℝ) * ST.h * ST.D α := by ring
      _ ≤ 4 * sc.T * ((P : ℝ) * ST.h * ST.D α) := by nlinarith
      _ = 4 * (sc.T ^ 40)⁻¹ * ((P : ℝ) * ST.h * ST.D α * sc.T ^ 41) := by
        rw [show 4 * (sc.T ^ 40)⁻¹ * ((P : ℝ) * ST.h * ST.D α * sc.T ^ 41) =
          4 * ((P : ℝ) * ST.h * ST.D α) * ((sc.T ^ 40)⁻¹ * sc.T ^ 41) by ring, h_eq_hyp_2530]
        ring
      _ ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by gcongr; exact ST.prop_fld_600 α

end AnalyticZeroFree
