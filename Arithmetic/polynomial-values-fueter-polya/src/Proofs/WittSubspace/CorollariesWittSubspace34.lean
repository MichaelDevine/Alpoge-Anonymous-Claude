module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part3
public import Proofs.AbelianHeights.CorollariesMatrixZmodExists

@[expose] public section

namespace Corollaries

open AbcStatement NumberField Real Module

noncomputable def wittSubspaceDef_34 (A : ℕ → ℕ) (d D : ℕ) : ℕ :=
  max 20 ⌈abelianHeightsDef_108 d D (1 + 1 / 100) (A d * (1 + log D))⌉₊

def IsDiscrFinrankAbsEqPred2 : Prop :=
  DiscrFinrankPrimeStruct10 → DiscrPrimeStruct6 → ∀ A : ℕ → ℕ,
    (∀ d, ArtinGaloisNs1958 d (1 / 100) (A d)) →
    DiscrFinrankPrimeStruct8 (wittSubspaceDef_34 A) ∧ IsPrimeNeZeroPred32 (wittSubspaceDef_34 A 1 1)

theorem discr_abs_prop_of_finrank_lem {F : Type} [Field F] [NumberField F] {ε A : ℝ} (h : ArtinGaloisNs1958 (finrank ℚ F) ε A) :
    IsAbelianHeightsNeZeroPred88 F (1 + ε) (A * (1 + log |(discr F : ℝ)|)) :=
  fun x hx hx1 => h F rfl x hx hx1

theorem discr_finrank_prime_ne_zero_lem : IsDiscrFinrankAbsEqPred2 := by
  intro hU hF A hA
  have key : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
      IsAbelianHeightsExistsPred52 W → p.Prime → wittSubspaceDef_34 A (finrank ℚ F) (discr F).natAbs < p →
      ¬ (p : ℤ) ∣ discr F → IsMatrixZmodExistsPred2 W p := by
    intro F _ _ W p hΔ h_step_hyp_39844 hp hB hD
    let σ : F →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace F)).embedding
    have h_le_hyp_11598 : 20 ≤ p := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hB)
    have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast this
    have hcast : ((discr F).natAbs : ℝ) = |(discr F : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    refine hF F W p hΔ hp h_le_hyp_11598 hD
      (hU F (1 + 1 / 100) (A (finrank ℚ F) * (1 + log |(discr F : ℝ)|)) (by norm_num)
        (by norm_num) ?_ (discr_abs_prop_of_finrank_lem (by exact_mod_cast hA (finrank ℚ F))) W σ p hΔ (h_step_hyp_39844 σ) hp ?_)
    · have : 0 ≤ log |(discr F : ℝ)| := log_nonneg hD1
      positivity
    · have h1 := lt_of_le_of_lt (le_max_right _ _) hB
      rw [← hcast]
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
  refine ⟨fun F _ _ W p hΔ h_step_hyp_39844 hp hB hD => key F W p hΔ h_step_hyp_39844 hp hB hD, ?_⟩
  intro W p hΔ h_step_hyp_39844 hp hB
  refine key ℚ W p hΔ h_step_hyp_39844 hp ?_ ?_
  · simpa [Module.finrank_self, NumberField.discr_rat] using hB
  · rw [NumberField.discr_rat]
    exact fun h => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)

end Corollaries
