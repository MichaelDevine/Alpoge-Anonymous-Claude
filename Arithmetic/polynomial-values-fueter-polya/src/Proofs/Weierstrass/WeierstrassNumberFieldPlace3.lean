module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly12
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix11

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 NumberField Real Module

noncomputable def logDef_3 (A : ℕ → ℕ) (d D : ℕ) : ℕ :=
  max 20 ⌈aux_sym_1300 d D (1 + 1 / 100) (A d * (1 + log D))⌉₊

def auxDef_4814 : Prop :=
  weierstrassNumberFieldFinrankDef_65 → weierstrassNumberFieldPrimeDef_18 → ∀ A : ℕ → ℕ,
    (∀ d, aux_sym_6738 d (1 / 100) (A d)) →
    weierstrassNumberFieldFinrankDef_56 (logDef_3 A) ∧ weierstrassPrimeDef_52 (logDef_3 A 1 1)

theorem log_of_number_field_finrank_lem {F : Type} [Field F] [NumberField F] {ε A : ℝ} (h : aux_sym_6738 (finrank ℚ F) ε A) :
    numberFieldDef_207 F (1 + ε) (A * (1 + log |(discr F : ℝ)|)) :=
  fun x hx hx1 => h F rfl x hx hx1

theorem aux_lem_27575 : auxDef_4814 := by
  intro hU hF A hA
  have key : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
      weierstrassRingHomComplexDef_3 W → p.Prime → logDef_3 A (finrank ℚ F) (discr F).natAbs < p →
      ¬ (p : ℤ) ∣ discr F → weierstrassMatrixZmodDef_3 W p := by
    intro F _ _ W p hΔ h_step_35176 hp hB hD
    let σ : F →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace F)).embedding
    have h_step_41701 : 20 ≤ p := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hB)
    have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast this
    have hcast : ((discr F).natAbs : ℝ) = |(discr F : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    refine hF F W p hΔ hp h_step_41701 hD
      (hU F (1 + 1 / 100) (A (finrank ℚ F) * (1 + log |(discr F : ℝ)|)) (by norm_num)
        (by norm_num) ?_ (log_of_number_field_finrank_lem (by exact_mod_cast hA (finrank ℚ F))) W σ p hΔ (h_step_35176 σ) hp ?_)
    · have : 0 ≤ log |(discr F : ℝ)| := log_nonneg hD1
      positivity
    · have h1 := lt_of_le_of_lt (le_max_right _ _) hB
      rw [← hcast]
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
  refine ⟨fun F _ _ W p hΔ h_step_35176 hp hB hD => key F W p hΔ h_step_35176 hp hB hD, ?_⟩
  intro W p hΔ h_step_35176 hp hB
  refine key ℚ W p hΔ h_step_35176 hp ?_ ?_
  · simpa [Module.finrank_self, NumberField.discr_rat] using hB
  · rw [NumberField.discr_rat]
    exact fun h => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)

end AuxNs3019
