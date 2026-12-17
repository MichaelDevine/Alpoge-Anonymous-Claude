module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Finset.LogFinsetCardNonempty

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs2771

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q Q : ℕ} [NeZero q] [NeZero Q] {a : ℕ → ℝ → ℝ≥0}

theorem aux_le_lem_9675 (hT : auxDef_12108 sc) (J : w.AuxNs3805 sc Q a) :
    integralNnrealFinsetDef sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have h_step_40752 : 1 ≤ sc.Y := by linarith [sc.aux_le_lem_6323]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, lt_of_lt_of_le (J.supp m μ h).2 sc.aux_le_lem_5434⟩
  exact (log_le_of_measurable_nnreal_lem_2 J.aux_sym_3831.1 J.le_one h_step_40752 hs).trans hT.2.1

theorem aux_le_lem_5477 (hT : auxDef_12108 sc) : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
  Real.one_le_rpow (by linarith [sc.aux_sym_5686]) (by norm_num)

theorem aux_le_lem_6222 (hT : auxDef_12108 sc) : 100 * sc.e * sc.T ≤ 1 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h2 : sc.T ^ (-20 : ℝ) ≤ sc.T ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h3 : sc.T ^ (-2 : ℝ) = (sc.T ^ 2)⁻¹ := by
    rw [Real.rpow_neg aux_sym_4786.le]
    norm_cast
  have he : sc.e ≤ (sc.T ^ 2)⁻¹ := hT.2.2.trans (h2.trans h3.le)
  have h_step_14050 : sc.e * sc.T ≤ sc.T⁻¹ := by
    calc sc.e * sc.T ≤ (sc.T ^ 2)⁻¹ * sc.T := mul_le_mul_of_nonneg_right he aux_sym_4786.le
      _ = sc.T⁻¹ := by field_simp
  have hinv : 100 * sc.T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one aux_sym_4786]
    exact sc.aux_sym_5686
  nlinarith [h_step_14050, hinv]

theorem le_of_zmod_lem_71 (hT : auxDef_12108 sc) (J : w.AuxNs3805 sc Q a) {X : aux_sym_1797 → ZMod Q} (hX : AuxNs2909 X) :
    aux_sym_2804 (J.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h := (abs_le.mp (AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w J hX)).2
  have hg := aux_le_lem_9675 hT J
  have h1 := aux_le_lem_5477 hT
  have h_step_40367 := aux_le_lem_6222 hT
  linarith

theorem le_of_zmod_lem_68 (hT : auxDef_12108 sc) (J : w.AuxNs3805 sc Q a) {ζ : ZmodDistLogStruct2 w sc q a} (hζ : ZmodNnrealStruct ζ)
    {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) : aux_sym_2804 (ζ.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h := (abs_le.mp (hζ.aux_sym_9005 X hX)).2
  have hg := aux_le_lem_9675 hT J
  have h1 := aux_le_lem_5477 hT
  have aux_sym_9572 : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith [sc.aux_sym_5686])]
    linarith [sc.aux_sym_5686]
  linarith

end aux_sym_10207.aux_sym_7357.AuxNs2771
