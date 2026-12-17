module
public import Proofs.Derivation.DerivationMatrixDet20

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.aux_sym_66
open Module aux_sym_4157 Filter aux_sym_5167.V.aux_sym_6479.AuxNs370

theorem aux_sym_5218 (𝒮 : AuxNs1802) : 0 ≤ 𝒮.η := by
  obtain ⟨i, aux_sym_5952, hm⟩ := ((𝒮.tendsto.eventually_gt_atTop 0).and 𝒮.mass).exists
  have hS : 0 ≤ ∑ q ∈ 𝒮.E i, Real.log (q : ℕ) :=
    Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  by_contra h
  nlinarith [mul_neg_of_neg_of_pos (not_le.mp h) aux_sym_5952]

theorem derivation_finset_le_lem (dichotomy : AuxNs6074) (mono : derivationFinsetDef_5) (step : derivationFinsetDef_4)
    (aux_sym_10276 : auxDef_3850) (space : AuxNs3730) (𝒮 : AuxNs1802) :
    ∀ (r : ℕ) (X : AuxNs1544 𝒮) (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K),
      X.AuxNs2493 Φ → X.derivationSubmoduleDef_10 v → X.aux_sym_5624 Φ v ≤ 𝒮.η := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro X Φ v hΦ aux_sym_6589
  by_contra hle
  have hlt := not_le.mp hle
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  obtain ⟨lam, h_step_54984⟩ : ∃ lam : ℝ, lam = (X.aux_sym_5624 Φ v - 𝒮.η) / (4 * ((r : ℝ) + 1)) := ⟨_, rfl⟩
  have aux_sym_6910 : 0 < lam := by rw [h_step_54984]; exact div_pos (by linarith) (by positivity)
  have hint : X.derivationDef_68 v := by
    refine aux_sym_10276 𝒮 X Φ r v lam aux_sym_6910 hΦ aux_sym_6589 ?_
    intro Φ' h_step_43071 hsub
    rcases dichotomy 𝒮 X Φ' r v (-2 * lam) h_step_43071 aux_sym_6589.1 lam aux_sym_6910 with aux_sym_4336 | hbasis
    · exfalso
      obtain ⟨X'', h_step_3463, r'', v'', h_step_13460, h_step_49367, hv'', hex⟩ := step 𝒮 X Φ' r v (-2 * lam) h_step_43071 aux_sym_6589 aux_sym_4336
      have h1 := ih r'' h_step_13460 X'' h_step_3463 v'' h_step_49367 hv''
      have h2 := mono 𝒮 X Φ Φ' r v hΦ h_step_43071 hsub aux_sym_6589.1
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have h3 : ((r : ℝ) + 1) * (-2 * lam) ≤ min (-2 * lam) ((r : ℝ) * (-2 * lam)) :=
        le_min (by nlinarith [mul_nonneg hr0 aux_sym_6910.le]) (by nlinarith)
      have h4 : ((r : ℝ) + 1) * (-2 * lam) = -((X.aux_sym_5624 Φ v - 𝒮.η) / 2) := by
        rw [h_step_54984]; field_simp; ring
      linarith
    · have h : -2 * lam + lam = -lam := by ring
      rwa [h] at hbasis
  exact hle (space 𝒮 X Φ r v hΦ aux_sym_6589.1 hint)

theorem aux_lem_21224 : auxDef_7134 := by
  intro aux_sym_8886 dichotomy mono step aux_sym_10276 space 𝒮 X Φ hΦ ε hε
  have hη := aux_sym_5218 𝒮
  have hD : X.derivationSubmoduleDef_10 X.D := (aux_sym_8886 𝒮).2 X
  rcases dichotomy 𝒮 X Φ X.s X.D (𝒮.η + ε / 2) hΦ hD.1 (ε / 2) (by positivity) with aux_sym_4336 | hbasis
  · exfalso
    obtain ⟨X', Φ', r', v', hr', h_step_43071, hv', hex⟩ := step 𝒮 X Φ X.s X.D _ hΦ hD aux_sym_4336
    have h1 := derivation_finset_le_lem dichotomy mono step aux_sym_10276 space 𝒮 r' X' Φ' v' h_step_43071 hv'
    have h0 : X.aux_sym_5624 Φ X.D = 0 := by simp [AuxNs1544.aux_sym_5624]
    have hs : (1 : ℝ) ≤ X.s := by exact_mod_cast Nat.one_le_of_lt hr'
    have aux_sym_2099 : min (𝒮.η + ε / 2) ((X.s : ℝ) * (𝒮.η + ε / 2)) = 𝒮.η + ε / 2 :=
      min_eq_left (by nlinarith)
    rw [h0, aux_sym_2099] at hex
    linarith
  · have h : 𝒮.η + ε / 2 + ε / 2 = 𝒮.η + ε := by ring
    rwa [h] at hbasis

end aux_sym_5167.V.aux_sym_6479.aux_sym_66
