module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPoly190

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_prop_lem_2400 (h_step_hyp_52744 : IsMatrixLinearLtPred74)
    (hdesc : ∀ g M : ℕ, IsMvpolyPolySubmoduleLtPred g M)
    (h_step_hyp_26878 : ∀ (g M : ℕ) (hM : 0 < M), IsMvpolyPolyCoprimeIffPred g M hM)
    (h_step_hyp_4406 : IsMatrixLinearLtPred72) (h_step_hyp_41630 : IsMatrixLinearExistsPred310)
    (hB : IsPolynomialRingsExistsPred38) (hχ : IsMatrixExistsPred114) (hT : IsCoprimeLtPred2)
    (core_arithmetic_eq_lem_15176 : IsMatrixNeZeroPred6) (h_step_hyp_50286 : IsMatrixExistsPred150) (mvpoly_poly_supp_mem_lem_114 : IsNormLtPred2)
    (h_step_hyp_24966 : IsMatrixLinearLePred14) (hhom : IsMvpolyPolyMatrixEqZeroPred12)
    (hprime : IsMatrixPrimeEqPred) (h_step_hyp_28724 : IsMvpolyPolyMatrixExistsPred126) (h_eq_hyp_1596 : MvpolyPolyIdealStruct134)
    (h_step_hyp_14460 : MvpolyPolyIdealStruct70) (witt_subspace_eq_zero_lem_174 : IsMatrixLinearLtPred8) : IsMatrixLinearExistsPred638 := by
  intro g
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun M hM _ => witt_subspace_eq_zero_lem_174 M hM⟩
  obtain ⟨M₁, hM₁, h₁⟩ := h_step_hyp_41630 hB hχ hT core_arithmetic_eq_lem_15176 h_step_hyp_50286 mvpoly_poly_supp_mem_lem_114 g
  refine ⟨2 * M₁, by positivity, fun M hM hdvd => ?_⟩
  have h_step_hyp_43548 : 2 ∣ M := Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd
  have h2 : 2 ≤ M := Nat.le_of_dvd hM h_step_hyp_43548
  exact h_step_hyp_24966 hhom hprime h_step_hyp_28724 h_eq_hyp_1596 h_step_hyp_14460 g M hM hg h2 h_step_hyp_43548
    (h₁ M hM (Dvd.dvd.trans ⟨2, by ring⟩ hdvd)
      (h_step_hyp_4406 h_step_hyp_52744 g M hM (hdesc g M) (h_step_hyp_26878 g M hM)))

theorem core_arithmetic_prop_lem_2680 (h_le_hyp_8720 : IsPolynomialRingsLtPred58)
    (hcyc : IsCoprimeExistsPred22) (hbij : IsCoprimeExistsPred28) (mvpoly_poly_supp_mem_lem_114 : IsNormLtPred2)
    (hrefl : IsMatrixEqPred62) (h_step_hyp_20032 : IsPolynomialRingsLtPred62) (schemes_curves_eq_lem_3492 : PolynomialRingsStruct22)
    (hconj : IsMatrixLinearExistsPred638)
    (hN : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → IsMvpolyPolyMatrixExistsPred110 g M hM)
    (hB : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ∃ N₁ : ℕ, 0 < N₁ ∧ IsMvpolyPolyMatrixExistsPred22 g M hM N₁) : IsPolynomialRingsExistsPred408 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hconj g
  obtain ⟨M₂, hM₂, h₂⟩ := hN g
  obtain ⟨M₃, h_eq_hyp_1848, h₃⟩ := hB g
  refine ⟨M₁ * M₂ * M₃, by positivity, fun M hM hdvd => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂, by ring⟩ hdvd
  obtain ⟨N₁, hN₁, hb⟩ := h₃ M hM d₃
  exact ⟨N₁, hN₁, h_le_hyp_8720 hcyc hbij mvpoly_poly_supp_mem_lem_114 hrefl g M hM N₁ (h_step_hyp_20032 hcyc schemes_curves_eq_lem_3492 g M hM (h₁ M hM d₁))
    (h₂ M hM d₂) hb⟩

end Arithmetic2.AbelianHeights
