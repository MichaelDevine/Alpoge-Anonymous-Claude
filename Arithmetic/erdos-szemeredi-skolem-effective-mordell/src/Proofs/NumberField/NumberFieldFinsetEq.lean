module
public import Proofs.NumberField.NumberFieldPlaceFinrankDefs2
public import Proofs.NumberField.NumberFieldFinsetListEq

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.NumberFieldFinsetNs6
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)

theorem aux_eq_lem_13649 (σ τ₁ τ₂ : AuxNs343 K) (f : AuxNs343 K → ℝ) (h₁ : τ₁.A' = σ.A') (aux_sym_8036 : σ.A'.Nonempty)
    (h₂ : τ₂.A' = ∅) : AuxNs343.aux_sym_181 σ τ₁ τ₂ f = f τ₁ := by
  have hc : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast aux_sym_8036.card_pos.ne'
  simp [AuxNs343.aux_sym_181, h₁, h₂, hc]

theorem aux_le_lem_6075 (σ τ₁ τ₂ : AuxNs343 K) (ε : ℝ) (hε : 0 ≤ ε) (hs : AuxNs343.AuxNs57 P A C σ τ₁ τ₂)
    (hnc : ¬ AuxNs343.auxDef_2616 P A B C σ τ₁ τ₂ ε)
    (h_step_7159 : 0 ≤ σ.aux_sym_7170 P B C - AuxNs343.aux_sym_181 σ τ₁ τ₂ (AuxNs343.aux_sym_7170 P B C)) :
    ε * (σ.aux_sym_3103 P B C - AuxNs343.aux_sym_181 σ τ₁ τ₂ (AuxNs343.aux_sym_3103 P B C)) ≤
      σ.aux_sym_7170 P B C - AuxNs343.aux_sym_181 σ τ₁ τ₂ (AuxNs343.aux_sym_7170 P B C) := by
  by_contra hlt
  push Not at hlt
  by_cases hg : AuxNs343.aux_sym_181 σ τ₁ τ₂ (AuxNs343.aux_sym_3103 P B C) < σ.aux_sym_3103 P B C
  · exact hnc ⟨hs, hlt.le, Or.inl hg⟩
  · push Not at hg
    have : ε * (σ.aux_sym_3103 P B C - AuxNs343.aux_sym_181 σ τ₁ τ₂ (AuxNs343.aux_sym_3103 P B C)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε (by linarith)
    linarith

theorem aux_lem_4622 (σ : AuxNs343 K) (ε κ : ℝ) (R₀ : ℕ) (hσ : σ.auxDef_8551 P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) :
    ε * (σ.aux_sym_3103 P B C - (⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ : AuxNs343 K).aux_sym_3103 P B C) <
      σ.aux_sym_7170 P B C - (⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ : AuxNs343 K).aux_sym_7170 P B C := by
  set τ₁ : AuxNs343 K := ⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ with hτ₁
  set τ₂ : AuxNs343 K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ with hτ₂
  have aux_sym_6589 := hσ.1
  have hs : AuxNs343.AuxNs57 P A C σ τ₁ τ₂ :=
    NumberFieldFinsetNs5.aux_lem_2940 P A C σ aux_sym_6589 q τ₂ rfl le_rfl le_rfl le_rfl le_rfl
  have hnc := hσ.2.2.2 τ₁ τ₂
  have hm : ∀ f : AuxNs343 K → ℝ, AuxNs343.aux_sym_181 σ τ₁ τ₂ f = f τ₁ := fun f =>
    aux_eq_lem_13649 σ τ₁ τ₂ f rfl aux_sym_6589.2.1 rfl
  by_contra hle
  push Not at hle
  refine hnc ⟨hs, by rw [hm, hm]; exact hle, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, q, hq, rfl⟩⟩

end AuxNs3019.AuxNs6261.NumberFieldFinsetNs6
