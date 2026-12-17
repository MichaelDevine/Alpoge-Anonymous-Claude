module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.LogFinsetNs3
open Finset Real
open scoped Classical

variable {Ω₁ Ω₂ α β γ : Type}

def logDef_113 (p : ℝ) : ℝ := p - p * Real.log p

def auxDef_45 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (X : Ω₁ → ℤ) (Y : Ω₂ → ℤ) (R : ℝ) : ℝ :=
  μ₁.aux_sym_10912 (fun ω => R < |(X ω : ℝ)|) + μ₂.aux_sym_10912 (fun ω => R < |(Y ω : ℝ)|)

def finsetSumDef_136 (μ : aux_sym_4778 Ω₁) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (R : ℝ) : ℝ :=
  ∑ s ∈ ({1, -1} : Finset ℤ), ∑ l ∈ μ.supp.image lam, μ.aux_sym_10912 (fun ω => lam ω = l) *
    logDef_113 (μ.aux_sym_10912 (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ)) / μ.aux_sym_10912 (fun ω => lam ω = l))

def auxDef_2626 (ε : ℝ) (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
    (W : Ω₁ × Ω₂ → γ) : Prop :=
  μ₁.sumDef_69 ∧ μ₂.sumDef_69 ∧
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.aux_sym_10912 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.aux_sym_10912 fun ω => lam ω = l) ∧
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.aux_sym_10912 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.aux_sym_10912 fun ω => mu ω = l) ∧
  (μ₁.aux_decl_100 μ₂).auxDef_4843 W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) ∧
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.auxDef_13926 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.auxDef_13926 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) ∧
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.auxDef_13926 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.auxDef_13926 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W)

end AuxNs3019.AuxNs6261.LogFinsetNs3
