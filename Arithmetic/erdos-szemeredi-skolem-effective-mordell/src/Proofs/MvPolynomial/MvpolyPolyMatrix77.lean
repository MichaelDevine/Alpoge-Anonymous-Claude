module
public import Proofs.MvPolynomial.MvpolyPolyMatrix15

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

def mvpolyIdealComplexDef_19 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ h : MvPolynomial ι ℂ, h ∉ P → ∃ (d : ℕ) (𝒢 : AuxNs6719 ι d), 𝒢.aux_decl_163 P h

def mvpolyIdealComplexDef_54 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : AuxNs6719 ι d), P.IsPrime → 𝒢.aux_decl_163 P h →
      zeroLocus ℂ P ⊆ closure (zeroLocus ℂ P ∩ {x | eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0})

def mvpolyComplexEvalDef_36 : Prop :=
  ∀ (d : ℕ) (D : MvPolynomial (Fin d) ℂ), D ≠ 0 → IsConnected {s : Fin d → ℂ | eval s D ≠ 0}

def mvpolyComplexDerivDef : Prop :=
  ∀ (d : ℕ) (D : MvPolynomial (Fin d) ℂ) (q : (Fin d → ℂ) → ℂ) (e : ℕ) (C : ℝ), D ≠ 0 →
    ContinuousOn q {s | eval s D ≠ 0} →
    (∀ s v : Fin d → ℂ, eval s D ≠ 0 → DifferentiableAt ℂ (fun z : ℂ => q (s + z • v)) 0) →
    (∀ s : Fin d → ℂ, eval s D ≠ 0 → ‖q s‖ ≤ C * (1 + ‖s‖) ^ e) →
      ∃ R : MvPolynomial (Fin d) ℂ, ∀ s : Fin d → ℂ, eval s D ≠ 0 → q s = eval s R

def mvpolyPolyComplexDef_28 : Prop :=
  ∀ (d : ℕ) (F : Polynomial (MvPolynomial (Fin d) ℂ)) (D : MvPolynomial (Fin d) ℂ),
    F.Monic → Irreducible F → D ≠ 0 →
    (∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable) →
      IsConnected {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ auxDef_8561 F p.1 p.2 = 0}

def auxDef_3408 : Prop :=
  mvpolyComplexEvalDef_36 → mvpolyComplexDerivDef → mvpolyPolyComplexDef_28

def mvpolyFinrankIdealDef_4 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : AuxNs6719 ι d), 𝒢.aux_decl_163 P h →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
      d ≤ Module.finrank ℂ E → ∀ (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V →
        ContDiffOn ℂ 1 Φ V → Function.Injective (fderiv ℂ Φ w₀) →
        (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) → eval (𝒢.aux_sym_313 (Φ w₀)) 𝒢.aux_sym_8326 ≠ 0 →
          ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' V

end aux_sym_5167.aux_sym_6953
