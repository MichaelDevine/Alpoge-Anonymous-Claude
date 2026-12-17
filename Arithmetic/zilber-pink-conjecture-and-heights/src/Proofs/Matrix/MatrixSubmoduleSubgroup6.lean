import Proofs.Matrix.MatrixDetFinrank28

set_option autoImplicit false
noncomputable section
namespace AuxNs5875
open Matrix aux_sym_6671 AuxNs1671

variable {n : ℕ}

def aux_sym_4554 (s : ℕ) (x : Fin n → ℚ) : Prop := ∀ i, (x i).num.natAbs ≤ s ∧ (x i).den ≤ s

variable (D : aux_sym_2482 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def aux_sym_270 (s : ℕ) : Prop :=
  n ≤ s ∧ (∀ i j k, |D.L.c i j k| ≤ s) ∧ aux_sym_4554 s D.w ∧ D.u ≤ Submodule.span ℚ {x ∈ D.u | aux_sym_4554 s x}

def AuxNs73 (s : ℕ) : Prop :=
  (∀ γ ∈ Γ, AuxNs1671.auxDef_4889 D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧
    ∀ γ : GL (Fin n) ℤ, AuxNs1671.auxDef_4889 D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def complexFinsetSumDef_3 (δ : ℕ) : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ k ≤ δ, ∃ (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → AuxNs1671.aux_sym_2504 D μ₀ → ℂ),
    (∀ χ ∈ s, aux_sym_4554 δ χ ∧ AuxNs1671.AuxNs2025 D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, AuxNs1671.AuxNs564 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def AuxNs200 (δ : ℕ) (V : Set (Fin n → ℂ)) : Prop := aux_sym_2832.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (complexFinsetSumDef_3 D μ₀ Γ δ) V

def aux_sym_4123 (V W : Set (Fin n → ℂ)) : Prop := aux_sym_2832.auxDef_1201 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Γ) (AuxNs1671.AuxNs5216 D μ₀ Γ) V W

def AuxNs5 (W Z : Set (Fin n → ℂ)) : Prop := Maximal (fun Y => aux_sym_2832.auxDef_14139 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Γ) Y ∧ Y ⊆ Z) W

def AuxNs6479 (C : ℕ → ℕ) : Prop := ∀ V, aux_sym_2832.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Γ) V → (∃ δ, AuxNs200 D μ₀ Γ δ V) ∧
  ∀ δ, AuxNs200 D μ₀ Γ δ V → {W | aux_sym_4123 D μ₀ Γ V W}.Finite ∧ {W | aux_sym_4123 D μ₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, aux_sym_4123 D μ₀ Γ V W → ∃ Z, AuxNs200 D μ₀ Γ (C δ) Z ∧ AuxNs5 D μ₀ Γ W Z

def auxDef_3690 : Prop := ∀ (n : ℕ) (D : aux_sym_2482 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  μ₀ ∈ AuxNs1671.aux_sym_8060 D → aux_sym_270 D s → AuxNs73 D μ₀ Γ s → AuxNs6479 D μ₀ Γ fun δ => ack 26 (δ + s + 1)

def subgroupComplexDef_6 : Prop := ∀ (n : ℕ) (D : aux_sym_2482 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  μ₀ ∈ AuxNs1671.aux_sym_8060 D → aux_sym_270 D s → AuxNs73 D μ₀ Γ s →
    (∀ x ∈ aux_sym_8744 D.L D.w ℚ 0, (∀ v ∈ aux_sym_8744 D.L D.w ℚ 1 ∪ aux_sym_8744 D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0) →
      AuxNs6479 D μ₀ Γ fun δ => ack 14 (δ + s + 1)

def subgroupDef_27 : Prop := ∀ (n : ℕ) (D : aux_sym_2482 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)),
  μ₀ ∈ AuxNs1671.aux_sym_8060 D → AuxNs1671.AuxNs326 D μ₀ Γ → ∃ C, AuxNs6479 D μ₀ Γ C

end AuxNs5875
