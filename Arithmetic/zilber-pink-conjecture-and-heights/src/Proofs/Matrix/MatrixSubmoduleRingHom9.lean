import Proofs.MvPolynomial.MvpolyMatrixDet48

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671
open Matrix

variable (ℓ : ℕ) [Fact ℓ.Prime]

def AuxNs6770 {n : ℕ} (u : ℕ → aux_sym_5046 n ℤ) (g : aux_sym_5046 n ℚ_[ℓ]) : Prop := ∀ (j : ℕ) i k, ‖g i k - u (ℓ ^ j) i k‖ ≤ (ℓ : ℝ) ^ (-(j : ℤ))

def AuxStruct54.AuxNs171.aux_sym_7793 {D : AuxStruct54} (C : D.AuxNs171) (s : Finset ℂ) (y : aux_sym_3583 D.n ℝ) : Set (aux_sym_5046 D.n ℚ_[ℓ]) :=
  {g | ∃ σ u, (∀ z ∈ s, σ z = z) ∧ C.AuxNs1714 σ y y u ∧ AuxNs6770 ℓ u g}

def AuxNs99 {n : ℕ} {K : Type} [Field K] (H : Set (aux_sym_5046 n K)) (W : Submodule K (aux_sym_3583 n K)) : Prop := ∀ g ∈ H, ∀ w ∈ W, g *ᵥ w ∈ W

def AuxNs5258 : Prop := Nonempty aux_sym_10109 ∧ ∀ (S : aux_sym_10109) (D : AuxStruct54) (ℓ : ℕ) [Fact ℓ.Prime], ∀ y ∈ D.X,
  (∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃! g, ∃ u, (S.C D).AuxNs1714 σ y y u ∧ AuxNs6770 ℓ u g) ∧ ∀ s,
    (∀ a, (∀ g ∈ (S.C D).aux_sym_7793 ℓ s y, g *ᵥ a = a) ↔
      a ∈ Submodule.span ℚ_[ℓ] ((fun b i => (b i : ℚ_[ℓ])) '' {b : aux_sym_3583 D.n ℚ | ad D.L ℝ y *ᵥ aux_sym_8218 b = 0})) ∧
    ∀ W, AuxNs99 ((S.C D).aux_sym_7793 ℓ s y) W → ∃ W', IsCompl W W' ∧ AuxNs99 ((S.C D).aux_sym_7793 ℓ s y) W'

end aux_sym_6671
