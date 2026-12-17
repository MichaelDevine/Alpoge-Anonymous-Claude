module
public import Proofs.NumberField.NumberFieldFinrankFinset3
public import Proofs.General.AuxLemmas160

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.AuxNs2861
open Finset Module aux_sym_4157
open scoped Pointwise Classical

def SumProductWithInternal (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)

def ManyFoldWithInternal (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(aux_sym_10018 h A) : ℝ) (#(aux_decl_144 h A) : ℝ)

def ThreeSetsInternal : Prop := SumProductWithInternal fun d n => aux_sym_8097 9 (10 ^ 9 * (n + 1) ^ 2 + d)

def ManyTermsInternal : Prop := ManyFoldWithInternal fun h d n => aux_sym_8097 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

end AuxNs3019.AuxNs6261.AuxNs2861
