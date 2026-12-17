module
public import Mathlib

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261
open Finset Module
open scoped Pointwise Classical

def AuxNs6261 : Prop := ∀ (d : ℕ) (η : ℝ), 0 < η → ∃ N₀ : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-η) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-η) < #(A * C)

def aux_sym_10018 {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i

def aux_decl_144 {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i

def numberFieldFinrankFinsetDef_20 : Prop := ∀ (h d : ℕ) (ε : ℝ), 2 ≤ h → 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(aux_sym_10018 h A) : ℝ) (#(aux_decl_144 h A) : ℝ)

end AuxNs3019.AuxNs6261
