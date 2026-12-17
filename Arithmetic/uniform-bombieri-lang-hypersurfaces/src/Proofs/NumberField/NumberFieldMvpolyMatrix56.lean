import Proofs.NumberField.NumberFieldMvpolyFinrankDefs3
set_option autoImplicit false

namespace AuxNs5267
open MvPolynomial

def aux_sym_270 : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs6818.AuxNs1847 K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | B * f.aux_decl_273 x.rep ≤ 1}.encard ≤ B
def AuxNs4035 : Prop := ∀ N δ d, 2 ≤ δ → ∃ ε : ℝ, 0 < ε ∧ ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs6818.AuxNs1847 K N δ),
  Module.finrank ℚ K ≤ d → ∀ x, x ≠ 0 → ¬ f.AuxStruct28 x → ε ≤ f.aux_decl_273 x
noncomputable def size {K : Type} [Field K] [NumberField K] {N δ : ℕ} (g : AuxNs6818.AuxNs1847 K N δ) : ℝ :=
  Height.logHeight fun p : Fin (N + 1) × (Fin (N + 1) → Fin (δ + 1)) => (g.F p.1).coeff (Finsupp.equivFunOnFinite.symm fun j => p.2 j)
def AuxNs5666 : Prop := ∀ N δ d, 1 ≤ N → 2 ≤ δ → ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs6818.AuxNs1847 K N δ),
  Module.finrank ℚ K ≤ d → ∀ x, (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.aux_sym_47^[n] x) G ≠ 0) →
    ∃ (u : GL (Fin (N + 1)) K) (g : AuxNs6818.AuxNs1847 K N δ), (∀ y, g.aux_sym_47 (u.1.mulVec y) = u.1.mulVec (f.aux_sym_47 y)) ∧ c * (1 + size g) ≤ f.aux_decl_273 x

end AuxNs5267
