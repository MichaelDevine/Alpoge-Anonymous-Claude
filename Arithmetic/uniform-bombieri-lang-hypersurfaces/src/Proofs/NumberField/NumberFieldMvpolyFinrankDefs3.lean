import Mathlib
set_option autoImplicit false

namespace AuxNs6818
open MvPolynomial

structure AuxNs1847 (K : Type) [Field K] (N δ : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K
  hom : ∀ i, (F i).IsHomogeneous δ
  aux_sym_5360 : ∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {N δ : ℕ}
noncomputable def AuxNs1847.aux_sym_47 (f : AuxNs1847 K N δ) (x : Fin (N + 1) → K) : Fin (N + 1) → K := fun i => eval x (f.F i)
def AuxNs1847.AuxStruct28 (f : AuxNs1847 K N δ) (x : Fin (N + 1) → K) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ f.aux_sym_47^[n] x = c • f.aux_sym_47^[m] x
noncomputable def AuxNs1847.aux_decl_273 [NumberField K] (f : AuxNs1847 K N δ) (x : Fin (N + 1) → K) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ => Height.logHeight (f.aux_sym_47^[n] x) / (δ : ℝ) ^ n

def numberFieldFinrankDef_13 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs1847 K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → (c * Module.finrank ℚ K ^ κ : ℕ) * f.aux_decl_273 x ≤ 1 → eval x G = 0
def numberFieldMvpolyFinrankDef_68 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs1847 K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → f.AuxStruct28 x → eval x G = 0

end AuxNs6818
