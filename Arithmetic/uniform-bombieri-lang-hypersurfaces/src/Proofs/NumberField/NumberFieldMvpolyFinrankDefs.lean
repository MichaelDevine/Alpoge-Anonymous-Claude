import Mathlib
set_option autoImplicit false

namespace aux_sym_10004
open MvPolynomial

structure AuxNs1847 (K : Type) [Field K] (δ : ℕ) where
  F : Fin 3 → MvPolynomial (Fin 3) K
  hom : ∀ i, (F i).IsHomogeneous δ
  aux_sym_5360 : ∀ x : Fin 3 → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {δ : ℕ}
noncomputable def AuxNs1847.aux_sym_47 (f : AuxNs1847 K δ) (x : Fin 3 → K) : Fin 3 → K := fun i => eval x (f.F i)
def AuxNs1847.AuxStruct28 (f : AuxNs1847 K δ) (x : Fin 3 → K) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ f.aux_sym_47^[n] x = c • f.aux_sym_47^[m] x
def AuxNs1847.AuxStruct325 (f : AuxNs1847 K δ) (x : Fin 3 → K) : Prop := ∃ (n : ℕ) (c : K), 0 < n ∧ f.aux_sym_47^[n] x = c • x

def aux_decl_852 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs1847 K δ),
  ∃ (G : MvPolynomial (Fin 3) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → f.AuxStruct28 x → eval x G = 0
def numberFieldFinrankFinsetDef : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs1847 K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.AuxStruct325 P.rep) → T.card ≤ c * Module.finrank ℚ K ^ κ
def AuxNs5392 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs1847 K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.AuxStruct28 P.rep) → T.card ≤ c * Module.finrank ℚ K ^ κ

end aux_sym_10004
