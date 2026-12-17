import Proofs.NumberField.NumberFieldMvpolyFinrankDefs
import Proofs.NumberField.NumberFieldMvpolyFinrankDefs3
set_option autoImplicit false

namespace AuxNs3482
open MvPolynomial

def aux_sym_8248 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ aux_sym_8248 k x
def const (n : ℕ) : ℕ := aux_sym_8248 (aux_sym_8248 99 n) 1
def aux_sym_10904 (N : ℕ) : ℕ := 2 ^ 2 ^ (21 * N + 200)

def numberFieldFinrankDef_13 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs6818.AuxNs1847 K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    e ≤ const (N + δ) * Module.finrank ℚ K ^ aux_sym_10904 N ∧
    ∀ x, x ≠ 0 → (const (N + δ) * Module.finrank ℚ K ^ aux_sym_10904 N : ℕ) * f.aux_decl_273 x ≤ 1 → eval x G = 0
def numberFieldMvpolyFinrankDef_68 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs6818.AuxNs1847 K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    e ≤ const (N + δ) * Module.finrank ℚ K ^ aux_sym_10904 N ∧ ∀ x, x ≠ 0 → f.AuxStruct28 x → eval x G = 0
def numberFieldFinrankDef_25 : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs6818.AuxNs1847 K 2 δ) (x : Fin 3 → K),
  x ≠ 0 → ¬ f.AuxStruct28 x → 1 ≤ (δ : ℝ) ^ (const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250) * f.aux_decl_273 x
def numberFieldFinrankFinsetDef : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : aux_sym_10004.AuxNs1847 K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.AuxStruct325 P.rep) →
    T.card ≤ const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250
def auxDef_122 : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : aux_sym_10004.AuxNs1847 K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.AuxStruct28 P.rep) →
    T.card ≤ δ ^ (const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250)
def AuxNs5392 : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : aux_sym_10004.AuxNs1847 K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.AuxStruct28 P.rep) →
    T.card ≤ aux_sym_8248 (aux_sym_8248 (250 * δ) 1) 1 * Module.finrank ℚ K ^ aux_sym_8248 (250 * δ) 1

end AuxNs3482
