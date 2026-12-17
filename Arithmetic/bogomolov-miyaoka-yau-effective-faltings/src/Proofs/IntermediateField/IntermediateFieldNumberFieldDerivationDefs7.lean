module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs8
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

structure AuxNs455 (k : Type) [Field k] [NumberField k] (r : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  [algebra : Algebra k K]
  ξ : Fin (r + 1) → K
  o : Fin (r + 1)
  one : ξ o = 1
  adjoin : IntermediateField.adjoin k (Set.range ξ) = ⊤
  n : ℕ
  D : Basis (Fin n) K (Derivation ℚ K K)
attribute [instance] AuxNs455.field AuxNs455.charZero AuxNs455.algebra

namespace AuxNs455
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : AuxNs455 k r)
def AuxNs5610 (G : Finset Z.K) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : aux_sym_5167.V.AuxStruct13 Z.K F) : Prop :=
  z Z.o ≠ 0 ∧ (∀ g ∈ G, g ∈ φ.A) ∧ (∀ l, Z.ξ l ∈ φ.A ∧ φ.val (Z.ξ l) = z l / z Z.o) ∧
    ∀ c : k, algebraMap k Z.K c ∈ φ.A ∧ φ.val (algebraMap k Z.K c) = algebraMap k F c
def aux_sym_7565 (b : Fin (r + 1)) : Subalgebra k Z.K := Algebra.adjoin k (Set.range fun l => Z.ξ l / Z.ξ b)
def aux_sym_5438 (u : Z.K) : Fin Z.n → Z.K := fun i => Z.D i u
def aux_decl_46 (b : Fin (r + 1)) : Submodule (Z.aux_sym_7565 b) (Fin Z.n → Z.K) := Submodule.span _ (Z.aux_sym_5438 '' Z.aux_sym_7565 b)
def submoduleDef_37 (t : Z.K) (e : ℕ) (b : Fin (r + 1)) : Submodule (Z.aux_sym_7565 b) (Fin Z.n → Z.K) :=
  Z.aux_decl_46 b ⊔ Submodule.span _ {(t / Z.ξ b ^ e)⁻¹ • Z.aux_sym_5438 (t / Z.ξ b ^ e)}
def matrixDetSubmoduleDef (t : Z.K) (e κ : ℕ) (f : Z.K) : Prop := ∀ b, Z.ξ b ≠ 0 → f / Z.ξ b ^ κ ∈ Submodule.span (Z.aux_sym_7565 b)
  {y | ∃ M : Matrix (Fin Z.n) (Fin Z.n) Z.K, (∀ i, M i ∈ Z.submoduleDef_37 t e b) ∧ y = M.det}
variable {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
def aux_sym_198 (ω : AuxNs2798 ρ) (a : Fin ω.g) (δ : Derivation ℚ Z.K Z.K) : Z.K := ∑ l, aeval Z.ξ (ω.c a Z.o l) * δ (Z.ξ l)
def aux_sym_14 {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (I : Fin Z.n → Fin g) : Z.K := (Matrix.of fun i => w (I i)).det
end AuxNs455

def numberFieldFinsetDef_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ)
  (P : ℝ → ∀ (F : Type) [Field F] [Algebra k F], (Fin (r + 1) → F) → Prop),
  (∀ C C' (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F), C ≤ C' → P C F z → P C' F z) →
  (∀ Z : AuxNs455 k r, ∃ (G : Finset Z.K) (C : ℝ), ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : aux_sym_5167.V.AuxStruct13 Z.K F), Z.AuxNs5610 G z φ → P C F z) →
  ∃ C, ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 → P C F z
def numberFieldMvpolyFinrankDef_43 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : AuxNs455 k r)
  (s : MvPolynomial (Fin (r + 1)) k) (e κ : ℕ), s.IsHomogeneous e → aeval Z.ξ s ≠ 0 → ∀ (τ : Type) [Fintype τ] (f : τ → Z.K),
  (∀ i, Z.matrixDetSubmoduleDef (aeval Z.ξ s) e κ (f i)) → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : Finset Z.K) (C : ℝ),
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d → ∀ (z : Fin (r + 1) → F) (φ : aux_sym_5167.V.AuxStruct13 Z.K F), Z.AuxNs5610 G z φ →
      logHeight (fun i => φ.val (f i)) ≤ sumDef_48 z (aeval z s) e + (κ + ε) * logHeight z + C * (1 + Real.log |(discr F : ℝ)|)
def numberFieldMvpolySubmoduleDef : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : AuxNs2798 ρ) (Z : AuxNs455 k r), (∀ i, aeval Z.ξ (ρ i) = 0) →
  (∀ a b, Z.ξ b ≠ 0 → (fun i => Z.aux_sym_198 ω a (Z.D i)) ∈ Z.aux_decl_46 b) ∧
  Submodule.span Z.K (Set.range fun a i => Z.aux_sym_198 ω a (Z.D i)) = ⊤ ∧
  (ω.aux_sym_223 → ∀ a δ δ', δ (Z.aux_sym_198 ω a δ') - δ' (Z.aux_sym_198 ω a δ) = Z.aux_sym_198 ω a ⁅δ, δ'⁆)
def finrankDef_10 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : AuxNs455 k r), 0 < Z.n →
  ∀ (g : ℕ) (w : Fin g → Fin Z.n → Z.K), (∀ a b, Z.ξ b ≠ 0 → w a ∈ Z.aux_decl_46 b) → Submodule.span Z.K (Set.range w) = ⊤ →
  ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), 0 < e → s.IsHomogeneous e → aeval Z.ξ s ≠ 0 →
  ∃ (N : ℕ) (f : Fin N → Z.K) (G : Finset Z.K) (c C : ℝ), 0 < c ∧ (∀ i, Z.matrixDetSubmoduleDef (aeval Z.ξ s) e 1 (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (φ : aux_sym_5167.V.AuxStruct13 Z.K F), Z.AuxNs5610 G z φ →
      (1 + c) * logHeight z ≤ logHeight (fun i => φ.val (f i)) + C * finrank ℚ F
def numberFieldFinsetDef : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : AuxNs455 k r) (τ : Type) [Fintype τ]
  (f : τ → Z.K) (i₀ : τ), f i₀ ≠ 0 →
  (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i => f i / f i₀)) (Z.ξ l)) →
  ∃ (G : Finset Z.K) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (φ : aux_sym_5167.V.AuxStruct13 Z.K F), Z.AuxNs5610 G z φ →
    logHeight z ≤ C * (logHeight (fun i => φ.val (f i)) + finrank ℚ F)
def AuxNs252 {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : AuxNs2798 ρ) (Z : AuxNs455 k r) : Prop := ∃ E : IntermediateField k Z.K, 0 < finrank Z.K Ω[Z.K⁄E] ∧
  finrank E (Submodule.span E (Set.range fun a =>
    ∑ l, aeval Z.ξ (ω.c a Z.o l) • KaehlerDifferential.D E Z.K (Z.ξ l))) ≤ finrank Z.K Ω[Z.K⁄E]
def intermediateFieldNumberFieldMvpolyDef_12 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : AuxNs2798 ρ), ω.aux_sym_223 → ∀ Z : AuxNs455 k r,
  (∀ i, aeval Z.ξ (ρ i) = 0) → let f := Z.aux_sym_14 fun a i => Z.aux_sym_198 ω a (Z.D i); ∀ I₀, f I₀ ≠ 0 →
  (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I => f I / f I₀)) (Z.ξ l)) ∨ AuxNs252 ω Z
def numberFieldMvpolyAlgHomDef_3 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : AuxNs2798 ρ) (Z : AuxNs455 k r), (∀ i, aeval Z.ξ (ρ i) = 0) →
  AuxNs252 ω Z → ∃ G : Finset Z.K, ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : aux_sym_5167.V.AuxStruct13 Z.K F), Z.AuxNs5610 G z φ →
    ω.AuxNs5216 fun l => algebraMap F (AlgebraicClosure F) (z l)
def auxDef_10014 : Prop := numberFieldFinsetDef_2 → numberFieldMvpolyFinrankDef_43 → numberFieldMvpolySubmoduleDef → finrankDef_10 → numberFieldFinsetDef → numberFieldMvpolyFinrankDef_73
def auxDef_660 : Prop := numberFieldFinsetDef_2 → numberFieldMvpolyFinrankDef_43 → numberFieldMvpolySubmoduleDef → numberFieldFinsetDef → intermediateFieldNumberFieldMvpolyDef_12 →
  numberFieldMvpolyAlgHomDef_3 → numberFieldMvpolyFinrankDef_85
end AuxNs3019.AuxNs4389
