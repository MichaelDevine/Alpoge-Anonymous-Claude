module
public import Proofs.AbelianHeights.CorollariesArtinGaloisHelpers
public import Proofs.WittSubspace.VAbelianHeights608

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

structure PolynomialRingsNs116 (k : Type) [Field k] [NumberField k] (r : ℕ) : Type 1 where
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
attribute [instance] PolynomialRingsNs116.field PolynomialRingsNs116.charZero PolynomialRingsNs116.algebra

namespace PolynomialRingsNs116
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PolynomialRingsNs116 k r)
def ArtinGaloisNs2558 (G : Finset Z.K) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : Arithmetic2.V.CoreArithmeticNs62 Z.K F) : Prop :=
  z Z.o ≠ 0 ∧ (∀ g ∈ G, g ∈ φ.A) ∧ (∀ l, Z.ξ l ∈ φ.A ∧ φ.val (Z.ξ l) = z l / z Z.o) ∧
    ∀ c : k, algebraMap k Z.K c ∈ φ.A ∧ φ.val (algebraMap k Z.K c) = algebraMap k F c
def artin_galois_eq_lem_7100 (b : Fin (r + 1)) : Subalgebra k Z.K := Algebra.adjoin k (Set.range fun l => Z.ξ l / Z.ξ b)
def deriv_sum_eq_lem_42 (u : Z.K) : Fin Z.n → Z.K := fun i => Z.D i u
def lin_indep_eq_lem (b : Fin (r + 1)) : Submodule (Z.artin_galois_eq_lem_7100 b) (Fin Z.n → Z.K) := Submodule.span _ (Z.deriv_sum_eq_lem_42 '' Z.artin_galois_eq_lem_7100 b)
def submoduleDef_94 (t : Z.K) (e : ℕ) (b : Fin (r + 1)) : Submodule (Z.artin_galois_eq_lem_7100 b) (Fin Z.n → Z.K) :=
  Z.lin_indep_eq_lem b ⊔ Submodule.span _ {(t / Z.ξ b ^ e)⁻¹ • Z.deriv_sum_eq_lem_42 (t / Z.ξ b ^ e)}
def IsMvpolyPolySubmoduleExistsPred (t : Z.K) (e κ : ℕ) (f : Z.K) : Prop := ∀ b, Z.ξ b ≠ 0 → f / Z.ξ b ^ κ ∈ Submodule.span (Z.artin_galois_eq_lem_7100 b)
  {y | ∃ M : Matrix (Fin Z.n) (Fin Z.n) Z.K, (∀ i, M i ∈ Z.submoduleDef_94 t e b) ∧ y = M.det}
variable {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
def sum_eq_lem_32 (ω : ArtinGaloisHelpersNs4 ρ) (a : Fin ω.g) (δ : Derivation ℚ Z.K Z.K) : Z.K := ∑ l, aeval Z.ξ (ω.c a Z.o l) * δ (Z.ξ l)
def mvpolyPolyMvpolyDef {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (I : Fin Z.n → Fin g) : Z.K := (Matrix.of fun i => w (I i)).det
end PolynomialRingsNs116

def ArtinGaloisStruct70 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ)
  (P : ℝ → ∀ (F : Type) [Field F] [Algebra k F], (Fin (r + 1) → F) → Prop),
  (∀ C C' (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F), C ≤ C' → P C F z → P C' F z) →
  (∀ Z : PolynomialRingsNs116 k r, ∃ (G : Finset Z.K) (C : ℝ), ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : Arithmetic2.V.CoreArithmeticNs62 Z.K F), Z.ArtinGaloisNs2558 G z φ → P C F z) →
  ∃ C, ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 → P C F z
def MvpolyPolyLogHeightStruct12 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : PolynomialRingsNs116 k r)
  (s : MvPolynomial (Fin (r + 1)) k) (e κ : ℕ), s.IsHomogeneous e → aeval Z.ξ s ≠ 0 → ∀ (τ : Type) [Fintype τ] (f : τ → Z.K),
  (∀ i, Z.IsMvpolyPolySubmoduleExistsPred (aeval Z.ξ s) e κ (f i)) → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : Finset Z.K) (C : ℝ),
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d → ∀ (z : Fin (r + 1) → F) (φ : Arithmetic2.V.CoreArithmeticNs62 Z.K F), Z.ArtinGaloisNs2558 G z φ →
      logHeight (fun i => φ.val (f i)) ≤ abelianHeightsDef_184 z (aeval z s) e + (κ + ε) * logHeight z + C * (1 + Real.log |(discr F : ℝ)|)
def MvpolyPolySubmoduleStruct10 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : ArtinGaloisHelpersNs4 ρ) (Z : PolynomialRingsNs116 k r), (∀ i, aeval Z.ξ (ρ i) = 0) →
  (∀ a b, Z.ξ b ≠ 0 → (fun i => Z.sum_eq_lem_32 ω a (Z.D i)) ∈ Z.lin_indep_eq_lem b) ∧
  Submodule.span Z.K (Set.range fun a i => Z.sum_eq_lem_32 ω a (Z.D i)) = ⊤ ∧
  (ω.Closed2 → ∀ a δ δ', δ (Z.sum_eq_lem_32 ω a δ') - δ' (Z.sum_eq_lem_32 ω a δ) = Z.sum_eq_lem_32 ω a ⁅δ, δ'⁆)
def IsWittSubspaceEqPred186 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : PolynomialRingsNs116 k r), 0 < Z.n →
  ∀ (g : ℕ) (w : Fin g → Fin Z.n → Z.K), (∀ a b, Z.ξ b ≠ 0 → w a ∈ Z.lin_indep_eq_lem b) → Submodule.span Z.K (Set.range w) = ⊤ →
  ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), 0 < e → s.IsHomogeneous e → aeval Z.ξ s ≠ 0 →
  ∃ (N : ℕ) (f : Fin N → Z.K) (G : Finset Z.K) (c C : ℝ), 0 < c ∧ (∀ i, Z.IsMvpolyPolySubmoduleExistsPred (aeval Z.ξ s) e 1 (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (φ : Arithmetic2.V.CoreArithmeticNs62 Z.K F), Z.ArtinGaloisNs2558 G z φ →
      (1 + c) * logHeight z ≤ logHeight (fun i => φ.val (f i)) + C * finrank ℚ F
def MvpolyPolyLogHeightStruct2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : PolynomialRingsNs116 k r) (τ : Type) [Fintype τ]
  (f : τ → Z.K) (i₀ : τ), f i₀ ≠ 0 →
  (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i => f i / f i₀)) (Z.ξ l)) →
  ∃ (G : Finset Z.K) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (φ : Arithmetic2.V.CoreArithmeticNs62 Z.K F), Z.ArtinGaloisNs2558 G z φ →
    logHeight z ≤ C * (logHeight (fun i => φ.val (f i)) + finrank ℚ F)
def CoreArithmeticNs126 {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : ArtinGaloisHelpersNs4 ρ) (Z : PolynomialRingsNs116 k r) : Prop := ∃ E : IntermediateField k Z.K, 0 < finrank Z.K Ω[Z.K⁄E] ∧
  finrank E (Submodule.span E (Set.range fun a =>
    ∑ l, aeval Z.ξ (ω.c a Z.o l) • KaehlerDifferential.D E Z.K (Z.ξ l))) ≤ finrank Z.K Ω[Z.K⁄E]
def MvpolyPolyStruct274 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : ArtinGaloisHelpersNs4 ρ), ω.Closed2 → ∀ Z : PolynomialRingsNs116 k r,
  (∀ i, aeval Z.ξ (ρ i) = 0) → let f := Z.mvpolyPolyMvpolyDef fun a i => Z.sum_eq_lem_32 ω a (Z.D i); ∀ I₀, f I₀ ≠ 0 →
  (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I => f I / f I₀)) (Z.ξ l)) ∨ CoreArithmeticNs126 ω Z
def MvpolyPolyStruct86 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : ArtinGaloisHelpersNs4 ρ) (Z : PolynomialRingsNs116 k r), (∀ i, aeval Z.ξ (ρ i) = 0) →
  CoreArithmeticNs126 ω Z → ∃ G : Finset Z.K, ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : Arithmetic2.V.CoreArithmeticNs62 Z.K F), Z.ArtinGaloisNs2558 G z φ →
    ω.WittSubspaceNs904 fun l => algebraMap F (AlgebraicClosure F) (z l)
def IsArtinGaloisEqPred1564 : Prop := ArtinGaloisStruct70 → MvpolyPolyLogHeightStruct12 → MvpolyPolySubmoduleStruct10 → IsWittSubspaceEqPred186 → MvpolyPolyLogHeightStruct2 → MvpolyPolyFinrankStruct28
def IsArtinGaloisEqPred64 : Prop := ArtinGaloisStruct70 → MvpolyPolyLogHeightStruct12 → MvpolyPolySubmoduleStruct10 → MvpolyPolyLogHeightStruct2 → MvpolyPolyStruct274 →
  MvpolyPolyStruct86 → MvpolyPolyFinrankStruct36
end Corollaries.GeneratedCotangent
