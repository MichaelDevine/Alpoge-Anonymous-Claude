module
public import Proofs.MatrixLinear.MatrixLinearNs326MvpolyPolySubmodule

@[expose] public section

noncomputable section

namespace Arithmetic2.AmpleCotangent.MatrixLinearNs326

open MvPolynomial

def MvpolyPolyStruct80 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (s : WittSubspaceNs30 ρ) (n : ℕ)
    (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (b : Fin (r + 1)) (a : Fin s.N),
    (mvpolyPolyDef_116 s z y b a).IsHomogeneous s.m

def MatrixLinearNs1978 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : WittSubspaceNs30 ρ), s.IsMvpolyPolyPropPred130 g → ∀ (L : Type) [Field L] [Algebra F L] (n : ℕ) (z : Fin (r + 1) → L)
    (y : Fin n → Fin (r + 1) → L) (b : Fin (r + 1)) (t : Fin n → L), (∀ j, Tangent2 ρ z (y j)) → aeval z g ≠ 0 →
    z b ≠ 0 → matrixDetDef_16 z y ≠ 0 → (∀ a, aeval (Sum.elim z (∑ j, t j • y j)) (s.σ a b) = 0) → t = 0

def MvpolyPolyStruct252 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : WittSubspaceNs30 ρ), s.IsMvpolyPolyPropPred130 g → ∀ (n : ℕ) (b : Fin (r + 1)) (j : Fin n) (I : Fin (n + 1) → Fin (r + 1)),
    mvpolyPolyIdealDef_208 r j * rename Sum.inl g * wittSubspaceDef_876 n b * matrixDetDef_16 (wittSubspaceDef_876 n) wittDef_50 I ∈
      (idealDerivDef s n b).radical

def IsPolynomialRingsEqPred1580 : Prop := MatrixLinearNs1978 → MvpolyPolyStruct252

def IsFinrankNcardExistsPred4 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : WittSubspaceNs30 ρ) (n : ℕ), 0 < n →
    (∀ (b : Fin (r + 1)) (j : Fin n) (I : Fin (n + 1) → Fin (r + 1)),
      mvpolyPolyIdealDef_208 r j * rename Sum.inl g * wittSubspaceDef_876 n b * matrixDetDef_16 (wittSubspaceDef_876 n) wittDef_50 I ∈
        (idealDerivDef s n b).radical) →
    ∃ N₀ : ℕ, ∀ (b : Fin (r + 1)) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, Tangent2 ρ z (y j)) →
      eval z g ≠ 0 → z b ≠ 0 → matrixDetDef_16 z y ≠ 0 → ∀ q : MvPolynomial (Fin n) F, q.IsHomogeneous N₀ →
        q ∈ Ideal.span (Set.range (mvpolyPolyDef_116 s z y b))

def ArtinGaloisNs2654 : Prop := MvpolyPolyIdealStruct36 → IsFinrankNcardExistsPred4

def MvpolyPolyMatrixStruct38 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (s : WittSubspaceNs30 ρ) (n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (G : Matrix (Fin n) (Fin n) F)
    (c : Fin n → F) (b : Fin (r + 1)), (∀ j, Tangent2 ρ z (y j)) →
    (∀ a, mvpolyPolyDef_116 s z (fun j => ∑ k, G j k • y k + c j • z) b a = subst G.transpose (mvpolyPolyDef_116 s z y b a)) ∧
      ∀ p, primeDef_102 z (fun j => ∑ k, G j k • y k + c j • z) p = subst G.transpose (primeDef_102 z y p)

end Arithmetic2.AmpleCotangent.MatrixLinearNs326
