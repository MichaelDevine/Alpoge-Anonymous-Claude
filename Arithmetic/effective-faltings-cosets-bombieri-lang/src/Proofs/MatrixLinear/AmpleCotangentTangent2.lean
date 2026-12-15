module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

@[expose] public section

noncomputable section
namespace Arithmetic2.AmpleCotangent
open NumberField Height Module MvPolynomial
variable {F : Type} [Field F] {r : ℕ} {ι : Type}

def Tangent2 (ρ : ι → MvPolynomial (Fin (r + 1)) F) {L : Type} [Field L] [Algebra F L] (x y : Fin (r + 1) → L) : Prop :=
  x ≠ 0 ∧ ∀ i, aeval x (ρ i) = 0 ∧ ∑ l, y l * aeval x (pderiv l (ρ i)) = 0

structure WittSubspaceNs30 (ρ : ι → MvPolynomial (Fin (r + 1)) F) where
  m : ℕ
  M : ℕ
  N : ℕ
  σ : Fin N → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F
  pos : 0 < m
  homogeneous : ∀ a b, (σ a b).IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (M, m)
  glue : ∀ (L : Type) [Field L] [Algebra F L] (x y : Fin (r + 1) → L), Tangent2 ρ x y → ∀ a b c,
    x c ^ (M + m + 1) * aeval (Sum.elim x y) (σ a b) = x b ^ (M + m + 1) * aeval (Sum.elim x y) (σ a c)
  polynomialRingsDef_106 : ∀ (L : Type) [Field L] [Algebra F L] (x y : Fin (r + 1) → L), Tangent2 ρ x y → ∀ a b (t : L),
    aeval (Sum.elim x (y + t • x)) (σ a b) = aeval (Sum.elim x y) (σ a b)

def WittSubspaceNs30.IsMvpolyPolyPropPred130 {ρ : ι → MvPolynomial (Fin (r + 1)) F} (s : WittSubspaceNs30 ρ) (g : MvPolynomial (Fin (r + 1)) F) :
    Prop := ∀ (L : Type) [Field L] [Algebra F L] (x y : Fin (r + 1) → L), Tangent2 ρ x y → aeval x g ≠ 0 →
  (∀ a b, aeval (Sum.elim x y) (s.σ a b) = 0) → ∃ t : L, y = t • x

def MvpolyPolyAbsStruct28 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type)
  (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ) (g : MvPolynomial (Fin (r + 1)) F) (e : ℕ),
  (∀ i, (ρ i).IsHomogeneous (deg i)) → g.IsHomogeneous e → ∀ s : WittSubspaceNs30 ρ, s.IsMvpolyPolyPropPred130 g →
  {P : Projectivization F (Fin (r + 1) → F) | (∀ i, eval P.rep (ρ i) = 0) ∧ eval P.rep g ≠ 0}.Finite

def matrixDetDef_16 {n : ℕ} (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (I : Fin (n + 1) → Fin (r + 1)) : F :=
  (Matrix.of fun j i => (Fin.cons z y : Fin (n + 1) → Fin (r + 1) → F) j (I i)).det

def IsMvpolyPolyIdealExistsPred74 : Prop := ∀ m n N : ℕ, ∃ N₀, ∀ (K : Type) [Field K] (ω : Fin N → MvPolynomial (Fin n) K),
  (∀ a, (ω a).IsHomogeneous m) → (∀ t : Fin n → AlgebraicClosure K, (∀ a, aeval t (ω a) = 0) → t = 0) →
  ∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N₀ → q ∈ Ideal.span (Set.range ω)
def MvpolyPolyFinrankStruct34 : Prop := ∀ (K : Type) [Field K] (n N : ℕ) (A : Matrix (Fin n) (Fin n) K)
  (T : homogeneousSubmodule (Fin n) K N →ₗ[K] homogeneousSubmodule (Fin n) K N),
  (∀ q, (T q : MvPolynomial (Fin n) K) = aeval (fun i => ∑ j, C (A i j) * X j) (q : MvPolynomial (Fin n) K)) →
  LinearMap.det T ^ n = A.det ^ (N * finrank K (homogeneousSubmodule (Fin n) K N))
def LogHeightFinrankStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type)
  (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ) (g : MvPolynomial (Fin (r + 1)) F),
  (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ s : WittSubspaceNs30 ρ, s.IsMvpolyPolyPropPred130 g → ∀ n, 0 < n → ∃ c > (0 : ℝ), ∃ C : ℝ,
  ∀ (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, Tangent2 ρ z (y j)) → eval z g ≠ 0 → matrixDetDef_16 z y ≠ 0 →
    (n + 1 + c) * logHeight z ≤ logHeight (matrixDetDef_16 z y) + C
def MvpolyPolyLogHeightStruct14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (S : Set (Projectivization F (Fin (r + 1) → F))),
  S.Infinite → ∃ n, 0 < n ∧ ∀ ε > (0 : ℝ), ∃ (C : ℝ) (S' : Set _), S' ⊆ S ∧ S'.Infinite ∧ ∀ P ∈ S',
    ∃ y : Fin n → Fin (r + 1) → F, matrixDetDef_16 P.rep y ≠ 0 ∧ logHeight (matrixDetDef_16 P.rep y) ≤ (n + 1 + ε) * logHeight P.rep + C ∧
      ∀ (G : MvPolynomial (Fin (r + 1)) F) (e : ℕ), G.IsHomogeneous e → (∀ Q ∈ S, eval Q.rep G = 0) →
        ∀ j, ∑ l, y j l * eval P.rep (pderiv l G) = 0
def IsMatrixLinearEqPred1552 : Prop := IsMvpolyPolyIdealExistsPred74 → MvpolyPolyFinrankStruct34 → LogHeightFinrankStruct6
def IsMatrixLinearEqPred1220 : Prop := AbcStatement.IsAbelianHeightsExistsPred142 → MvpolyPolyLogHeightStruct14
def ArtinGaloisNs760 : Prop := LogHeightFinrankStruct6 → MvpolyPolyLogHeightStruct14 → MvpolyPolyAbsStruct28
end Arithmetic2.AmpleCotangent
