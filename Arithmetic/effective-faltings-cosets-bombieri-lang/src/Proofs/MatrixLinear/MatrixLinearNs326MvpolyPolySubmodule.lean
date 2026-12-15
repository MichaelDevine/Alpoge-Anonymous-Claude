module
public import Proofs.MatrixLinear.MatrixLinearNs326AlgebraMvpolyPoly116

@[expose] public section

noncomputable section

namespace Arithmetic2.AmpleCotangent.MatrixLinearNs326

open MvPolynomial

def MvpolyPolySubmoduleStruct16 : Prop :=
  ∀ (K : Type) [Field K] (r n : ℕ) (z : Fin (r + 1) → K) (y : Fin n → Fin (r + 1) → K),
    (∀ p, (primeDef_102 z y p).IsHomogeneous 1) ∧
      (matrixDetDef_16 z y ≠ 0 → ∀ j, (X j : MvPolynomial (Fin n) K) ∈ Submodule.span K (Set.range (primeDef_102 z y)))

def MatrixDetSumStruct14 : Prop :=
  ∀ (K : Type) [CommRing K] (κ : Type) (n : ℕ) (z : κ → K) (y : Fin n → κ → K) (G : Matrix (Fin n) (Fin n) K)
    (c : Fin n → K) (I : Fin (n + 1) → κ),
    matrixDetDef_16 z (fun j => ∑ k, G j k • y k + c j • z) I = G.det * matrixDetDef_16 z y I

def MvpolyPolyIdealStruct118 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (α π : Type) (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K)
    (m N₀ : ℕ), 0 < m → (∀ e, (ω e).IsHomogeneous m) → (∀ p, (l p).IsHomogeneous 1) →
    (∀ j, (X j : MvPolynomial (Fin n) K) ∈ Submodule.span K (Set.range l)) →
    (∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N₀ → q ∈ Ideal.span (Set.range ω)) →
    ∀ (a : ℕ) (q : MvPolynomial (Fin n) K), q.IsHomogeneous (N₀ + a * m) →
      q ∈ Submodule.span K (Set.range fun AB : (Fin a → α) × (Fin N₀ → π) => mvpolyPolyMvpolyDef_72 ω l AB.1 AB.2)

def MvpolyPolyIdealStruct36 : Prop :=
  ∀ (K : Type) [Field K] (n k : ℕ) (J : Ideal (MvPolynomial (Fin n) K)), 0 < n → (∀ j, X j ^ k ∈ J) →
    ∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous (n * k) → q ∈ J

def MvpolyPolySubmoduleStruct4 : Prop :=
  ∀ (K : Type) [Field K] (n N D : ℕ) (τ : Fin D → Fin n → ℤ), IsMvpolyPolySubmoduleExistsPred10 K τ N →
    ∀ (β : Type) (e : β → MvPolynomial (Fin n) K), (∀ b, (e b).IsHomogeneous N) →
      (∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N → q ∈ Submodule.span K (Set.range e)) →
      ∃ IsCoreArithmeticExistsPred526 : Fin D → β, (matrixMvpolyPolyDef_12 τ (e ∘ IsCoreArithmeticExistsPred526)).det ≠ 0

def IsMatrixLinearExistsPred450 : Prop :=
  ∀ n N : ℕ, ∃ (D : ℕ) (τ : Fin D → Fin n → ℤ), ∀ (K : Type) [Field K] [CharZero K], IsMvpolyPolySubmoduleExistsPred10 K τ N

def MvpolyPolyFinrankStruct6 : Prop :=
  ∀ (K : Type) [Field K] (n N D : ℕ) (τ : Fin D → Fin n → ℤ), IsMvpolyPolySubmoduleExistsPred10 K τ N →
    Module.finrank K (homogeneousSubmodule (Fin n) K N) = D ∧
      ∀ (G : Matrix (Fin n) (Fin n) K) (e : Fin D → MvPolynomial (Fin n) K), (∀ k, (e k).IsHomogeneous N) →
        (matrixMvpolyPolyDef_12 τ fun k => subst G (e k)).det = LinearMap.det (mvpolyPolyDef_306 G N) * (matrixMvpolyPolyDef_12 τ e).det

def MatrixStruct52 : Prop :=
  ∀ (K : Type) [Field K] (n N : ℕ) (G H : Matrix (Fin n) (Fin n) K),
    mvpolyPolyDef_306 (G * H) N = (mvpolyPolyDef_306 H N).comp (mvpolyPolyDef_306 G N)

def FinrankSubmoduleMatrixStruct4 : Prop :=
  ∀ (K : Type) [Field K] (n N : ℕ) (d : Fin n → K),
    LinearMap.det (mvpolyPolyDef_306 (Matrix.diagonal d) N) ^ n =
      (∏ i, d i) ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))

def MatrixDetStruct40 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (i j : Fin n) (c : K), i ≠ j →
    LinearMap.det (mvpolyPolyDef_306 (Matrix.transvection i j c) N) = 1

def MvpolyPolyFinrankStruct34 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (G : Matrix (Fin n) (Fin n) K),
    LinearMap.det (mvpolyPolyDef_306 G N) ^ n = G.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))

def IsMatrixLinearEqPred1790 : Prop := MatrixStruct52 → FinrankSubmoduleMatrixStruct4 → MatrixDetStruct40 → MvpolyPolyFinrankStruct34

end Arithmetic2.AmpleCotangent.MatrixLinearNs326
