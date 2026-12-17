module
public import Proofs.MvPolynomial.MvpolyMatrixLinearMap10

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3151.AuxNs963

open MvPolynomial

def mvpolySubmoduleDef_7 : Prop :=
  ∀ (K : Type) [Field K] (r n : ℕ) (z : Fin (r + 1) → K) (y : Fin n → Fin (r + 1) → K),
    (∀ p, (aux_sym_4174 z y p).IsHomogeneous 1) ∧
      (matrixDetDef_6 z y ≠ 0 → ∀ j, (X j : MvPolynomial (Fin n) K) ∈ Submodule.span K (Set.range (aux_sym_4174 z y)))

def matrixDetSumDef_13 : Prop :=
  ∀ (K : Type) [CommRing K] (κ : Type) (n : ℕ) (z : κ → K) (y : Fin n → κ → K) (G : Matrix (Fin n) (Fin n) K)
    (c : Fin n → K) (I : Fin (n + 1) → κ),
    matrixDetDef_6 z (fun j => ∑ k, G j k • y k + c j • z) I = G.det * matrixDetDef_6 z y I

def mvpolySubmoduleIdealDef_3 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (α π : Type) (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K)
    (m N₀ : ℕ), 0 < m → (∀ e, (ω e).IsHomogeneous m) → (∀ p, (l p).IsHomogeneous 1) →
    (∀ j, (X j : MvPolynomial (Fin n) K) ∈ Submodule.span K (Set.range l)) →
    (∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N₀ → q ∈ Ideal.span (Set.range ω)) →
    ∀ (a : ℕ) (q : MvPolynomial (Fin n) K), q.IsHomogeneous (N₀ + a * m) →
      q ∈ Submodule.span K (Set.range fun AB : (Fin a → α) × (Fin N₀ → π) => mvpolyProdDef_5 ω l AB.1 AB.2)

def mvpolyIdealDef_14 : Prop :=
  ∀ (K : Type) [Field K] (n k : ℕ) (J : Ideal (MvPolynomial (Fin n) K)), 0 < n → (∀ j, X j ^ k ∈ J) →
    ∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous (n * k) → q ∈ J

def mvpolyDetSubmoduleDef : Prop :=
  ∀ (K : Type) [Field K] (n N D : ℕ) (τ : Fin D → Fin n → ℤ), mvpolyEvalDef_35 K τ N →
    ∀ (β : Type) (e : β → MvPolynomial (Fin n) K), (∀ b, (e b).IsHomogeneous N) →
      (∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N → q ∈ Submodule.span K (Set.range e)) →
      ∃ aux_sym_10991 : Fin D → β, (mvpolyMatrixEvalDef τ (e ∘ aux_sym_10991)).det ≠ 0

def auxDef_10308 : Prop :=
  ∀ n N : ℕ, ∃ (D : ℕ) (τ : Fin D → Fin n → ℤ), ∀ (K : Type) [Field K] [CharZero K], mvpolyEvalDef_35 K τ N

def mvpolyMatrixDetDef_5 : Prop :=
  ∀ (K : Type) [Field K] (n N D : ℕ) (τ : Fin D → Fin n → ℤ), mvpolyEvalDef_35 K τ N →
    Module.finrank K (homogeneousSubmodule (Fin n) K N) = D ∧
      ∀ (G : Matrix (Fin n) (Fin n) K) (e : Fin D → MvPolynomial (Fin n) K), (∀ k, (e k).IsHomogeneous N) →
        (mvpolyMatrixEvalDef τ fun k => subst G (e k)).det = LinearMap.det (auxDef_2944 G N) * (mvpolyMatrixEvalDef τ e).det

def matrixDef_172 : Prop :=
  ∀ (K : Type) [Field K] (n N : ℕ) (G H : Matrix (Fin n) (Fin n) K),
    auxDef_2944 (G * H) N = (auxDef_2944 H N).comp (auxDef_2944 G N)

def matrixDetFinrankDef_6 : Prop :=
  ∀ (K : Type) [Field K] (n N : ℕ) (d : Fin n → K),
    LinearMap.det (auxDef_2944 (Matrix.diagonal d) N) ^ n =
      (∏ i, d i) ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))

def matrixDetLinearMapDef_7 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (i j : Fin n) (c : K), i ≠ j →
    LinearMap.det (auxDef_2944 (Matrix.transvection i j c) N) = 1

def matrixDetFinrankDef_5 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (G : Matrix (Fin n) (Fin n) K),
    LinearMap.det (auxDef_2944 G N) ^ n = G.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))

def auxDef_12721 : Prop := matrixDef_172 → matrixDetFinrankDef_6 → matrixDetLinearMapDef_7 → matrixDetFinrankDef_5

end aux_sym_5167.AuxNs3151.AuxNs963
