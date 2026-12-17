module
public import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule9

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

section Algebra

variable {R S : Type} [CommRing R] [CommRing S]

def AuxNs5989 (d : ℕ) (q : R[X][Y]) : Prop :=
  ∀ i j : ℕ, (q.coeff j).coeff i ≠ 0 → i + j ≤ d

def aux_decl_932 [Algebra R S] (d : ℕ) (q : R[X][Y]) (w u v : S) : S :=
  ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
    algebraMap R S ((q.coeff j).coeff i) * u ^ i * v ^ j * w ^ (d - i - j)

def AuxNs2901 (R : Type) [CommRing R] (c : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ c → (i : R) ≠ 0

def sumDef_201 {io : Type} [Fintype io] {c : ℕ} (e : io → S) (la : io → Fin (c + 1)) : S :=
  ∑ a, ((la a : ℕ) : S) * e a

def submoduleDef_18 (R : Type) [CommRing R] [Algebra R S] {io : Type} (e : io → S) (m : ℕ) :
    Submodule R S :=
  (MvPolynomial.homogeneousSubmodule io R m).map (MvPolynomial.aeval e).toLinearMap

def polyDef_142 (n : ℕ) (G : R[X][Y]) : R[X] :=
  resultant G (derivative G) n (n - 1)

def polyMatrixAlgHomDef [Algebra ℚ R] (r : ℕ) (B : R[X]) : R[X] :=
  Matrix.charpoly (Matrix.of fun i j : Fin r =>
    ((B * X ^ (j : ℕ)) %ₘ (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B)).coeff i)

def polyDef_189 [Algebra ℚ R] : ℕ → R[X] → R[X]
  | 0, _ => X
  | r + 1, B => (polyDef_189 r (polyMatrixAlgHomDef r B)).comp B

def polyEvalDef_6 [Algebra ℚ R] : (r : ℕ) → R[X] → Fin r → R
  | 0, _ => Fin.elim0
  | r + 1, B => Fin.cons ((polyDef_189 r (polyMatrixAlgHomDef r B)).eval 0) (polyEvalDef_6 r (polyMatrixAlgHomDef r B))

def polyDef_12 {F : Type} [Field F] (r : ℕ) (N : F[X]) : F[X] :=
  X ^ (r - N.natDegree) * (N * C N.leadingCoeff⁻¹)

end Algebra

section AuxStruct209

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def AuxNs2323 (A : aux_sym_4569 k L) (s : L) (P : aux_sym_360 k L) : Prop :=
  P.1 s = WithZero.exp (A P)

structure AuxNs2547 (x y : L) (G : k[X][Y]) : Prop where
  transcendental : Transcendental k x
  monic : G.Monic
  aeval_eq_zero : aevalAeval x y G = 0
  aux_sym_5582 : adjoin k {x, y} = ⊤
  natDegree_eq : G.natDegree = finrank k⟮x⟯ L

def AuxNs6688 (x y : L) (G : k[X][Y]) (P : aux_sym_360 k L) : Prop :=
  P.1 x ≤ 1 ∧ P.1 (aevalAeval x y (derivative G)) = 1

def auxDef_2065 (s : Fin 3 → L) : L := s 1 / s 0

def auxDef_13601 (s : Fin 3 → L) : L := s 2 / s 0

structure AuxStruct170 (A : aux_sym_4569 k L) (s : Fin 3 → L) : Prop where
  mem : ∀ i, s i ∈ aux_sym_2217 A
  free : ∀ P, AuxNs2323 A (s 0) P ∨ AuxNs2323 A (s 1) P
  transcendental : Transcendental k (auxDef_2065 s)
  aux_sym_5582 : adjoin k {auxDef_2065 s, auxDef_13601 s} = ⊤

structure AuxNs5568 (A : aux_sym_4569 k L) (s : Fin 3 → L) (G : k[X][Y]) : Prop extends AuxStruct170 A s where
  aux_sym_3472 : AuxNs2547 (auxDef_2065 s) (auxDef_13601 s) G
  fld_1937 : AuxNs5989 G.natDegree G
  aux_sym_4098 : auxDef_12956 k (auxDef_2065 s)

def polyDef_216 (s : Fin 3 → L) (G : k[X][Y]) : L :=
  s 0 ^ G.natDegree * aevalAeval (auxDef_2065 s) (auxDef_13601 s) (derivative G)

def auxDef_11738 {io : Type} [Fintype io] {c : ℕ} (e : io → L) (la : Fin 3 → io → Fin (c + 1)) :
    Fin 3 → L :=
  fun i => sumDef_201 e (la i)

end AuxStruct209

end aux_sym_5167.aux_sym_3096
