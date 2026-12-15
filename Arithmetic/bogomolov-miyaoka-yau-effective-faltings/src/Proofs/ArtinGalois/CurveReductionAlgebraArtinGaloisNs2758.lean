module
public import Proofs.ArtinGalois.ArtinGaloisNs2170DerivCoeffExists

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

section Algebra

variable {R S : Type} [CommRing R] [CommRing S]

def ArtinGaloisNs2758 (d : ℕ) (q : R[X][Y]) : Prop :=
  ∀ i j : ℕ, (q.coeff j).coeff i ≠ 0 → i + j ≤ d

def coeffNatDegSumDef_20 [Algebra R S] (d : ℕ) (q : R[X][Y]) (w u v : S) : S :=
  ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
    algebraMap R S ((q.coeff j).coeff i) * u ^ i * v ^ j * w ^ (d - i - j)

def ArtinGaloisNs1268 (R : Type) [CommRing R] (c : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ c → (i : R) ≠ 0

def submoduleSumDef {io : Type} [Fintype io] {c : ℕ} (e : io → S) (la : io → Fin (c + 1)) : S :=
  ∑ a, ((la a : ℕ) : S) * e a

def submoduleAbsDef_6 (R : Type) [CommRing R] [Algebra R S] {io : Type} (e : io → S) (m : ℕ) :
    Submodule R S :=
  (MvPolynomial.homogeneousSubmodule io R m).map (MvPolynomial.aeval e).toLinearMap

def derivDef_84 (n : ℕ) (G : R[X][Y]) : R[X] :=
  resultant G (derivative G) n (n - 1)

def matrixDerivCoeffDef [Algebra ℚ R] (r : ℕ) (B : R[X]) : R[X] :=
  Matrix.charpoly (Matrix.of fun i j : Fin r =>
    ((B * X ^ (j : ℕ)) %ₘ (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B)).coeff i)

def absDef_494 [Algebra ℚ R] : ℕ → R[X] → R[X]
  | 0, _ => X
  | r + 1, B => (absDef_494 r (matrixDerivCoeffDef r B)).comp B

def absDef_94 [Algebra ℚ R] : (r : ℕ) → R[X] → Fin r → R
  | 0, _ => Fin.elim0
  | r + 1, B => Fin.cons ((absDef_494 r (matrixDerivCoeffDef r B)).eval 0) (absDef_94 r (matrixDerivCoeffDef r B))

def natDegDef_2 {F : Type} [Field F] (r : ℕ) (N : F[X]) : F[X] :=
  X ^ (r - N.natDegree) * (N * C N.leadingCoeff⁻¹)

end Algebra

section CoreArithmeticNs2430

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def ArtinGaloisNs998 (A : CoreArithmeticNs1746 k L) (s : L) (P : CoreArithmeticNs226 k L) : Prop :=
  P.1 s = WithZero.exp (A P)

structure ArtinGaloisNs1122 (x y : L) (G : k[X][Y]) : Prop where
  transcendental : Transcendental k x
  monic : G.Monic
  aeval_eq_zero : aevalAeval x y G = 0
  artin_galois_eq_lem_5068 : adjoin k {x, y} = ⊤
  natDegree_eq : G.natDegree = finrank k⟮x⟯ L

def ArtinGaloisNs3078 (x y : L) (G : k[X][Y]) (P : CoreArithmeticNs226 k L) : Prop :=
  P.1 x ≤ 1 ∧ P.1 (aevalAeval x y (derivative G)) = 1

def artinGaloisDef_278 (s : Fin 3 → L) : L := s 1 / s 0

def artinGaloisDef_1564 (s : Fin 3 → L) : L := s 2 / s 0

structure IsChart (A : CoreArithmeticNs1746 k L) (s : Fin 3 → L) : Prop where
  mem : ∀ i, s i ∈ matrixDef_200 A
  free : ∀ P, ArtinGaloisNs998 A (s 0) P ∨ ArtinGaloisNs998 A (s 1) P
  transcendental : Transcendental k (artinGaloisDef_278 s)
  artin_galois_eq_lem_5068 : adjoin k {artinGaloisDef_278 s, artinGaloisDef_1564 s} = ⊤

structure ArtinGaloisNs2528 (A : CoreArithmeticNs1746 k L) (s : Fin 3 → L) (G : k[X][Y]) : Prop extends IsChart A s where
  CombinatoricsGraphNs350 : ArtinGaloisNs1122 (artinGaloisDef_278 s) (artinGaloisDef_1564 s) G
  nat_deg_fld_2 : ArtinGaloisNs2758 G.natDegree G
  IsMvpolyPolyExistsPred114 : IsDerivCoeffExistsPred2 k (artinGaloisDef_278 s)

def derivNatDegDef (s : Fin 3 → L) (G : k[X][Y]) : L :=
  s 0 ^ G.natDegree * aevalAeval (artinGaloisDef_278 s) (artinGaloisDef_1564 s) (derivative G)

def artinGaloisDef_1340 {io : Type} [Fintype io] {c : ℕ} (e : io → L) (la : Fin 3 → io → Fin (c + 1)) :
    Fin 3 → L :=
  fun i => submoduleSumDef e (la i)

end CoreArithmeticNs2430

end Arithmetic2.CurveReduction
