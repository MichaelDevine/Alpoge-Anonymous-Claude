module
public import Proofs.PolynomialRings.LogCotangentMvpolyPoly402
public import Proofs.ArtinGalois.ArtinGaloisNs2802ArtinGalois62
public import Proofs.WittSubspace.VAbelianHeights608

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs874
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

structure AbelianHeightsStateNs (r p : ℕ) (γ K : Type) [Field K] [CharZero K] where
  W : γ ⊕ Fin (r + 1) → K
  U : Finset γ
  T : Finset (Fin (r + 1))
  D : T → Derivation ℚ K K
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  o : Fin (r + 1)
  q : Fin p → Fin (r + 1) → Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ
  J : Option T → T → Fin p

namespace AbelianHeightsStateNs
variable {r p : ℕ} {γ K : Type} [Field K] [CharZero K] (X : AbelianHeightsStateNs r p γ K)

def v : X.U ⊕ X.T → K := Sum.elim (fun j => X.W (.inl j)) fun t => X.W (.inr t)

def polynomialRingsDef_44 (l : Fin (r + 1)) : K := X.W (.inr l)

def convexMeasureDef_8 (i : Fin p) (t : X.T) : K := ∑ l, aeval X.W (X.q i X.o l) * X.D t (X.polynomialRingsDef_44 l)

def f (s : Option X.T) : K := (Matrix.of fun t t' : X.T => X.convexMeasureDef_8 (X.J s t) t').det

structure MatrixLinearNs104 [Fintype γ] (g : ℕ) : Prop where
  card_le : Fintype.card γ + r + p + 1 ≤ g
  sum_prod_eq_lem_94 : gen X.W = ⊤
  indep : AlgebraicIndependent ℚ X.v
  size : ∀ i, AlgOfSize g X.v (X.W i)
  dual : ∀ t, (∀ j, X.D t (X.W (.inl j)) = 0) ∧ ∀ t' : X.T, X.D t (X.polynomialRingsDef_44 t') = if t = t' then 1 else 0
  bounded : ∀ i b l, Bounded2 g (X.q i b l)
  prop_fld_226 : X.polynomialRingsDef_44 X.o = 1
  artin_galois_eq_lem_7100 : ∀ b, X.polynomialRingsDef_44 b ≠ 0 → (∀ l ∈ X.Λ b, X.polynomialRingsDef_44 l ≠ 0) ∧ ∀ i t, X.convexMeasureDef_8 i t = mvpolyPolyDef_402 (X.Λ b) b X.polynomialRingsDef_44
    (fun l => aeval (Sum.elim (fun j => X.W (.inl j)) fun j => X.polynomialRingsDef_44 j / X.polynomialRingsDef_44 b) (X.q i b l)) (X.D t)
  val_fld_6020 : X.f none ≠ 0
  jacobian : (Matrix.of fun s t : X.T => X.D t (X.f (some s) / X.f none)).det ≠ 0

def artin_galois_eq_lem_56 (b l : Fin (r + 1)) : K := X.polynomialRingsDef_44 l / X.polynomialRingsDef_44 b

def coeff (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : K :=
  aeval (Sum.elim (fun j => X.W (.inl j)) (X.artin_galois_eq_lem_56 b)) (X.q i b l)

def coreArithmeticDef_646 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  if l ∉ X.Λ b ∧ ε l = true then 1 + X.artin_galois_eq_lem_56 b l else X.artin_galois_eq_lem_56 b l

def mvpolyPolyIdealDef (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  if l ∈ X.Λ b then 1 else X.coreArithmeticDef_646 b ε l

def matrixDef_10 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) : X.U ⊕ X.T → K :=
  Sum.elim (fun j => X.W (.inl j)) fun t => X.coreArithmeticDef_646 b ε (φ t)

open Classical in
def AbelianHeightsStruct226 (deriv_sum_eq_of_coeff_lem : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : Prop :=
  (∀ j a, deriv_sum_eq_of_coeff_lem (.inl j) (X.v a) = if a = .inl j then 1 else 0) ∧ ∀ t, deriv_sum_eq_of_coeff_lem (.inr t) = X.D t

variable {F : Type} [Field F]

def polynomialRingsDef_758 (x : Fin (r + 1) → F) (b l : Fin (r + 1)) : F := x l / x b

def polynomialRingsDef_182 (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : F :=
  aeval (Sum.elim c (polynomialRingsDef_758 x b)) (X.q i b l)

def polynomialRingsDef_1056 (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : F :=
  if l ∉ X.Λ b ∧ ε l = true then 1 + polynomialRingsDef_758 x b l else polynomialRingsDef_758 x b l

def primeValDef (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : F :=
  if l ∈ X.Λ b then 1 else X.polynomialRingsDef_1056 x b ε l

def artinGaloisDef_1526 (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool)
    (φ : X.T → Fin (r + 1)) : X.U ⊕ X.T → F :=
  Sum.elim (fun j => c j) fun t => X.polynomialRingsDef_1056 x b ε (φ t)

section Pair
variable [Fintype γ] {g : ℕ}

abbrev combinatorics_graph_eq_of_finrank_lem : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1) → K := ArtinGaloisNs2802.cardDef_42 X.W

def index (a : X.U ⊕ X.T) : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1) :=
  (Fintype.equivFin (γ ⊕ Fin (r + 1)) (Sum.map Subtype.val Subtype.val a)).succ

def mvpoly_poly_eq_lem_28 (hX : X.MatrixLinearNs104 g) (deriv_sum_eq_of_coeff_lem : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : AbcStatement.Pair where
  K := K
  M := Fintype.card (γ ⊕ Fin (r + 1))
  x := X.combinatorics_graph_eq_of_finrank_lem
  x_zero := by simp [ArtinGaloisNs2802.cardDef_42]
  x_ne b h := by
    induction b using Fin.cases with
    | zero => simp [ArtinGaloisNs2802.cardDef_42] at h
    | succ b => exact ArtinGaloisNs2802.artin_galois_ne_zero_lem_788 X.W _ (by simpa [ArtinGaloisNs2802.cardDef_42] using h)
  adjoin_x := (ArtinGaloisNs2802.card_eq_zero_lem_54 X.W).trans hX.sum_prod_eq_lem_94
  n := Fintype.card (X.U ⊕ X.T)
  deriv_sum_eq_of_coeff_lem := deriv_sum_eq_of_coeff_lem.reindex (Fintype.equivFin _)
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def polynomialRingsDef_90 (hX : X.MatrixLinearNs104 g) (deriv_sum_eq_of_coeff_lem : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) :
    Fin (X.mvpoly_poly_eq_lem_28 hX deriv_sum_eq_of_coeff_lem).n → Fin ((X.mvpoly_poly_eq_lem_28 hX deriv_sum_eq_of_coeff_lem).M + 1) :=
  fun i => X.index ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

def IsWittSubspaceNePred2 (hX : X.MatrixLinearNs104 g) (deriv_sum_eq_of_coeff_lem : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) : Fin (X.mvpoly_poly_eq_lem_28 hX deriv_sum_eq_of_coeff_lem).n → (X.mvpoly_poly_eq_lem_28 hX deriv_sum_eq_of_coeff_lem).K :=
  fun i => X.matrixDef_10 b ε φ ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

end Pair

end AbelianHeightsStateNs

end Corollaries.LogCotangent.WittSubspaceNs874
