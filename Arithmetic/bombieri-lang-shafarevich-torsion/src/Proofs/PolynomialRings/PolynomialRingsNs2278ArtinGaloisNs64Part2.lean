import Proofs.SchemesCurves.HyperbolicHyperbolicFinite

noncomputable section

open MvPolynomial

namespace Arithmetic2.Hyperbolic.PolynomialRingsNs2278

open Arithmetic2.Hyperbolic

inductive ArtinGaloisNs64 (n M : ℕ) : Type
  | frame (a : Fin (n + 1)) (i : Fin (M + 1))
  | coord (j : Fin n)
  | zeta
  | val_fld_4686
  | zmod_eq_lem_242
  deriving DecidableEq, Fintype

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n M : ℕ}

def mvpolyPolyMvpolyDef_48 (x : Fin (M + 1) → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (ζ v : K) :
    ArtinGaloisNs64 n M → K
  | .frame a i => schemesCurvesDef_514 x D a i
  | .coord j => ξ j
  | .zeta => ζ
  | .val_fld_4686 => ζ⁻¹
  | .zmod_eq_lem_242 => v⁻¹

variable (k) in
def mvpolyPolyDef_1414 (α : Fin (n + 1) → Fin (M + 1)) : MvPolynomial (ArtinGaloisNs64 n M) k :=
  mvpolyPolyMvpolyDef (fun a i => X (ArtinGaloisNs64.frame a i)) α

def mvpolyPolyDef_1210 (c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → k) : MvPolynomial (ArtinGaloisNs64 n M) k :=
  derivDef_2 (fun i α => C (c i α)) (fun i => X (ArtinGaloisNs64.frame 0 i)) fun a i => X (ArtinGaloisNs64.frame a i)

variable (k) in
def mvpolyPolyDef_226 : Fin (n + 1) → MvPolynomial (ArtinGaloisNs64 n M) k :=
  Fin.cons 1 fun j => X (ArtinGaloisNs64.coord j)

variable {A : Type} [CommRing A] [Algebra k A]

theorem matrix_linear_eq_lem_4336 (w : ArtinGaloisNs64 n M → A) (α : Fin (n + 1) → Fin (M + 1)) :
    aeval w (mvpolyPolyDef_1414 k α) = mvpolyPolyMvpolyDef (fun a i => w (ArtinGaloisNs64.frame a i)) α := by
  simp only [mvpolyPolyDef_1414, mvpolyPolyMvpolyDef, AlgHom.map_det]
  congr 1
  ext a b
  simp [AlgHom.mapMatrix_apply]

theorem polynomial_rings_eq_lem_6016 (w : ArtinGaloisNs64 n M → A) (c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → k) :
    aeval w (mvpolyPolyDef_1210 c) =
      derivDef_2 (fun i α => algebraMap k A (c i α)) (fun i => w (ArtinGaloisNs64.frame 0 i)) fun a i => w
          (ArtinGaloisNs64.frame a i) := by
  simp only [mvpolyPolyDef_1210, derivDef_2, map_sum, map_mul, aeval_C, aeval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [show mvpolyPolyMvpolyDef (fun a i => (X (ArtinGaloisNs64.frame a i) : MvPolynomial (ArtinGaloisNs64 n M) k)) α = mvpolyPolyDef_1414 k
      α from rfl,
    matrix_linear_eq_lem_4336]

theorem polynomial_rings_eq_lem_3732 (w : ArtinGaloisNs64 n M → A) (i : Fin (n + 1)) :
    aeval w (mvpolyPolyDef_226 k i) = (Fin.cons 1 fun j => w (ArtinGaloisNs64.coord j) : Fin (n + 1) → A) i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [mvpolyPolyDef_226]

end Arithmetic2.Hyperbolic.PolynomialRingsNs2278
