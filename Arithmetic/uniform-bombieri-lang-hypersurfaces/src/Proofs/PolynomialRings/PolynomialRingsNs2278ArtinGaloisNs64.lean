import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart3

noncomputable section

open MvPolynomial

namespace Arithmetic2.Hyperbolic.Log2.PolynomialRingsNs2278

inductive ArtinGaloisNs64 (n M R : ℕ) : Type
  | frame (a : Fin (n + 1)) (i : Fin (M + 1))
  | coord (j : Fin n)
  | lift (j : Fin n) (r : Fin R)
  | zeta
  | val_fld_4686
  | zmod_eq_lem_242
  | val_fld_5430
  deriving DecidableEq, Fintype

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n M R P : ℕ}

def mvpolyPolyMvpolyDef_48 (x : Fin (M + 1) → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K)
    (c : Fin n → Fin R → K) (ζ v m : K) : ArtinGaloisNs64 n M R → K
  | .frame a i => schemesCurvesDef_514 x D a i
  | .coord j => ξ j
  | .lift j r => c j r
  | .zeta => ζ
  | .val_fld_4686 => ζ⁻¹
  | .zmod_eq_lem_242 => v⁻¹
  | .val_fld_5430 => m⁻¹

def mvpolyPolyMvpolyDef_66 (θ : Fin R → Fin P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin P → MvPolynomial (Fin (M + 1)) k) :
    Fin (n + 1) → Fin P → MvPolynomial (ArtinGaloisNs64 n M R) k :=
  Fin.cons (fun a => rename (ArtinGaloisNs64.frame 0) (u a)) fun j a =>
    ∑ r, X (ArtinGaloisNs64.lift j r) * rename (ArtinGaloisNs64.frame 0) (θ r a)

variable (k) in
def mvpolyPolyDef_226 : Fin (n + 1) → MvPolynomial (ArtinGaloisNs64 n M R) k :=
  Fin.cons 1 fun j => X (ArtinGaloisNs64.coord j)

theorem witt_subspace_eq_lem_1642 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {r N : ℕ}
    (V : Fin r → Fin N → A) (α : Fin r → Fin N) :
    f (mvpolyPolyMvpolyDef V α) = mvpolyPolyMvpolyDef (fun a b => f (V a b)) α := by
  simp only [mvpolyPolyMvpolyDef, RingHom.map_det]
  congr 1

theorem polynomial_rings_eq_lem_6682 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {r N Q : ℕ}
    (l : Fin N → (Fin r → Fin Q) → A) (y : Fin N → A) (V : Fin r → Fin Q → A) :
    f (derivDef_2 l y V) = derivDef_2 (fun i α => f (l i α)) (fun i => f (y i)) fun a b => f (V a b) := by
  simp only [derivDef_2, map_sum, map_mul, witt_subspace_eq_lem_1642]

variable {A : Type} [CommRing A] [Algebra k A]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_562 {ι : Type} (w : ι → A) {r N : ℕ} (V : Fin r → Fin N → MvPolynomial ι k)
    (α : Fin r → Fin N) : aeval w (mvpolyPolyMvpolyDef V α) = mvpolyPolyMvpolyDef (fun a b => aeval w (V a b)) α :=
  witt_subspace_eq_lem_1642 (aeval w).toRingHom V α

theorem polynomial_rings_eq_of_mvpoly_poly_lem_714 {ι : Type} (w : ι → A) {r N Q : ℕ}
    (l : Fin N → (Fin r → Fin Q) → MvPolynomial ι k)
    (y : Fin N → MvPolynomial ι k) (V : Fin r → Fin Q → MvPolynomial ι k) :
    aeval w (derivDef_2 l y V) =
      derivDef_2 (fun i α => aeval w (l i α)) (fun i => aeval w (y i)) fun a b => aeval w (V a b) :=
  polynomial_rings_eq_lem_6682 (aeval w).toRingHom l y V

theorem sum_eq_of_mvpoly_poly_lem_4 (w : ArtinGaloisNs64 n M R → A) (θ : Fin R → Fin P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin P → MvPolynomial (Fin (M + 1)) k) :
    (fun b a => aeval w (mvpolyPolyMvpolyDef_66 θ u b a)) =
      Fin.cons (fun a => aeval (fun i => w (.frame 0 i)) (u a)) fun j a =>
        ∑ r, w (.lift j r) * aeval (fun i => w (.frame 0 i)) (θ r a) := by
  funext b a
  cases b using Fin.cases with
  | zero => simp [mvpolyPolyMvpolyDef_66, aeval_rename, Function.comp_def]
  | succ j => simp [mvpolyPolyMvpolyDef_66, aeval_rename, Function.comp_def]

theorem polynomial_rings_eq_lem_3732 (w : ArtinGaloisNs64 n M R → A) (i : Fin (n + 1)) :
    aeval w (mvpolyPolyDef_226 k i) = (Fin.cons 1 fun j => w (ArtinGaloisNs64.coord j) : Fin (n + 1) → A) i := by
  cases i using Fin.cases with
  | zero => simp [mvpolyPolyDef_226]
  | succ j => simp [mvpolyPolyDef_226]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1090 [Algebra k ℂ] {N : ℕ} (y : Space2 N) (G : MvPolynomial (Fin N) k) :
    eval y (map (algebraMap k ℂ) G) = aeval y G := by
  rw [eval_map, aeval_def]

end Arithmetic2.Hyperbolic.Log2.PolynomialRingsNs2278
