import Proofs.Scheme.SchemeSheafIntermediateField2

noncomputable section

open MvPolynomial

namespace aux_sym_5167.AuxNs5459.AuxNs6708

open aux_sym_5167.AuxNs5459

inductive aux_sym_264 (n M : ℕ) : Type
  | frame (a : Fin (n + 1)) (i : Fin (M + 1))
  | coord (j : Fin n)
  | zeta
  | ctor_6
  | aux_sym_2250
  deriving DecidableEq, Fintype

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n M : ℕ}

def derivationDef_14 (x : Fin (M + 1) → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (ζ v : K) :
    aux_sym_264 n M → K
  | .frame a i => derivationDef_80 x D a i
  | .coord j => ξ j
  | .zeta => ζ
  | .ctor_6 => ζ⁻¹
  | .aux_sym_2250 => v⁻¹

variable (k) in
def aux_sym_10784 (α : Fin (n + 1) → Fin (M + 1)) : MvPolynomial (aux_sym_264 n M) k :=
  aux_sym_14 (fun a i => X (aux_sym_264.frame a i)) α

def mvpolyDef_287 (c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → k) : MvPolynomial (aux_sym_264 n M) k :=
  aux_sym_71 (fun i α => C (c i α)) (fun i => X (aux_sym_264.frame 0 i)) fun a i => X (aux_sym_264.frame a i)

variable (k) in
def mvpolyDef_51 : Fin (n + 1) → MvPolynomial (aux_sym_264 n M) k :=
  Fin.cons 1 fun j => X (aux_sym_264.coord j)

variable {A : Type} [CommRing A] [Algebra k A]

theorem aeval_lem_20 (w : aux_sym_264 n M → A) (α : Fin (n + 1) → Fin (M + 1)) :
    aeval w (aux_sym_10784 k α) = aux_sym_14 (fun a i => w (aux_sym_264.frame a i)) α := by
  simp only [aux_sym_10784, aux_sym_14, AlgHom.map_det]
  congr 1
  ext a b
  simp [AlgHom.mapMatrix_apply]

theorem aeval_lem_63 (w : aux_sym_264 n M → A) (c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → k) :
    aeval w (mvpolyDef_287 c) =
      aux_sym_71 (fun i α => algebraMap k A (c i α)) (fun i => w (aux_sym_264.frame 0 i)) fun a i => w
          (aux_sym_264.frame a i) := by
  simp only [mvpolyDef_287, aux_sym_71, map_sum, map_mul, aeval_C, aeval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [show aux_sym_14 (fun a i => (X (aux_sym_264.frame a i) : MvPolynomial (aux_sym_264 n M) k)) α = aux_sym_10784 k
      α from rfl,
    aeval_lem_20]

theorem aeval_eq_lem_85 (w : aux_sym_264 n M → A) (i : Fin (n + 1)) :
    aeval w (mvpolyDef_51 k i) = (Fin.cons 1 fun j => w (aux_sym_264.coord j) : Fin (n + 1) → A) i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [mvpolyDef_51]

end aux_sym_5167.AuxNs5459.AuxNs6708
