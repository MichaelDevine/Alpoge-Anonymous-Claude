import Proofs.General.AuxLemmas610

noncomputable section

open MvPolynomial

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs6708

inductive aux_sym_264 (n M R : ℕ) : Type
  | frame (a : Fin (n + 1)) (i : Fin (M + 1))
  | coord (j : Fin n)
  | lift (j : Fin n) (r : Fin R)
  | zeta
  | ctor_6
  | aux_sym_2250
  | ctor_7
  deriving DecidableEq, Fintype

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n M R P : ℕ}

def derivationDef_14 (x : Fin (M + 1) → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K)
    (c : Fin n → Fin R → K) (ζ v m : K) : aux_sym_264 n M R → K
  | .frame a i => derivationDef_80 x D a i
  | .coord j => ξ j
  | .lift j r => c j r
  | .zeta => ζ
  | .ctor_6 => ζ⁻¹
  | .aux_sym_2250 => v⁻¹
  | .ctor_7 => m⁻¹

def mvpolySumDef_10 (θ : Fin R → Fin P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin P → MvPolynomial (Fin (M + 1)) k) :
    Fin (n + 1) → Fin P → MvPolynomial (aux_sym_264 n M R) k :=
  Fin.cons (fun a => rename (aux_sym_264.frame 0) (u a)) fun j a =>
    ∑ r, X (aux_sym_264.lift j r) * rename (aux_sym_264.frame 0) (θ r a)

variable (k) in
def mvpolyDef_51 : Fin (n + 1) → MvPolynomial (aux_sym_264 n M R) k :=
  Fin.cons 1 fun j => X (aux_sym_264.coord j)

theorem eq_of_ring_hom_lem_219 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {r N : ℕ}
    (V : Fin r → Fin N → A) (α : Fin r → Fin N) :
    f (aux_sym_14 V α) = aux_sym_14 (fun a b => f (V a b)) α := by
  simp only [aux_sym_14, RingHom.map_det]
  congr 1

theorem eq_of_ring_hom_lem_406 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {r N Q : ℕ}
    (l : Fin N → (Fin r → Fin Q) → A) (y : Fin N → A) (V : Fin r → Fin Q → A) :
    f (aux_sym_71 l y V) = aux_sym_71 (fun i α => f (l i α)) (fun i => f (y i)) fun a b => f (V a b) := by
  simp only [aux_sym_71, map_sum, map_mul, eq_of_ring_hom_lem_219]

variable {A : Type} [CommRing A] [Algebra k A]

theorem aeval_lem_32 {ι : Type} (w : ι → A) {r N : ℕ} (V : Fin r → Fin N → MvPolynomial ι k)
    (α : Fin r → Fin N) : aeval w (aux_sym_14 V α) = aux_sym_14 (fun a b => aeval w (V a b)) α :=
  eq_of_ring_hom_lem_219 (aeval w).toRingHom V α

theorem aeval_of_mvpoly_lem_54 {ι : Type} (w : ι → A) {r N Q : ℕ}
    (l : Fin N → (Fin r → Fin Q) → MvPolynomial ι k)
    (y : Fin N → MvPolynomial ι k) (V : Fin r → Fin Q → MvPolynomial ι k) :
    aeval w (aux_sym_71 l y V) =
      aux_sym_71 (fun i α => aeval w (l i α)) (fun i => aeval w (y i)) fun a b => aeval w (V a b) :=
  eq_of_ring_hom_lem_406 (aeval w).toRingHom l y V

theorem aeval_sum_of_mvpoly_lem (w : aux_sym_264 n M R → A) (θ : Fin R → Fin P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin P → MvPolynomial (Fin (M + 1)) k) :
    (fun b a => aeval w (mvpolySumDef_10 θ u b a)) =
      Fin.cons (fun a => aeval (fun i => w (.frame 0 i)) (u a)) fun j a =>
        ∑ r, w (.lift j r) * aeval (fun i => w (.frame 0 i)) (θ r a) := by
  funext b a
  cases b using Fin.cases with
  | zero => simp [mvpolySumDef_10, aeval_rename, Function.comp_def]
  | succ j => simp [mvpolySumDef_10, aeval_rename, Function.comp_def]

theorem aeval_eq_lem_85 (w : aux_sym_264 n M R → A) (i : Fin (n + 1)) :
    aeval w (mvpolyDef_51 k i) = (Fin.cons 1 fun j => w (aux_sym_264.coord j) : Fin (n + 1) → A) i := by
  cases i using Fin.cases with
  | zero => simp [mvpolyDef_51]
  | succ j => simp [mvpolyDef_51]

theorem alg_hom_complex_eq_of_mvpoly_lem_10 [Algebra k ℂ] {N : ℕ} (y : AuxStruct22 N) (G : MvPolynomial (Fin N) k) :
    eval y (map (algebraMap k ℂ) G) = aeval y G := by
  rw [eval_map, aeval_def]

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs6708
