import Proofs.MvPolynomial.MvpolySubmoduleIdealLt

namespace aux_sym_5167.AuxNs5782

namespace AuxNs3763

open MvPolynomial V.aux_sym_956

theorem aeval_eq_lem_120 {R : Type} [CommRing R] (x : ℕ → R) (p : AuxNs44) :
    p.val x = aeval x (p.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  simp [AuxNs44.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem aux_lem_29110 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) (l : ℕ) :
    aux_sym_357 T x l = if h : l < T.length then x T[l] else 0 := by
  unfold aux_sym_357
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

def listDef_70 (T : List ℕ) : List AuxNs44 := T.map fun j => [(false, [j])]

theorem computable_lem_512 : Primrec listDef_70 :=
  Primrec.list_map .id (Primrec.list_cons.comp (Primrec.pair (Primrec.const false)
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))) (Primrec.const [])).to₂

theorem mvpoly_eq_of_list_lem_7 (T : List ℕ) (l : ℕ) : ((listDef_70 T).getD l []).val (X : ℕ → MvPolynomial ℕ ℤ) = aux_sym_357 T (X : ℕ → MvPolynomial ℕ ℤ) l := by
  rw [aux_lem_29110]
  split_ifs with h
  · simp [listDef_70, List.getD_eq_getElem?_getD, h, AuxNs44.val]
  · simp [listDef_70, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h), AuxNs44.val]

theorem mvpoly_aeval_of_computable_lem (aux_sym_7773 : MvpolyMatrixDetStruct3) {α : Type} [Primcodable α] {T : α → List ℕ} (hT : Computable T) :
    AuxNs4079 fun b : α × AuxNs44 => aeval (fun l => aux_sym_357 (T b.1) (X : ℕ → MvPolynomial ℕ ℤ) l) (b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) :=
  aux_sym_7773.subst (p := fun b : α × AuxNs44 => b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) (q := fun p => aux_sym_357 (T p.1.1) (X : ℕ → MvPolynomial ℕ ℤ) p.2)
    ⟨Prod.snd, Computable.snd, fun _ => rfl⟩
    ⟨fun p => (listDef_70 (T p.1.1)).getD p.2 [], (Primrec.list_getD []).to_comp.comp
      (computable_lem_512.to_comp.comp (hT.comp (Computable.fst.comp .fst))) Computable.snd,
      fun _ => mvpoly_eq_of_list_lem_7 _ _⟩

theorem mvpoly_aeval_eq_of_list_lem {R : Type} [CommRing R] (T : List ℕ) (D : AuxNs44) (x : ℕ → R) :
    aeval x (aeval (fun l => aux_sym_357 T (X : ℕ → MvPolynomial ℕ ℤ) l) (D.val (X : ℕ → MvPolynomial ℕ ℤ))) = D.val (aux_sym_357 T x) := by
  rw [aeval_eq_lem_120 (aux_sym_357 T x), aeval_eq_bind₁, aeval_bind₁]
  congr 1
  congr 1
  funext l
  rw [aux_lem_29110, aux_lem_29110]
  split_ifs <;> simp

theorem complex_iff_of_list_lem (E : List AuxNs44) :
    (∀ z : ℕ → ℂ, ∃ c ∈ E, c.val z ≠ 0) ↔ ∀ x, ¬ auxDef_258 E x := by
  constructor
  · rintro h x ⟨y, hy⟩
    obtain ⟨c, hc, aux_sym_8036⟩ := h (aux_sym_4646 x y)
    exact aux_sym_8036 (hy c hc)
  · intro h z
    by_contra hz
    simp only [not_exists, not_and, ne_eq, not_not] at hz
    refine h (fun i => z (2 * i)) ⟨fun i => z (2 * i + 1), fun c hc => ?_⟩
    have : aux_sym_4646 (fun i => z (2 * i)) (fun i => z (2 * i + 1)) = z := funext fun i => by
      unfold aux_sym_4646
      split_ifs with hi
      · dsimp only
        rw [show 2 * (i / 2) = i by have := Nat.div_add_mod i 2; omega]
      · dsimp only
        rw [show 2 * (i / 2) + 1 = i by have := Nat.div_add_mod i 2; omega]
    rw [this]
    exact hz c hc

end AuxNs3763

end aux_sym_5167.AuxNs5782
