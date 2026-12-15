import Proofs.MatrixLinear.SearchHeightsMatrixLinearExists

namespace Arithmetic2.SearchHeights

namespace PolynomialRingsNs1288

open MvPolynomial V.SchemeSetting

theorem mvpoly_poly_eq_lem_1990 {R : Type} [CommRing R] (x : ℕ → R) (p : SearchProcedure) :
    p.val x = aeval x (p.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  simp [SearchProcedure.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem coeff_iff_lem_86 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) (l : ℕ) :
    IsCoreArithmeticExistsPred22 T x l = if h : l < T.length then x T[l] else 0 := by
  unfold IsCoreArithmeticExistsPred22
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

def polynomialRingsDef_888 (T : List ℕ) : List SearchProcedure := T.map fun j => [(false, [j])]

theorem mvpoly_poly_eq_lem_1580 : Primrec polynomialRingsDef_888 :=
  Primrec.list_map .id (Primrec.list_cons.comp (Primrec.pair (Primrec.const false)
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))) (Primrec.const [])).to₂

theorem mvpoly_poly_computable_eq_lem (T : List ℕ) (l : ℕ) : ((polynomialRingsDef_888 T).getD l []).val (X : ℕ → MvPolynomial ℕ ℤ) = IsCoreArithmeticExistsPred22 T (X : ℕ → MvPolynomial ℕ ℤ) l := by
  rw [coeff_iff_lem_86]
  split_ifs with h
  · simp [polynomialRingsDef_888, List.getD_eq_getElem?_getD, h, SearchProcedure.val]
  · simp [polynomialRingsDef_888, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h), SearchProcedure.val]

theorem mvpoly_poly_eq_of_computable_lem_2 (val_fld_4704 : MvpolyPolyStruct146) {α : Type} [Primcodable α] {T : α → List ℕ} (hT : Computable T) :
    LinearRecurrenceNatNs6 fun b : α × SearchProcedure => aeval (fun l => IsCoreArithmeticExistsPred22 (T b.1) (X : ℕ → MvPolynomial ℕ ℤ) l) (b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) :=
  val_fld_4704.subst (p := fun b : α × SearchProcedure => b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) (q := fun p => IsCoreArithmeticExistsPred22 (T p.1.1) (X : ℕ → MvPolynomial ℕ ℤ) p.2)
    ⟨Prod.snd, Computable.snd, fun _ => rfl⟩
    ⟨fun p => (polynomialRingsDef_888 (T p.1.1)).getD p.2 [], (Primrec.list_getD []).to_comp.comp
      (mvpoly_poly_eq_lem_1580.to_comp.comp (hT.comp (Computable.fst.comp .fst))) Computable.snd,
      fun _ => mvpoly_poly_computable_eq_lem _ _⟩

theorem mvpoly_poly_eq_lem_364 {R : Type} [CommRing R] (T : List ℕ) (D : SearchProcedure) (x : ℕ → R) :
    aeval x (aeval (fun l => IsCoreArithmeticExistsPred22 T (X : ℕ → MvPolynomial ℕ ℤ) l) (D.val (X : ℕ → MvPolynomial ℕ ℤ))) = D.val (IsCoreArithmeticExistsPred22 T x) := by
  rw [mvpoly_poly_eq_lem_1990 (IsCoreArithmeticExistsPred22 T x), aeval_eq_bind₁, aeval_bind₁]
  congr 1
  congr 1
  funext l
  rw [coeff_iff_lem_86, coeff_iff_lem_86]
  split_ifs <;> simp

theorem polynomial_rings_iff_lem_486 (E : List SearchProcedure) :
    (∀ z : ℕ → ℂ, ∃ c ∈ E, c.val z ≠ 0) ↔ ∀ x, ¬ IsLinearRecurrenceExistsPred2 E x := by
  constructor
  · rintro h x ⟨y, hy⟩
    obtain ⟨c, hc, coeff_ne_zero_of_val_lem⟩ := h (coreArithmeticDef_1216 x y)
    exact coeff_ne_zero_of_val_lem (hy c hc)
  · intro h z
    by_contra hz
    simp only [not_exists, not_and, ne_eq, not_not] at hz
    refine h (fun i => z (2 * i)) ⟨fun i => z (2 * i + 1), fun c hc => ?_⟩
    have : coreArithmeticDef_1216 (fun i => z (2 * i)) (fun i => z (2 * i + 1)) = z := funext fun i => by
      unfold coreArithmeticDef_1216
      split_ifs with hi
      · dsimp only
        rw [show 2 * (i / 2) = i by have := Nat.div_add_mod i 2; omega]
      · dsimp only
        rw [show 2 * (i / 2) + 1 = i by have := Nat.div_add_mod i 2; omega]
    rw [this]
    exact hz c hc

end PolynomialRingsNs1288

end Arithmetic2.SearchHeights
