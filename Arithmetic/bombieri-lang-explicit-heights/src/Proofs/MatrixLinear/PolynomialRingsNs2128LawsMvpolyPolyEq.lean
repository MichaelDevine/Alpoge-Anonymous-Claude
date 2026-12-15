import Proofs.LinearRecurrence.SearchHeightsLinearRecurrenceNat
import Proofs.CoreArithmetic.SchemeSettingCoreArithmeticEqPart6
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatIdPart2

noncomputable section

namespace Arithmetic2.SearchHeights.PolynomialRingsNs2128

open MvPolynomial V.SchemeSetting
open private core_arithmetic_eq_lem_19054 core_arithmetic_eq_lem_13948 core_arithmetic_eq_lem_2846 core_arithmetic_eq_lem_23612 from
  Proofs.CoreArithmetic.SchemeSettingCoreArithmeticEqPart6

variable {α : Type} [Primcodable α]

def mvpoly_poly_eq_lem : SearchProcedure := [(false, [])]

def matrixLinearDef_688 (f : ℕ → ℕ) (c : SearchProcedure) : SearchProcedure := c.map fun m => (m.1, m.2.map f)

def artinGaloisDef_976 (L : List ℕ) (d : ℕ → SearchProcedure) : SearchProcedure := L.foldr (fun i acc => SearchProcedure.mul (d i) acc) mvpoly_poly_eq_lem

def matrixLinearDef_650 (c : SearchProcedure) (d : ℕ → SearchProcedure) : SearchProcedure := c.flatMap fun m => SearchProcedure.mul [(m.1, [])] (artinGaloisDef_976 m.2 d)

def matrixLinearDef_954 (i k : ℕ) : ℕ :=
  Nat.pair ((Nat.unpair k).1 + min ((Nat.unpair k).1 + 1 - i) 1) ((Nat.unpair k).2 + 1)

def mvpolyPolyMatrixDef_70 (n : ℕ) (c : SearchProcedure) : SearchProcedure :=
  (List.range (n + 1)).flatMap fun i => SearchProcedure.mul [(Nat.bodd i, [Nat.pair i 0])] (matrixLinearDef_688 (matrixLinearDef_954 i) c)

def mvpolyPolyMatrixDef_94 : ℕ → SearchProcedure
  | 0 => mvpoly_poly_eq_lem
  | n + 1 => mvpolyPolyMatrixDef_70 n (mvpolyPolyMatrixDef_94 n)

def generic (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial ℕ ℤ) := Matrix.of fun i j => X (Nat.pair i j)

theorem matrix_linear_eq_lem_12576 {R : Type} [CommRing R] (x : ℕ → R) (p q : SearchProcedure) :
    SearchProcedure.val x (p ++ q) = SearchProcedure.val x p + SearchProcedure.val x q := by
  simp [SearchProcedure.val]

theorem matrix_linear_eq_lem_8476 {β R : Type} [CommRing R] (x : ℕ → R) (L : List β) (g : β → SearchProcedure) :
    SearchProcedure.val x (L.flatMap g) = (L.map fun b => SearchProcedure.val x (g b)).sum := by
  induction L with
  | nil => simp [SearchProcedure.val]
  | cons b L ih => rw [List.flatMap_cons, matrix_linear_eq_lem_12576, ih, List.map_cons, List.sum_cons]

theorem core_arithmetic_ne_lem_58 {R : Type} [CommRing R] (x : ℕ → R) (b : Bool) (l : List ℕ) :
    SearchProcedure.val x [(b, l)] = (if b then -1 else 1) * (l.map x).prod := by
  simp [SearchProcedure.val]

theorem tensor_liouville_eq_zero_lem_2 {R : Type} [CommRing R] (x : ℕ → R) : SearchProcedure.val x mvpoly_poly_eq_lem = 1 := by
  simp [mvpoly_poly_eq_lem, SearchProcedure.val]

theorem matrix_linear_eq_lem_490 {R : Type} [CommRing R] (x : ℕ → R) (f : ℕ → ℕ) (c : SearchProcedure) :
    SearchProcedure.val x (matrixLinearDef_688 f c) = SearchProcedure.val (fun i => x (f i)) c := by
  simp [SearchProcedure.val, matrixLinearDef_688, Function.comp_def]

theorem sum_mem_lem_424 {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem prod_mem_lem_120 {M : Type} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.prod_range_succ, ih]

theorem mvpoly_poly_abs_lt_lem_2 (i : ℕ) : ((-1 : MvPolynomial ℕ ℤ) ^ i) = if Nat.bodd i then -1 else 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, ih, Nat.bodd_succ]; cases Nat.bodd i <;> simp

theorem matrix_linear_eq_lem_5266 {n : ℕ} (i : Fin (n + 1)) (i' : Fin n) :
    (i.succAbove i' : ℕ) = (i' : ℕ) + min ((i' : ℕ) + 1 - (i : ℕ)) 1 := by
  rcases lt_or_ge (i' : ℕ) i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    simp only [Fin.val_castSucc]
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    simp only [Fin.val_succ]
    omega

section Laws

variable (hC : IsMvpolyPolyDerivIffPred)
include hC

theorem mvpoly_poly_eq_lem_628 (p q : SearchProcedure) : SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (p ++ q) = SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p + SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).1

theorem core_arithmetic_eq_lem_15990 (p q : SearchProcedure) : SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (p.core_arithmetic_prop_lem_12 q) = SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p - SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).2.1

theorem matrix_linear_prop_lem_644 (p q : SearchProcedure) : SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (p.mul q) = SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p * SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).2.2.1

theorem mvpoly_poly_deriv_iff_lem_2 (p : SearchProcedure) (l : ℕ) : SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (p.tendsto_exists_lem l) = pderiv l (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p) := (hC p p).2.2.2.1 l

theorem mvpoly_poly_iff_lem_180 (p : SearchProcedure) : p.polynomialRingsDef_22 = true ↔ SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p = 0 := (hC p p).2.2.2.2.1

theorem mvpoly_poly_eq_lem_1990 {R : Type} [CommRing R] (x : ℕ → R) (p : SearchProcedure) : p.val x = aeval x (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p) :=
  (hC p p).2.2.2.2.2.1 R x

theorem mvpoly_poly_eq_lem_796 (f : ℕ → ℕ) (c : SearchProcedure) : SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (matrixLinearDef_688 f c) = rename f (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) c) := by
  rw [matrix_linear_eq_lem_490, mvpoly_poly_eq_lem_1990 hC, ← aeval_X_left_apply (rename f _), aeval_rename]
  rfl

theorem mvpoly_poly_eq_lem_756 (L : List ℕ) (d : ℕ → SearchProcedure) :
    SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (artinGaloisDef_976 L d) = (L.map fun i => SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)).prod := by
  induction L with
  | nil => simp [artinGaloisDef_976, tensor_liouville_eq_zero_lem_2]
  | cons i L ih =>
    rw [artinGaloisDef_976, List.foldr_cons, matrix_linear_prop_lem_644 hC, ← artinGaloisDef_976, ih, List.map_cons, List.prod_cons]

theorem mvpoly_poly_eq_lem_2192 (c : SearchProcedure) (d : ℕ → SearchProcedure) :
    SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (matrixLinearDef_650 c d) = SearchProcedure.val (fun i => SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)) c := by
  rw [matrixLinearDef_650, matrix_linear_eq_lem_8476]
  change _ = (c.map fun m => (if m.1 then -1 else 1) *
    (m.2.map fun i => SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)).prod).sum
  congr 1
  refine List.map_congr_left fun m _ => ?_
  rw [matrix_linear_prop_lem_644 hC, mvpoly_poly_eq_lem_756 hC, core_arithmetic_ne_lem_58]
  simp

theorem mvpoly_poly_matrix_eq_lem_54 (n : ℕ) : SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (mvpolyPolyMatrixDef_94 n) = (generic n).det := by
  induction n with
  | zero => simp [mvpolyPolyMatrixDef_94, tensor_liouville_eq_zero_lem_2, generic]
  | succ n ih =>
    rw [mvpolyPolyMatrixDef_94, mvpolyPolyMatrixDef_70, matrix_linear_eq_lem_8476, sum_mem_lem_424, ← Fin.sum_univ_eq_sum_range, Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : (generic (n + 1)).submatrix i.succAbove Fin.succ = (rename (matrixLinearDef_954 i)).mapMatrix (generic n) := by
      ext i' j'
      simp [generic, matrixLinearDef_954, matrix_linear_eq_lem_5266]
    rw [matrix_linear_prop_lem_644 hC, core_arithmetic_ne_lem_58, mvpoly_poly_eq_lem_796 hC, ih, hsub, ← AlgHom.map_det, mvpoly_poly_abs_lt_lem_2]
    simp [generic]

end Laws

section Computable

variable {γ : Type} [Primcodable γ]

@[fun_prop] theorem computable_eq_lem_252 {f g : γ → SearchProcedure} (hf : Computable f) (hg : Computable g) :
    Computable fun a => SearchProcedure.core_arithmetic_prop_lem_12 (f a) (g a) := core_arithmetic_eq_lem_19054.to_comp.comp hf hg

@[fun_prop] theorem computable_eq_lem_1218 {f g : γ → SearchProcedure} (hf : Computable f) (hg : Computable g) :
    Computable fun a => SearchProcedure.mul (f a) (g a) := core_arithmetic_eq_lem_13948.to_comp.comp hf hg

@[fun_prop] theorem computable_eq_lem_624 {f : γ → ℕ} (hf : Computable f) : Computable fun a => Nat.bodd (f a) :=
  Primrec.nat_bodd.to_comp.comp hf

theorem computable_eq_lem_1306 : Computable SearchProcedure.polynomialRingsDef_22 := core_arithmetic_eq_lem_23612.to_comp

theorem computable_eq_lem_1050 : Computable₂ SearchProcedure.tendsto_exists_lem := core_arithmetic_eq_lem_2846.to_comp

@[fun_prop] theorem computable_eq_lem_894 {f : γ → ℕ → ℕ} (hf : Computable fun x : γ × ℕ => f x.1 x.2)
    {c : γ → SearchProcedure} (hc : Computable c) : Computable fun a => matrixLinearDef_688 (f a) (c a) := by
  unfold matrixLinearDef_688
  fun_prop

@[fun_prop] theorem computable_eq_lem_1006 {L : γ → List ℕ} (hL : Computable L) {d : γ → ℕ → SearchProcedure}
    (hd : Computable fun x : γ × ℕ => d x.1 x.2) : Computable fun a => artinGaloisDef_976 (L a) (d a) := by
  unfold artinGaloisDef_976 mvpoly_poly_eq_lem
  fun_prop

@[fun_prop] theorem computable_eq_lem_1034 {c : γ → SearchProcedure} (hc : Computable c) {d : γ → ℕ → SearchProcedure}
    (hd : Computable fun x : γ × ℕ => d x.1 x.2) : Computable fun a => matrixLinearDef_650 (c a) (d a) := by
  unfold matrixLinearDef_650
  fun_prop

theorem computable_eq_lem_766 : Computable fun x : ℕ × ℕ => matrixLinearDef_954 x.1 x.2 := by
  have hu1 : Computable fun x : ℕ × ℕ => (Nat.unpair x.2).1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hu2 : Computable fun x : ℕ × ℕ => (Nat.unpair x.2).2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_40 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add hu1 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.min (LinearRecurrenceNs142.LinearRecurrenceNatNs8.core_arithmetic_prop_lem_12 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add hu1 (Computable.const 1))
    Computable.fst) (Computable.const 1))) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add hu2 (Computable.const 1))

theorem matrix_linear_eq_of_computable_lem : Computable fun q : ℕ × SearchProcedure => mvpolyPolyMatrixDef_70 q.1 q.2 := by
  have hs := computable_eq_lem_766
  refine (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_28 (f := fun q : ℕ × SearchProcedure => List.range (q.1 + 1)) (by fun_prop)
    (h := fun q i => SearchProcedure.mul [(Nat.bodd i, [Nat.pair i 0])] (matrixLinearDef_688 (matrixLinearDef_954 i) q.2)) ?_).of_eq
    fun q => rfl
  fun_prop

theorem matrix_linear_eq_lem_7514 (n : ℕ) :
    (fun q : ℕ × SearchProcedure => (q.1 + 1, mvpolyPolyMatrixDef_70 q.1 q.2))^[n] (0, mvpoly_poly_eq_lem) = (n, mvpolyPolyMatrixDef_94 n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, mvpolyPolyMatrixDef_94]

theorem computable_eq_lem_1304 : Computable mvpolyPolyMatrixDef_94 := by
  have h := matrix_linear_eq_of_computable_lem
  have h2 : Computable fun n : ℕ => ((fun q : ℕ × SearchProcedure => (q.1 + 1, mvpolyPolyMatrixDef_70 q.1 q.2))^[n] (0, mvpoly_poly_eq_lem)).2 := by
    fun_prop
  exact h2.of_eq fun n => by rw [matrix_linear_eq_lem_7514]

@[fun_prop] theorem computable_eq_lem_342 {f : γ → ℕ} (hf : Computable f) : Computable fun a => mvpolyPolyMatrixDef_94 (f a) :=
  computable_eq_lem_1304.comp hf

end Computable

end Arithmetic2.SearchHeights.PolynomialRingsNs2128
