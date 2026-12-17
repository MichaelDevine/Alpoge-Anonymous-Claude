import Proofs.MvPolynomial.MvpolyMatrixDet136
import Proofs.Computability.ComputableListOption7
import Proofs.Computability.PrimeComputableFinset2

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs6314

open MvPolynomial V.aux_sym_956
open private computable_lem_644 computable_lem_463 computable_lem_93 computable_lem_803 from
  Proofs.Computability.ComputableListOption7

variable {α : Type} [Primcodable α]

def aux_sym_62 : AuxNs44 := [(false, [])]

def auxDef_6244 (f : ℕ → ℕ) (c : AuxNs44) : AuxNs44 := c.map fun m => (m.1, m.2.map f)

def listDef_60 (L : List ℕ) (d : ℕ → AuxNs44) : AuxNs44 := L.foldr (fun i acc => AuxNs44.mul (d i) acc) aux_sym_62

def auxDef_5850 (c : AuxNs44) (d : ℕ → AuxNs44) : AuxNs44 := c.flatMap fun m => AuxNs44.mul [(m.1, [])] (listDef_60 m.2 d)

def auxDef_8687 (i k : ℕ) : ℕ :=
  Nat.pair ((Nat.unpair k).1 + min ((Nat.unpair k).1 + 1 - i) 1) ((Nat.unpair k).2 + 1)

def listDef_47 (n : ℕ) (c : AuxNs44) : AuxNs44 :=
  (List.range (n + 1)).flatMap fun i => AuxNs44.mul [(Nat.bodd i, [Nat.pair i 0])] (auxDef_6244 (auxDef_8687 i) c)

def auxDef_9327 : ℕ → AuxNs44
  | 0 => aux_sym_62
  | n + 1 => listDef_47 n (auxDef_9327 n)

def aux_sym_7162 (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial ℕ ℤ) := Matrix.of fun i j => X (Nat.pair i j)

theorem aux_eq_lem_14841 {R : Type} [CommRing R] (x : ℕ → R) (p q : AuxNs44) :
    AuxNs44.val x (p ++ q) = AuxNs44.val x p + AuxNs44.val x q := by
  simp [AuxNs44.val]

theorem sum_eq_of_list_lem_13 {β R : Type} [CommRing R] (x : ℕ → R) (L : List β) (g : β → AuxNs44) :
    AuxNs44.val x (L.flatMap g) = (L.map fun b => AuxNs44.val x (g b)).sum := by
  induction L with
  | nil => simp [AuxNs44.val]
  | cons b L ih => rw [List.flatMap_cons, aux_eq_lem_14841, ih, List.map_cons, List.sum_cons]

theorem aux_eq_lem_3154 {R : Type} [CommRing R] (x : ℕ → R) (b : Bool) (l : List ℕ) :
    AuxNs44.val x [(b, l)] = (if b then -1 else 1) * (l.map x).prod := by
  simp [AuxNs44.val]

theorem aux_lem_319 {R : Type} [CommRing R] (x : ℕ → R) : AuxNs44.val x aux_sym_62 = 1 := by
  simp [aux_sym_62, AuxNs44.val]

theorem aux_eq_lem_616 {R : Type} [CommRing R] (x : ℕ → R) (f : ℕ → ℕ) (c : AuxNs44) :
    AuxNs44.val x (auxDef_6244 f c) = AuxNs44.val (fun i => x (f i)) c := by
  simp [AuxNs44.val, auxDef_6244, Function.comp_def]

theorem finset_list_eq_lem_2 {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem finset_list_eq_lem_3 {M : Type} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.prod_range_succ, ih]

theorem mvpoly_eq_lem (i : ℕ) : ((-1 : MvPolynomial ℕ ℤ) ^ i) = if Nat.bodd i then -1 else 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, ih, Nat.bodd_succ]; cases Nat.bodd i <;> simp

theorem aux_eq_lem_6254 {n : ℕ} (i : Fin (n + 1)) (i' : Fin n) :
    (i.succAbove i' : ℕ) = (i' : ℕ) + min ((i' : ℕ) + 1 - (i : ℕ)) 1 := by
  rcases lt_or_ge (i' : ℕ) i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    simp only [Fin.val_castSucc]
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    simp only [Fin.val_succ]
    omega

section Laws

variable (hC : mvpolyCoeffMultisetDef)
include hC

theorem mvpoly_eq_lem_55 (p q : AuxNs44) : AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (p ++ q) = AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) p + AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).1

theorem aux_lem_20678 (p q : AuxNs44) : AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (p.aux_sym_60 q) = AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) p - AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).2.1

theorem aux_sym_3137 (p q : AuxNs44) : AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (p.mul q) = AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) p * AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).2.2.1

theorem mvpoly_eq_lem_98 (p : AuxNs44) (l : ℕ) : AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (p.aux_decl_81 l) = pderiv l (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) p) := (hC p p).2.2.2.1 l

theorem aux_iff_lem_2060 (p : AuxNs44) : p.auxDef_130 = true ↔ AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) p = 0 := (hC p p).2.2.2.2.1

theorem aeval_eq_lem_120 {R : Type} [CommRing R] (x : ℕ → R) (p : AuxNs44) : p.val x = aeval x (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) p) :=
  (hC p p).2.2.2.2.2.1 R x

theorem mvpoly_eq_lem_67 (f : ℕ → ℕ) (c : AuxNs44) : AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (auxDef_6244 f c) = rename f (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) c) := by
  rw [aux_eq_lem_616, aeval_eq_lem_120 hC, ← aeval_X_left_apply (rename f _), aeval_rename]
  rfl

theorem mvpoly_prod_eq_of_list_lem (L : List ℕ) (d : ℕ → AuxNs44) :
    AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (listDef_60 L d) = (L.map fun i => AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)).prod := by
  induction L with
  | nil => simp [listDef_60, aux_lem_319]
  | cons i L ih =>
    rw [listDef_60, List.foldr_cons, aux_sym_3137 hC, ← listDef_60, ih, List.map_cons, List.prod_cons]

theorem mvpoly_eq_lem_198 (c : AuxNs44) (d : ℕ → AuxNs44) :
    AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (auxDef_5850 c d) = AuxNs44.val (fun i => AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)) c := by
  rw [auxDef_5850, sum_eq_of_list_lem_13]
  change _ = (c.map fun m => (if m.1 then -1 else 1) *
    (m.2.map fun i => AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)).prod).sum
  congr 1
  refine List.map_congr_left fun m _ => ?_
  rw [aux_sym_3137 hC, mvpoly_prod_eq_of_list_lem hC, aux_eq_lem_3154]
  simp

theorem mvpoly_det_eq_lem_2 (n : ℕ) : AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (auxDef_9327 n) = (aux_sym_7162 n).det := by
  induction n with
  | zero => simp [auxDef_9327, aux_lem_319, aux_sym_7162]
  | succ n ih =>
    rw [auxDef_9327, listDef_47, sum_eq_of_list_lem_13, finset_list_eq_lem_2, ← Fin.sum_univ_eq_sum_range, Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : (aux_sym_7162 (n + 1)).submatrix i.succAbove Fin.succ = (rename (auxDef_8687 i)).mapMatrix (aux_sym_7162 n) := by
      ext i' j'
      simp [aux_sym_7162, auxDef_8687, aux_eq_lem_6254]
    rw [aux_sym_3137 hC, aux_eq_lem_3154, mvpoly_eq_lem_67 hC, ih, hsub, ← AlgHom.map_det, mvpoly_eq_lem]
    simp [aux_sym_7162]

end Laws

section Computable

variable {γ : Type} [Primcodable γ]

@[fun_prop] theorem computable_lem_142 {f g : γ → AuxNs44} (hf : Computable f) (hg : Computable g) :
    Computable fun a => AuxNs44.aux_sym_60 (f a) (g a) := computable_lem_644.to_comp.comp hf hg

@[fun_prop] theorem computable_lem_807 {f g : γ → AuxNs44} (hf : Computable f) (hg : Computable g) :
    Computable fun a => AuxNs44.mul (f a) (g a) := computable_lem_463.to_comp.comp hf hg

@[fun_prop] theorem computable_lem_402 {f : γ → ℕ} (hf : Computable f) : Computable fun a => Nat.bodd (f a) :=
  Primrec.nat_bodd.to_comp.comp hf

theorem computable_lem_854 : Computable AuxNs44.auxDef_130 := computable_lem_803.to_comp

theorem computable_lem_682 : Computable₂ AuxNs44.aux_decl_81 := computable_lem_93.to_comp

@[fun_prop] theorem computable_lem_571 {f : γ → ℕ → ℕ} (hf : Computable fun x : γ × ℕ => f x.1 x.2)
    {c : γ → AuxNs44} (hc : Computable c) : Computable fun a => auxDef_6244 (f a) (c a) := by
  unfold auxDef_6244
  fun_prop

@[fun_prop] theorem computable_of_list_lem_24 {L : γ → List ℕ} (hL : Computable L) {d : γ → ℕ → AuxNs44}
    (hd : Computable fun x : γ × ℕ => d x.1 x.2) : Computable fun a => listDef_60 (L a) (d a) := by
  unfold listDef_60 aux_sym_62
  fun_prop

@[fun_prop] theorem computable_lem_664 {c : γ → AuxNs44} (hc : Computable c) {d : γ → ℕ → AuxNs44}
    (hd : Computable fun x : γ × ℕ => d x.1 x.2) : Computable fun a => auxDef_5850 (c a) (d a) := by
  unfold auxDef_5850
  fun_prop

theorem computable_lem_499 : Computable fun x : ℕ × ℕ => auxDef_8687 x.1 x.2 := by
  have hu1 : Computable fun x : ℕ × ℕ => (Nat.unpair x.2).1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hu2 : Computable fun x : ℕ × ℕ => (Nat.unpair x.2).2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  exact aux_sym_9224.aux_sym_7783.computable_lem_5 (aux_sym_9224.aux_sym_7783.add hu1 (aux_sym_9224.aux_sym_7783.min (aux_sym_9224.aux_sym_7783.aux_sym_60 (aux_sym_9224.aux_sym_7783.add hu1 (Computable.const 1))
    Computable.fst) (Computable.const 1))) (aux_sym_9224.aux_sym_7783.add hu2 (Computable.const 1))

theorem computable_lem_546 : Computable fun q : ℕ × AuxNs44 => listDef_47 q.1 q.2 := by
  have hs := computable_lem_499
  refine (aux_sym_9224.aux_sym_7783.computable_of_list_lem (f := fun q : ℕ × AuxNs44 => List.range (q.1 + 1)) (by fun_prop)
    (h := fun q i => AuxNs44.mul [(Nat.bodd i, [Nat.pair i 0])] (auxDef_6244 (auxDef_8687 i) q.2)) ?_).of_eq
    fun q => rfl
  fun_prop

theorem aux_eq_lem_8760 (n : ℕ) :
    (fun q : ℕ × AuxNs44 => (q.1 + 1, listDef_47 q.1 q.2))^[n] (0, aux_sym_62) = (n, auxDef_9327 n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, auxDef_9327]

theorem computable_lem_853 : Computable auxDef_9327 := by
  have h := computable_lem_546
  have h2 : Computable fun n : ℕ => ((fun q : ℕ × AuxNs44 => (q.1 + 1, listDef_47 q.1 q.2))^[n] (0, aux_sym_62)).2 := by
    fun_prop
  exact h2.of_eq fun n => by rw [aux_eq_lem_8760]

@[fun_prop] theorem computable_lem_202 {f : γ → ℕ} (hf : Computable f) : Computable fun a => auxDef_9327 (f a) :=
  computable_lem_853.comp hf

end Computable

end aux_sym_5167.AuxNs5782.AuxNs6314
