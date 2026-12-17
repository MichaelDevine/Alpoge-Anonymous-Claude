module

public import Proofs.General.AuxModule46
import Proofs.Matrix.MatrixSubmoduleTendstoEq
import Proofs.Matrix.MatrixSubmoduleFinsetEq2
import Proofs.Matrix.MatrixCardEvalDefs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

abbrev aux_sym_9362 (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R := t.map (↑)

def AuxNs3403 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ R) : Prop :=
  ∃ s : Matrix κ ρ R, ∀ j j', (v * s) j j' = open Classical in if j = j' then 1 else 0

private theorem matrix_iff_lem_11 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ R} :
    AuxNs3403 v ↔ ∃ s : Matrix κ ρ R, v * s = 1 :=
  exists_congr fun s => by simp only [← Matrix.ext_iff, Matrix.one_apply]; congr!

private theorem iff_of_matrix_lem_29 {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : AuxNs3403 v ↔ Function.Surjective (aux_sym_47 R v) := by
  classical
  exact matrix_iff_lem_11.trans Matrix.mulVec_surjective_iff_exists_right_inverse.symm

private theorem AuxNs3403.aux_sym_3327 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : AuxNs3403 t) : AuxNs3403 (Matrix.of fun r j => t r ((), j)) :=
  let ⟨s, hs⟩ := h
  ⟨Matrix.of fun j r => s ((), j) r, fun r r' => by simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'⟩

private theorem AuxNs3403.aux_decl_293 {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : AuxNs3403 (Matrix.fromRows k p)) : AuxNs3403 k :=
  iff_of_matrix_lem_29.2 fun y =>
    let ⟨x, hx⟩ := iff_of_matrix_lem_29.1 h (Sum.elim y 0)
    ⟨x, (Sum.elim_eq_iff.1 ((aux_sym_7577 k p x).symm.trans hx)).1⟩

namespace AuxStruct26
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R}

def Sub.aux_decl_369 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.aux_sym_139 (fun j => v j i) (U i)

theorem Sub.eq_of_matrix_lem_548 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.aux_decl_369 v U = (Sub.aux_decl_151 U).map fun j (p : Unit × κ) => v j p.2 :=
  Subtype.ext (((Sub.eq_of_finset_lem_355 ..).trans (Finset.sup_univ_eq_iSup _)).trans (AuxNs2399.matrix_i_sup_lem v U))
theorem Sub.aux_lem_36 {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.aux_decl_369 v U).map p = Sub.aux_decl_369 (p * v) U := by
  rw [Sub.eq_of_matrix_lem_548, Sub.eq_of_matrix_lem_548]
  exact Sub.aux_eq_lem_195 ..
private theorem Sub.matrix_eq_lem_120 {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.aux_decl_151 U).map t = Sub.aux_decl_369 (Matrix.of fun r j => t r ((), j)) U :=
  (Sub.eq_of_matrix_lem_548 (Matrix.of fun r j => t r ((), j)) U).symm
end AuxStruct26

theorem aux_sym_3844.i_sup_eq_of_matrix_lem_4 {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (AuxStruct26.Sub.aux_decl_369 v U : M.Sub ρ) = ⨆ i, AuxStruct26.Sub.aux_sym_139 (fun j => v j i) (U i) :=
  Finset.sup_univ_eq_iSup (β := M.Sub ρ) _

inductive AuxNs5377 (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : AuxNs5377 R A Unit
  | bot (ι : Type) [Fintype ι] : AuxNs5377 R A ι
  | inf {ι : Type} [Fintype ι] (w w' : AuxNs5377 R A ι) : AuxNs5377 R A ι
  | sup {ι : Type} [Fintype ι] (w w' : AuxNs5377 R A ι) : AuxNs5377 R A ι
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : AuxNs5377 R A ι) : AuxNs5377 R A κ
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : AuxNs5377 R A κ) : AuxNs5377 R A ι

inductive aux_sym_8988 (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : aux_sym_8988 R A Unit
  | aux_sym_6126 {ι κ : Type} [Fintype ι] [Fintype κ] (e : aux_sym_8988 R A ι) (e' : aux_sym_8988 R A κ) : aux_sym_8988 R A (ι ⊕ κ)
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (h : AuxNs3403 t) (e : aux_sym_8988 R A ι) : aux_sym_8988 R A κ
  | aux_sym_7234 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (e : aux_sym_8988 R A ι) (e' : aux_sym_8988 R A κ) :
      aux_sym_8988 R A ι

variable {R : Type} [CommRing R] {A : Type}

def AuxNs5377.eval {M : AuxStruct26.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], AuxNs5377 R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @AuxNs5377.bot _ _ _ _ _ => ⊥
  | _, _, @AuxNs5377.inf _ _ _ _ _ w w' => w.eval U ⊓ w'.eval U
  | _, _, @AuxNs5377.sup _ _ _ _ _ w w' => w.eval U ⊔ w'.eval U
  | _, _, @AuxNs5377.map _ _ _ _ _ _ _ t w => (w.eval U).map t
  | _, _, @AuxNs5377.comap _ _ _ _ _ _ _ t w => (w.eval U).aux_sym_254 t

def aux_sym_8988.eval {M : AuxStruct26.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], aux_sym_8988 R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @aux_sym_8988.aux_sym_6126 _ _ _ _ _ _ _ e e' => (e.eval U).aux_sym_6126 (e'.eval U)
  | _, _, @aux_sym_8988.map _ _ _ _ _ _ _ t _ e => (e.eval U).map t
  | _, _, @aux_sym_8988.aux_sym_7234 _ _ _ _ _ _ _ t e e' => e.eval U ⊓ (e'.eval U).aux_sym_254 t

theorem AuxStruct26.eval_iff_lem {M : AuxStruct26.{u} R} (U : A → M.Sub Unit) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    AuxStruct26.AuxNs457 (Set.range U) ι S ↔ ∃ w : AuxNs5377 R A ι, w.eval U = S := by
  constructor
  · intro h
    induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.inf w', rfl⟩
    | sup _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.sup w', rfl⟩
    | map t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.map t, rfl⟩
    | comap t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.comap t, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ a b => exact a.inf b
    | sup _ _ a b => exact a.sup b
    | map t _ a => exact a.map t
    | comap t _ a => exact a.comap t

private theorem AuxNs5377.eval_eq_lem_108 {ι : Type} [Fintype ι] (w : AuxNs5377 R A ι) : ∃ d : MatrixEvalNs.AuxNs2430 R (Option A) ι,
    ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by rw [MatrixEvalNs.AuxNs2430.eval_eq_lem_31]; rfl⟩
  | bot ι => exact ⟨.aux_decl_417 ι, fun M U => by rw [MatrixEvalNs.AuxNs2430.eval_eq_lem_13]; rfl⟩
  | inf _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.aux_sym_7234 1 d', fun M U => by rw [MatrixEvalNs.AuxNs2430.eval_eq_of_matrix_lem_2, AuxStruct26.Sub.aux_lem_27450, AuxNs5377.eval, hd, hd']⟩
  | sup _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.aux_decl_213 d', fun M U => by rw [MatrixEvalNs.AuxNs2430.eval_eq_lem_45, AuxNs5377.eval, hd, hd']⟩
  | map t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨d.map t, fun M U => by rw [MatrixEvalNs.AuxNs2430.eval_eq_lem_5, AuxNs5377.eval, hd]⟩
  | comap t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨(MatrixEvalNs.AuxNs2430.pow none _).aux_sym_7234 t d, fun M U => by
      rw [MatrixEvalNs.AuxNs2430.eval_eq_of_matrix_lem_2, MatrixEvalNs.AuxNs2430.eval_eq_lem_2, Option.elim_none, AuxStruct26.Sub.aux_eq_lem_10144, top_inf_eq, AuxNs5377.eval, hd]⟩

private theorem aux_sym_8988.eval_eq_lem_108 {ι : Type} [Fintype ι] (e : aux_sym_8988 R A ι) : ∃ d : MatrixEvalNs.AuxNs2430 R A ι, d.AuxNs3403 ∧
    ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, MatrixEvalNs.AuxNs2430.aux_lem_18541 a, fun M U => by rw [MatrixEvalNs.AuxNs2430.eval_eq_lem_31]; rfl⟩
  | aux_sym_6126 _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.aux_sym_6126 d', h.aux_sym_6126 h', fun M U => by rw [MatrixEvalNs.AuxNs2430.eval_eq_lem_78, aux_sym_8988.eval, hd, hd']⟩
  | map t ht _ a =>
    obtain ⟨d, h, hd⟩ := a
    exact ⟨d.map t, h.map (iff_of_matrix_lem_29.1 ht), fun M U => by rw [MatrixEvalNs.AuxNs2430.eval_eq_lem_5, aux_sym_8988.eval, hd]⟩
  | aux_sym_7234 t _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.aux_sym_7234 t d', h.aux_sym_7234 t h', fun M U => by rw [MatrixEvalNs.AuxNs2430.eval_eq_of_matrix_lem_2, aux_sym_8988.eval, hd, hd']⟩

theorem AuxNs5377.aux_lem_415 {ι : Type} [Fintype ι] (w : AuxNs5377 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit),
        w.eval U = (AuxStruct26.Sub.aux_decl_151 (fun j => (a j).elim ⊤ U) ⊓ AuxStruct26.Sub.aux_sym_254 k ⊥).map p :=
  let ⟨d, hd⟩ := w.eval_eq_lem_108
  let ⟨n, m, a, k, p, _, h⟩ := d.aux_lem_89
  ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem aux_sym_8988.aux_lem_415 {ι : Type} [Fintype ι] (e : aux_sym_8988 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      AuxNs3403 (Matrix.fromRows k p) ∧ ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit),
        e.eval U = (AuxStruct26.Sub.aux_decl_151 (fun j => U (a j)) ⊓ AuxStruct26.Sub.aux_sym_254 k ⊥).map p :=
  let ⟨d, aux_sym_1139, hd⟩ := e.eval_eq_lem_108
  let ⟨n, m, a, k, p, surj, h⟩ := d.aux_lem_89
  ⟨n, m, a, k, p, iff_of_matrix_lem_29.2 (surj aux_sym_1139), fun M U => (hd M U).trans (h M U)⟩

theorem AuxNs5377.eval_lem_13 {ι : Type} [Fintype ι] (w : AuxNs5377 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : aux_sym_3844.{u} R) (U : A → M.Sub Unit), aux_sym_3844.aux_sym_6360 (M := M) (w.eval U) =
        aux_sym_3844.aux_sym_6360 (M := M) (AuxStruct26.Sub.aux_decl_369 v fun j => (a j).elim ⊤ U) -
          aux_sym_3844.aux_sym_6360 (M := M) (AuxStruct26.Sub.aux_decl_369 v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := w.aux_lem_415
  refine ⟨n, m, a, .of fun r j => Matrix.fromRows k p r ((), j), .of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h, MatrixEvalNs.of_matrix_lem_175, AuxStruct26.Sub.matrix_eq_lem_120, AuxStruct26.Sub.matrix_eq_lem_120]
theorem AuxNs5377.tendsto_nhds_lem_231 {I : Type*} (l : Filter I) (M : I → aux_sym_3844.{u} R) (U : ∀ i, A → (M i).Sub Unit)
    (N : aux_sym_3844.{u} R) (V : A → N.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → Option A),
      Tendsto (fun i => aux_sym_3844.aux_sym_6360 (M := M i) (AuxStruct26.Sub.aux_decl_369 v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (aux_sym_3844.aux_sym_6360 (M := N) (AuxStruct26.Sub.aux_decl_369 v fun j => (a j).elim ⊤ V))))
    {ι : Type} [Fintype ι] (w : AuxNs5377 R A ι) :
    Tendsto (fun i => aux_sym_3844.aux_sym_6360 (M := M i) (w.eval (U i))) l (𝓝 (aux_sym_3844.aux_sym_6360 (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, v, v', e⟩ := AuxNs5377.eval_lem_13.{u} w
  simp only [e]
  exact (h v a).sub (h v' a)
theorem AuxNs5377.list_eval_le_lem {ι : Type} [Fintype ι] (w : AuxNs5377 R A ι) : ∃ (l : List A), ∀ (M : aux_sym_3844.{u} R)
    (U V : A → M.Sub Unit), AuxStruct315.aux_decl_247 (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => AuxStruct315.aux_decl_247 (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [AuxNs5377.eval]⟩
  | bot ι => exact ⟨[], fun M U V => (AuxStruct315.aux_sym_5233 _).le⟩
  | inf w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (AuxStruct315.aux_le_lem_7107 _ (w.eval V ⊓ w'.eval U) _).trans (add_le_add ((AuxStruct315.aux_le_lem_9678 ..).trans (h ..)) ?_)
    rw [AuxNs5377.eval, inf_comm, inf_comm (w.eval V)]
    exact (AuxStruct315.aux_le_lem_9678 ..).trans (h' ..)
  | sup w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (AuxStruct315.aux_le_lem_7107 _ (w.eval V ⊔ w'.eval U) _).trans (add_le_add ((AuxStruct315.aux_le_lem_9554 ..).trans (h ..)) ?_)
    rw [AuxNs5377.eval, sup_comm, sup_comm (w.eval V)]
    exact (AuxStruct315.aux_le_lem_9554 ..).trans (h' ..)
  | map t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (aux_sym_3844.le_of_matrix_lem_186 ..).trans (h ..)⟩
  | comap t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (aux_sym_3844.le_of_matrix_lem_78 ..).trans (h ..)⟩
theorem aux_lem_21216 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : AuxStruct26.{u} ℚ) (U : κ → M.Sub Unit), AuxStruct26.Sub.aux_decl_369 v U = AuxStruct26.Sub.aux_decl_369 (aux_sym_9362 ℚ v') U := by
  refine ⟨v.num, fun M U => ?_⟩
  have unit : IsUnit (v.den : ℚ)⁻¹ := (inv_ne_zero (Nat.cast_ne_zero.2 v.den_ne_zero)).isUnit
  rw [AuxStruct26.Sub.eq_of_matrix_lem_548, AuxStruct26.Sub.eq_of_matrix_lem_548, ← AuxStruct26.Sub.eq_of_matrix_lem_555 unit (fun j p => aux_sym_9362 ℚ v.num j _)]
  congr 1
  funext j p
  exact (congrFun₂ v.inv_denom_smul_num j p.2).symm

namespace AuxStruct262
variable (N : AuxStruct262.{u} R)
private theorem mem_of_matrix_lem_14 {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι R} (h : AuxNs3403 t)
    {S : N.toAuxStruct26.Sub ι} (hS : S ∈ N.L ι) : S.map t ∈ N.L κ := by
  classical
  obtain ⟨s, hs⟩ := matrix_iff_lem_11.1 h
  exact (N.map_mem' t s hs).1 S hS
theorem aux_lem_80 {U : A → N.toAuxStruct26.Sub Unit} (hU : ∀ a, U a ∈ N.L Unit) {ι : Type} [Fintype ι]
    (e : aux_sym_8988 R A ι) : e.eval U ∈ N.L ι := by
  induction e with
  | gen a => exact hU a
  | aux_sym_6126 _ _ a b => exact N.fld_1620 _ a _ b
  | map t ht _ a => exact N.mem_of_matrix_lem_14 ht a
  | aux_sym_7234 t _ _ a b => exact N.aux_sym_10104 t _ a _ b
theorem aux_lem_4523 {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (aux_sym_6589 : AuxNs3403 v)
    {U : κ → N.toAuxStruct26.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : AuxStruct26.Sub.aux_decl_369 v U ∈ N.L ρ := by
  obtain ⟨s, hs⟩ := aux_sym_6589
  rw [AuxStruct26.Sub.eq_of_matrix_lem_548]
  refine N.mem_of_matrix_lem_14 (t := .of fun r p => v r p.2) ⟨.of fun p r => s p.2 r, fun r r' => ?_⟩ (aux_mem_lem_2124 hU)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'
def AuxStruct27 (U : A → N.toAuxStruct26.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : aux_sym_8988 R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end AuxStruct262

theorem aux_sym_8988.matrix_eval_eq_lem {ι : Type} [Fintype ι] (e : aux_sym_8988 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      AuxNs3403 v ∧ AuxNs3403 v' ∧ ∀ (N : AuxStruct262.{u} R) (U : A → N.toAuxStruct26.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.aux_sym_10069 (e.eval U) = N.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun j => U (a j)) - N.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, aux_sym_1139, h⟩ := e.aux_lem_415
  refine ⟨n, m, a, _, _, aux_sym_1139.aux_sym_3327, aux_sym_1139.aux_decl_293.aux_sym_3327, fun N U hU => ?_⟩
  rw [h, MatrixEvalNs.eq_of_matrix_lem_631 N _ k p (N.mem_of_matrix_lem_14 aux_sym_1139 (AuxStruct262.aux_mem_lem_2124 fun j => hU (a j))),
    AuxStruct26.Sub.matrix_eq_lem_120, AuxStruct26.Sub.matrix_eq_lem_120]
theorem aux_sym_8988.aux_eq_lem_13753 (N N' : AuxStruct262.{u} R) (U : A → N.toAuxStruct26.Sub Unit) (U' : A → N'.toAuxStruct26.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), AuxNs3403 v →
      N'.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun j => U' (a j)) = c * N.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : aux_sym_8988 R A ι) : N'.aux_sym_10069 (e.eval U') = c * N.aux_sym_10069 (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have aux_sym_10069 : ∀ e : aux_sym_8988 R A ι, N'.aux_sym_10069 (e.eval U') = c * N.aux_sym_10069 (e.eval U) := fun e => by
    obtain ⟨n, m, a, v, v', aux_sym_6589, hv', value⟩ := e.matrix_eval_eq_lem
    rw [value N U hU, value N' U' hU', h v a aux_sym_6589, h v' a hv', mul_sub]
  have rel : ∀ (P : AuxStruct262.{u} R) (V : A → P.toAuxStruct26.Sub Unit), (∀ a, V a ∈ P.L Unit) → P.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (P.aux_sym_10069 (e.eval V) - P.aux_sym_10069 ((e.aux_sym_7234 1 e').eval V)) := fun P V hV => by
    rw [aux_sym_8988.eval, AuxStruct26.Sub.aux_lem_27450]
    exact AuxStruct262.ennreal_eq_lem_27 ⟨_, P.aux_lem_80 hV e⟩ ⟨_, P.aux_lem_80 hV e'⟩
  refine ⟨aux_sym_10069 e, ?_⟩
  rw [rel N U hU, rel N' U' hU', aux_sym_10069, aux_sym_10069, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end aux_sym_4249
