module
public import Proofs.General.AuxModule46
import Proofs.Matrix.MatrixSubmoduleFinsetEq4

@[expose] public section

open Matrix
noncomputable section
namespace aux_sym_4249.MatrixEvalNs
open AuxStruct26 AuxStruct26.Sub
universe u

structure AuxNs2430 (R A ι : Type) : Type 1 where
  {ν μ : Type}
  [h_step_24063 : Fintype ν]
  [h_step_12625 : Fintype μ]
  a : ν → A
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] AuxNs2430.h_step_24063 AuxNs2430.h_step_12625

namespace AuxNs2430
variable {R : Type} [CommRing R] {A ι κ : Type} [Fintype ι] [Fintype κ] {M : AuxStruct26.{u} R}

def eval (d : AuxNs2430 R A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  ((Sub.aux_decl_151 fun j => U (d.a j)).aux_sym_254 (aux_sym_10991 R Prod.snd) ⊓ aux_sym_254 d.k ⊥).map d.p

def AuxNs3403 (d : AuxNs2430 R A ι) : Prop := ∀ y z, ∃ x, aux_sym_47 R d.k x = y ∧ aux_sym_47 R d.p x = z

def gen (a : A) : AuxNs2430 R A Unit := ⟨fun _ : Unit => a, (0 : Matrix Empty Unit R), 1⟩
def aux_decl_417 (ι : Type) : AuxNs2430 R A ι := ⟨(Empty.elim : Empty → A), (0 : Matrix Empty Empty R), 0⟩
open Classical in
def pow (a : A) (ι : Type) [Fintype ι] : AuxNs2430 R A ι := ⟨fun _ : ι => a, (0 : Matrix Empty ι R), 1⟩
def map (t : Matrix κ ι R) (d : AuxNs2430 R A ι) : AuxNs2430 R A κ := ⟨d.a, d.k, t * d.p⟩
def aux_decl_213 (d d' : AuxNs2430 R A ι) : AuxNs2430 R A ι := ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromCols d.p d'.p⟩
def aux_sym_6126 (d : AuxNs2430 R A ι) (d' : AuxNs2430 R A κ) : AuxNs2430 R A (ι ⊕ κ) :=
  ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromBlocks d.p 0 0 d'.p⟩
def aux_sym_7234 (t : Matrix κ ι R) (d : AuxNs2430 R A ι) (d' : AuxNs2430 R A κ) : AuxNs2430 R A ι :=
  ⟨Sum.elim d.a d'.a, fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p)), fromCols d.p 0⟩

section Eval
private theorem aux_iff_lem_161 {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
  ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun ⟨hf, hg⟩ => funext fun i => by cases i <;> simp [hf, hg]⟩

variable (U : A → M.Sub Unit)

theorem eval_lem_7 {d : AuxNs2430 R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ aux_sym_47 M.W d.k x = 0 ∧ aux_sym_47 M.W d.p x = y := by
  constructor
  · rintro ⟨x, ⟨hU, hk⟩, rfl⟩
    exact ⟨x, Sub.aux_sym_46.1 (Sub.aux_iff_lem_777.1 hU), Sub.aux_sym_334.1 hk, rfl⟩
  · rintro ⟨x, hU, hk, rfl⟩
    exact ⟨x, ⟨Sub.aux_iff_lem_777.2 (Sub.aux_sym_46.2 hU), Sub.aux_sym_334.2 hk⟩, rfl⟩

theorem eval_eq_lem_31 (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  rw [eval_lem_7]
  refine ⟨fun ⟨x, hx, _, e⟩ => ?_, fun hy => ⟨y, fun _ => hy, aux_sym_2933 y, aux_sym_324 y⟩⟩
  have one : aux_sym_47 M.W (gen a).p x = x := aux_sym_324 (ι := Unit) x
  rw [← e, one]
  exact hx ()

theorem eval_eq_lem_13 : (aux_decl_417 ι).eval U = ⊥ := Sub.ext fun y => by
  rw [eval_lem_7, Sub.aux_sym_334]
  exact ⟨fun ⟨x, _, _, e⟩ => e ▸ aux_sym_2933 x, fun e => ⟨0, nofun, aux_sym_2933 _, e ▸ aux_sym_2933 _⟩⟩

theorem eval_eq_lem_2 (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  classical
  rw [eval_lem_7, Sub.aux_lem_614]
  refine ⟨fun ⟨x, hx, _, e⟩ => ?_, fun hy => ⟨y, hy, aux_sym_2933 y, aux_sym_324 y⟩⟩
  rw [← e, show aux_sym_47 M.W (pow a ι).p x = x from aux_sym_324 x]; exact hx

theorem eval_eq_lem_5 (t : Matrix κ ι R) (d : AuxNs2430 R A ι) : (d.map t).eval U = (d.eval U).map t := (Sub.aux_eq_lem_195 t d.p _).symm

theorem eval_eq_lem_45 (d d' : AuxNs2430 R A ι) : (d.aux_decl_213 d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [eval_lem_7, Sub.aux_iff_lem_4, AuxNs2430.aux_decl_213, aux_sym_5362, aux_sym_573, aux_sym_2933, add_zero, zero_add,
    aux_iff_lem_161]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk.1, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, rfl⟩

theorem eval_eq_lem_78 (d : AuxNs2430 R A ι) (d' : AuxNs2430 R A κ) : (d.aux_sym_6126 d').eval U = (d.eval U).aux_sym_6126 (d'.eval U) := Sub.ext fun y => by
  simp only [eval_lem_7, Sub.aux_iff_lem_1132, AuxNs2430.aux_sym_6126, aux_sym_5362, aux_sym_2933, add_zero, zero_add, aux_iff_lem_161]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk.1, rfl⟩, ⟨_, fun j => hx (.inr j), hk.2, rfl⟩⟩
  · rintro ⟨⟨x, hx, hk, e⟩, ⟨x', hx', hk', e'⟩⟩
    refine ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, funext fun i => ?_⟩
    cases i
    exacts [congrFun e _, congrFun e' _]

theorem eval_eq_of_matrix_lem_2 (t : Matrix κ ι R) (d : AuxNs2430 R A ι) (d' : AuxNs2430 R A κ) :
    (d.aux_sym_7234 t d').eval U = d.eval U ⊓ (d'.eval U).aux_sym_254 t := Sub.ext fun y => by
  simp only [Sub.aux_iff_lem_49, Sub.iff_of_matrix_lem, eval_lem_7, AuxNs2430.aux_sym_7234, aux_sym_7577, aux_sym_5362, aux_sym_573,
    aux_sym_2933, add_zero, zero_add, aux_iff_lem_161, aux_sym_7709, aux_sym_10662, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, ⟨_, fun j => hx (.inr j), hk', e.symm⟩⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, ⟨x', hx', hk', e⟩⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section AuxNs3403
theorem aux_lem_18541 (a : A) : (gen a : AuxNs2430 R A Unit).AuxNs3403 := fun _ z => ⟨z, funext nofun, aux_sym_324 z⟩

omit [Fintype κ] in
theorem AuxNs3403.map {t : Matrix κ ι R} (ht : Function.Surjective (aux_sym_47 R t)) {d : AuxNs2430 R A ι} (h : d.AuxNs3403) :
    (d.map t).AuxNs3403 := fun y z => by
  obtain ⟨w, rfl⟩ := ht z
  obtain ⟨x, hx, e⟩ := h y w
  exact ⟨x, hx, (aux_sym_10662 t d.p x).trans (congrArg _ e)⟩

omit [Fintype ι] [Fintype κ] in
theorem AuxNs3403.aux_sym_6126 {d : AuxNs2430 R A ι} {d' : AuxNs2430 R A κ} (h : d.AuxNs3403) (h' : d'.AuxNs3403) : (d.aux_sym_6126 d').AuxNs3403 := by
  unfold AuxNs2430.AuxNs3403 AuxNs2430.aux_sym_6126
  intro y z
  obtain ⟨x, hx, e⟩ := h (fun i => y (.inl i)) (fun i => z (.inl i))
  obtain ⟨x', hx', e'⟩ := h' (fun i => y (.inr i)) (fun i => z (.inr i))
  refine ⟨Sum.elim x x', ?_, ?_⟩ <;> funext i <;> cases i <;> simp [aux_sym_5362, hx, hx', e, e']

theorem AuxNs3403.aux_sym_7234 (t : Matrix κ ι R) {d : AuxNs2430 R A ι} {d' : AuxNs2430 R A κ} (h : d.AuxNs3403) (h' : d'.AuxNs3403) :
    (d.aux_sym_7234 t d').AuxNs3403 := by
  unfold AuxNs2430.AuxNs3403 AuxNs2430.aux_sym_7234
  intro y z
  obtain ⟨x, hx, e⟩ := h (fun i => y (.inl (.inl i))) z
  obtain ⟨x', hx', e'⟩ := h' (fun i => y (.inl (.inr i))) (aux_sym_47 R t z - fun i => y (.inr i))
  refine ⟨Sum.elim x x', funext fun i => ?_, ?_⟩
  · rcases i with (i | i) | i <;> simp [aux_sym_7577, aux_sym_5362, aux_sym_573, aux_sym_7709, aux_sym_10662, hx, hx', e, e']
  · simp [aux_sym_573, e]
end AuxNs3403

theorem aux_lem_89 (d : AuxNs2430 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.AuxNs3403 → Function.Surjective (aux_sym_47 R (fromRows k p))) ∧ ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.aux_decl_151 (fun j => U (a j)) ⊓ aux_sym_254 k ⊥).map p := by
  let e := Fintype.equivFin d.ν
  let f := Fintype.equivFin d.μ
  let E : Unit × Fin _ ≃ d.ν := (Equiv.punitProd _).trans e.symm
  refine ⟨_, _, d.a ∘ e.symm, d.k.submatrix f.symm E, d.p.submatrix id E, fun h w => ?_, fun M U => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := h (fun i => w (.inl (f i))) (fun i => w (.inr i))
    refine ⟨x ∘ E, funext fun i => ?_⟩
    rcases i with i | i <;> simp [aux_sym_7577, aux_sym_831, Function.comp_def, hx, hx']
  · refine Sub.ext fun y => ?_
    rw [eval_lem_7, Sub.aux_sym_206]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      refine ⟨x ∘ E, ⟨Sub.aux_sym_46.2 fun j => hx _, Sub.aux_sym_334.2 ?_⟩, ?_⟩
      · ext i
        simp [aux_sym_831, Function.comp_def, hk]
      · simp [aux_sym_831, Function.comp_def]
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ E.symm, fun j => ?_, funext fun i => ?_, (aux_sym_831 d.p id E x).symm⟩
      · have := Sub.aux_sym_46.1 hx (e j)
        rw [Function.comp_apply, e.symm_apply_apply] at this
        exact this
      · simpa [aux_sym_831] using congrFun (Sub.aux_sym_334.1 (Sub.iff_of_matrix_lem.1 hk)) (f i)
end AuxNs2430

theorem eq_of_matrix_lem_631 {R : Type} [CommRing R] (N : AuxStruct262.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.toAuxStruct26.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.aux_sym_10069 ((S ⊓ aux_sym_254 k ⊥).map p) = N.aux_sym_10069 (S.map (fromRows k p)) - N.aux_sym_10069 (S.map k) := by
  classical
  have e : (S.map (fromRows k p)).aux_sym_254 (fromRows (0 : Matrix κ ι R) 1) = (S ⊓ aux_sym_254 k ⊥).map p := by
    refine Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨x, ⟨hx, hk⟩, e⟩ => ⟨x, hx, ?_⟩⟩
    · rw [aux_sym_7577, aux_sym_7577, aux_sym_2933, aux_sym_324] at e
      exact ⟨x, ⟨hx, Sub.aux_sym_334.2 (funext fun i => congrFun e (.inl i))⟩, funext fun i => congrFun e (.inr i)⟩
    · rw [aux_sym_7577, aux_sym_7577, aux_sym_2933, aux_sym_324, ← e, Sub.aux_sym_334.1 (Sub.iff_of_matrix_lem.1 hk)]
  have key := N.eq_of_matrix_lem_818 (fromRows (0 : Matrix κ ι R) 1) (fromCols (1 : Matrix κ κ R) 0) (fromCols (0 : Matrix ι κ R) 1)
    (fromRows (1 : Matrix κ κ R) 0) (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]; simp [fromBlocks_one])
    (by simp [fromCols_mul_fromRows]) h
  rw [e, Sub.aux_eq_lem_195, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero] at key
  linarith

theorem of_matrix_lem_175 {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    aux_sym_3844.aux_sym_6360 ((S ⊓ aux_sym_254 k ⊥).map p : M.Sub ι) =
      aux_sym_3844.aux_sym_6360 (S.map (fromRows k p) : M.Sub _) - aux_sym_3844.aux_sym_6360 (S.map k : M.Sub κ) := by
  have e₁ := aux_sym_3844.eq_of_matrix_lem_354 k S
  have e₂ := aux_sym_3844.eq_of_matrix_lem_354 (fromRows k p) S
  have e₃ := aux_sym_3844.eq_of_matrix_lem_354 p (S ⊓ aux_sym_254 k ⊥)
  have : S ⊓ aux_sym_254 k ⊥ ⊓ aux_sym_254 p ⊥ = S ⊓ aux_sym_254 (fromRows k p) ⊥ := Sub.ext fun x => by
    simp only [Sub.aux_iff_lem_49, Sub.iff_of_matrix_lem, Sub.aux_sym_334, aux_sym_7577, AuxNs2430.aux_iff_lem_161, and_assoc]
  rw [this] at e₃
  linarith

end aux_sym_4249.MatrixEvalNs
