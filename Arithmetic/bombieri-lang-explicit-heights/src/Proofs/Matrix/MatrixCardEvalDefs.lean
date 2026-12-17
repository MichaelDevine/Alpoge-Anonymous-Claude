module

public import Proofs.General.AuxModule46
import Proofs.Matrix.MatrixSubmoduleFinsetEq2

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
variable (U : A → M.Sub Unit)

theorem eval_lem_7 {d : AuxNs2430 R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ aux_sym_47 M.W d.k x = 0 ∧ aux_sym_47 M.W d.p x = y := by
  simp only [eval, aux_sym_206, aux_iff_lem_49, aux_sym_46, iff_of_matrix_lem, aux_eq_lem_8387, aux_sym_334, and_assoc]
  rfl

private theorem aux_iff_lem_161 {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  simp [funext_iff]

theorem eval_eq_lem_31 (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  simp only [eval_lem_7, gen, aux_sym_2933, aux_sym_324]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx (), fun hy => ⟨y, fun _ => hy, trivial, rfl⟩⟩

theorem eval_eq_lem_13 : (aux_decl_417 ι).eval U = ⊥ := matrix_eq_lem_244 _

theorem eval_eq_lem_2 (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  simp only [eval_lem_7, pow, aux_sym_2933, aux_sym_324, aux_lem_614]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx, fun hy => ⟨y, hy, trivial, rfl⟩⟩

theorem eval_eq_lem_5 (t : Matrix κ ι R) (d : AuxNs2430 R A ι) : (d.map t).eval U = (d.eval U).map t :=
  (Sub.aux_eq_lem_195 ..).symm

theorem eval_eq_lem_45 (d d' : AuxNs2430 R A ι) : (d.aux_decl_213 d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [aux_iff_lem_4, eval_lem_7, aux_decl_213, aux_sym_5362, aux_sym_573, aux_sym_2933, zero_add, add_zero, aux_iff_lem_161]
  constructor
  · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩

theorem eval_eq_lem_78 (d : AuxNs2430 R A ι) (d' : AuxNs2430 R A κ) : (d.aux_sym_6126 d').eval U = (d.eval U).aux_sym_6126 (d'.eval U) :=
  Sub.ext fun y => by
    simp only [aux_iff_lem_1132, eval_lem_7, aux_sym_6126, aux_sym_5362, aux_sym_2933, zero_add, add_zero, aux_iff_lem_161]
    constructor
    · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
      exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', rfl⟩
    · rintro ⟨⟨x, hx, hk, e⟩, x', hx', hk', e'⟩
      exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, funext (Sum.forall.2 ⟨congrFun e, congrFun e'⟩)⟩

theorem eval_eq_of_matrix_lem_2 (t : Matrix κ ι R) (d : AuxNs2430 R A ι) (d' : AuxNs2430 R A κ) :
    (d.aux_sym_7234 t d').eval U = d.eval U ⊓ (d'.eval U).aux_sym_254 t := Sub.ext fun y => by
  simp only [aux_iff_lem_49, iff_of_matrix_lem, eval_lem_7, aux_sym_7234, aux_sym_7577, aux_sym_5362, aux_sym_573, aux_sym_2933, aux_sym_7709,
    aux_sym_10662, zero_add, add_zero, aux_iff_lem_161, add_neg_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', e.symm⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', e⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section AuxNs3403
theorem aux_lem_18541 (a : A) : (gen a : AuxNs2430 R A Unit).AuxNs3403 := fun _ z => ⟨z, funext Empty.rec, aux_sym_324 z⟩

omit [Fintype κ] in
theorem AuxNs3403.map {t : Matrix κ ι R} (ht : Function.Surjective (aux_sym_47 R t)) {d : AuxNs2430 R A ι} (h : d.AuxNs3403) :
    (d.map t).AuxNs3403 := fun y z => by
  obtain ⟨z, rfl⟩ := ht z
  obtain ⟨x, hk, rfl⟩ := h y z
  exact ⟨x, hk, aux_sym_10662 ..⟩

omit [Fintype ι] [Fintype κ] in
theorem AuxNs3403.aux_sym_6126 {d : AuxNs2430 R A ι} {d' : AuxNs2430 R A κ} (h : d.AuxNs3403) (h' : d'.AuxNs3403) : (d.aux_sym_6126 d').AuxNs3403 := by
  change ∀ y z, ∃ x, aux_sym_47 R (fromBlocks d.k 0 0 d'.k) x = y ∧ aux_sym_47 R (fromBlocks d.p 0 0 d'.p) x = z
  simp only [aux_sym_5362, aux_sym_2933, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h (y ∘ .inl) (z ∘ .inl)
  obtain ⟨x', hk', hp'⟩ := h' (y ∘ .inr) (z ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', Sum.elim_comp_inl_inr, and_self]

theorem AuxNs3403.aux_sym_7234 (t : Matrix κ ι R) {d : AuxNs2430 R A ι} {d' : AuxNs2430 R A κ} (h : d.AuxNs3403) (h' : d'.AuxNs3403) :
    (d.aux_sym_7234 t d').AuxNs3403 := by
  change ∀ y z, ∃ x, aux_sym_47 R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p))) x = y ∧
    aux_sym_47 R (fromCols d.p (0 : Matrix ι d'.ν R)) x = z
  simp only [aux_sym_7577, aux_sym_5362, aux_sym_573, aux_sym_2933, aux_sym_7709, aux_sym_10662, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ .inl) z
  obtain ⟨x', hk', hp'⟩ := h' ((y ∘ .inl) ∘ .inr) (aux_sym_47 R t z - y ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', neg_sub, add_sub_cancel, Sum.elim_comp_inl_inr, and_self]
end AuxNs3403

theorem aux_lem_89 (d : AuxNs2430 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.AuxNs3403 → Function.Surjective (aux_sym_47 R (fromRows k p))) ∧ ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.aux_decl_151 (fun j => U (a j)) ⊓ aux_sym_254 k ⊥).map p := by
  let a := (Fintype.equivFin d.ν).symm
  let b := (Fintype.equivFin d.μ).symm
  let e : Unit × Fin (Fintype.card d.ν) ≃ d.ν := (Equiv.uniqueProd _ _).trans a
  have back : ∀ {W : Type _} (x : d.ν → W), (x ∘ e) ∘ e.symm = x := fun x =>
    funext fun j => congrArg x (e.apply_symm_apply j)
  refine ⟨_, _, d.a ∘ a, d.k.submatrix b e, d.p.submatrix id e, fun h y => ?_, fun M U => Sub.ext fun y => ?_⟩
  · obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ b.symm) (y ∘ .inr)
    refine ⟨x ∘ e, ?_⟩
    simp only [aux_sym_7577, aux_sym_831, Function.comp_assoc, e.self_comp_symm, b.symm_comp_self, hk, hp,
      Function.comp_id, Sum.elim_comp_inl_inr]
  · have kernel : ∀ z : d.μ → M.W, z ∘ b = 0 ↔ z = 0 := fun z =>
      ⟨fun hz => funext (b.surjective.forall.2 (congrFun hz)), fun hz => hz ▸ rfl⟩
    simp only [eval_lem_7, aux_sym_206, aux_iff_lem_49, aux_sym_46, iff_of_matrix_lem, aux_sym_831, aux_sym_334, kernel, Function.comp_id]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      exact ⟨x ∘ e, ⟨fun j => hx (a j), by rwa [back]⟩, by rw [back]⟩
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ e.symm, a.surjective.forall.2 fun j => ?_, hk, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun _ => congrArg x (e.symm_apply_apply ((), j))) (hx j)
end AuxNs2430

theorem eq_of_matrix_lem_631 {R : Type} [CommRing R] (N : AuxStruct262.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.toAuxStruct26.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.aux_sym_10069 ((S ⊓ aux_sym_254 k ⊥).map p) = N.aux_sym_10069 (S.map (fromRows k p)) - N.aux_sym_10069 (S.map k) := by
  classical
  have split := AuxStruct262.eq_of_matrix_lem_818 (μ := ι) (κ := κ) (fromRows 0 1) (fromCols 1 0) (fromCols 0 1) (fromRows 1 0)
    (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols]; simp [fromBlocks_add])
    (by simp [fromCols_mul_fromRows]) h
  have sub : (S.map (fromRows k p)).aux_sym_254 (fromRows 0 1) = (S ⊓ aux_sym_254 k ⊥).map p := Sub.ext fun y => by
    simp only [iff_of_matrix_lem, aux_sym_206, aux_iff_lem_49, aux_sym_334, aux_sym_7577, aux_sym_2933, aux_sym_324, Sum.elim_eq_iff, and_assoc]
  rw [split, sub, Sub.aux_eq_lem_195, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, add_sub_cancel_right]

theorem of_matrix_lem_175 {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    aux_sym_3844.aux_sym_6360 ((S ⊓ aux_sym_254 k ⊥).map p : M.Sub ι) =
      aux_sym_3844.aux_sym_6360 (S.map (fromRows k p) : M.Sub _) - aux_sym_3844.aux_sym_6360 (S.map k : M.Sub κ) := by
  have kernel : aux_sym_254 (fromRows k p) (⊥ : M.Sub _) = aux_sym_254 k ⊥ ⊓ aux_sym_254 p ⊥ := Sub.ext fun x => by
    simp [aux_sym_7577, funext_iff]
  have h₁ := aux_sym_3844.eq_of_matrix_lem_354 k S
  have h₂ := aux_sym_3844.eq_of_matrix_lem_354 (fromRows k p) S
  have h₃ := aux_sym_3844.eq_of_matrix_lem_354 p (S ⊓ aux_sym_254 k ⊥)
  rw [kernel, ← inf_assoc] at h₂
  linarith

end aux_sym_4249.MatrixEvalNs
