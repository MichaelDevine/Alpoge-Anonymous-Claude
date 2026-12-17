module

public import Proofs.Matrix.MatrixNnrealFinsetDefs2
public import Proofs.Matrix.MatrixFinsetEq4
public import Proofs.General.AuxModule21

@[expose] public section

open Matrix
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2498

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R] (r : AuxNs1445 C R)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open Classical in
def auxDef_4205 (R : Type) (a : C) : AuxNs2430 C R := ⟨fun c => if c = a then 1 else 0, 0⟩
open Classical in
def auxDef_4939 (C : Type) (b : R) : AuxNs2430 C R := ⟨fun _ => 1, of fun k _ => if k = b then 1 else 0⟩

theorem aux_mono_lem_68 : Monotone (auxDef_4205 R : C → AuxNs2430 C R) := by
  classical
  intro a a' h
  refine ⟨single a' a 1, 0, fun c' c hc => by simp_all [single_apply], fun _ _ hg => by simp at hg,
    ?_, by simp [auxDef_4205]⟩
  ext c
  simp [auxDef_4205, vecMul, dotProduct, single_apply, ite_and] <;> grind

theorem aux_mono_lem_144 : Monotone (auxDef_4939 C : R → AuxNs2430 C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, fun c' c hc => by simp_all [one_apply],
    fun e' e he => by simp_all [single_apply], by simp [auxDef_4939], ?_⟩
  ext k c
  simp [auxDef_4939, mul_apply, single_apply, one_apply] <;> grind

theorem aux_eq_zero_lem_1151 (a : ι → C) : aux_sym_363 r (auxDef_4205 R ∘ a) = 0 := by
  have : aux_sym_281 (auxDef_4205 R ∘ a) = 0 := by ext x y; simp [aux_sym_281, auxDef_4205]
  rw [aux_sym_363, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def aux_sym_9001 : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (aux_sym_281 (Sum.elim (auxDef_4205 R ∘ a) (auxDef_4939 C ∘ b)))
    (aux_sym_249 (Sum.elim (auxDef_4205 R ∘ a) (auxDef_4939 C ∘ b)) (fromCols t 1))
def aux_sym_6434 : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (aux_sym_281 (auxDef_4939 C ∘ b)) (aux_sym_249 (auxDef_4939 C ∘ b) 1))

theorem aux_le_lem_2581 : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (aux_sym_9001 a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (aux_sym_6434 (C := C) b t) := by
  classical
  refine aux_sym_351 r (of fun x y => match x, y with
      | .inl (.inr k, e), .inl l => if l = k ∧ e = b k then -1 else 0
      | .inl (.inr k, e), .inr (.inr (l, f)) => if l = k ∧ e = b k ∧ f = e then 1 else 0
      | .inr (k, e), .inr (.inr (l, f)) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl j, c) => if i = j ∧ c = a j then 1 else 0
      | .inr (k, d), (.inl j, c) => if d = c ∧ c = a j then t k j else 0
      | .inr (k, d), (.inr l, c) => if k = l ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨_ | k, e⟩ | ⟨k, e⟩) (l | ⟨l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro (i | ⟨k, d⟩) ⟨_ | _, c⟩ h <;> simp_all
  · ext (⟨_ | k, e⟩ | ⟨k, e⟩) ⟨j | l, c⟩ <;>
      simp [aux_sym_9001, aux_sym_6434, aux_sym_281, aux_sym_249, auxDef_4205, auxDef_4939, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

theorem aux_le_lem_276 : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (aux_sym_6434 (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (aux_sym_9001 a b t) := by
  classical
  refine aux_sym_351 r (of fun x y => match x, y with
      | .inl k, .inr (l, e) => if l = k ∧ e = b k then 1 else 0
      | .inl k, .inl (.inr l, e) => if l = k ∧ e = b k then -1 else 0
      | .inr (.inl (k, e)), .inr (l, f) => if l = k ∧ f = e ∧ e = b k then 1 else 0
      | .inr (.inr (k, e)), .inr (l, f) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl j, c), .inl i => if j = i ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr l, d), .inr (k, c) => if l = k ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, e⟩ | ⟨k, e⟩) (⟨_ | l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro ⟨_ | _, c⟩ (i | ⟨k, d⟩) h <;> simp_all
  · ext (k | ⟨k, e⟩ | ⟨k, e⟩) (i | ⟨l, c⟩) <;>
      simp [aux_sym_9001, aux_sym_6434, aux_sym_281, aux_sym_249, auxDef_4205, auxDef_4939, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

theorem matrix_lem_112 : aux_sym_272 r (Sum.elim (auxDef_4205 R ∘ a) (auxDef_4939 C ∘ b)) (fromCols t 1) =
    r.N b a t + aux_sym_272 r (auxDef_4939 C ∘ b) (1 : Matrix κ κ ℚ) := by
  have e : aux_sym_21 r (Sum.elim (auxDef_4205 R ∘ a) (auxDef_4939 C ∘ b)) (fromCols t 1) =
      r.N b a t + aux_sym_21 r (auxDef_4939 C ∘ b) 1 :=
    ((aux_le_lem_2581 r a b t).antisymm (aux_le_lem_276 r a b t)).trans
      (r.block b _ a _ t _ 0).1
  rw [aux_sym_272, aux_sym_272, e, aux_eq_lem_6605, aux_eq_zero_lem_1151, zero_add, add_tsub_assoc_of_le (le_of_matrix_lem_146 r _ _)]
end split

theorem aux_nonempty_lem_53 : Nonempty (AuxNs2179 r) := by
  classical
  obtain ⟨M, U, hU, -, hM⟩ := (aux_decl_506 r).aux_lem_6750
  have aux_sym_2828 {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → AuxNs2430 C R) (q : Matrix κ ι ℚ) :
      aux_sym_3844.aux_sym_6360 (aux_sym_3327 q (U ∘ τ)) = aux_sym_272 r τ q := by
    rw [aux_sym_3327, Finset.sup_univ_eq_iSup]
    exact hM τ q
  refine ⟨⟨M.toAuxStruct328, U ∘ auxDef_4205 R, U ∘ auxDef_4939 C, hU.comp aux_mono_lem_68, hU.comp aux_mono_lem_144,
    fun a b p q => ?_⟩⟩
  simp only [Function.comp_assoc]
  have e : ∀ K : _ → M.Sub Unit, aux_sym_6674 p K = (aux_sym_3327 1 K).aux_sym_254 p := fun K => by
    rw [matrix_eq_lem_307, eq_of_matrix_lem_580, Matrix.one_mul]
  rw [e, ← AuxStruct318.eq_of_matrix_lem_12, eq_of_matrix_lem_137, ← AuxStruct318.aux_eq_lem_15046,
    ← ENNReal.toReal_eq_toReal_iff' (aux_sym_3844.aux_ne_lem_71 _ _) ENNReal.coe_ne_top, ENNReal.coe_toReal,
    aux_sym_3844.aux_eq_lem_7888 le_sup_right, ← aux_sym_8394, ← Sum.comp_elim, aux_sym_2828, aux_sym_2828,
    matrix_lem_112]
  simp

end aux_sym_4249.AuxNs65.AuxNs2498
