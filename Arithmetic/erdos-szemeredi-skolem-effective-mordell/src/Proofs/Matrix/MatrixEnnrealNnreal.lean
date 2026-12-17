module

public import Proofs.Matrix.MatrixNnrealFinsetDefs
public import Proofs.Matrix.MatrixFinsetSumEq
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
  refine ⟨single a' a 1, 0, fun c' c e => ?_, by simp, ?_, by simp [auxDef_4205]⟩
  · obtain ⟨rfl, rfl⟩ : a' = c' ∧ a = c := by simpa [single_apply] using e
    exact h
  · ext c
    by_cases e : a = c <;> simp [auxDef_4205, vecMul, dotProduct, single_apply, e, eq_comm (a := c)]

theorem aux_mono_lem_144 : Monotone (auxDef_4939 C : R → AuxNs2430 C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, le_of_matrix_lem_52, fun k' k e => ?_, vecMul_one _, ?_⟩
  · obtain ⟨rfl, rfl⟩ : b' = k' ∧ b = k := by simpa [single_apply] using e
    exact h
  · ext k c
    by_cases e : k = b' <;> simp [auxDef_4939, mul_apply, single_apply, one_apply, e, eq_comm]

theorem aux_eq_zero_lem_1151 (a : ι → C) : aux_sym_363 r (auxDef_4205 R ∘ a) = 0 := by
  have : aux_sym_281 (auxDef_4205 R ∘ a) = 0 := by
    ext x y
    simp [aux_sym_281, auxDef_4205]
  rw [aux_sym_363, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def aux_sym_9001 : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (aux_sym_281 (Sum.elim (auxDef_4205 R ∘ a) (auxDef_4939 C ∘ b))) (aux_sym_249 (Sum.elim (auxDef_4205 R ∘ a) (auxDef_4939 C ∘ b)) (fromCols t 1))
def aux_sym_6434 : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (aux_sym_281 (auxDef_4939 C ∘ b)) (aux_sym_249 (auxDef_4939 C ∘ b) 1))

theorem aux_le_lem_2581 : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (aux_sym_9001 a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (aux_sym_6434 (C := C) b t) := by
  classical
  refine aux_sym_351 r
    (of fun x y => match x, y with
      | .inl (.inr k, s), .inl k' => if k = k' ∧ s = b k then -1 else 0
      | .inl (.inr k, s), .inr (.inr z) => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr z, .inr (.inr z') => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl i', c) => if i = i' ∧ c = a i then 1 else 0
      | .inr (k, c'), (.inl i, c) => if c' = c ∧ c = a i then t k i else 0
      | .inr z, (.inr k, c) => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨i | k, s⟩ | z) (k' | z' | z') h <;> simp at h ⊢
    · simp [h.1 ▸ h.2]
    · simp [h.1]
    · simp [h]
  · rintro (i | ⟨k, c'⟩) ⟨i' | k', c⟩ h <;> simp at h ⊢
    · exact h.2.le
    · exact h.1.ge
    · exact h.2.ge
  · ext (⟨i | k, s⟩ | ⟨k, s⟩) ⟨i' | k', c⟩ <;>
      simp [aux_sym_9001, aux_sym_6434, mul_apply, aux_sym_281, aux_sym_249, auxDef_4205, auxDef_4939, Fintype.sum_prod_type, one_apply, ite_and] <;>
      grind

theorem aux_le_lem_276 : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (aux_sym_6434 (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (aux_sym_9001 a b t) := by
  classical
  refine aux_sym_351 r
    (of fun x y => match x, y with
      | .inl k, .inl z => if z = (.inr k, b k) then -1 else 0
      | .inl k, .inr z => if z = (k, b k) then 1 else 0
      | .inr (.inl (k, s)), .inr z => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr (.inr z), .inr z' => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl i, c), .inl i' => if i = i' ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr k, c), .inr z => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, s⟩ | z) (z' | z') h <;> simp at h ⊢
    · simp [h]
    · simp [h]
    · simp [h.1]
    · simp [h]
  · rintro ⟨i | k, c⟩ (i' | z) h <;> simp at h ⊢
    · simp [h.2, h.1]
    · exact h.1.ge
    · simp [h]
  · ext (k | ⟨k, s⟩ | ⟨k, s⟩) (i' | ⟨k', c⟩) <;>
      simp [aux_sym_9001, aux_sym_6434, mul_apply, aux_sym_281, aux_sym_249, auxDef_4205, auxDef_4939, Fintype.sum_prod_type, one_apply, ite_and]
    grind

theorem matrix_lem_112 : aux_sym_272 r (Sum.elim (auxDef_4205 R ∘ a) (auxDef_4939 C ∘ b)) (fromCols t 1) =
    r.N b a t + aux_sym_272 r (auxDef_4939 C ∘ b) (1 : Matrix κ κ ℚ) := by
  have h : aux_sym_21 r (Sum.elim (auxDef_4205 R ∘ a) (auxDef_4939 C ∘ b)) (fromCols t 1) =
      r.N b a t + aux_sym_21 r (auxDef_4939 C ∘ b) (1 : Matrix κ κ ℚ) :=
    (le_antisymm (aux_le_lem_2581 r a b t) (aux_le_lem_276 r a b t)).trans (r.block _ _ _ _ _ _ 0).1
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_add, eq_of_matrix_lem_101, h, aux_eq_lem_6605, aux_eq_zero_lem_1151, zero_add]
  ring
end split

theorem aux_nonempty_lem_53 : Nonempty (AuxNs2179 r) := by
  classical
  obtain ⟨M, U, hU, -, hlg⟩ := (aux_decl_506 r).aux_lem_6750
  have hcols : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → AuxNs2430 C R) (t : Matrix κ ι ℚ),
      aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_3327 t (U ∘ τ)) = aux_sym_272 r τ t := fun τ t => by
    rw [aux_sym_3327, Finset.sup_univ_eq_iSup]
    exact hlg τ t
  refine ⟨⟨M.toAuxStruct328, U ∘ auxDef_4205 R, U ∘ auxDef_4939 C, hU.comp aux_mono_lem_68, hU.comp aux_mono_lem_144, fun a b p q => ?_⟩⟩
  rw [← Matrix.one_mul p, ← eq_of_matrix_lem_580, ← matrix_eq_lem_307, ← M.rel_map, eq_of_matrix_lem_137, Matrix.one_mul,
    ← ENNReal.toReal_eq_toReal_iff' (aux_sym_3844.aux_ne_lem_71 _ _) ENNReal.coe_ne_top, aux_sym_3844.aux_eq_lem_7888 le_sup_right,
    ← aux_sym_8394, Function.comp_assoc, Function.comp_assoc, ← Sum.comp_elim, hcols, hcols, matrix_lem_112]
  simp

end aux_sym_4249.AuxNs65.AuxNs2498
