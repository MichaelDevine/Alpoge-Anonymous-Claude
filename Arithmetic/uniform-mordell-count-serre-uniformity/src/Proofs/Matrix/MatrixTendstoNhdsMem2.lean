module

public import Proofs.General.AuxModule49
public import Proofs.Matrix.MatrixTendstoNhds4

@[expose] public section

open Filter Topology
open scoped ENNReal aux_sym_4249.aux_sym_3498
noncomputable section
namespace aux_sym_4249.MatrixTendstoNs2
open aux_sym_223 aux_sym_8988

variable {T : aux_sym_223} {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

theorem aux_mem_lem_2583 (φ : ℝ) (hS : S ∈ T.C ι) : T.aux_sym_3054 φ S ∈ T.L ι := T.fld_2495 φ S hS

theorem aux_eq_lem_5387 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.aux_sym_3054 φ (T.aux_sym_3054 φ' S) = T.aux_sym_3054 φ S := by
  rw [aux_sym_3054, aux_sym_3054, aux_sym_3054, sup_assoc, sup_eq_right.2 (aux_sym_9837 h aux_mem_lem_2553)]

theorem aux_eq_lem_4835 (φ : ℝ) (S X : T.Sub ι) : T.aux_sym_3054 φ (S ⊔ X) = T.aux_sym_3054 φ S ⊔ T.aux_sym_3054 φ X := sup_sup_distrib_right _ _ _

theorem eq_of_matrix_lem_344 (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.aux_sym_3054 φ (S.map t) = (T.aux_sym_3054 φ S).map t ⊔ T.aux_sym_9569 φ (T.o.pow κ) := by
  have le : (T.aux_sym_9569 φ (T.o.pow ι)).map t ≤ T.aux_sym_9569 φ (T.o.pow κ) := by
    rw [← aux_sym_10593 φ t aux_mem_lem_2553]
    exact (aux_sym_4375 φ (T.matrix_fld_28 t _ aux_mem_lem_2553) aux_mem_lem_2553).2 (AuxStruct26.Sub.le_of_matrix_lem_94 t _)
  rw [aux_sym_3054, aux_sym_3054, AuxStruct26.Sub.of_matrix_lem_4, sup_assoc, sup_eq_right.2 le]

theorem aux_lem_11339 (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.aux_sym_3054 φ (S.aux_sym_6126 B) = (T.aux_sym_3054 φ S).aux_sym_6126 (T.aux_sym_3054 φ B) := by
  rw [aux_sym_3054, aux_sym_3054, aux_sym_3054, AuxStruct26.Sub.aux_eq_lem_4716, AuxStruct26.Sub.aux_eq_lem_568, aux_eq_lem_5407 φ aux_mem_lem_2553 aux_mem_lem_2553]

theorem aux_eq_lem_3501 (φ t : ℝ) (hS : S ∈ T.C ι) : T.aux_sym_3054 φ (T.aux_sym_9569 t S) = T.aux_sym_9569 t (T.aux_sym_3054 (φ - t) S) := T.aux_sym_8679 t φ S hS

theorem mem_of_tendsto_nhds_lem_4 (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → aux_sym_8988 ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
  T.closed _ S (fun n => T.toAuxStruct262.aux_lem_80 hU (e n)) (aux_sym_3498.tendsto_nhds_iff_of_filter_lem.1 h)

theorem aux_mem_lem_600 (gen : T.toAuxStruct262.AuxStruct27 U) (hS : S ∈ T.L ι) : S ∈ aux_decl_224 (M := T.toAuxStruct328) U ι := by
  choose e he using fun n : ℕ => gen.2 ι S hS (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  refine aux_iff_lem_2051.2 ⟨e, aux_sym_3498.tendsto_nhds_iff_of_filter_lem.2 ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => (add_comm _ _).trans_le (he n).le

theorem eval_eq_lem_94 (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : aux_sym_8988 ℤ A ι) :
    (e.eval fun a => T.aux_sym_9569 t (U a)) = T.aux_sym_9569 t (e.eval U) := by
  have mem : ∀ {ι : Type} [Fintype ι] (e : aux_sym_8988 ℤ A ι), e.eval U ∈ T.C ι := fun e =>
    T.fld_1412 _ (T.toAuxStruct262.aux_lem_80 hU e)
  induction e with
  | gen a => rfl
  | aux_sym_6126 e e' ih ih' => rw [eval, eval, ih, ih', aux_eq_lem_5407 t (mem e) (mem e')]
  | map p _ e ih => rw [eval, eval, ih, aux_sym_10593 t p (mem e)]
  | aux_sym_7234 p e e' ih ih' => rw [eval, eval, ih, ih', eq_of_matrix_lem_327 t p (mem e) (mem e')]

theorem tendsto_nhds_lem_178 (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → aux_sym_8988 ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.aux_sym_9569 t (U a)) atTop (𝓝 (T.aux_sym_9569 t S)) := by
  have hS := T.fld_1412 _ (mem_of_tendsto_nhds_lem_4 hU h)
  refine aux_sym_3498.tendsto_nhds_iff_of_filter_lem.2 ((aux_sym_3498.tendsto_nhds_iff_of_filter_lem.1 h).congr fun n => ?_)
  have he := T.fld_1412 _ (T.toAuxStruct262.aux_lem_80 hU (e n))
  rw [eval_eq_lem_94 hU, aux_eq_lem_9031 t he hS, aux_eq_lem_9031 t hS he]

variable (U V) in
structure AuxNs393 : Prop where
  gen : T.toAuxStruct262.AuxStruct27 U
  mem : ∀ a, V a ∈ T.L Unit
  isom : AuxNs2406 (M := T.toAuxStruct328) U V
  base : ∃ a, U a = T.o ∧ V a = T.o
  shift : ∀ t a, ∃ a', U a' = T.aux_sym_9569 t (U a) ∧ V a' = T.aux_sym_9569 t (V a)

namespace AuxNs393
variable (c : AuxNs393 U V)
include c

theorem aux_mem_lem_2107 (hS : S ∈ T.L ι) : ∃ S' ∈ T.L ι, (S, S') ∈ aux_sym_38 (M := T.toAuxStruct328) U V ι := by
  obtain ⟨S', h⟩ := c.isom.aux_mem_lem_2107 (aux_mem_lem_600 c.gen hS)
  obtain ⟨e, -, he⟩ := tendsto_nhds_iff_lem.1 h
  exact ⟨S', mem_of_tendsto_nhds_lem_4 c.mem he, h⟩

theorem aux_mem_lem_184 : (T.o.pow ι, T.o.pow ι) ∈ aux_sym_38 (M := T.toAuxStruct328) U V ι := by
  obtain ⟨a, h, h'⟩ := c.base
  simpa only [h, h'] using aux_mem_lem_2424 (M := T.toAuxStruct328) (ι := ι) (U := U) (V := V) a

theorem aux_mem_lem_1100 (t : ℝ) (h : (S, S') ∈ aux_sym_38 (M := T.toAuxStruct328) U V ι) :
    (T.aux_sym_9569 t S, T.aux_sym_9569 t S') ∈ aux_sym_38 (M := T.toAuxStruct328) U V ι := by
  choose σ hU hV using c.shift t
  obtain ⟨e, h₁, h₂⟩ := tendsto_nhds_iff_lem.1 h
  refine tendsto_nhds_iff_lem.2 ⟨fun n => (e n).auxDef_3046 σ, ?_, ?_⟩
  · simpa only [eval_eq_lem_83, Function.comp_def, hU] using tendsto_nhds_lem_178 c.gen.1 t h₁
  · simpa only [eval_eq_lem_83, Function.comp_def, hV] using tendsto_nhds_lem_178 c.mem t h₂

theorem aux_mem_lem_2348 (φ : ℝ) (h : (S, S') ∈ aux_sym_38 (M := T.toAuxStruct328) U V ι) :
    (T.aux_sym_3054 φ S, T.aux_sym_3054 φ S') ∈ aux_sym_38 (M := T.toAuxStruct328) U V ι := aux_mem_lem_1950 h (c.aux_mem_lem_1100 φ c.aux_mem_lem_184)
end AuxNs393

variable (U V) in
structure AuxNs504 (S S' : T.Sub ι) : Prop where
  left : S ∈ T.C ι
  right : S' ∈ T.C ι
  aux_sym_3054 : ∀ φ, (T.aux_sym_3054 φ S, T.aux_sym_3054 φ S') ∈ aux_sym_38 (M := T.toAuxStruct328) U V ι

namespace AuxNs504

theorem aux_sym_169 (gen : T.toAuxStruct262.AuxStruct27 U) (hS : S ∈ T.C ι) : AuxNs504 U U S S :=
  ⟨hS, hS, fun φ => aux_mem_lem_600 gen (aux_mem_lem_2583 φ hS)⟩

theorem aux_decl_213 (h : AuxNs504 U V S S') (h' : AuxNs504 U V X X') : AuxNs504 U V (S ⊔ X) (S' ⊔ X') :=
  ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ => by
    rw [aux_eq_lem_4835, aux_eq_lem_4835]
    exact aux_mem_lem_1950 (h.aux_sym_3054 φ) (h'.aux_sym_3054 φ)⟩

theorem aux_sym_6126 (h : AuxNs504 U V S S') (h' : AuxNs504 U V B B') : AuxNs504 U V (S.aux_sym_6126 B) (S'.aux_sym_6126 B') :=
  ⟨T.fld_1739 _ h.left _ h'.left, T.fld_1739 _ h.right _ h'.right, fun φ => by
    rw [aux_lem_11339, aux_lem_11339]
    exact aux_mem_lem_1539 (h.aux_sym_3054 φ) (h'.aux_sym_3054 φ)⟩
end AuxNs504

namespace AuxNs393
variable (c : AuxNs393 U V)
include c

theorem aux_lem_21808 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : (S, S') ∈ aux_sym_38 (M := T.toAuxStruct328) U V ι) :
    AuxNs504 U V S S' := ⟨hS, hS', fun φ => c.aux_mem_lem_2348 φ h⟩

theorem aux_lem_20395 (a : A) : AuxNs504 U V (U a) (V a) :=
  c.aux_lem_21808 (T.fld_1412 _ (c.gen.1 a)) (T.fld_1412 _ (c.mem a)) (eval_mem_lem_2 (.gen a))

theorem aux_lem_8472 : AuxNs504 U V (T.o.pow ι) (T.o.pow ι) := c.aux_lem_21808 aux_mem_lem_2553 aux_mem_lem_2553 c.aux_mem_lem_184

theorem aux_exists_lem_514 (hS : S ∈ T.C ι) : ∃ S', AuxNs504 U V S S' := by
  choose W mem hW using fun n : ℕ => c.aux_mem_lem_2107 (aux_mem_lem_2583 n hS)
  obtain ⟨S', hS', e⟩ := T.limit W mem fun n => by
    have h := c.aux_mem_lem_2348 n (hW (n + 1))
    rw [aux_eq_lem_5387 (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.aux_lem_392 (hW n) h
  refine ⟨S', hS, hS', fun φ => ?_⟩
  have h := c.aux_mem_lem_2348 φ (hW ⌈φ⌉₊)
  rwa [← e, ← aux_sym_3054, aux_eq_lem_5387 (Nat.le_ceil φ), aux_eq_lem_5387 (Nat.le_ceil φ)] at h

theorem aux_lem_343 (h : AuxNs504 U V S S') (h' : AuxNs504 U V X X') : T.rel S' X' = T.rel S X :=
  tendsto_nhds_unique (tendsto_nhds_lem_281 h.right h'.right)
    ((tendsto_nhds_lem_281 h.left h'.left).congr fun φ => (c.isom.aux_lem_343 (h.aux_sym_3054 φ) (h'.aux_sym_3054 φ)).symm)

theorem aux_sym_85 (h : AuxNs504 U V S S') (h' : AuxNs504 U V X X') : S' ≤ X' ↔ S ≤ X :=
  ⟨fun le => T.strict (c.aux_lem_343 h h' ▸ T.aux_sym_7315 le), fun le => T.strict (c.aux_lem_343 h h' ▸ T.aux_sym_7315 le)⟩

theorem aux_lem_392 (h : AuxNs504 U V S S') (h' : AuxNs504 U V S X') : S' = X' :=
  le_antisymm ((c.aux_sym_85 h h').2 le_rfl) ((c.aux_sym_85 h' h).2 le_rfl)

theorem of_matrix_lem_386 (t : Matrix κ ι ℤ) (h : AuxNs504 U V S S') : AuxNs504 U V (S.map t) (S'.map t) :=
  ⟨T.matrix_fld_28 t _ h.left, T.matrix_fld_28 t _ h.right, fun φ => by
    rw [eq_of_matrix_lem_344, eq_of_matrix_lem_344]
    exact mem_of_matrix_lem_11 t (h.aux_sym_3054 φ) (c.aux_mem_lem_1100 φ c.aux_mem_lem_184)⟩

theorem aux_lem_32913 (t : ℝ) (h : AuxNs504 U V S S') : AuxNs504 U V (T.aux_sym_9569 t S) (T.aux_sym_9569 t S') :=
  ⟨T.aux_sym_7336 t _ h.left, T.aux_sym_7336 t _ h.right, fun φ => by
    rw [aux_eq_lem_3501 φ t h.left, aux_eq_lem_3501 φ t h.right]
    exact c.aux_mem_lem_1100 t (h.aux_sym_3054 _)⟩

theorem aux_lem_1479 {f : A → A} {S'' : T.Sub ι} (h : AuxNs504 U (U ∘ f) S S') (h' : AuxNs504 U V S' S'') :
    AuxNs504 U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.aux_mem_lem_501 (h.aux_sym_3054 φ) (h'.aux_sym_3054 φ)⟩

theorem of_matrix_lem_293 (aux_sym_1139 : ∀ Y' ∈ T.C ι, ∃ Y, AuxNs504 U V Y Y') (t : Matrix κ ι ℤ) (h : AuxNs504 U V S S')
    (h' : AuxNs504 U V B B') : AuxNs504 U V (S ⊓ B.aux_sym_254 t) (S' ⊓ B'.aux_sym_254 t) := by
  have key : ∀ {Y Y' : T.Sub ι}, AuxNs504 U V Y Y' → (Y' ≤ S' ⊓ B'.aux_sym_254 t ↔ Y ≤ S ⊓ B.aux_sym_254 t) := fun hY => by
    rw [le_inf_iff, le_inf_iff, ← AuxStruct26.Sub.iff_of_matrix_lem_7, ← AuxStruct26.Sub.iff_of_matrix_lem_7, c.aux_sym_85 hY h,
      c.aux_sym_85 (c.of_matrix_lem_386 t hY) h']
  obtain ⟨Y, hY⟩ := aux_sym_1139 _ (T.aux_sym_1331 t _ h.right _ h'.right)
  obtain ⟨Z', aux_sym_5944⟩ := c.aux_exists_lem_514 (T.aux_sym_1331 t _ h.left _ h'.left)
  rwa [← le_antisymm ((key hY).1 le_rfl) ((c.aux_sym_85 aux_sym_5944 hY).1 ((key aux_sym_5944).2 le_rfl))]

open Classical in
def aux_sym_387 (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.aux_exists_lem_514 h).choose else S

theorem aux_lem_3112 (hS : S ∈ T.C ι) : AuxNs504 U V S (c.aux_sym_387 S) := by
  rw [aux_sym_387, dite_eq_left hS]
  exact (c.aux_exists_lem_514 hS).choose_spec

theorem aux_eq_lem_245 (h : AuxNs504 U V S S') : c.aux_sym_387 S = S' := c.aux_lem_392 (c.aux_lem_3112 h.left) h
end AuxNs393

end aux_sym_4249.MatrixTendstoNs2
