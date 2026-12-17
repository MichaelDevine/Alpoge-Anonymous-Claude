module
public import Proofs.General.AuxModule49
public import Proofs.Matrix.MatrixTendstoNhds8

@[expose] public section

open Filter Topology
open scoped ENNReal aux_sym_4249.aux_sym_3498
noncomputable section
namespace aux_sym_4249.MatrixTendstoNs2
open aux_sym_223 aux_sym_8988

variable {T : aux_sym_223} {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

private theorem aux_mem_lem_135 : T.o ∈ T.C Unit := by
  simpa only [aux_sym_223.aux_eq_lem_16223] using (aux_mem_lem_2553 : T.o.pow Unit ∈ T.C Unit)

private theorem eval_mem_lem (hU : ∀ a, U a ∈ T.L Unit) (e : aux_sym_8988 ℤ A ι) : e.eval U ∈ T.C ι :=
  T.fld_1412 ι (T.toAuxStruct262.aux_lem_80 hU e)

theorem aux_mem_lem_2583 (φ : ℝ) (hS : S ∈ T.C ι) : T.aux_sym_3054 φ S ∈ T.L ι := T.fld_2495 φ S hS

theorem aux_eq_lem_5387 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.aux_sym_3054 φ (T.aux_sym_3054 φ' S) = T.aux_sym_3054 φ S := by
  unfold aux_sym_223.aux_sym_3054; rw [sup_assoc, sup_eq_right.2 (aux_sym_9837 h aux_mem_lem_2553)]

theorem aux_eq_lem_4835 (φ : ℝ) (S X : T.Sub ι) : T.aux_sym_3054 φ (S ⊔ X) = T.aux_sym_3054 φ S ⊔ T.aux_sym_3054 φ X := by
  unfold aux_sym_223.aux_sym_3054; exact sup_sup_distrib_right _ _ _

theorem eq_of_matrix_lem_344 (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.aux_sym_3054 φ (S.map t) = (T.aux_sym_3054 φ S).map t ⊔ T.aux_sym_9569 φ (T.o.pow κ) := by
  have hle : (T.aux_sym_9569 φ (T.o.pow ι)).map t ≤ T.aux_sym_9569 φ (T.o.pow κ) := by
    rw [aux_lem_31648 φ aux_mem_lem_135, aux_lem_31648 φ aux_mem_lem_135]; exact AuxStruct26.Sub.le_of_matrix_lem_94 t _
  unfold aux_sym_223.aux_sym_3054; rw [AuxStruct26.Sub.of_matrix_lem_4, sup_assoc, sup_eq_right.2 hle]

theorem aux_lem_11339 (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.aux_sym_3054 φ (S.aux_sym_6126 B) =
    (T.aux_sym_3054 φ S).aux_sym_6126 (T.aux_sym_3054 φ B) := by
  unfold aux_sym_223.aux_sym_3054; rw [AuxStruct26.Sub.aux_eq_lem_4716, AuxStruct26.Sub.aux_eq_lem_568, aux_eq_lem_5407 φ aux_mem_lem_2553 aux_mem_lem_2553]

theorem aux_eq_lem_3501 (φ t : ℝ) (hS : S ∈ T.C ι) : T.aux_sym_3054 φ (T.aux_sym_9569 t S) = T.aux_sym_9569 t (T.aux_sym_3054 (φ - t) S) :=
    T.aux_sym_8679 t φ S hS

theorem mem_of_tendsto_nhds_lem_4 (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → aux_sym_8988 ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
        T.closed _ S (fun n => T.toAuxStruct262.aux_lem_80 hU (e n)) (aux_sym_3498.tendsto_nhds_iff_of_filter_lem.1 h)

theorem aux_mem_lem_600 (gen : T.toAuxStruct262.AuxStruct27 U) (hS : S ∈ T.L ι) : S ∈ aux_decl_224 (M := T.toAuxStruct328) U ι := by
  have h : ∀ n : ℕ, ∃ e : aux_sym_8988 ℤ A ι, T.rel S (e.eval U) + T.rel (e.eval U) S < (n : ℝ≥0∞)⁻¹ :=
    fun n => gen.2 ι S hS _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  choose e he using h
  refine aux_sym_8988.aux_iff_lem_2051.2 ⟨e, aux_sym_3498.tendsto_nhds_iff_of_filter_lem.2 ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => ?_
  rw [add_comm]; exact (he n).le

theorem eval_eq_lem_94 (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : aux_sym_8988 ℤ A ι) :
    (e.eval fun a => T.aux_sym_9569 t (U a)) = T.aux_sym_9569 t (e.eval U) := by
  induction e with
  | gen a => rfl
  | aux_sym_6126 e e' ih ih' =>
    simp only [aux_sym_8988.eval]; rw [ih, ih', aux_eq_lem_5407 t (eval_mem_lem hU e) (eval_mem_lem hU e')]
  | map g _ e ih => simp only [aux_sym_8988.eval]; rw [ih, aux_sym_10593 t g (eval_mem_lem hU e)]
  | aux_sym_7234 g e e' ih ih' =>
    simp only [aux_sym_8988.eval]; rw [ih, ih', eq_of_matrix_lem_327 t g (eval_mem_lem hU e) (eval_mem_lem hU e')]

theorem tendsto_nhds_lem_178 (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → aux_sym_8988 ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.aux_sym_9569 t (U a)) atTop (𝓝 (T.aux_sym_9569 t S)) := by
  have hS := T.fld_1412 ι (mem_of_tendsto_nhds_lem_4 hU h)
  refine (?_ : Tendsto (fun n => T.aux_sym_9569 t ((e n).eval U)) atTop _).congr
      fun n => (eval_eq_lem_94 hU t (e n)).symm
  rw [aux_sym_3498.tendsto_nhds_iff_of_filter_lem] at h ⊢
  refine h.congr fun n => ?_
  rw [aux_eq_lem_9031 t (eval_mem_lem hU _) hS, aux_eq_lem_9031 t hS (eval_mem_lem hU _)]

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
  obtain ⟨a, hU, hV⟩ := c.base
  have h := aux_mem_lem_2424 (M := T.toAuxStruct328) (U := U) (V := V) (ι := ι) a
  rwa [hU, hV] at h

theorem aux_mem_lem_1100 (t : ℝ) (h : (S, S') ∈ aux_sym_38 (M := T.toAuxStruct328) U V ι) :
    (T.aux_sym_9569 t S, T.aux_sym_9569 t S') ∈ aux_sym_38 (M := T.toAuxStruct328) U V ι := by
  obtain ⟨e, hU, hV⟩ := tendsto_nhds_iff_lem.1 h
  choose f hfU h_step_6581 using fun a => c.shift t a
  have aux_sym_1384 : U ∘ f = fun a => T.aux_sym_9569 t (U a) := funext hfU
  have aux_sym_10544 : V ∘ f = fun a => T.aux_sym_9569 t (V a) := funext h_step_6581
  refine tendsto_nhds_iff_lem.2 ⟨fun n => (e n).auxDef_3046 f, ?_, ?_⟩
  · simp only [aux_sym_8988.eval_eq_lem_83, aux_sym_1384]; exact tendsto_nhds_lem_178 c.gen.1 t hU
  · simp only [aux_sym_8988.eval_eq_lem_83, aux_sym_10544]; exact tendsto_nhds_lem_178 c.mem t hV

theorem aux_mem_lem_2348 (φ : ℝ) (h : (S, S') ∈ aux_sym_38 (M := T.toAuxStruct328) U V ι) :
    (T.aux_sym_3054 φ S, T.aux_sym_3054 φ S') ∈ aux_sym_38 (M := T.toAuxStruct328) U V ι :=
        aux_mem_lem_1950 h (c.aux_mem_lem_1100 φ c.aux_mem_lem_184)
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
  rw [aux_eq_lem_4835, aux_eq_lem_4835]; exact aux_mem_lem_1950 (h.aux_sym_3054 φ) (h'.aux_sym_3054 φ)⟩

theorem aux_sym_6126 (h : AuxNs504 U V S S') (h' : AuxNs504 U V B B') : AuxNs504 U V (S.aux_sym_6126 B) (S'.aux_sym_6126 B') :=
    ⟨T.fld_1739 _ h.left _ h'.left, T.fld_1739 _ h.right _ h'.right, fun φ => by
  rw [aux_lem_11339, aux_lem_11339]; exact aux_mem_lem_1539 (h.aux_sym_3054 φ) (h'.aux_sym_3054 φ)⟩
end AuxNs504

namespace AuxNs393
variable (c : AuxNs393 U V)
include c

theorem aux_lem_21808 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : (S, S') ∈ aux_sym_38 (M := T.toAuxStruct328) U V ι) :
    AuxNs504 U V S S' := ⟨hS, hS', fun φ => c.aux_mem_lem_2348 φ h⟩

theorem aux_lem_20395 (a : A) : AuxNs504 U V (U a) (V a) :=
    c.aux_lem_21808 (T.fld_1412 Unit (c.gen.1 a)) (T.fld_1412 Unit (c.mem a))
    (eval_mem_lem_2 (M := T.toAuxStruct328) (aux_sym_8988.gen a : aux_sym_8988 ℤ A Unit))

theorem aux_lem_8472 : AuxNs504 U V (T.o.pow ι) (T.o.pow ι) :=
    c.aux_lem_21808 aux_mem_lem_2553 aux_mem_lem_2553 c.aux_mem_lem_184

theorem aux_exists_lem_514 (hS : S ∈ T.C ι) : ∃ S', AuxNs504 U V S S' := by
  choose W h_step_8035 h_step_53399 using fun n : ℕ => c.aux_mem_lem_2107 (aux_mem_lem_2583 n hS)
  have step : ∀ n : ℕ, W n = W (n + 1) ⊔ T.aux_sym_9569 n (T.o.pow ι) := fun n => by
    have h := c.aux_mem_lem_2348 (n : ℝ) (h_step_53399 (n + 1))
    rw [aux_eq_lem_5387 (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.aux_lem_392 (h_step_53399 n) h
  obtain ⟨S', hS', hlim⟩ := T.limit W h_step_8035 step
  refine ⟨S', hS, hS', fun φ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge φ
  have h := c.aux_mem_lem_2348 φ (h_step_53399 n)
  rwa [← hlim n, show S' ⊔ T.aux_sym_9569 n (T.o.pow ι) = T.aux_sym_3054 n S' from rfl, aux_eq_lem_5387 hn, aux_eq_lem_5387 hn] at h

theorem aux_lem_343 (h : AuxNs504 U V S S') (h' : AuxNs504 U V X X') : T.rel S' X' = T.rel S X := by
  rw [T.aux_sym_3789 S h.left X h'.left, T.aux_sym_3789 S' h.right X' h'.right]
  refine iSup_congr fun n => ?_
  have e := c.isom.aux_lem_343 (aux_mem_lem_1950 (h.aux_sym_3054 n) (h'.aux_sym_3054 n)) (h'.aux_sym_3054 n)
  rw [← aux_eq_lem_4835, ← aux_eq_lem_4835] at e
  exact e

theorem aux_sym_85 (h : AuxNs504 U V S S') (h' : AuxNs504 U V X X') : S' ≤ X' ↔ S ≤ X := by
  have e := c.aux_lem_343 h h'
  exact ⟨fun hle => T.strict (by rw [← e]; exact T.aux_sym_7315 hle),
    fun hle => T.strict (by rw [e]; exact T.aux_sym_7315 hle)⟩

theorem aux_lem_392 (h : AuxNs504 U V S S') (h' : AuxNs504 U V S X') : S' = X' :=
    le_antisymm ((c.aux_sym_85 h h').2 le_rfl) ((c.aux_sym_85 h' h).2 le_rfl)

theorem of_matrix_lem_386 (t : Matrix κ ι ℤ) (h : AuxNs504 U V S S') : AuxNs504 U V (S.map t) (S'.map t) :=
    ⟨T.matrix_fld_28 t S h.left, T.matrix_fld_28 t S' h.right, fun φ => by
  rw [eq_of_matrix_lem_344, eq_of_matrix_lem_344]; exact mem_of_matrix_lem_11 t (h.aux_sym_3054 φ) (c.aux_mem_lem_1100 φ c.aux_mem_lem_184)⟩

theorem aux_lem_32913 (t : ℝ) (h : AuxNs504 U V S S') : AuxNs504 U V (T.aux_sym_9569 t S) (T.aux_sym_9569 t S') :=
    ⟨T.aux_sym_7336 t S h.left, T.aux_sym_7336 t S' h.right, fun φ => by
  rw [aux_eq_lem_3501 φ t h.left, aux_eq_lem_3501 φ t h.right]; exact c.aux_mem_lem_1100 t (h.aux_sym_3054 (φ - t))⟩

theorem aux_lem_1479 {f : A → A} {S'' : T.Sub ι} (h : AuxNs504 U (U ∘ f) S S') (h' : AuxNs504 U V S' S'') :
    AuxNs504 U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.aux_mem_lem_501 (h.aux_sym_3054 φ) (h'.aux_sym_3054 φ)⟩

theorem of_matrix_lem_293 (aux_sym_1139 : ∀ Y' ∈ T.C ι, ∃ Y, AuxNs504 U V Y Y') (t : Matrix κ ι ℤ)
    (h : AuxNs504 U V S S')
    (h' : AuxNs504 U V B B') : AuxNs504 U V (S ⊓ B.aux_sym_254 t) (S' ⊓ B'.aux_sym_254 t) := by
  obtain ⟨Y', hY⟩ := c.aux_exists_lem_514 (T.aux_sym_1331 t S h.left B h'.left)
  obtain ⟨Z, aux_sym_5944⟩ := aux_sym_1139 _ (T.aux_sym_1331 t S' h.right B' h'.right)
  suffices e : Y' = S' ⊓ B'.aux_sym_254 t by rwa [← e]
  refine le_antisymm (le_inf ((c.aux_sym_85 hY h).2 inf_le_left) (AuxStruct26.Sub.iff_of_matrix_lem_7.1
    ((c.aux_sym_85 (c.of_matrix_lem_386 t hY) h').2 (AuxStruct26.Sub.iff_of_matrix_lem_7.2 inf_le_right)))) ?_
  refine (c.aux_sym_85 aux_sym_5944 hY).2 (le_inf ((c.aux_sym_85 aux_sym_5944 h).1 inf_le_left) (AuxStruct26.Sub.iff_of_matrix_lem_7.1 ?_))
  exact (c.aux_sym_85 (c.of_matrix_lem_386 t aux_sym_5944) h').1 (AuxStruct26.Sub.iff_of_matrix_lem_7.2 inf_le_right)

open Classical in
def aux_sym_387 (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.aux_exists_lem_514 h).choose else S

theorem aux_lem_3112 (hS : S ∈ T.C ι) : AuxNs504 U V S (c.aux_sym_387 S) := by
  unfold AuxNs393.aux_sym_387; simp only [hS, ↓reduceDIte]; exact (c.aux_exists_lem_514 hS).choose_spec

theorem aux_eq_lem_245 (h : AuxNs504 U V S S') : c.aux_sym_387 S = S' := c.aux_lem_392 (c.aux_lem_3112 h.left) h
end AuxNs393

end aux_sym_4249.MatrixTendstoNs2
