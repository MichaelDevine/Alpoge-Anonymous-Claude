module

public import Proofs.Measure.MeasureMatrixFilter4
public import Proofs.Matrix.MatrixSubmoduleFinsetEq2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_279
open AuxStruct26.Sub
variable {A : aux_sym_279} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem aux_iff_lem_1709 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (aux_decl_290 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, aux_sym_4249.aux_sym_47 A.M.W (aux_sym_2775 ℚ e) z = fun k => z (e.symm k) :=
    eq_of_matrix_lem_220 e.symm _ (by simp [aux_sym_2775]) fun k i hi => by simpa [aux_sym_2775, ← Equiv.eq_symm_apply] using hi
  refine ⟨fun ⟨z, hz, e'⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
  · rw [← e', key]; simpa using hz
  · rw [key]; simp

private theorem aux_iff_lem_1693 {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  have key : aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_8832 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
    classical
    ext (j | j) <;> simp [aux_sym_9294, aux_sym_8832, Sum.inr.injEq]
  rw [iff_of_matrix_lem, key]

private theorem aux_iff_lem_293 {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (aux_sym_8652 S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  have key : ∀ z : ι ⊕ κ → A.M.W, aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) z = fun i => z (.inl i) :=
    eq_of_matrix_lem_220 Sum.inl _ (by simp [aux_sym_2340]) (by simp +contextual [aux_sym_2340])
  simp only [aux_sym_206, key]

private def matrixDef_306 [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def matrixDef_29 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem matrix_injective_lem_9 [DecidableEq ι] (t : Matrix κ ι ℤ) : Function.Injective (matrixDef_306 t).mulVec := by
  intro x y h
  funext i
  simpa [matrixDef_306, Matrix.fromRows_mulVec] using congrFun h (.inr i)

private theorem matrix_injective_lem_18 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (matrixDef_29 t).mulVec := by
  intro x y h
  have h₁ : x ∘ Sum.inl = y ∘ Sum.inl := funext fun i => by
    simpa [matrixDef_29, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have h₂ : x ∘ Sum.inr = y ∘ Sum.inr := funext fun k => by
    simpa [matrixDef_29, Matrix.fromBlocks_mulVec, h₁, Matrix.neg_mulVec] using congrFun h (.inl k)
  rw [← Sum.elim_comp_inl_inr x, h₁, h₂, Sum.elim_comp_inl_inr]

omit [Fintype ι] in
private theorem matrix_eq_lem_242 [DecidableEq ι] : aux_sym_9362 ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

omit [Fintype κ] in
private theorem eq_of_matrix_lem_282 [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ (matrixDef_306 t)) x = Sum.elim (aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ t) x) x := by
  rw [matrixDef_306, aux_sym_9362, Matrix.fromRows_map, aux_sym_7577, ← aux_sym_9362, ← aux_sym_9362, matrix_eq_lem_242, aux_sym_324]

private theorem of_matrix_lem_369 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ (matrixDef_29 t)) x =
      Sum.elim (aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k)) fun i => x (.inl i) := by
  have e : aux_sym_9362 ℚ (matrixDef_29 t) = Matrix.fromBlocks (aux_sym_9362 ℚ t) (-1) 1 0 := by
    ext (k | i) (i' | k') <;> simp [matrixDef_29, Matrix.one_apply]
  rw [e, aux_sym_5362, aux_sym_7709, aux_sym_324, aux_sym_324, aux_sym_2933, add_zero, sub_eq_add_neg]

private theorem eq_of_matrix_lem_832 [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    aux_sym_8652 (aux_sym_4418 (matrixDef_306 t) S) = aux_sym_4418 t S := by
  refine aux_eq_lem_16641 fun y => ?_
  rw [aux_iff_lem_293]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, by rw [← e', ← e, eq_of_matrix_lem_282]; rfl⟩,
    fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, by rw [eq_of_matrix_lem_282, e]; rfl⟩⟩

private theorem aux_lem_10706 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    flat (aux_sym_4418 (matrixDef_29 t) (aux_decl_764 S S')) = S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ t) S' := by
  refine aux_eq_lem_16641 fun x => ?_
  rw [aux_iff_lem_1693, aux_iff_lem_49, iff_of_matrix_lem, aux_sym_206]
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, e⟩
    rw [of_matrix_lem_369] at e
    have e₁ : (fun i => z (.inl i)) = x := funext fun i => congrFun e (.inr i)
    have e₂ : aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ t) (fun i => z (.inl i)) = fun k => z (.inr k) :=
      sub_eq_zero.1 (funext fun k => congrFun e (.inl k))
    rw [← e₁, e₂]
    exact ⟨hz, hz'⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨Sum.elim x (aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ t) x), ⟨hx, hx'⟩, ?_⟩
    rw [of_matrix_lem_369]
    simp

private theorem matrix_eq_lem_62 [DecidableEq ι] (S S' : A.M.Sub ι) :
    aux_sym_4418 (Matrix.fromCols 1 1) (aux_decl_764 S S') = S ⊔ S' := by
  have key : ∀ z : ι ⊕ ι → A.M.W, aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := fun z => by
    rw [aux_sym_9362, Matrix.fromCols_map, aux_sym_573, ← aux_sym_9362, matrix_eq_lem_242, aux_sym_324, aux_sym_324]
  refine aux_eq_lem_16641 fun x => ?_
  rw [aux_iff_lem_4, aux_sym_206]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨_, hz.1, _, hz.2, by rw [← e, key]; rfl⟩,
    fun ⟨y, hy, y', hy', e⟩ => ⟨Sum.elim y y', ⟨hy, hy'⟩, by rw [key, ← e]; rfl⟩⟩

private theorem matrix_eq_lem_278 (t : Matrix κ ι ℚ) : ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • aux_sym_9362 ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

structure AuxNs6538 (Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop) : Prop where
  top : Q Unit ⊤
  sum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ}, Q ι S → Q κ S' →
    Q (ι ⊕ κ) (aux_decl_764 S S')
  perm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {S : A.M.Sub ι}, Q ι S → Q κ (aux_decl_290 e S)
  aux_sym_4418 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : A.M.Sub ι},
    Function.Injective g.mulVec → Q ι S → Q κ (aux_sym_4418 g S)
  flat : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S)
  aux_sym_8652 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q ι (aux_sym_8652 S)

namespace AuxNs6538
variable {Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop} (hQ : AuxNs6538 Q)
include hQ

theorem aux_lem_588 [IsEmpty κ] (S : A.M.Sub κ) : Q κ S := by
  have := hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  rwa [aux_eq_lem_13290 (aux_sym_279.flat _) S] at this

theorem aux_lem_318 (ι : Type) [Fintype ι] : Q ι ⊥ := by
  have := hQ.aux_sym_4418 (0 : Matrix ι Empty ℤ) (Function.injective_of_subsingleton _) (hQ.aux_lem_588 ⊥)
  rwa [aux_sym_279.aux_sym_4418, AuxStruct26.Sub.eq_of_matrix_lem_14] at this

theorem aux_lem_8504 (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  have e' : aux_sym_279.aux_decl_290 e (⊤ : A.M.Sub ι) = ⊤ := aux_eq_lem_16641 fun x => iff_of_true (aux_iff_lem_1709.2 (aux_lem_554 _)) (aux_lem_554 x)
  exact e' ▸ hQ.perm e h

theorem aux_lem_533 (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine Fintype.induction_empty_option (P := fun ι _ => Q ι ⊤)
    (fun α β _ e h => @aux_lem_8504 _ _ _ (Fintype.ofEquiv β e.symm) _ _ hQ e h) (hQ.aux_lem_588 ⊤)
    (fun α _ h => ?_) ι
  have := hQ.sum h hQ.top
  rw [aux_decl_764, aux_eq_lem_15037] at this
  exact hQ.aux_lem_8504 (Equiv.optionEquivSumPUnit α).symm this

theorem of_matrix_lem_66 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (aux_sym_279.aux_sym_4418 t S) := by
  classical
  exact eq_of_matrix_lem_832 t S ▸ hQ.aux_sym_8652 (hQ.aux_sym_4418 _ (matrix_injective_lem_9 t) h)

theorem aux_sym_10104 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S) (h' : Q κ S') :
    Q ι (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ t) S') := by
  classical
  exact aux_lem_10706 t S S' ▸ hQ.flat (hQ.aux_sym_4418 _ (matrix_injective_lem_18 t) (hQ.sum h h'))

theorem aux_lem_325 {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι} (h : AuxStruct26.AuxNs457 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen h => exact h𝒰 _ h
  | bot ι => exact hQ.aux_lem_318 ι
  | inf _ _ h h' =>
    have := hQ.aux_sym_10104 1 h h'
    rwa [matrix_eq_lem_242, aux_lem_27450] at this
  | sup _ _ h h' =>
    rw [← matrix_eq_lem_62]
    exact hQ.of_matrix_lem_66 _ (hQ.sum h h')
  | map t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := matrix_eq_lem_278 t
    rw [eq_of_matrix_lem_555 hc]
    exact hQ.of_matrix_lem_66 t' h
  | comap t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := matrix_eq_lem_278 t
    have := hQ.aux_sym_10104 t' (hQ.aux_lem_533 _) h
    rwa [top_inf_eq, ← eq_of_matrix_lem_911 hc] at this
end AuxNs6538

end aux_sym_279
end aux_sym_4249
