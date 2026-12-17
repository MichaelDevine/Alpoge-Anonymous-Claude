module

public import Proofs.Measure.MeasureMatrixFilter4
public import Proofs.Matrix.MatrixSubmoduleFinsetEq4

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_279
open AuxStruct26.Sub
variable {A : aux_sym_279} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem aux_eq_lem_9130 (e : ι ≃ κ) (y : ι → A.M.W) :
    aux_sym_4249.aux_sym_47 A.M.W (aux_sym_2775 ℚ e) y = fun k => y (e.symm k) :=
  eq_of_matrix_lem_220 _ _ (fun k => by simp [aux_sym_2775]) (fun k i hi => by
    simp only [aux_sym_2775, ite_eq_right_iff, one_ne_zero]; rintro rfl; simp at hi) y
private theorem aux_eq_lem_13923 (x : κ → A.M.W) :
    aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_8832 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; cases j <;> simp [aux_sym_9294, aux_sym_8832]
private theorem aux_eq_lem_11123 (z : ι ⊕ κ → A.M.W) :
    aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) z = fun i => z (.inl i) := by
  classical
  funext i; simp [aux_sym_9294, aux_sym_2340]
private theorem aux_iff_lem_1709 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (aux_decl_290 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  rw [show aux_decl_290 e S = AuxStruct26.Sub.map (aux_sym_2775 ℚ e) S from rfl, AuxStruct26.Sub.aux_sym_206]
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩ <;> simp only [aux_eq_lem_9130] at * <;> subst_vars
  · simpa using hy
  · simp
private theorem aux_iff_lem_1693 {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [← aux_eq_lem_13923]; rfl
private theorem aux_iff_lem_293 {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (aux_sym_8652 S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  exact AuxStruct26.Sub.aux_sym_206.trans (by simp only [aux_eq_lem_11123])

private def matrixDef_306 [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def matrixDef_29 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem matrix_injective_lem_9 [DecidableEq ι] (t : Matrix κ ι ℤ) :
    Function.Injective (matrixDef_306 t).mulVec := by
  intro v w h
  funext i
  simpa [matrixDef_306, Matrix.fromRows_mulVec] using congrFun h (.inr i)
private theorem matrix_injective_lem_18 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (matrixDef_29 t).mulVec := by
  intro v w h
  have h1 : ∀ i, v (.inl i) = w (.inl i) := fun i => by
    simpa [matrixDef_29, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have e : v ∘ Sum.inl = w ∘ Sum.inl := funext h1
  funext j
  cases j with
  | inl i => exact h1 i
  | inr k => simpa [matrixDef_29, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, e] using congrFun h (.inl k)
omit [Fintype ι] in
private theorem matrix_eq_lem_242 [DecidableEq ι] : aux_sym_9362 ℚ (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; simp [Matrix.one_apply]
omit [Fintype κ] in
private theorem eq_of_matrix_lem_282 [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ (matrixDef_306 t)) x = Sum.elim (aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ t) x) x := by
  funext j; cases j <;> simp [aux_sym_9294, matrixDef_306, Matrix.one_apply]
private theorem of_matrix_lem_369 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ (matrixDef_29 t)) x =
      Sum.elim (aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k))
        fun i => x (.inl i) := by
  funext j
  cases j <;> simp [aux_sym_9294, matrixDef_29, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg]
private theorem eq_of_matrix_lem_832 [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    aux_sym_8652 (aux_sym_4418 (matrixDef_306 t) S) = aux_sym_4418 t S := by
  exact aux_eq_lem_16641 fun x => by simp [eq_of_matrix_lem_282, aux_eq_lem_11123]
private theorem aux_lem_10706 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (S' : A.M.Sub κ) :
    flat (aux_sym_4418 (matrixDef_29 t) (aux_decl_764 S S')) = S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ t) S' := by
  refine aux_eq_lem_16641 fun x => ?_
  simp only [aux_eq_lem_13923, AuxStruct26.Sub.aux_sym_206, of_matrix_lem_369, AuxStruct26.Sub.aux_iff_lem_49, AuxStruct26.Sub.iff_of_matrix_lem,
    AuxStruct26.Sub.aux_iff_lem_1132]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, e⟩
    obtain ⟨e1, rfl⟩ := Sum.elim_eq_iff.1 e
    exact ⟨h1, by rwa [sub_eq_zero.1 e1]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Sum.elim x (aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ t) x), ⟨h1, h2⟩, by simp⟩
private theorem matrix_eq_lem_62 [DecidableEq ι] (S S' : A.M.Sub ι) :
    aux_sym_4418 (Matrix.fromCols 1 1) (aux_decl_764 S S') = S ⊔ S' := by
  have h (z : ι ⊕ ι → A.M.W) : aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ (Matrix.fromCols 1 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := by
    funext i; simp [aux_sym_9294, Fintype.sum_sum_type, Matrix.one_apply]
  refine aux_eq_lem_16641 fun x => ?_
  simp only [AuxStruct26.Sub.aux_sym_206, AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_iff_lem_4, h]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨_, h1, _, h2, rfl⟩
  · rintro ⟨y, hy, w, hw, rfl⟩; exact ⟨Sum.elim y w, ⟨hy, hw⟩, rfl⟩
private theorem matrix_eq_lem_278 (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • aux_sym_9362 ℚ t' := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : κ × ι => t p.1 p.2
  choose t' ht' using fun p => RingHom.mem_rangeS.1 (hb p)
  have aux_sym_989 : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  refine ⟨((b : ℤ) : ℚ)⁻¹, fun k i => t' (k, i), isUnit_iff_ne_zero.2 (inv_ne_zero aux_sym_989), ?_⟩
  ext k i
  have h := ht' (k, i)
  simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at h
  show t k i = _ * ((t' (k, i) : ℤ) : ℚ)
  rw [h, inv_mul_cancel_left₀ aux_sym_989]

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
  convert hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  exact AuxStruct26.Sub.aux_eq_lem_13290 _ _
theorem aux_lem_318 (ι : Type) [Fintype ι] : Q ι ⊥ := by
  convert hQ.aux_sym_4418 (0 : Matrix ι Empty ℤ) (fun _ _ _ => Subsingleton.elim _ _) (hQ.aux_lem_588 ⊥)
  exact (AuxStruct26.Sub.eq_of_matrix_lem_14 _).symm
theorem aux_lem_8504 (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  convert hQ.perm e h
  exact aux_eq_lem_16641 fun x => iff_of_true (AuxStruct26.Sub.aux_lem_554 x) (aux_iff_lem_1709.2 (AuxStruct26.Sub.aux_lem_554 _))
theorem aux_lem_533 (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine hQ.aux_lem_8504 (Fintype.equivFin ι).symm ?_
  generalize Fintype.card ι = n
  induction n with
  | zero => exact hQ.aux_lem_588 ⊤
  | succ n ih =>
    refine hQ.aux_lem_8504 finSumFinEquiv ?_
    simpa [aux_sym_279.aux_decl_764] using hQ.sum ih (hQ.aux_lem_8504 (Equiv.ofUnique Unit (Fin 1)) hQ.top)
theorem of_matrix_lem_66 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (aux_sym_279.aux_sym_4418 t S) := by
  classical
  rw [← eq_of_matrix_lem_832]
  exact hQ.aux_sym_8652 (hQ.aux_sym_4418 _ (matrix_injective_lem_9 t) h)
theorem aux_sym_10104 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S)
    (h' : Q κ S') :
    Q ι (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ t) S') := by
  classical
  rw [← aux_lem_10706]
  exact hQ.flat (hQ.aux_sym_4418 _ (matrix_injective_lem_18 t) (hQ.sum h h'))
theorem aux_lem_325 {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι}
    (h : AuxStruct26.AuxNs457 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen hU => exact h𝒰 _ hU
  | bot ι => exact hQ.aux_lem_318 ι
  | inf _ _ a b => simpa [matrix_eq_lem_242] using hQ.aux_sym_10104 1 a b
  | sup _ _ a b => rw [← matrix_eq_lem_62]; exact hQ.of_matrix_lem_66 _ (hQ.sum a b)
  | map t _ a =>
    obtain ⟨c, t', hc, rfl⟩ := matrix_eq_lem_278 t
    rw [AuxStruct26.Sub.eq_of_matrix_lem_555 hc]; exact hQ.of_matrix_lem_66 t' a
  | comap t _ b =>
    obtain ⟨c, t', hc, rfl⟩ := matrix_eq_lem_278 t
    simpa [AuxStruct26.Sub.eq_of_matrix_lem_911 hc] using hQ.aux_sym_10104 t' (hQ.aux_lem_533 _) b
end AuxNs6538

end aux_sym_279
end aux_sym_4249
