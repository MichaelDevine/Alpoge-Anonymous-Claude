module

public import Proofs.Measure.MeasureIntegralMatrix10
public import Proofs.Matrix.MatrixLinearMapRingHom11
public import Proofs.Measure.MeasureIntegrableIntegralLe8

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs1060
open AuxStruct26.Sub aux_sym_3844
universe u

variable {K : Type} [Field K] {M : aux_sym_3844.{u} K} {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem aux_le_lem_9167 (A : M.Sub ρ) : 0 ≤ aux_sym_6360 A := aux_sym_7861.aux_sym_10201 A
theorem aux_le_lem_1915 {A B : M.Sub ρ} (h : A ≤ B) : aux_sym_6360 A ≤ aux_sym_6360 B := aux_sym_4351.monotone h

theorem le_of_matrix_lem_84 (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    aux_sym_6360 (M := M) (A.map t) - aux_sym_6360 (M := M) (B.map t) ≤ aux_sym_6360 A - aux_sym_6360 B := by
  have := aux_le_lem_1915 (inf_le_inf_right (aux_sym_254 t ⊥) h)
  linarith [eq_of_matrix_lem_354 t A, eq_of_matrix_lem_354 t B]

theorem le_of_matrix_lem_64 (t : Matrix ρ' ρ K) (A : M.Sub ρ) : aux_sym_6360 (M := M) (A.map t) ≤ aux_sym_6360 A := by
  simpa only [AuxStruct26.Sub.eq_of_matrix_lem_14, aux_eq_zero_lem_1398, sub_zero] using le_of_matrix_lem_84 t (bot_le : ⊥ ≤ A)

theorem eq_of_matrix_lem_321 [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    aux_sym_6360 (M := M) (A.map t) = aux_sym_6360 A := by
  rw [eq_of_matrix_lem_354 t A, eq_of_matrix_lem_11 h, inf_bot_eq, aux_eq_zero_lem_1398, add_zero]

theorem aux_le_lem_1306 (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    AuxStruct315.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ AuxStruct315.rel A B :=
  (sub_le_sub_left (aux_le_lem_1915 (le_of_matrix_lem_2 t A B)) _).trans (le_of_matrix_lem_84 t inf_le_left)

section
omit [Fintype κ] [Fintype κ']
theorem le_of_matrix_lem_167 (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    aux_sym_139 (fun j => (v j i : K)) (U i) ≤ matrixISupDef_2 v U := le_iSup (fun i => aux_sym_139 (fun j => (v j i : K)) (U i)) i

theorem le_of_matrix_lem_25 {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, aux_sym_139 (fun j => (v j i : K)) (U i) ≤ S) : matrixISupDef_2 v U ≤ S := iSup_le h

theorem mono_of_matrix_lem_2 (v : Matrix ρ κ ℤ) : Monotone (matrixISupDef_2 (M := M) v) :=
  fun _ _ h => iSup_mono fun i => aux_lem_25864 _ (h i)

theorem eq_of_matrix_lem_176 (v : Matrix ρ κ ℤ) : matrixISupDef_2 (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (le_of_matrix_lem_25 fun _ => (AuxStruct26.Sub.eq_of_matrix_lem_14 _).le)

theorem eq_of_matrix_lem_742 [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : matrixISupDef_2 v U = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨i, hU, aux_sym_6589⟩ := h j
  refine le_of_matrix_lem_167 v U i (aux_iff_lem_2056.2 ⟨x j, hU ▸ aux_lem_554 _, funext fun j' => ?_⟩)
  by_cases e : j' = j <;> simp [aux_sym_6589, e]

theorem eq_of_matrix_lem_551 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (aux_sym_6589 : matrixDef_298 v) : matrixISupDef_2 (M := M) v ⊤ = ⊤ :=
  eq_of_matrix_lem_742 fun j => (aux_sym_6589 j).imp fun _ h => ⟨rfl, h⟩

theorem eq_of_matrix_lem_829 (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (matrixISupDef_2 v U).map (aux_sym_9362 K p) = matrixISupDef_2 (p * v) U := by
  refine ((of_matrix_lem (aux_sym_9362 K p)).l_iSup (f := fun i => aux_sym_139 (fun j => (v j i : K)) (U i))).trans
    (iSup_congr fun i => ?_)
  rw [matrix_eq_lem_286]
  congr 1
  funext j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem matrix_eq_lem_76 (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    matrixISupDef_2 (Matrix.fromCols v v') U = matrixISupDef_2 v (fun i => U (.inl i)) ⊔ matrixISupDef_2 v' fun i => U (.inr i) :=
  iSup_sum

theorem matrix_eq_lem_340 (U : κ → M.Sub Unit) : matrixISupDef_2 (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 (le_of_matrix_lem_25 fun i => by
    rintro x hx
    obtain ⟨w, -, rfl⟩ := aux_iff_lem_2056.1 hx
    exact aux_sym_334.2 (by funext j; simp))

theorem aux_eq_lem_14109 {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : aux_sym_139 (fun j => q * w j) U = aux_sym_139 w U :=
  eq_of_matrix_lem_555 hq.isUnit (Matrix.of fun j (_ : Unit) => w j) U
end

theorem sum_le_of_matrix_lem_30 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    AuxStruct315.rel (matrixISupDef_2 v U) (matrixISupDef_2 v V) ≤ ∑ i, AuxStruct315.rel (U i) (V i) := by
  rw [matrixISupDef_2, ← Finset.sup_univ_eq_iSup]
  exact (AuxStruct315.sum_le_of_finset_lem_69 _ _ _).trans (Finset.sum_le_sum fun i _ =>
    (AuxStruct315.aux_le_lem_9646 _ (le_of_matrix_lem_167 v V i)).trans (aux_le_lem_1306 _ _ _))

theorem sum_le_of_matrix_lem_20 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    aux_sym_6360 (matrixISupDef_2 v U) - aux_sym_6360 (matrixISupDef_2 v V) ≤ ∑ i, AuxStruct315.rel (U i) (V i) :=
  (sub_le_sub_left (aux_le_lem_1915 inf_le_right) _).trans (sum_le_of_matrix_lem_30 v U V)

theorem sum_le_of_matrix_lem_8 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    aux_sym_6360 (matrixISupDef_2 v U) - aux_sym_6360 (matrixISupDef_2 v V) ≤ ∑ i, (aux_sym_6360 (U i) - aux_sym_6360 (V i)) := by
  refine (sum_le_of_matrix_lem_20 v U V).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [AuxStruct315.rel, inf_eq_right.2 (h i)]
  rfl

theorem matrix_sum_eq_lem_20 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    aux_sym_6360 (matrixISupDef_2 (1 : Matrix ρ ρ ℤ) U) = ∑ j, aux_sym_6360 (U j) := by
  have up := sum_le_of_matrix_lem_8 (1 : Matrix ρ ρ ℤ) U ⊥ bot_le
  have low := sum_le_of_matrix_lem_8 (1 : Matrix ρ ρ ℤ) ⊤ U le_top
  rw [eq_of_matrix_lem_551 fun j => ⟨j, fun j' => Matrix.one_apply⟩, aux_eq_lem_930] at low
  simp only [eq_of_matrix_lem_176, Pi.bot_apply, aux_eq_zero_lem_1398, sub_zero] at up
  simp only [Pi.top_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  rw [aux_sym_3844.aux_sym_127] at low
  linarith

omit [Fintype κ'] in
theorem le_of_matrix_lem_109 (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : matrixISupDef_2 (v * q) U' ≤ matrixISupDef_2 v U := by
  refine le_of_matrix_lem_25 fun i' x hx => ?_
  obtain ⟨w, hw, rfl⟩ := aux_iff_lem_2056.1 hx
  have e : (fun j => (((v * q) j i' : ℤ) : K) • w) = ∑ i, (q i i' : K) • fun j => (v j i : K) • w := by
    funext j
    simp [Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases eq_or_ne (q i i') 0 with h₀ | h₀
  · simp [h₀]
  · exact Submodule.smul_mem _ _ (le_of_matrix_lem_167 v U i (aux_iff_lem_2056.2 ⟨w, h i i' h₀ hw, rfl⟩))

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem matrix_eq_lem_89 (V : κ → M.Sub Unit) :
    aux_sym_6360 (matrixISupDef_2 (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = aux_sym_6360 (matrixISupDef_2 v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  rw [e, ← eq_of_matrix_lem_829]
  refine eq_of_matrix_lem_321 (s := Matrix.fromCols 1 0) ?_ _
  ext j j'
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem matrix_le_lem_39 : aux_sym_6360 (matrixISupDef_2 v fun i => U (.inl i)) + aux_sym_6360 (matrixISupDef_2 v' fun i => U (.inr i)) ≤
    aux_sym_6360 (matrixISupDef_2 (Matrix.fromBlocks v w 0 v') U) := by
  let p : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have image : (matrixISupDef_2 (Matrix.fromBlocks v w 0 v') U).map (aux_sym_9362 K p) = matrixISupDef_2 v' fun i => U (.inr i) := by
    rw [eq_of_matrix_lem_829, Matrix.fromCols_mul_fromBlocks, matrix_eq_lem_76]
    simp [matrix_eq_lem_340]
  have ker : matrixISupDef_2 (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      matrixISupDef_2 (Matrix.fromBlocks v w 0 v') U ⊓ aux_sym_254 (aux_sym_9362 K p) ⊥ := by
    refine le_inf ?_ (iff_of_matrix_lem_7.1 ?_)
    · rw [← Matrix.fromCols_fromRows_eq_fromBlocks, matrix_eq_lem_76]
      exact le_sup_left
    · rw [eq_of_matrix_lem_829, Matrix.fromCols_mul_fromRows]
      simp [matrix_eq_lem_340]
  rw [eq_of_matrix_lem_354 (aux_sym_9362 K p) (matrixISupDef_2 (Matrix.fromBlocks v w 0 v') U), image, add_comm,
    ← matrix_eq_lem_89 (ρ' := ρ') v]
  exact add_le_add le_rfl (aux_le_lem_1915 ker)

theorem matrix_lem_71 : aux_sym_6360 (matrixISupDef_2 (Matrix.fromBlocks v 0 0 v') U) =
    aux_sym_6360 (matrixISupDef_2 v fun i => U (.inl i)) + aux_sym_6360 (matrixISupDef_2 v' fun i => U (.inr i)) := by
  refine le_antisymm ?_ (matrix_le_lem_39 v 0 v' U)
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  have e' : Matrix.fromRows (0 : Matrix ρ κ' ℤ) v' =
      Matrix.fromRows (0 : Matrix ρ ρ' ℤ) (1 : Matrix ρ' ρ' ℤ) * v' := by simp [Matrix.fromRows_mul]
  rw [← Matrix.fromCols_fromRows_eq_fromBlocks, matrix_eq_lem_76, e, e', ← eq_of_matrix_lem_829, ← eq_of_matrix_lem_829]
  refine le_trans (le_add_of_nonneg_right (aux_le_lem_9167 _)) ((aux_eq_lem_14465 _ _).trans_le ?_)
  exact add_le_add (le_of_matrix_lem_64 _ _) (le_of_matrix_lem_64 _ _)
end Blocks

end aux_sym_4249.AuxNs1060
