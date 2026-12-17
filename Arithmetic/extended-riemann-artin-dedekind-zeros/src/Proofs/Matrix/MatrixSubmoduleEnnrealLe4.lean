module
public import Proofs.Measure.MeasureIntegralMatrix16
public import Proofs.Matrix.MatrixSubmoduleRingHom6
public import Proofs.Measure.MeasureIntegrableIntegralLe42

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs1060
open AuxStruct26.Sub aux_sym_3844
universe u

variable {K : Type} [Field K] {M : aux_sym_3844.{u} K} {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem aux_le_lem_9167 (A : M.Sub ρ) : 0 ≤ aux_sym_6360 A := ENNReal.toReal_nonneg
theorem aux_le_lem_1915 {A B : M.Sub ρ} (h : A ≤ B) : aux_sym_6360 A ≤ aux_sym_6360 B := AuxStruct315.aux_sym_5520 h

theorem aux_le_lem_1306 (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    AuxStruct315.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ AuxStruct315.rel A B := by
  rw [← aux_sym_3844.aux_eq_lem_6490, ← aux_sym_3844.aux_eq_lem_6490]
  exact ENNReal.toReal_mono (aux_sym_3844.aux_ne_lem_71 _ _) (M.aux_le_lem_1306 t A B)

theorem le_of_matrix_lem_84 (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    aux_sym_6360 (M := M) (A.map t) - aux_sym_6360 (M := M) (B.map t) ≤ aux_sym_6360 A - aux_sym_6360 B := by
  have e := aux_le_lem_1306 (M := M) t A B
  simp only [AuxStruct315.rel, aux_sym_3844.aux_eq_lem_4150, inf_eq_right.2 h, inf_eq_right.2 (AuxStruct26.Sub.aux_lem_91 t h)] at e
  exact e

theorem le_of_matrix_lem_64 (t : Matrix ρ' ρ K) (A : M.Sub ρ) : aux_sym_6360 (M := M) (A.map t) ≤ aux_sym_6360 A := aux_sym_3844.le_of_matrix_lem_64 t A

theorem eq_of_matrix_lem_321 [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    aux_sym_6360 (M := M) (A.map t) = aux_sym_6360 A := by
  rw [aux_sym_3844.eq_of_matrix_lem_354 t A, AuxStruct26.Sub.eq_of_matrix_lem_11 h, inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398, add_zero]

section
omit [Fintype κ] [Fintype κ']
theorem le_of_matrix_lem_167 (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    aux_sym_139 (fun j => (v j i : K)) (U i) ≤ matrixISupDef_2 v U :=
  le_iSup (fun i => AuxStruct26.Sub.aux_sym_139 (fun j => (v j i : K)) (U i)) i

theorem le_of_matrix_lem_25 {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, aux_sym_139 (fun j => (v j i : K)) (U i) ≤ S) : matrixISupDef_2 v U ≤ S := iSup_le h

theorem mono_of_matrix_lem_2 (v : Matrix ρ κ ℤ) : Monotone (matrixISupDef_2 (M := M) v) := fun _ _ h =>
  le_of_matrix_lem_25 fun i => (AuxStruct26.Sub.aux_lem_25864 _ (h i)).trans (le_of_matrix_lem_167 v _ i)

theorem eq_of_matrix_lem_176 (v : Matrix ρ κ ℤ) : matrixISupDef_2 (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (le_of_matrix_lem_25 fun _ => (AuxStruct26.Sub.eq_of_matrix_lem_14 _).le)

theorem eq_of_matrix_lem_742 [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : matrixISupDef_2 v U = ⊤ := by
  choose f hf using h
  refine top_unique (le_trans (AuxStruct26.Sub.aux_iff_lem_969.2 fun x _ => ?_) (iSup_le fun j => le_of_matrix_lem_167 v U (f j)))
  rw [aux_sym_3844.i_sup_eq_lem_2]
  have e : x = ∑ j, fun j' => ((v j' (f j) : ℤ) : K) • x j := by
    funext j'
    simp [Finset.sum_apply, hf]
  rw [e]
  exact Submodule.sum_mem_iSup fun j => AuxStruct26.Sub.aux_iff_lem_2056.2 ⟨x j, by rw [(hf j).1]; exact AuxStruct26.Sub.aux_lem_554 _, rfl⟩

theorem eq_of_matrix_lem_551 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (aux_sym_6589 : matrixDef_298 v) : matrixISupDef_2 (M := M) v ⊤ = ⊤ :=
  eq_of_matrix_lem_742 fun j => (aux_sym_6589 j).imp fun _ hi => ⟨rfl, hi⟩

theorem eq_of_matrix_lem_829 (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (matrixISupDef_2 v U).map (aux_sym_9362 K p) = matrixISupDef_2 (p * v) U := by
  simp only [matrixISupDef_2, aux_sym_3844.i_sup_eq_of_matrix_lem, AuxStruct26.Sub.matrix_eq_lem_286]
  congr 1
  funext i
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem matrix_eq_lem_76 (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    matrixISupDef_2 (Matrix.fromCols v v') U = matrixISupDef_2 v (fun i => U (.inl i)) ⊔ matrixISupDef_2 v' fun i => U (.inr i) := by
  simp only [matrixISupDef_2, iSup_sum, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

theorem matrix_eq_lem_340 (U : κ → M.Sub Unit) : matrixISupDef_2 (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 <| le_of_matrix_lem_25 fun i => by
    show (U i).map _ ≤ ⊥
    convert (AuxStruct26.Sub.matrix_eq_lem_244 (U i)).le using 2
    ext
    simp

theorem aux_eq_lem_14109 {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : aux_sym_139 (fun j => q * w j) U = aux_sym_139 w U := by
  have e : (Matrix.of fun j (_ : Unit) => q * w j) = q • Matrix.of fun j (_ : Unit) => w j := by ext; simp
  simp only [AuxStruct26.Sub.aux_sym_139]
  rw [e, AuxStruct26.Sub.eq_of_matrix_lem_555 (IsUnit.mk0 q hq)]
end

private theorem matrix_eq_lem_213 (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    matrixISupDef_2 v U = (AuxStruct26.Sub.aux_decl_151 U).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 : K)) :=
  aux_sym_3844.matrix_i_sup_lem (aux_sym_9362 K v) U

theorem sum_le_of_matrix_lem_30 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    AuxStruct315.rel (matrixISupDef_2 v U) (matrixISupDef_2 v V) ≤ ∑ i, AuxStruct315.rel (U i) (V i) := by
  rw [matrix_eq_lem_213, matrix_eq_lem_213]
  refine (aux_le_lem_1306 _ _ _).trans ?_
  rw [← aux_sym_3844.aux_eq_lem_6490, M.sum_eq_lem_805, ENNReal.toReal_sum fun _ _ => aux_sym_3844.aux_ne_lem_71 _ _]
  exact (Finset.sum_congr rfl fun i _ => aux_sym_3844.aux_eq_lem_6490 _ _).le

theorem sum_le_of_matrix_lem_20 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    aux_sym_6360 (matrixISupDef_2 v U) - aux_sym_6360 (matrixISupDef_2 v V) ≤ ∑ i, AuxStruct315.rel (U i) (V i) := by
  have e := sum_le_of_matrix_lem_30 v U V
  simp only [AuxStruct315.rel, aux_sym_3844.aux_eq_lem_4150] at e ⊢
  linarith [aux_le_lem_1915 (M := M) (inf_le_right : matrixISupDef_2 v U ⊓ matrixISupDef_2 v V ≤ matrixISupDef_2 v V)]

theorem sum_le_of_matrix_lem_8 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    aux_sym_6360 (matrixISupDef_2 v U) - aux_sym_6360 (matrixISupDef_2 v V) ≤ ∑ i, (aux_sym_6360 (U i) - aux_sym_6360 (V i)) :=
  (sum_le_of_matrix_lem_20 v U V).trans_eq <| Finset.sum_congr rfl fun i _ => by
    rw [AuxStruct315.rel, inf_eq_right.2 (h i)]; rfl

theorem matrix_sum_eq_lem_20 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    aux_sym_6360 (matrixISupDef_2 (1 : Matrix ρ ρ ℤ) U) = ∑ j, aux_sym_6360 (U j) := by
  rw [matrix_eq_lem_213, eq_of_matrix_lem_321 (s := Matrix.of fun (p : Unit × ρ) k => ((1 : Matrix ρ ρ ℤ) k p.2 : K)),
    aux_sym_3844.sum_eq_lem_443]
  ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩
  simp [Matrix.mul_apply, Matrix.one_apply, @eq_comm _ j']

omit [Fintype κ'] in
theorem le_of_matrix_lem_109 (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : matrixISupDef_2 (v * q) U' ≤ matrixISupDef_2 v U :=
  le_of_matrix_lem_25 fun i' => AuxStruct26.Sub.aux_iff_lem_969.2 fun x hx => by
    obtain ⟨y, hy, hxy⟩ := AuxStruct26.Sub.aux_iff_lem_2056.1 hx
    have e : x = ∑ i, fun j => (v j i : K) • ((q i i' : K) • y) := by
      rw [hxy]
      funext j
      simp [Matrix.mul_apply, Finset.sum_apply, Finset.sum_smul, mul_smul]
    rw [e]
    refine (matrixISupDef_2 v U).1.sum_mem fun i _ => ?_
    by_cases hq : q i i' = 0
    · convert (matrixISupDef_2 v U).1.zero_mem using 1; funext j; simp [hq]
    · exact AuxStruct26.Sub.aux_iff_lem_969.1 (le_of_matrix_lem_167 v U i) _ (AuxStruct26.Sub.aux_iff_lem_2056.2
        ⟨_, AuxStruct26.Sub.aux_iff_lem_969.1 (h i i' hq) _ ((U' i').1.smul_mem (q i i' : K) hy), rfl⟩)

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem matrix_eq_lem_89 (V : κ → M.Sub Unit) :
    aux_sym_6360 (matrixISupDef_2 (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = aux_sym_6360 (matrixISupDef_2 v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [e, ← eq_of_matrix_lem_829, eq_of_matrix_lem_321 (s := aux_sym_9362 K (Matrix.fromCols (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ ρ' ℤ)))]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem matrix_le_lem_39 : aux_sym_6360 (matrixISupDef_2 v fun i => U (.inl i)) + aux_sym_6360 (matrixISupDef_2 v' fun i => U (.inr i)) ≤
    aux_sym_6360 (matrixISupDef_2 (Matrix.fromBlocks v w 0 v') U) := by
  set X := matrixISupDef_2 (Matrix.fromBlocks v w 0 v') U
  let P : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have hP : P * Matrix.fromBlocks v w 0 v' = Matrix.fromCols 0 v' := by
    ext i (j | j) <;> simp [P, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hP0 : P * Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = 0 := by
    ext i j
    simp [P, Matrix.mul_apply, Fintype.sum_sum_type]
  have aux_sym_5060 : X.map (aux_sym_9362 K P) = matrixISupDef_2 v' fun i => U (.inr i) := by
    rw [eq_of_matrix_lem_829, hP, matrix_eq_lem_76, matrix_eq_lem_340, bot_sup_eq]
  have aux_sym_5181 : matrixISupDef_2 (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      X ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 K P) ⊥ := by
    refine le_inf (le_of_matrix_lem_25 fun i => ?_) (AuxStruct26.Sub.iff_of_matrix_lem_7.1 (by rw [eq_of_matrix_lem_829, hP0, matrix_eq_lem_340]))
    have e : (fun j => ((Matrix.fromRows v (0 : Matrix ρ' κ ℤ) j i : ℤ) : K)) =
        fun j => ((Matrix.fromBlocks v w 0 v' j (.inl i) : ℤ) : K) := by
      funext j; cases j <;> simp
    rw [e]; exact le_of_matrix_lem_167 _ U (.inl i)
  have := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 K P) X
  rw [aux_sym_5060] at this
  linarith [aux_le_lem_1915 aux_sym_5181, matrix_eq_lem_89 (ρ' := ρ') v fun i => U (.inl i)]

theorem matrix_lem_71 : aux_sym_6360 (matrixISupDef_2 (Matrix.fromBlocks v 0 0 v') U) =
    aux_sym_6360 (matrixISupDef_2 v fun i => U (.inl i)) + aux_sym_6360 (matrixISupDef_2 v' fun i => U (.inr i)) := by
  refine le_antisymm ((aux_le_lem_1915 (le_of_matrix_lem_25 ?_)).trans (aux_sym_3844.aux_eq_lem_431 _ _).le) (matrix_le_lem_39 v 0 v' U)
  intro i
  refine AuxStruct26.Sub.aux_iff_lem_969.2 fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := AuxStruct26.Sub.aux_iff_lem_2056.1 hx
  subst hxy
  refine AuxStruct26.Sub.aux_iff_lem_1132.2 ⟨?_, ?_⟩ <;> rcases i with i | i
  · exact AuxStruct26.Sub.aux_iff_lem_969.1 (le_of_matrix_lem_167 v _ i) _ (AuxStruct26.Sub.aux_iff_lem_2056.2 ⟨y, hy, by funext j; simp⟩)
  · convert (matrixISupDef_2 v fun i => U (.inl i)).1.zero_mem using 1; funext j; simp
  · convert (matrixISupDef_2 v' fun i => U (.inr i)).1.zero_mem using 1; funext j; simp
  · exact AuxStruct26.Sub.aux_iff_lem_969.1 (le_of_matrix_lem_167 v' _ i) _ (AuxStruct26.Sub.aux_iff_lem_2056.2 ⟨y, hy, by funext j; simp⟩)
end Blocks

end aux_sym_4249.AuxNs1060
