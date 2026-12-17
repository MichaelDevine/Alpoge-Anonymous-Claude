module

public import Proofs.Matrix.MatrixSum2
public import Proofs.Matrix.MatrixDetLogEq5

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix

variable {A : aux_sym_279} (d : AuxNs273 A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem aux_lem_31800 {S : A.M.Sub ι} (hS : A.AuxNs457 S) (t : Matrix κ ι ℚ) (t' : Matrix μ κ ℚ) :
    tor d S (t' * t) + tor d (S ⊓ AuxStruct26.Sub.aux_sym_254 (t' * t) ⊥) t =
      tor d S t + tor d (S.map t : A.M.Sub κ) t' := by
  have aux_sym_6589 := d.eq_of_matrix_lem_872 hS t' t
  have hc : AuxStruct26.Sub.aux_sym_254 (t' * t) (⊥ : A.M.Sub μ) = AuxStruct26.Sub.aux_sym_254 t (AuxStruct26.Sub.aux_sym_254 t' ⊥) :=
    (AuxStruct26.Sub.aux_eq_lem_255 t' t ⊥).symm
  have hle : AuxStruct26.Sub.aux_sym_254 t (⊥ : A.M.Sub κ) ≤ AuxStruct26.Sub.aux_sym_254 (t' * t) ⊥ := by
    rw [hc]; exact AuxStruct26.Sub.aux_lem_427 t bot_le
  have aux_sym_5181 : S ⊓ AuxStruct26.Sub.aux_sym_254 (t' * t) ⊥ ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ = S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ := by
    rw [inf_assoc, inf_eq_right.mpr hle]
  have aux_sym_5060 : (S ⊓ AuxStruct26.Sub.aux_sym_254 (t' * t) ⊥).map t = (S.map t : A.M.Sub κ) ⊓ AuxStruct26.Sub.aux_sym_254 t' ⊥ := by
    rw [hc, AuxStruct26.Sub.eq_of_matrix_lem_378]
  have hmm : (S.map (t' * t) : A.M.Sub μ) = (S.map t : A.M.Sub κ).map t' := (AuxStruct26.Sub.aux_eq_lem_195 t' t S).symm
  simp only [tor, aux_sym_5181, aux_sym_5060, hmm]
  linarith

theorem eq_of_matrix_lem_799 {S : A.M.Sub ι} (hS : A.AuxNs457 S) (t : Matrix κ ι ℤ) :
    tor d S (aux_sym_9362 ℚ t) = A.aux_sym_358 t S := by
  simp only [tor, d.eq_of_matrix_lem_790 hS, AuxNs273.aux_sym_10069, aux_sym_279.aux_decl_255, aux_sym_279.aux_sym_4418]
  ring

theorem AuxNs175.aux_le_lem_8962 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : 0 ≤ A.aux_sym_358 t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    ENNReal.toReal_nonneg

theorem le_of_matrix_lem_196 {S : A.M.Sub ι} (hS : A.AuxNs457 S) (t : Matrix κ ι ℤ) :
    0 ≤ tor d S (aux_sym_9362 ℚ t) := by
  rw [eq_of_matrix_lem_799 d hS]
  exact AuxNs175.aux_le_lem_8962 t S

theorem AuxNs175.eq_of_matrix_lem_694 (s t : Matrix κ ι ℤ) : aux_sym_9362 ℚ (s - t) = aux_sym_9362 ℚ s - aux_sym_9362 ℚ t := by
  ext i j
  simp [aux_sym_9362]

theorem AuxNs175.matrix_eq_lem_242 [DecidableEq ι] : aux_sym_9362 ℚ (1 : Matrix ι ι ℤ) = 1 := by
  ext i j
  simp only [aux_sym_9362, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem AuxNs175.aux_sym_1172 (u : Matrix ι κ ℤ) (t : Matrix κ ι ℤ) :
    aux_sym_9362 ℚ (u * t) = aux_sym_9362 ℚ u * aux_sym_9362 ℚ t := by
  ext i j
  simp [aux_sym_9362, Matrix.mul_apply]

theorem AuxNs175.eq_of_matrix_lem_151 [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ) (u : Matrix ι κ ℤ)
    (h : S ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (u * t - 1)) ⊥) {x : ι → A.M.W} (hx : x ∈ S.1) :
    aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ u) (aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ t) x) = x := by
  have h2 := AuxStruct26.Sub.iff_of_matrix_lem.mp ((AuxStruct26.Sub.aux_iff_lem_16.mp h) hx)
  rw [AuxNs175.eq_of_matrix_lem_694, AuxNs175.matrix_eq_lem_242, aux_sym_4249.eq_of_matrix_lem_242, aux_sym_4249.aux_sym_324, AuxNs175.aux_sym_1172, aux_sym_4249.aux_sym_10662] at h2
  simp only [AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot] at h2
  exact sub_eq_zero.mp h2

theorem AuxNs175.eq_of_matrix_lem_894 [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (u * t - 1)) ⊥) :
    aux_sym_279.aux_decl_255 (u * t) S = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  rw [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf] at hx
  have h1 := AuxStruct26.Sub.iff_of_matrix_lem.mp hx.2
  rw [AuxNs175.aux_sym_1172, aux_sym_4249.aux_sym_10662, AuxNs175.eq_of_matrix_lem_151 t u h hx.1] at h1
  simpa only [AuxStruct26.Sub.aux_eq_lem_65] using h1

theorem AuxNs175.eq_of_matrix_lem_757 [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (u * t - 1)) ⊥) :
    aux_sym_279.aux_decl_255 u (aux_sym_279.aux_sym_4418 t S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro y hy
  rw [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf] at hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.mp hy.1
  have h1 := AuxStruct26.Sub.iff_of_matrix_lem.mp hy.2
  rw [AuxNs175.eq_of_matrix_lem_151 t u h hx] at h1
  simp only [AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot] at h1 ⊢
  rw [h1, map_zero]

theorem eq_zero_of_matrix_lem_44 [DecidableEq ι] {S : A.M.Sub ι} (hS : A.AuxNs457 S) (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (u * t - 1)) ⊥) :
    A.aux_sym_358 t S = 0 ∧ A.aux_sym_358 u (aux_sym_279.aux_sym_4418 t S) = 0 := by
  have hl : ∀ ℓ, A.matrixEnnrealNnrealDef_2 ℓ u (aux_sym_279.aux_sym_4418 t S) = 0 ∧ A.matrixEnnrealNnrealDef_2 ℓ t S = 0 := by
    intro ℓ
    have hm := aux_sym_279.of_matrix_lem_37 ℓ u t S
    rw [AuxNs5324.eq_of_matrix_lem_614 ℓ (t' := 1) (by rw [← AuxNs175.eq_of_matrix_lem_694]; exact h),
      aux_sym_279.eq_zero_of_matrix_lem_19 ℓ (mul_one (1 : Matrix ι ι ℤ)) S, AuxNs175.eq_of_matrix_lem_894 t u h,
      AuxNs175.eq_of_matrix_lem_757 t u h, aux_sym_279.aux_eq_lem_7196,
      (A.pl ℓ).T.aux_sym_7315 bot_le, add_zero] at hm
    exact add_eq_zero.mp hm.symm
  exact ⟨AuxNs5324.eq_zero_of_matrix_lem_4 fun ℓ => (hl ℓ).2, AuxNs5324.eq_zero_of_matrix_lem_4 fun ℓ => (hl ℓ).1⟩

theorem matrix_eq_zero_lem_15 [DecidableEq ι] {S : A.M.Sub ι} {S' : A.M.Sub κ} (hS : A.AuxNs457 S)
    (hS' : A.AuxNs457 S') (t' : Matrix ι κ ℤ) (h : aux_sym_279.aux_sym_4418 t' S' ≤ S) :
    A.aux_sym_358 (Matrix.fromCols (1 : Matrix ι ι ℤ) t') (aux_decl_764 S S') = 0 := by
  classical
  have h_step_5657 : aux_sym_279.aux_sym_4418 (1 : Matrix ι ι ℤ) S = S := by
    simp only [aux_sym_279.aux_sym_4418, AuxNs175.matrix_eq_lem_242, AuxStruct26.Sub.aux_lem_78]
  apply AuxNs5324.eq_zero_of_matrix_lem_4
  intro ℓ
  have hp := AuxNs5324.matrix_eq_lem_344 ℓ (S := S) (S' := S') (t := (1 : Matrix ι ι ℤ)) (t' := t')
    (by rw [h_step_5657]; exact h)
  rw [aux_sym_279.eq_zero_of_matrix_lem_19 ℓ (mul_one (1 : Matrix ι ι ℤ)) S] at hp
  exact (add_eq_zero.mp hp.symm).1

end aux_sym_10207.aux_sym_4778
