module
public import Proofs.NumberField.NumberFieldPlaceMatrix23

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open Matrix Module

theorem aux_eq_lem_5537 {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    auxDef_7887 (N := m + 1) j i = j.succAbove i := by
  ext
  simp only [auxDef_7887, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all

theorem matrix_det_lem_26 {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (v : Fin (m + 1) → R) :
    ∑ j, aux_sym_3289 (N := m + 1) y j * v j =
      (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).det := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).submatrix Fin.succ j.succAbove
      = Matrix.of fun b i => y b (auxDef_7887 (N := m + 1) j i) := by
    ext b i
    simp [aux_eq_lem_5537]
  rw [h]
  simp only [aux_sym_3289, Matrix.of_apply, Fin.cons_zero]
  exact mul_right_comm _ _ _

theorem aux_eq_zero_lem_395 {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (b : Fin m) : aux_sym_3289 (N := m + 1) y ⬝ᵥ y b = 0 := by
  rw [dotProduct, matrix_det_lem_26]
  refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm ?_
  funext k
  simp

theorem ne_zero_of_lin_indep_lem_8 {F : Type} [Field F] {m : ℕ} (y : Fin m → Fin (m + 1) → F)
    (hy : LinearIndependent F y) : aux_sym_3289 (N := m + 1) y ≠ 0 := by
  have hlt : finrank F (Submodule.span F (Set.range y)) < finrank F (Fin (m + 1) → F) := by
    rw [finrank_span_eq_card hy, Module.finrank_fin_fun]
    simp
  obtain ⟨v, aux_sym_6589⟩ : ∃ v, v ∉ Submodule.span F (Set.range y) := by
    by_contra h
    push_neg at h
    have htop : Submodule.span F (Set.range y) = ⊤ := eq_top_iff.2 fun v _ => h v
    rw [htop, finrank_top] at hlt
    exact lt_irrefl _ hlt
  have hli : LinearIndependent F (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F) :=
    linearIndependent_finCons.2 ⟨hy, aux_sym_6589⟩
  have hunit : IsUnit (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)) :=
    Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have aux_sym_6395 : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  intro h0
  apply aux_sym_6395
  rw [← matrix_det_lem_26, h0]
  simp

theorem aux_lem_22458 : linIndepDef_11 := by
  intro N F _ hN y hy ξ hξ h_step_44324
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let L := (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F).mulVecLin
  have hrank : finrank F (LinearMap.range L) = m := by
    have h := Matrix.rank_eq_finrank_span_row (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F)
    unfold Matrix.rank at h
    rw [h]
    exact (finrank_span_eq_card hy).trans (Fintype.card_fin m)
  have aux_sym_5181 : finrank F (LinearMap.ker L) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hrank, Module.finrank_fin_fun] at h
    omega
  have hmem : ∀ v : Fin (m + 1) → F, (∀ b, v ⬝ᵥ y b = 0) → v ∈ LinearMap.ker L := by
    intro v aux_sym_6589
    rw [LinearMap.mem_ker]
    funext b
    change y b ⬝ᵥ v = 0
    rw [dotProduct_comm]
    exact aux_sym_6589 b
  have h_step_47841 := hmem ξ h_step_44324
  have hxk := hmem (aux_sym_3289 (N := m + 1) y) (aux_eq_zero_lem_395 y)
  have aux_sym_8036 : (⟨ξ, h_step_47841⟩ : LinearMap.ker L) ≠ 0 := fun h => hξ (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ aux_sym_8036).1 aux_sym_5181 ⟨_, hxk⟩
  have hc' : c • ξ = aux_sym_3289 (N := m + 1) y := congrArg Subtype.val hc
  refine ⟨c, ?_, fun j => ?_⟩
  · rintro rfl
    apply ne_zero_of_lin_indep_lem_8 y hy
    rw [← hc', zero_smul]
  · rw [← hc']
    simp

end aux_sym_5167.AuxNs191.AuxNs380
