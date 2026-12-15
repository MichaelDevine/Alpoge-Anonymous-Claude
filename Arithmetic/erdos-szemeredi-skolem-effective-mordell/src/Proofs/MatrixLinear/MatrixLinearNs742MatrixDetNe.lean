module
public import Proofs.MatrixLinear.MatrixLinearNs742SumStruct80

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs742

open Matrix

namespace MatrixLinearNs2914

variable {F τ : Type} [Field F] [Fintype τ] [DecidableEq τ]

theorem matrix_det_ne_zero_lem_44 {W : Set (τ → F)} (hW : Submodule.span F W = ⊤) (t₀ : τ) {u : τ → F}
    (hu : u ≠ 0) : ∃ c : τ → τ → F, c t₀ = u ∧ (∀ t, t ≠ t₀ → c t ∈ W) ∧
      (Matrix.of fun s t => c t s).det ≠ 0 := by
  classical
  obtain ⟨b, hbt, combinatoricsGraphDef_132, val_prod_le_lem_4, hli⟩ := exists_linearIndepOn_id_extension (K := F)
    (s := {u}) (t := insert u W) ((linearIndepOn_singleton_iff F (v := (id : (τ → F) → τ → F))).2 hu) (by simp)
  have h_lin_indep_hyp_58 : LinearIndependent F ((↑) : b → τ → F) := hli
  have mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ Submodule.span F (Set.range ((↑) : b → τ → F)) := by
    rw [Subtype.range_coe, ← hW]
    exact Submodule.span_le.2 fun w hw => val_prod_le_lem_4 (Set.mem_insert_of_mem _ hw)
  let e := (Pi.basisFun F τ).indexEquiv (Module.Basis.mk h_lin_indep_hyp_58 mvpoly_poly_submodule_exists_lem_6)
  let ub : b := ⟨u, combinatoricsGraphDef_132 (Set.mem_singleton u)⟩
  let e' := e.trans (Equiv.swap (e t₀) ub)
  have matrix_linear_eq_zero_lem_1192 : e' t₀ = ub := by simp [e']
  refine ⟨fun t => (e' t : τ → F), by simp [matrix_linear_eq_zero_lem_1192, ub], fun t ht => ?_, ?_⟩
  · have coeff_ne_zero_of_val_lem : e' t ≠ ub := fun h => ht (e'.injective (h.trans matrix_linear_eq_zero_lem_1192.symm))
    rcases hbt (e' t).2 with h | h
    · exact absurd (Subtype.ext h) coeff_ne_zero_of_val_lem
    · exact h
  · have hc : (Matrix.of fun s t => (e' t : τ → F) s).col = fun t => (e' t : τ → F) := by
      ext t s; rfl
    have hunit : IsUnit (Matrix.of fun s t => (e' t : τ → F) s) :=
      Matrix.linearIndependent_cols_iff_isUnit.1 (by rw [hc]; exact h_lin_indep_hyp_58.comp e' e'.injective)
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero

theorem det_sum_eq_of_matrix_lem_52 (A : Matrix τ τ F) (t₀ : τ) (v : τ → F) :
    (A.updateCol t₀ v).det = ∑ s, v s * cramer A (fun j => if s = j then 1 else 0) t₀ := by
  rw [← cramer_apply, LinearMap.pi_apply_eq_sum_univ (cramer A) v, Finset.sum_apply]
  simp [smul_eq_mul]

theorem submodule_matrix_eq_lem_8 {P : Type} [Nonempty P] (w : P → τ → F)
    (hw : Submodule.span F (Set.range w) = ⊤) (t₀ : τ) :
    Submodule.span F (Set.range fun X : τ → P => fun s =>
      cramer (Matrix.of fun s t => w (X t) s) (fun j => if s = j then 1 else 0) t₀) = ⊤ := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨f, core_arithmetic_eq_zero_lem_46, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 coeff_ne_zero_of_val_lem)
  let u : τ → F := fun s => f (fun j => if s = j then 1 else 0)
  have hu : u ≠ 0 := by
    intro hu0
    apply core_arithmetic_eq_zero_lem_46
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f x, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [show f (fun j => if s = j then 1 else 0) = u s from rfl, hu0, Pi.zero_apply, smul_zero]
  obtain ⟨c, hc₀, h_step_hyp_42952, diff_det_eq_of_matrix_lem_6⟩ := matrix_det_ne_zero_lem_44 hw t₀ hu
  have h_exists_hyp_326 : ∀ t, t ≠ t₀ → ∃ y, w y = c t := h_step_hyp_42952
  choose! X hX using h_exists_hyp_326
  have hA : (Matrix.of fun s t => w (X t) s).updateCol t₀ u = Matrix.of fun s t => c t s := by
    ext s t
    by_cases ht : t = t₀
    · rw [ht]; simp [updateCol_apply, hc₀]
    · simp [updateCol_apply, ht, hX t ht]
  have witt_subspace_eq_zero_lem_174 := hle (Submodule.subset_span ⟨X, rfl⟩)
  rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at witt_subspace_eq_zero_lem_174
  apply diff_det_eq_of_matrix_lem_6
  rw [← hA, det_sum_eq_of_matrix_lem_52]
  refine (Finset.sum_congr rfl fun s _ => ?_).trans witt_subspace_eq_zero_lem_174
  rw [smul_eq_mul]
  exact mul_comm _ _

end MatrixLinearNs2914

open MatrixLinearNs2914 in
public theorem matrix_eq_lem_2448 : MatrixLinearNs2914 := by
  intro F τ _ _ _ g k B h t₀ h_mem_hyp_2074 t
  let A : (τ → (Fin g → F) × (Fin g → F)) → Matrix τ τ F :=
    fun X => Matrix.of fun s t => (X t).1 ⬝ᵥ B s *ᵥ (X t).2
  let ℓ : (τ → (Fin g → F) × (Fin g → F)) → τ → F :=
    fun X s => cramer (A X) (fun j => if s = j then 1 else 0) t₀
  let G : τ → Matrix (Fin k) (Fin k) F := fun s => Matrix.of fun i i' => h i ⬝ᵥ B s *ᵥ h i'
  let Φ : (τ → F) →ₗ[F] Matrix (Fin k) (Fin k) F := Fintype.linearCombination F G
  have key : ∀ X : τ → (Fin g → F) × (Fin g → F), (Matrix.of fun i i' =>
      (Matrix.of fun s t => if t = t₀ then h i ⬝ᵥ B s *ᵥ h i' else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det) =
        Φ (ℓ X) := by
    intro X
    ext i i'
    have hu : (Matrix.of fun s t => if t = t₀ then h i ⬝ᵥ B s *ᵥ h i' else (X t).1 ⬝ᵥ B s *ᵥ (X t).2) =
        (A X).updateCol t₀ (fun s => h i ⬝ᵥ B s *ᵥ h i') := by
      ext s t'; simp [A, updateCol_apply]
    rw [Matrix.of_apply, hu, det_sum_eq_of_matrix_lem_52]
    simp [Φ, Fintype.linearCombination_apply, Matrix.sum_apply, G, ℓ, mul_comm]
  have hG : G t = Φ (fun j => if t = j then 1 else 0) := by
    change G t = ∑ x, (if t = x then (1 : F) else 0) • G x
    rw [Finset.sum_eq_single t (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_smul])
      (fun h => absurd (Finset.mem_univ t) h), if_pos rfl, one_smul]
  have hℓ : Submodule.span F (Set.range ℓ) = ⊤ :=
    submodule_matrix_eq_lem_8 (fun p : (Fin g → F) × (Fin g → F) => fun s => p.1 ⬝ᵥ B s *ᵥ p.2) h_mem_hyp_2074 t₀
  simp_rw [key]
  rw [show Set.range (fun X => Φ (ℓ X)) = Φ '' Set.range ℓ from Set.range_comp Φ ℓ,
    ← Submodule.map_span, hℓ]
  rw [show (Matrix.of fun i i' => h i ⬝ᵥ B t *ᵥ h i') = G t from rfl, hG]
  exact Submodule.mem_map_of_mem Submodule.mem_top

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs742
