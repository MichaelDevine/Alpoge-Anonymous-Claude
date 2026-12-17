module
public import Proofs.Matrix.MatrixDetFinrank4

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs1874

open Matrix

namespace AuxNs6896

variable {F τ : Type} [Field F] [Fintype τ] [DecidableEq τ]

theorem det_ne_zero_lem_26 {W : Set (τ → F)} (hW : Submodule.span F W = ⊤) (t₀ : τ) {u : τ → F}
    (hu : u ≠ 0) : ∃ c : τ → τ → F, c t₀ = u ∧ (∀ t, t ≠ t₀ → c t ∈ W) ∧
      (Matrix.of fun s t => c t s).det ≠ 0 := by
  classical
  obtain ⟨b, hbt, aux_sym_1520, aux_sym_8993, hli⟩ := exists_linearIndepOn_id_extension (K := F)
    (s := {u}) (t := insert u W) ((linearIndepOn_singleton_iff F (v := (id : (τ → F) → τ → F))).2 hu) (by simp)
  have h_step_21558 : LinearIndependent F ((↑) : b → τ → F) := hli
  have aux_sym_2720 : ⊤ ≤ Submodule.span F (Set.range ((↑) : b → τ → F)) := by
    rw [Subtype.range_coe, ← hW]
    exact Submodule.span_le.2 fun w hw => aux_sym_8993 (Set.mem_insert_of_mem _ hw)
  let e := (Pi.basisFun F τ).indexEquiv (Module.Basis.mk h_step_21558 aux_sym_2720)
  let ub : b := ⟨u, aux_sym_1520 (Set.mem_singleton u)⟩
  let e' := e.trans (Equiv.swap (e t₀) ub)
  have aux_sym_7719 : e' t₀ = ub := by simp [e']
  refine ⟨fun t => (e' t : τ → F), by simp [aux_sym_7719, ub], fun t ht => ?_, ?_⟩
  · have aux_sym_8036 : e' t ≠ ub := fun h => ht (e'.injective (h.trans aux_sym_7719.symm))
    rcases hbt (e' t).2 with h | h
    · exact absurd (Subtype.ext h) aux_sym_8036
    · exact h
  · have hc : (Matrix.of fun s t => (e' t : τ → F) s).col = fun t => (e' t : τ → F) := by
      ext t s; rfl
    have hunit : IsUnit (Matrix.of fun s t => (e' t : τ → F) s) :=
      Matrix.linearIndependent_cols_iff_isUnit.1 (by rw [hc]; exact h_step_21558.comp e' e'.injective)
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero

theorem det_sum_eq_of_matrix_lem_27 (A : Matrix τ τ F) (t₀ : τ) (v : τ → F) :
    (A.updateCol t₀ v).det = ∑ s, v s * cramer A (fun j => if s = j then 1 else 0) t₀ := by
  rw [← cramer_apply, LinearMap.pi_apply_eq_sum_univ (cramer A) v, Finset.sum_apply]
  simp [smul_eq_mul]

theorem matrix_submodule_eq_lem {P : Type} [Nonempty P] (w : P → τ → F)
    (hw : Submodule.span F (Set.range w) = ⊤) (t₀ : τ) :
    Submodule.span F (Set.range fun X : τ → P => fun s =>
      cramer (Matrix.of fun s t => w (X t) s) (fun j => if s = j then 1 else 0) t₀) = ⊤ := by
  by_contra aux_sym_8036
  obtain ⟨f, aux_sym_706, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 aux_sym_8036)
  let u : τ → F := fun s => f (fun j => if s = j then 1 else 0)
  have hu : u ≠ 0 := by
    intro hu0
    apply aux_sym_706
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f x, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [show f (fun j => if s = j then 1 else 0) = u s from rfl, hu0, Pi.zero_apply, smul_zero]
  obtain ⟨c, hc₀, h_step_37944, aux_sym_6395⟩ := det_ne_zero_lem_26 hw t₀ hu
  have h_step_40228 : ∀ t, t ≠ t₀ → ∃ y, w y = c t := h_step_37944
  choose! X hX using h_step_40228
  have hA : (Matrix.of fun s t => w (X t) s).updateCol t₀ u = Matrix.of fun s t => c t s := by
    ext s t
    by_cases ht : t = t₀
    · rw [ht]; simp [updateCol_apply, hc₀]
    · simp [updateCol_apply, ht, hX t ht]
  have aux_sym_6647 := hle (Submodule.subset_span ⟨X, rfl⟩)
  rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at aux_sym_6647
  apply aux_sym_6395
  rw [← hA, det_sum_eq_of_matrix_lem_27]
  refine (Finset.sum_congr rfl fun s _ => ?_).trans aux_sym_6647
  rw [smul_eq_mul]
  exact mul_comm _ _

end AuxNs6896

open AuxNs6896 in
public theorem aux_lem_26999 : AuxNs6896 := by
  intro F τ _ _ _ g k B h t₀ h_step_26873 t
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
    rw [Matrix.of_apply, hu, det_sum_eq_of_matrix_lem_27]
    simp [Φ, Fintype.linearCombination_apply, Matrix.sum_apply, G, ℓ, mul_comm]
  have hG : G t = Φ (fun j => if t = j then 1 else 0) := by
    change G t = ∑ x, (if t = x then (1 : F) else 0) • G x
    rw [Finset.sum_eq_single t (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_smul])
      (fun h => absurd (Finset.mem_univ t) h), if_pos rfl, one_smul]
  have hℓ : Submodule.span F (Set.range ℓ) = ⊤ :=
    matrix_submodule_eq_lem (fun p : (Fin g → F) × (Fin g → F) => fun s => p.1 ⬝ᵥ B s *ᵥ p.2) h_step_26873 t₀
  simp_rw [key]
  rw [show Set.range (fun X => Φ (ℓ X)) = Φ '' Set.range ℓ from Set.range_comp Φ ℓ,
    ← Submodule.map_span, hℓ]
  rw [show (Matrix.of fun i i' => h i ⬝ᵥ B t *ᵥ h i') = G t from rfl, hG]
  exact Submodule.mem_map_of_mem Submodule.mem_top

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs1874
