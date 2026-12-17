module
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n c : ℕ}

private lemma matrix_lin_indep_of_linear_map_lem (D : Basis (Fin n) K V) {ψ : Fin c → V →ₗ[K] K}
    (hψ : LinearIndependent K ψ) : LinearIndependent K (Matrix.of fun i j => ψ i (D j)).row :=
  hψ.map' (D.constr K).symm.toLinearMap (D.constr K).symm.ker

private lemma matrix_submodule_eq_of_lin_indep_lem (D : Basis (Fin n) K V) {ψ : Fin c → V →ₗ[K] K}
    (hψ : LinearIndependent K ψ) :
    Submodule.span K (Set.range (Matrix.of fun i j => ψ i (D j)).col) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row,
    finrank_span_eq_card (matrix_lin_indep_of_linear_map_lem D hψ), Module.finrank_fin_fun, Fintype.card_fin]

private lemma matrix_lin_indep_exists_of_linear_map_lem (D : Basis (Fin n) K V)
    {ψ : Fin c → V →ₗ[K] K} (hψ : LinearIndependent K ψ) :
    ∃ τ : Fin c → Fin n, Function.Injective τ ∧
      LinearIndependent K ((Matrix.of fun i j => ψ i (D j)).col ∘ τ) := by
  obtain ⟨κ, a, ha, h_step_26873, hli⟩ := exists_linearIndependent' K (Matrix.of fun i j => ψ i (D j)).col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hκ : Fintype.card κ = c := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, h_step_26873,
      matrix_submodule_eq_of_lin_indep_lem D hψ, finrank_top, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hκ
  exact ⟨a ∘ e.symm, ha.comp e.symm.injective, hli.comp _ e.symm.injective⟩

private lemma eq_of_finrank_lin_indep_lem {m : ℕ} (D : Basis (Fin n) K V)
    {ψ : Fin c → V →ₗ[K] K} (hψ : LinearIndependent K ψ)
    (hm : finrank K ↥(⨅ i, LinearMap.ker (ψ i)) = m) : c + m = n := by
  have : FiniteDimensional K V := Module.Finite.of_basis D
  have hrange : LinearMap.range (LinearMap.pi ψ) = ⊤ := by
    rw [eq_top_iff, ← matrix_submodule_eq_of_lin_indep_lem D hψ, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨D j, by ext i; rfl⟩
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ψ)
  rwa [hrange, finrank_top, Module.finrank_fin_fun, LinearMap.ker_pi, hm,
    Module.finrank_eq_card_basis D, Fintype.card_fin] at h

theorem matrix_det_ne_zero_of_finrank_lem {m : ℕ} (D : Basis (Fin n) K V) (ψ : Fin c → V →ₗ[K] K)
    (hψ : LinearIndependent K ψ) (hm : finrank K ↥(⨅ i, LinearMap.ker (ψ i)) = m) :
    ∃ C : Fin c ⊕ Fin m ≃ Fin n, (Matrix.of fun i j => ψ i (D (C (.inl j)))).det ≠ 0 := by
  classical
  obtain ⟨τ, hτ, hli⟩ := matrix_lin_indep_exists_of_linear_map_lem D hψ
  have aux_sym_7610 := eq_of_finrank_lin_indep_lem D hψ hm
  have hcard : Fintype.card {j // j ∉ Set.range τ} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      (Set.card_range_of_injective hτ).trans (Fintype.card_fin c)]
    omega
  let C : Fin c ⊕ Fin m ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective τ hτ) (Fintype.equivFinOfCardEq hcard).symm).trans
      (Equiv.sumCompl (· ∈ Set.range τ))
  refine ⟨C, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  convert hli using 1
  ext j i
  simp only [Matrix.col, C, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.sumCompl_apply_inl, Equiv.ofInjective_apply]
  rfl

end AuxNs3019.AuxNs4389
