module
public import Proofs.MatrixLinear.MatrixLinearNs2424MvpolyPolyIdeal
import Proofs.MatrixLinear.WittSubspaceNs836MvpolyPolyEq
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs2424

open Module Fintype

public theorem submodule_eq_lem_42 : FinrankSubmoduleMatrixStruct := by
  intro L κ μ _ _ _ r n V hn h_exists_hyp_20 hV
  classical
  set W : Submodule L (κ → L) := Submodule.span L (Set.range r)
  let ψ : Module.Dual L (κ → L) →ₗ[L] (κ → L) :=
    LinearMap.pi fun j => LinearMap.applyₗ (Pi.single j (1 : L))
  have hψ : ∀ ξ j, ψ ξ j = ξ (Pi.single j 1) := fun _ _ => rfl
  have mvpoly_poly_coeff_eq_lem_106 : ∀ ξ ∈ W.dualAnnihilator, ψ ξ ∈ V := by
    intro ξ hξ
    refine h_exists_hyp_20 _ fun i => ?_
    have h0 : ξ (r i) = 0 := (Submodule.mem_dualAnnihilator ξ).mp hξ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hsum := congrArg ξ ((Pi.basisFun L κ).sum_repr (r i))
    simp only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul] at hsum
    simpa [hψ, hsum] using h0
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ hξ
    refine (Pi.basisFun L κ).ext fun j => ?_
    simpa [hψ] using congr_fun hξ j
  let f : W.dualAnnihilator →ₗ[L] V :=
    (ψ.comp W.dualAnnihilator.subtype).codRestrict V fun ξ => mvpoly_poly_coeff_eq_lem_106 ξ.1 ξ.2
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (hinj (congrArg Subtype.val hab))
  have hdim : card κ ≤ finrank L W + n := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hf
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega
  obtain ⟨T, h_le_hyp_5486, h_ideal_hyp_54, h_lin_indep_hyp_102⟩ := exists_linearIndependent L (Set.range r)
  haveI : Fintype T := (LinearIndependent.setFinite h_lin_indep_hyp_102).fintype
  have h_finrank_hyp_70 : finrank L W = card T := by
    change finrank L (Submodule.span L (Set.range r)) = card T
    rw [← h_ideal_hyp_54, ← finrank_span_eq_card h_lin_indep_hyp_102, Subtype.range_coe]
  set m := card κ - n with hm
  have h_le_hyp_7224 : m ≤ card T := by omega
  let emb : Fin m ↪ T := (Fin.castLEEmb h_le_hyp_7224).trans (Fintype.equivFin T).symm.toEmbedding
  let ρ : Fin m → κ → L := fun k => (emb k : κ → L)
  have hρ : LinearIndependent L ρ := h_lin_indep_hyp_102.comp emb emb.injective
  have artin_galois_le_lem_3434 : ∀ k, ∃ i, r i = ρ k := fun k => h_le_hyp_5486 (emb k).2
  choose row h_lt_hyp_704 using artin_galois_le_lem_3434
  obtain ⟨col, hcol⟩ := WittSubspaceNs836.matrix_linear_eq_lem_1372 L κ m ρ hρ
  have h_inj_hyp_242 : Function.Injective col := by
    intro a b hab
    by_contra coeff_ne_zero_of_val_lem
    exact hcol (Matrix.det_zero_of_column_eq coeff_ne_zero_of_val_lem fun k => by simp [hab])
  let B : Finset κ := Finset.univ.image col
  have hB : ∀ x, x ∈ B ↔ x ∈ Set.range col := fun x => by simp [B]
  let τ : B ≃ Fin m := (Equiv.subtypeEquivRight hB).trans (Equiv.ofInjective col h_inj_hyp_242).symm
  have hτ : ∀ b : B, col (τ b) = b := fun b =>
    Equiv.apply_ofInjective_symm h_inj_hyp_242 ⟨b, (hB b).mp b.2⟩
  refine ⟨B, fun b => row (τ b), ?_, ?_⟩
  · have : B.card = m := by
      rw [Finset.card_image_of_injective _ h_inj_hyp_242, Finset.card_univ, Fintype.card_fin]
    omega
  · have hsub : (Matrix.of fun i j : B => r (row (τ i)) j) =
        (Matrix.of fun k k' => ρ k (col k')).submatrix τ τ := by
      ext i j
      simp [h_lt_hyp_704, hτ]
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact hcol

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs2424
