module

public import Proofs.Polynomial.PolyFinsetCard6
public import Proofs.Polynomial.PolySubmoduleIdealMem2
public import Proofs.Polynomial.PolyIdealAlgHomLe
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace aux_sym_3002

private def polySubalgebraComplexDef_2 : Subalgebra ℚ (ℍ → ℂ) :=
  (Polynomial.aeval (R := ℚ) (aux_sym_7873 : ℍ → ℂ)).range

private theorem poly_alg_hom_iff_lem_7 {f : ℍ → ℂ} :
    f ∈ polySubalgebraComplexDef_2 ↔ ∃ P : ℚ[X], ∀ τ, f τ = (P.map (algebraMap ℚ ℂ)).eval (aux_sym_7873 τ) := by
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨P, fun τ ↦ ?_⟩, fun ⟨P, hP⟩ ↦ ⟨P, funext fun τ ↦ ?_⟩⟩
  · rw [← hP, eval_map_algebraMap]
    exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) aux_sym_7873 P).symm
  · rw [hP, eval_map_algebraMap]
    exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) aux_sym_7873 P).symm

private def aux_sym_4401 (m : ℕ) (x : aux_sym_6642 m) : ℍ → ℂ := fun τ ↦ aux_sym_7873 (aux_sym_5569 x τ)

private theorem mvpoly_aeval_eq_lem_60 (m : ℕ) (p : MvPolynomial (aux_sym_6642 m) ℚ) (τ : ℍ) :
    MvPolynomial.aeval (aux_sym_4401 m) p τ = MvPolynomial.aeval (fun x ↦ aux_sym_4401 m x τ) p :=
  MvPolynomial.comp_aeval_apply (f := aux_sym_4401 m) (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) p

private theorem mvpoly_aeval_mem_lem_9 (m r : ℕ) :
    MvPolynomial.aeval (aux_sym_4401 m) (MvPolynomial.psum (aux_sym_6642 m) ℚ r) ∈ polySubalgebraComplexDef_2 := by
  have h_step_55675 : MvPolynomial.aeval (aux_sym_4401 m) (MvPolynomial.psum (aux_sym_6642 m) ℚ r) =
      fun τ ↦ ∑ x ∈ aux_sym_6642 m, aux_sym_7873 (aux_sym_5569 x τ) ^ r := by
    funext τ
    rw [mvpoly_aeval_eq_lem_60, ← Finset.sum_coe_sort (aux_sym_6642 m)]
    simp [MvPolynomial.psum, aux_sym_4401]
  rw [h_step_55675]
  obtain ⟨c, hc⟩ := sum_mem_lem_45 m r
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      ∑ x ∈ aux_sym_6642 m, aux_sym_7873 (aux_sym_5569 x (γ • τ)) ^ r =
        ∑ x ∈ aux_sym_6642 m, aux_sym_7873 (aux_sym_5569 x τ) ^ r := by
    intro γ τ
    obtain ⟨e, he⟩ := aux_eq_lem_16588 m γ
    rw [← Finset.sum_coe_sort (aux_sym_6642 m), ← Finset.sum_coe_sort (aux_sym_6642 m)]
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    obtain ⟨δ, hδ⟩ := he x
    rw [hδ, aux_sym_3420]
  obtain ⟨P, -, -, hP⟩ :=
    poly_coeff_le_of_ideal_lem (⊤ : Ideal ℤ) one_pos hinv (fun _ ↦ Submodule.mem_top) hc
  refine poly_alg_hom_iff_lem_7.mpr ⟨P.map (algebraMap ℤ ℚ), fun τ ↦ (hP τ).trans ?_⟩
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap]

private theorem mvpoly_aeval_mem_lem_4 (m k : ℕ) :
    MvPolynomial.aeval (aux_sym_4401 m) (MvPolynomial.esymm (aux_sym_6642 m) ℚ k) ∈ polySubalgebraComplexDef_2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [polySubalgebraComplexDef_2.one_mem]
  have h := congrArg (MvPolynomial.aeval (aux_sym_4401 m))
    (MvPolynomial.mul_esymm_eq_sum (aux_sym_6642 m) ℚ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at h
  have hmem : (k : ℍ → ℂ) *
      MvPolynomial.aeval (aux_sym_4401 m) (MvPolynomial.esymm (aux_sym_6642 m) ℚ k) ∈ polySubalgebraComplexDef_2 := by
    rw [h]
    refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun a ha ↦ ?_)
    exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (ih _ (Finset.mem_filter.mp ha).2))
      (mvpoly_aeval_mem_lem_9 m a.2)
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ] at hmem
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  simpa [smul_smul, inv_mul_cancel₀ hk'] using polySubalgebraComplexDef_2.smul_mem hmem (k : ℚ)⁻¹

theorem poly_alg_hom_eq_lem_13 (m k : ℕ) :
    ∃ P : ℚ[X], ∀ τ,
      (aux_sym_9751 m τ).coeff k = (P.map (algebraMap ℚ ℂ)).eval (aux_sym_7873 τ) := by
  refine poly_alg_hom_iff_lem_7 (f := fun τ ↦ (aux_sym_9751 m τ).coeff k) |>.mp ?_
  rcases le_or_gt k (aux_sym_6642 m).card with hk | hk
  · have h : (fun τ ↦ (aux_sym_9751 m τ).coeff k) = (-1) ^ ((aux_sym_6642 m).card - k) *
        MvPolynomial.aeval (aux_sym_4401 m)
          (MvPolynomial.esymm (aux_sym_6642 m) ℚ ((aux_sym_6642 m).card - k)) := by
      funext τ
      have aux_sym_8200 : aux_sym_9751 m τ = ((Finset.univ.val.map fun x : aux_sym_6642 m ↦
          aux_sym_7873 (aux_sym_5569 x τ)).map fun t ↦ X - C t).prod := by
        rw [aux_sym_9751, ← Finset.prod_coe_sort, Finset.prod_eq_multiset_prod, Multiset.map_map]
        rfl
      have hcard : Multiset.card (Finset.univ.val.map fun x : aux_sym_6642 m ↦
          aux_sym_7873 (aux_sym_5569 x τ)) = (aux_sym_6642 m).card := by
        rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe]
      rw [aux_sym_8200, Multiset.prod_X_sub_C_coeff _ (hcard ▸ hk), hcard]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
      rw [mvpoly_aeval_eq_lem_60, MvPolynomial.aeval_esymm_eq_multiset_esymm]
      rfl
    rw [h]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (mvpoly_aeval_mem_lem_4 m _)
  · have h : (fun τ ↦ (aux_sym_9751 m τ).coeff k) = 0 := funext fun τ ↦
      coeff_eq_zero_of_natDegree_lt (by rw [poly_card_eq_lem_4]; exact hk)
    rw [h]
    exact zero_mem _

end aux_sym_3002
