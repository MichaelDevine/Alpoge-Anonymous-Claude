module

public import Proofs.CoreArithmetic.CoreArithmeticNs1176CardNatDeg
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1176SumMem674
public import Proofs.CombinatoricsGraph.ModularFormPolyCoeffLe
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace CoreArithmeticNs1176

private def polyDef_80 : Subalgebra ℚ (ℍ → ℂ) :=
  (Polynomial.aeval (R := ℚ) (discrDef_10 : ℍ → ℂ)).range

private theorem combinatorics_graph_eq_lem_4974 {f : ℍ → ℂ} :
    f ∈ polyDef_80 ↔ ∃ P : ℚ[X], ∀ τ, f τ = (P.map (algebraMap ℚ ℂ)).eval (discrDef_10 τ) := by
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨P, fun τ ↦ ?_⟩, fun ⟨P, hP⟩ ↦ ⟨P, funext fun τ ↦ ?_⟩⟩
  · rw [← hP, eval_map_algebraMap]
    exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) discrDef_10 P).symm
  · rw [hP, eval_map_algebraMap]
    exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) discrDef_10 P).symm

private def convexMeasureDef_348 (m : ℕ) (x : coreArithmeticDef_1772 m) : ℍ → ℂ := fun τ ↦ discrDef_10 (coreArithmeticDef_1466 x τ)

private theorem mvpoly_poly_eq_lem_1180 (m : ℕ) (p : MvPolynomial (coreArithmeticDef_1772 m) ℚ) (τ : ℍ) :
    MvPolynomial.aeval (convexMeasureDef_348 m) p τ = MvPolynomial.aeval (fun x ↦ convexMeasureDef_348 m x τ) p :=
  MvPolynomial.comp_aeval_apply (f := convexMeasureDef_348 m) (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) p

private theorem mvpoly_poly_mem_lem_216 (m r : ℕ) :
    MvPolynomial.aeval (convexMeasureDef_348 m) (MvPolynomial.psum (coreArithmeticDef_1772 m) ℚ r) ∈ polyDef_80 := by
  have h_eq_hyp_9734 : MvPolynomial.aeval (convexMeasureDef_348 m) (MvPolynomial.psum (coreArithmeticDef_1772 m) ℚ r) =
      fun τ ↦ ∑ x ∈ coreArithmeticDef_1772 m, discrDef_10 (coreArithmeticDef_1466 x τ) ^ r := by
    funext τ
    rw [mvpoly_poly_eq_lem_1180, ← Finset.sum_coe_sort (coreArithmeticDef_1772 m)]
    simp [MvPolynomial.psum, convexMeasureDef_348]
  rw [h_eq_hyp_9734]
  obtain ⟨c, hc⟩ := sum_mem_lem_2180 m r
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      ∑ x ∈ coreArithmeticDef_1772 m, discrDef_10 (coreArithmeticDef_1466 x (γ • τ)) ^ r =
        ∑ x ∈ coreArithmeticDef_1772 m, discrDef_10 (coreArithmeticDef_1466 x τ) ^ r := by
    intro γ τ
    obtain ⟨e, he⟩ := matrix_linear_eq_lem_14094 m γ
    rw [← Finset.sum_coe_sort (coreArithmeticDef_1772 m), ← Finset.sum_coe_sort (coreArithmeticDef_1772 m)]
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    obtain ⟨δ, hδ⟩ := he x
    rw [hδ, matrix_mem_lem_76]
  obtain ⟨P, -, -, hP⟩ :=
    poly_coeff_le_of_ideal_lem_2 (⊤ : Ideal ℤ) one_pos hinv (fun _ ↦ Submodule.mem_top) hc
  refine combinatorics_graph_eq_lem_4974.mpr ⟨P.map (algebraMap ℤ ℚ), fun τ ↦ (hP τ).trans ?_⟩
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap]

private theorem mvpoly_poly_mem_lem_144 (m k : ℕ) :
    MvPolynomial.aeval (convexMeasureDef_348 m) (MvPolynomial.esymm (coreArithmeticDef_1772 m) ℚ k) ∈ polyDef_80 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [polyDef_80.one_mem]
  have h := congrArg (MvPolynomial.aeval (convexMeasureDef_348 m))
    (MvPolynomial.mul_esymm_eq_sum (coreArithmeticDef_1772 m) ℚ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at h
  have hmem : (k : ℍ → ℂ) *
      MvPolynomial.aeval (convexMeasureDef_348 m) (MvPolynomial.esymm (coreArithmeticDef_1772 m) ℚ k) ∈ polyDef_80 := by
    rw [h]
    refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun a ha ↦ ?_)
    exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (ih _ (Finset.mem_filter.mp ha).2))
      (mvpoly_poly_mem_lem_216 m a.2)
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ] at hmem
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  simpa [smul_smul, inv_mul_cancel₀ hk'] using polyDef_80.smul_mem hmem (k : ℚ)⁻¹

theorem coeff_eq_lem_188 (m k : ℕ) :
    ∃ P : ℚ[X], ∀ τ,
      (prodDef_144 m τ).coeff k = (P.map (algebraMap ℚ ℂ)).eval (discrDef_10 τ) := by
  refine combinatorics_graph_eq_lem_4974 (f := fun τ ↦ (prodDef_144 m τ).coeff k) |>.mp ?_
  rcases le_or_gt k (coreArithmeticDef_1772 m).card with hk | hk
  · have h : (fun τ ↦ (prodDef_144 m τ).coeff k) = (-1) ^ ((coreArithmeticDef_1772 m).card - k) *
        MvPolynomial.aeval (convexMeasureDef_348 m)
          (MvPolynomial.esymm (coreArithmeticDef_1772 m) ℚ ((coreArithmeticDef_1772 m).card - k)) := by
      funext τ
      have mvpoly_poly_tot_deg_le_lem_206 : prodDef_144 m τ = ((Finset.univ.val.map fun x : coreArithmeticDef_1772 m ↦
          discrDef_10 (coreArithmeticDef_1466 x τ)).map fun t ↦ X - C t).prod := by
        rw [prodDef_144, ← Finset.prod_coe_sort, Finset.prod_eq_multiset_prod, Multiset.map_map]
        rfl
      have hcard : Multiset.card (Finset.univ.val.map fun x : coreArithmeticDef_1772 m ↦
          discrDef_10 (coreArithmeticDef_1466 x τ)) = (coreArithmeticDef_1772 m).card := by
        rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe]
      rw [mvpoly_poly_tot_deg_le_lem_206, Multiset.prod_X_sub_C_coeff _ (hcard ▸ hk), hcard]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
      rw [mvpoly_poly_eq_lem_1180, MvPolynomial.aeval_esymm_eq_multiset_esymm]
      rfl
    rw [h]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (mvpoly_poly_mem_lem_144 m _)
  · have h : (fun τ ↦ (prodDef_144 m τ).coeff k) = 0 := funext fun τ ↦
      coeff_eq_zero_of_natDegree_lt (by rw [card_nat_deg_eq_lem_8]; exact hk)
    rw [h]
    exact zero_mem _

end CoreArithmeticNs1176
