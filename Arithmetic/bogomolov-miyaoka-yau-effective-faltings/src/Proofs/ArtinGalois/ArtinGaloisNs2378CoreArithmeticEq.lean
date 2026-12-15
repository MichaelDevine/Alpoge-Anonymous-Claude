import Proofs.SchemesCurves.SmoothCurveCoeff
import Proofs.WittSubspace.ArtinGaloisNs2378SchemesCurves8

noncomputable section
namespace Arithmetic2.SmoothCurve.ArtinGaloisNs2378
open Module IntermediateField Polynomial
open MilnorWood.Genus (CoreArithmeticEchelonNs2)
open scoped LaurentSeries

namespace ArtinGaloisNs1482
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem core_arithmetic_eq_zero_of_coeff_lem {k : ℕ} {f : K⸨X⸩} (h : CoreArithmeticEchelonNs2 k f) : f ≠ 0 ∧ f.order = -(k : ℤ) := by
  have h1 : f.coeff (-(k : ℤ)) ≠ 0 := by rw [h.1]; exact one_ne_zero
  have h0 : f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero h1
  refine ⟨h0, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h1) (not_lt.1 fun hlt => h0 ?_)⟩
  exact HahnSeries.coeff_order_eq_zero.1 (h.2 _ hlt)

theorem mvpolyPolyAbsDef_2 (j : L →ₐ[K] K⸨X⸩) {a b : ℕ} {y z : L} (hy : CoreArithmeticEchelonNs2 a (j y)) (hz : CoreArithmeticEchelonNs2 b (j z))
    (hA : ∀ f ∈ Algebra.adjoin K {y, z}, (j f).order ≤ 0) :
    ∃ (D : ℕ) (g : Fin D × Fin (a + 1) → K), g ≠ 0 ∧ schemes_curves_prop_lem_8 y z g = 0 := by
  obtain ⟨sumDef_200, h_step_hyp_62362⟩ := core_arithmetic_eq_zero_of_coeff_lem hy
  obtain ⟨z0, coreArithmeticDef_1360⟩ := core_arithmetic_eq_zero_of_coeff_lem hz
  set D := a * b + 2 with hD
  let v : Fin D × Fin (a + 1) → Fin (a * D + a * b + 1) → K := fun i n =>
    (j (y ^ (i.1 : ℕ) * z ^ (i.2 : ℕ))).coeff (-((n : ℕ) : ℤ))
  have dep : ¬ LinearIndependent K v := fun h => by
    have := h.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_fin, finrank_fintype_fun_eq_card] at this
    nlinarith
  obtain ⟨g, hg, i0, matrix_linear_eq_zero_lem_1390⟩ := Fintype.not_linearIndependent_iff.1 dep
  refine ⟨D, g, fun h => matrix_linear_eq_zero_lem_1390 (congrFun h i0), ?_⟩
  have hc : ∀ n : ℤ, (j (schemes_curves_prop_lem_8 y z g)).coeff n = ∑ i, g i * (j (y ^ (i.1 : ℕ) * z ^ (i.2 : ℕ))).coeff n := by
    intro n
    rw [schemes_curves_prop_lem_8, map_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, j.commutes, MatrixLinearNs498.schemes_curves_eq_lem_1848, HahnSeries.coeff_smul, smul_eq_mul]
  have hmem : schemes_curves_prop_lem_8 y z g ∈ Algebra.adjoin K {y, z} := Subalgebra.sum_mem _ fun i _ =>
    mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (pow_mem (Algebra.subset_adjoin (by simp)) _)
      (pow_mem (Algebra.subset_adjoin (by simp)) _))
  have ho := hA _ hmem
  refine (map_eq_zero_iff j j.toRingHom.injective).1 (HahnSeries.coeff_order_eq_zero.1 ?_)
  generalize (j (schemes_curves_prop_lem_8 y z g)).order = n at ho ⊢
  rw [hc]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
  by_cases hm : m < a * D + a * b + 1
  · have := congrFun hg ⟨m, hm⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] using this
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [HahnSeries.coeff_eq_zero_of_lt_order, mul_zero]
    rw [map_mul, map_pow, map_pow, HahnSeries.order_mul (pow_ne_zero _ sumDef_200) (pow_ne_zero _ z0),
      HahnSeries.order_pow, HahnSeries.order_pow, h_step_hyp_62362, coreArithmeticDef_1360]
    have h1 : (i.1 : ℕ) * a ≤ D * a := Nat.mul_le_mul_right _ i.1.2.le
    have h2 : (i.2 : ℕ) * b ≤ a * b := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 i.2.2)
    have h3 : (i.1 : ℕ) * a + (i.2 : ℕ) * b < m := by rw [mul_comm D] at h1; omega
    have h4 : (((i.1 : ℕ) * a + (i.2 : ℕ) * b : ℕ) : ℤ) < m := by exact_mod_cast h3
    push_cast at h4
    simp only [nsmul_eq_mul]
    linarith

theorem inj_exists_of_matrix_lem (j : L →ₐ[K] K⸨X⸩) {a b : ℕ} {y z : L} (ha : 0 < a) (hy : CoreArithmeticEchelonNs2 a (j y)) (hz : CoreArithmeticEchelonNs2 b (j z))
    (hA : ∀ f ∈ Algebra.adjoin K {y, z}, (j f).order ≤ 0) (htop : K⟮y, z⟯ = ⊤) : LinIndepSumStruct K y a := by
  obtain ⟨sumDef_200, h_step_hyp_62362⟩ := core_arithmetic_eq_zero_of_coeff_lem hy
  have tr : Transcendental K y := fun h => by
    have h1 := hA y⁻¹ (h.isIntegral.inv_mem (Algebra.subset_adjoin (by simp)))
    have h2 := HahnSeries.order_mul sumDef_200 (inv_ne_zero sumDef_200)
    rw [mul_inv_cancel₀ sumDef_200, HahnSeries.order_one, h_step_hyp_62362] at h2
    rw [map_inv₀] at h1
    omega
  obtain ⟨D, g, hg0, hg⟩ := mvpolyPolyAbsDef_2 j hy hz hA
  let y' : K⟮y⟯ := AdjoinSimple.gen K y
  let p : Fin (a + 1) → K[X] := fun e => ∑ i : Fin D, monomial i (g (i, e))
  let Q : K⟮y⟯[X] := ∑ e : Fin (a + 1), monomial e (aeval y' (p e))
  have matrix_linear_eq_lem_12664 : ∀ e : Fin (a + 1), Q.coeff e = aeval y' (p e) := fun e => by
    simp only [Q, finsetSum_coeff, coeff_monomial, Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hpc : ∀ (e) (i : Fin D), (p e).coeff i = g (i, e) := fun e i => by
    simp only [p, finsetSum_coeff, coeff_monomial, Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h_ne_zero_hyp_604 : Q ≠ 0 := fun h => hg0 <| funext fun i => by
    have h1 := matrix_linear_eq_lem_12664 i.2
    rw [h, coeff_zero] at h1
    have h2 : aeval y (p i.2) = 0 := by
      rw [← AdjoinSimple.coe_aeval_gen_apply, ← h1]; rfl
    have h3 : p i.2 = 0 := by
      by_contra h4
      exact tr ⟨_, h4, h2⟩
    have h5 := hpc i.2 i.1
    rw [h3, coeff_zero] at h5
    exact h5.symm
  have hQz : aeval z Q = 0 := by
    rw [← hg, schemes_curves_prop_lem_8, Fintype.sum_prod_type_right, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [aeval_monomial]
    change ((aeval y' (p e) : K⟮y⟯) : L) * _ = _
    rw [AdjoinSimple.coe_aeval_gen_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_monomial, mul_assoc]
  have h_step_hyp_19510 : Q.natDegree ≤ a := natDegree_sum_le_of_forall_le _ _ fun e _ =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 e.2)
  have hint : IsIntegral K⟮y⟯ z := IsAlgebraic.isIntegral ⟨Q, h_ne_zero_hyp_604, hQz⟩
  have h_mem_hyp_2526 : K⟮y⟯⟮z⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := K), adjoin_simple_adjoin_simple, htop]
  have h1 := adjoin.finiteDimensional hint
  have h2 := adjoin.finrank hint
  rw [h_mem_hyp_2526] at h1 h2
  refine ⟨tr, Module.Finite.equiv (topEquiv (F := K⟮y⟯) (E := L)).toLinearEquiv, ?_⟩
  rw [← finrank_top', h2]
  exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ h_ne_zero_hyp_604 hQz)).trans h_step_hyp_19510

end ArtinGaloisNs1482

theorem ArtinGaloisNs1482 : WittSubspaceStruct338 := by
  intro K L _ _ _ j k y z hk hy hz hA htop
  exact ⟨ArtinGaloisNs1482.inj_exists_of_matrix_lem j hk hy hz hA htop, ArtinGaloisNs1482.inj_exists_of_matrix_lem j k.succ_pos hz hy
    (by rwa [Set.pair_comm]) (by rwa [Set.pair_comm])⟩

end Arithmetic2.SmoothCurve.ArtinGaloisNs2378
