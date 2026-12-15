import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem matrix_linear_eq_lem_5028 : IsMatrixLinearEqPred1202 := by
  intro hS hE hX hB hPa hC hL hK hR h_step_hyp_58844 L _ S G e ζ lam D
  obtain ⟨hd, -, -, h_norm_le_hyp_172, h_step_hyp_22738, -, -⟩ := hS L S
  obtain ⟨h_eq_hyp_8642, h_step_hyp_12462, -, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, -⟩ := hK L S G e ζ lam D
  obtain ⟨r1, -, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, val_fld_864⟩ := hR L S G e ζ lam D
  obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := h_step_hyp_58844 L S D.val_fld_652
  have nn : ∀ {V : Type} [AddCommGroup V] [Module L V] (T : End L V) (W : Submodule L V), 0 ≤ submoduleSumSubmoduleDef e ζ T W :=
    fun T W => by unfold submoduleSumSubmoduleDef; positivity
  obtain ⟨x1, -, core_arithmetic_le_lem_5916⟩ := hX L _ _ e ζ G.T (LinearMap.funLeft L L G.π.symm) _ f r1 fun q hq => by
    funext β
    obtain ⟨β, rfl⟩ := G.π.surjective β
    rw [LinearMap.funLeft_apply, Equiv.symm_apply_apply, f1 _ (r1.map q hq), f1 q hq]
    by_cases h : β ∈ S.coreArithmeticDef_324
    · rw [if_pos h, if_pos ((linear_recurrence_eq_lem_500 β).2.2 h), val_fld_864 q hq β (mem_filter.1 h).1]
    · rw [if_neg h, if_neg fun h' => h ((linear_recurrence_eq_lem_500 β).2.1 h')]
  rw [f2] at x1
  rw [f2, linear_recurrence_eq_lem_228] at core_arithmetic_le_lem_5916
  have hA : G.A e ζ =
      submoduleSumSubmoduleDef e ζ G.T (⨆ i, poly_tot_deg_mem_of_mvpoly_lem S i) + submoduleSumSubmoduleDef e ζ (LinearMap.funLeft L L G.π.symm) (absDef_100 L S.coreArithmeticDef_324 S.log_eventually_lem_8) := by
    simp only [MatrixLinearNs34.A, submoduleSumSubmoduleDef, core_arithmetic_le_lem_5916, Nat.cast_add, add_mul, sum_add_distrib]
  have hM : polynomial_rings_eq_lem_5700 e ζ G.T (S.CoreArithmeticStepNs2 2 0) =
      polynomial_rings_eq_lem_5700 e ζ G.T (⨆ i, poly_tot_deg_mem_of_mvpoly_lem S i) + polynomial_rings_eq_lem_5700 e ζ (LinearMap.funLeft L L G.π.symm) (absDef_100 L S.coreArithmeticDef_324 S.log_eventually_lem_8) := by
    simp only [polynomial_rings_eq_lem_5700, core_arithmetic_le_lem_5916, Nat.cast_add, sum_add_distrib]
  obtain ⟨p1, p2⟩ := hPa L _ e ζ S.coreArithmeticDef_324 S.log_eventually_lem_8 G.π D.pos D.prim h_step_hyp_12462 fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (h_step_hyp_22738 D.val_fld_652 β hn).2 hβ
    ⟨(linear_recurrence_eq_lem_500 β).2.2 hβ, h.2, (h_norm_le_hyp_172 β hn h.1).2.1, (h_norm_le_hyp_172 β hn h.1).2.2.1, linear_recurrence_eq_lem_320 β hβ⟩
  have ind : iSupIndep (poly_tot_deg_mem_of_mvpoly_lem S) := fun i => by
    refine Submodule.disjoint_def.2 ?_
    rintro _ ⟨y, -, rfl⟩ h
    have : (⨆ j, ⨆ (_ : j ≠ i), poly_tot_deg_mem_of_mvpoly_lem S j) ≤ LinearMap.ker (LinearMap.proj i) := iSup₂_le fun j hj => by
      rintro _ ⟨z, -, rfl⟩
      simp [Pi.single_eq_of_ne hj.symm]
    have h0 : y = 0 := by simpa using this h
    rw [h0, map_zero]
  obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := hB L _ _ e ζ G.T (poly_tot_deg_mem_of_mvpoly_lem S) G.σ x1 h_eq_hyp_8642 ind matrix_linear_le_lem_238
  have hB0 : 0 ≤ 4 * B := le_trans (sum_nonneg fun i _ => Nat.cast_nonneg _) polynomial_rings_eq_lem_3516
  have tr : ∀ i φ, G.ArtinGaloisNs1958 1 i φ → 0 < S.d i →
      submoduleSumSubmoduleDef e ζ G.T (poly_tot_deg_mem_of_mvpoly_lem S i) = submoduleSumSubmoduleDef e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.matrixLinearDef_696 i)) ∧
      polynomial_rings_eq_lem_5700 e ζ G.T (poly_tot_deg_mem_of_mvpoly_lem S i) = polynomial_rings_eq_lem_5700 e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.matrixLinearDef_696 i)) := fun i φ h hi => by
    have := (hX L _ _ e ζ _ G.T _ (LinearMap.single L S.K i) (hC L _ _ _ φ e ζ _ _ ((linear_recurrence_eq_lem_372 1 i φ h).2.2 hi)).1
      fun v _ => (matrix_linear_le_lem_1950 i φ h v).symm).2.2
    simp only [LinearMap.ker_single, inf_bot_eq, show ∀ j, sumDef_10 ζ (pull (S.X i) φ) ⊥ j = 0 by simp [sumDef_10],
      zero_add] at this
    simp only [submoduleSumSubmoduleDef, polynomial_rings_eq_lem_5700, this, poly_tot_deg_mem_of_mvpoly_lem, and_self]
  have witt_subspace_le_of_fin_place_ideal_lem_2 : ∀ i, G.σ i = i → submoduleSumSubmoduleDef e ζ G.T (poly_tot_deg_mem_of_mvpoly_lem S i) ≤ G.A e ζ := fun i hi => by
    have := single_le_sum (s := univ.filter fun i => G.σ i = i) (fun i _ => nn G.T (poly_tot_deg_mem_of_mvpoly_lem S i))
      (mem_filter.2 ⟨mem_univ i, hi⟩)
    have := nn (LinearMap.funLeft L L G.π.symm) (absDef_100 L S.coreArithmeticDef_324 S.log_eventually_lem_8)
    linarith
  have s0 : 0 ≤ ∑ i with G.σ i = i, submoduleSumSubmoduleDef e ζ G.T (poly_tot_deg_mem_of_mvpoly_lem S i) := sum_nonneg fun i _ => nn _ _
  have polynomial_rings_not_lem_24 := nn (LinearMap.funLeft L L G.π.symm) (absDef_100 L S.coreArithmeticDef_324 S.log_eventually_lem_8)
  refine ⟨?_, fun i φ h hi => (tr i φ h hi).1 ▸ witt_subspace_le_of_fin_place_ideal_lem_2 i h.1, fun i h hi => ?_, ?_⟩
  · have : ∑ i with G.σ i = i, polynomial_rings_eq_lem_5700 e ζ G.T (poly_tot_deg_mem_of_mvpoly_lem S i) ≤ 2000 * ∑ i with G.σ i = i, submoduleSumSubmoduleDef e ζ G.T (poly_tot_deg_mem_of_mvpoly_lem S i) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rcases (D.val_fld_652.1 i).1.eq_or_lt with h | h
      · rw [linear_recurrence_eq_lem_836 i h.symm]
        simp [polynomial_rings_eq_lem_5700, submoduleSumSubmoduleDef, show ∀ j, sumDef_10 ζ G.T ⊥ j = 0 by simp [sumDef_10]]
      · obtain ⟨φ, hφ⟩ := linear_recurrence_eq_lem_844 1 i (mem_filter.1 hi).2
        rw [(tr i φ hφ h).1, (tr i φ hφ h).2]
        exact (hL L _ _ _ φ e ζ _ _ ((linear_recurrence_eq_lem_372 1 i φ hφ).2.2 h)).1
    linarith
  · have h0 : 0 < S.d i := by omega
    by_cases hσ : G.σ i = i
    · obtain ⟨φ, hφ⟩ := linear_recurrence_eq_lem_844 1 i hσ
      refine le_trans ?_ (witt_subspace_le_of_fin_place_ideal_lem_2 i hσ)
      rw [(tr i φ hφ h0).1]
      exact (hL L _ _ _ φ e ζ _ _ ((linear_recurrence_eq_lem_372 1 i φ hφ).2.2 h0)).2 (fun h' => h (by rwa [h'] at hφ)) (by omega)
    · obtain ⟨φ, hφ⟩ := linear_recurrence_eq_lem_844 0 i rfl
      have c2 := (hC L _ _ _ φ e ζ _ _ ((linear_recurrence_eq_lem_372 0 i φ hφ).2.2 h0)).2.1
      have matrix_linear_eq_lem_12938 : finrank L (poly_tot_deg_mem_of_mvpoly_lem S i) = finrank L ((S.X i).R 2 (S.matrixLinearDef_696 i)) :=
        (Submodule.equivMapOfInjective _ (Pi.single_injective i) _).finrank_eq.symm
      have combinatoricsGraphDef_634 : (8 : ℝ) ≤ finrank L (poly_tot_deg_mem_of_mvpoly_lem S i) := by exact_mod_cast (by omega : 8 ≤ finrank L (poly_tot_deg_mem_of_mvpoly_lem S i))
      have := single_le_sum (s := univ.filter fun i => G.σ i ≠ i) (f := fun i => (finrank L (poly_tot_deg_mem_of_mvpoly_lem S i) : ℝ))
        (fun i _ => Nat.cast_nonneg _) (mem_filter.2 ⟨mem_univ i, hσ⟩)
      linarith
  · have : (G.IsSumEqZeroPred6.card : ℝ) ≤ 8 * submoduleSumSubmoduleDef e ζ (LinearMap.funLeft L L G.π.symm) (absDef_100 L S.coreArithmeticDef_324 S.log_eventually_lem_8) := by
      unfold MatrixLinearNs34.IsSumEqZeroPred6
      convert p2
    linarith

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
