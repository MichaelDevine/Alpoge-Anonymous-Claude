import Proofs.ArtinGalois.Data2ConvexMeasureNs74

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_eq_lem_6378 : IsMatrixLinearEqPred1636 := by
  intro cl matrixLinearDef_184 re computable_le_lem_16 h_step_hyp_23734 k K _ _ _ _ X s b hb L w M Q r f hw hf hQ hm
  have := MatrixLinearNs232.val_fld_5046 (k := k) K
  have : Nonempty (Fin s) := ⟨⟨0, by have := hb.two; omega⟩⟩
  have hg (j) : Q j ∈ measurableDef_6 X b L := hQ.le ⟨j, rfl⟩
  have reg (i j) := (re k K X s b hb w _ (hm i)).2.2.2 (Q j) (hg j).1 (hg j).2.1
  have lin (a : Fin r → k) (j) : (Q j).val (∑ i, a i • f i) = ∑ i, a i * val_prod_le_lem Q f i j :=
    (ConvexMeasureNs74.core_arithmetic_prop_lem_8 cl _ fun i _ => ConvexMeasureNs74.smul cl ⟨(reg i j).1, rfl⟩ (a i)).2
  have mem (a : Fin r → k) : ∑ i, a i • f i ∈ X.R w 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hm i)
  have hd : deg_ne_lem X ≤ L := by unfold ConvexMeasureNs1206 at hf; omega
  have key (β : Valuation k ℝ≥0) (h1 : β (L.factorial : k) = 1) (a) :
      mkPlacedTensor (matrix_linear_le_lem_4 β) X b w (∑ i, a i • f i) = norm_integral_eq_of_measurable_lem (matrix_linear_le_lem_4 β) (val_prod_le_lem Q f) (wt (matrix_linear_le_lem_4 β) b (fun j => (Q j).val X.x) w) a := by
    refine le_antisymm (h_step_hyp_23734 k K X s b hb β L w hw hf h1 _ (mem a) _ (Real.iSup_nonneg fun j => mul_nonneg
      (NNReal.coe_nonneg _) (pow_nonneg (Real.iInf_nonneg fun _ => NNReal.coe_nonneg _) _)) fun y hy => ?_)
      (Real.iSup_le (fun j => ?_) ?_)
    · obtain ⟨j, rfl⟩ := hQ.ge hy
      rw [lin]
      exact le_ciSup_of_le (Finite.bddAbove_range _) j le_rfl
    · rw [← lin]
      exact (computable_le_lem_16 k K X s b hb β L w hd h1 _ (mem a)).2 _ (hg j).1 (hg j).2.1
    · exact Real.iSup_nonneg fun _ => mul_nonneg (Real.iSup_nonneg fun _ => Real.rpow_nonneg
        (Real.iSup_nonneg fun _ => by positivity) _) (by positivity)
  refine ⟨fun hi => Fintype.linearIndependent_iff.mpr fun a ha => Fintype.linearIndependent_iff.mp hi a ?_,
    fun r' g => ⟨?_, ?_⟩, fun v => ⟨fun j => ?_, fun core_arithmetic_eq_lem_15176 h1 a => ?_⟩⟩
  · have h1 : (1 : Valuation k ℝ≥0) (L.factorial : k) = 1 :=
      Valuation.one_apply_of_ne_zero (Nat.cast_ne_zero.mpr L.factorial_ne_zero)
    by_contra h
    have h2 := (computable_le_lem_16 k K X s b hb 1 L w hd h1 _ (mem a)).1 h
    have h3 (j) : ∑ i, a i * val_prod_le_lem Q f i j = 0 := by simpa using congrFun ha j
    rw [key 1 h1 a] at h2
    simp [norm_integral_eq_of_measurable_lem, h3, matrix_linear_le_lem_4] at h2
  · ext i j
    exact lin _ j
  · ext i j
    simp only [val_prod_le_lem, map_sum, Derivation.map_smul]
    exact (ConvexMeasureNs74.core_arithmetic_prop_lem_8 cl _ fun l _ => ConvexMeasureNs74.smul cl ⟨(reg l j).2, rfl⟩ (g i l)).2
  · obtain ⟨l, hl⟩ := exists_eq_ciInf_of_finite (f := fun l => v ((Q j).val X.x - b l))
    exact ⟨_, pow_ne_zero w (sub_ne_zero.mpr fun h => (hg j).2.1 ⟨l, h.symm⟩), by rw [wt, ← hl, map_pow]⟩
  · obtain ⟨β, hβ⟩ := matrixLinearDef_184 k v fun n => core_arithmetic_eq_lem_15176.apply_natCast_le_one (by simp) (by simp)
    rw [hβ] at h1 ⊢
    exact key β (NNReal.coe_eq_one.mp h1) a

end Arithmetic2.Parshin.Data2
