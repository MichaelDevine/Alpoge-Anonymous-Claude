module

public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.CoreArithmetic.BaseLogIff2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.ConvexMeasureNs440

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical in
def IsLogLePred60 (η : ℝ) (i₀ val_fld_1420 : ℕ) : Finset ℕ :=
  (Finset.range (i₀ + val_fld_1420)).filter fun i => IsExpLePred24 η ((i : ℤ) - i₀)

theorem core_arithmetic_eq_of_log_lem_4 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) {m : ℕ} (hm : 1 ≤ m) (i₀ val_fld_1420 : ℕ)
    (h_ne_hyp_194 : val_fld_1420 = ⌈Real.log 2 / η⌉₊) (i : ℕ) :
    (coreArithmeticDef_2620 η m i).convex_measure_eq_lem_2594 h η = Full.IsSumLtPred8 (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420) (IsLogLePred60 η i₀ val_fld_1420) m i := by
  rw [core_arithmetic_eq_lem_7978 hh hη val_fld_128 i₀ val_fld_1420]
  congr 1
  funext j k
  by_cases hb : IsExpLePred24 η k
  · have core_arithmetic_exists_lem_758 : 0 ≤ k := by
      by_contra hneg
      have hk : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hneg))
      have h_eq_hyp_3694 : (k : ℝ) * η ≤ 0 := by nlinarith
      have := Real.exp_le_one_iff.mpr h_eq_hyp_3694
      linarith [hb.1]
    have schemes_curves_mem_lem_272 : k < val_fld_1420 := by
      have hl := Real.log_le_log (Real.exp_pos _) hb.2
      rw [Real.log_exp] at hl
      have h2 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
      have h3 : (k : ℝ) + 1 < Real.log 2 / η := by
        rw [lt_div_iff₀ hη]; linarith
      have h4 : Real.log 2 / η ≤ (val_fld_1420 : ℝ) := by
        rw [h_ne_hyp_194]; exact Nat.le_ceil _
      have h5 : ((k + 1 : ℤ) : ℝ) < ((val_fld_1420 : ℤ) : ℝ) := by push_cast; linarith
      have core_arithmetic_eq_lem_23628 : k + 1 < (val_fld_1420 : ℤ) := by exact_mod_cast h5
      omega
    have hU : (k + (i₀ : ℤ)).toNat ∈ IsLogLePred60 η i₀ val_fld_1420 := by
      simp only [IsLogLePred60, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have e : (((k + (i₀ : ℤ)).toNat : ℕ) : ℤ) - i₀ = k := by omega
      rw [e]; exact hb
    unfold coreArithmeticDef_2620 IsCoreArithmeticLePred48
    rw [if_pos hb, if_pos ⟨by omega, by omega, hU⟩]
    exact (core_arithmetic_eq_lem_11972 hm i j k).symm
  · unfold coreArithmeticDef_2620 IsCoreArithmeticLePred48
    rw [if_neg hb, if_neg]
    rintro ⟨h0, -, hU⟩
    simp only [IsLogLePred60, Finset.mem_filter, Finset.mem_range] at hU
    apply hb
    have e : (((k + (i₀ : ℤ)).toNat : ℕ) : ℤ) - i₀ = k := by omega
    have h3 := hU.2
    rw [e] at h3
    exact h3

end ArtinDedekindLSeries.Base.ConvexMeasureNs440
