import Mathlib
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.ConvexMeasureNs86Deriv2
import Proofs.TorusFourier.ConvexMeasureNs86SumIntegralCont
import Proofs.ConvexMeasure.ConvexMeasureNs86NormLeInj
import Proofs.ConvexMeasure.ConvexMeasureNs86SumEqIntegrable
import Proofs.WittSubspace.ConvexMeasureNs86IdealSumEq
import Proofs.WittSubspace.ConvexMeasureNs86WittSubspaceEq

namespace Deduction.ZetaLSeriesNs44.ConvexMeasureNs86

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem integrable_prop_of_cont_exp_lem (g : mixedSpace K → ℂ) (hg : Continuous g) (C c : ℝ)
    (hc : 0 < c) (hgd : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) : Integrable g := by
  have h : Integrable (fun z : mixedSpace K ↦ Real.exp (-c * ‖z‖ ^ 2)) := by
    refine (integrable_fun_norm_addHaar (volume : Measure (mixedSpace K))
      (f := fun y : ℝ ↦ Real.exp (-c * y ^ 2))).2 ?_
    have := integrableOn_rpow_mul_exp_neg_mul_sq hc
      (s := ((Module.finrank ℝ (mixedSpace K) - 1 : ℕ) : ℝ))
      (by have := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (mixedSpace K) - 1); linarith)
    refine this.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp [Real.rpow_natCast]
  exact (h.const_mul C).mono' hg.aestronglyMeasurable (ae_of_all _ hgd)

private theorem convex_measure_eq_zero_lem_360 (x y : mixedSpace K) : derivDef_2 K x y = derivDef_2 K y x := by
  unfold derivDef_2
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm (x.2 _)]

private theorem inj_sum_eq_zero_lem (y : mixedSpace K) : derivDef_2 K 0 y = 0 := by
  simp [derivDef_2]

private theorem sum_prop_of_inj_lem {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K) :
    Function.Injective fun k : ι → ℤ ↦ ∑ j, (k j : ℚ) • v j := by
  intro k k' h
  have h' : v.equivFun.symm (fun j ↦ (k j : ℚ)) = v.equivFun.symm (fun j ↦ (k' j : ℚ)) := by
    simpa [Module.Basis.equivFun_symm_apply] using h
  funext j
  exact_mod_cast congrFun (v.equivFun.symm.injective h') j

private noncomputable def sumDef_422 {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, x = ∑ j, (k j : ℚ) • v j) : (ι → ℤ) ≃ S :=
  Equiv.ofBijective (fun k ↦ ⟨∑ j, (k j : ℚ) • v j, (hS _).2 ⟨k, rfl⟩⟩)
    ⟨fun k k' h ↦ sum_prop_of_inj_lem v (congrArg Subtype.val h),
     fun x ↦ by obtain ⟨k, hk⟩ := (hS x).1 x.2; exact ⟨k, Subtype.ext hk.symm⟩⟩

private theorem sum_eq_lem_2104 {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, x = ∑ j, (k j : ℚ) • v j) (k : ι → ℤ) :
    ((sumDef_422 v S hS k : S) : K) = ∑ j, (k j : ℚ) • v j := rfl

private theorem ideal_sum_eq_lem_8 (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (x : K) :
    x ∈ (M : Set K) ↔ ∃ k : Module.Free.ChooseBasisIndex ℤ (Units.mk0 M hM) → ℤ,
      x = ∑ j, (k j : ℚ) • basisOfFractionalIdeal K (Units.mk0 M hM) j := by
  rw [← show x ∈ ((Units.mk0 M hM : FractionalIdeal (𝓞 K)⁰ K) : Set K) ↔ x ∈ (M : Set K) from
    Iff.rfl, ← mem_span_basisOfFractionalIdeal, Submodule.mem_span_range_iff_exists_fun]
  simp_rw [← Int.cast_smul_eq_zsmul ℚ]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

private theorem sum_eq_lem_2528 {ι : Type*} [Fintype ι] (v : ι → K) (k : ι → ℤ) :
    mixedEmbedding K (∑ j, (k j : ℚ) • v j) = ∑ j, (k j : ℝ) • mixedEmbedding K (v j) := by
  simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul]

private theorem sum_eq_lem_684 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι ℚ K) (i : ι) (k : ι → ℤ) :
    Algebra.trace ℚ K (v i * ∑ j, (k j : ℚ) • v.traceDual j) = k i := by
  simp [Finset.mul_sum, mul_smul_comm, map_sum, Module.Basis.trace_mul_traceDual]

private noncomputable def convexMeasureDef_514 {ι : Type*} [Fintype ι] (w : ι → mixedSpace K) :
    (ι → ℝ) →ₗ[ℝ] mixedSpace K where
  toFun t := ∑ j, t j • w j
  map_add' s t := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a t := by simp [Finset.smul_sum, smul_smul]

private theorem sum_eq_lem_386 {ι : Type*} [Fintype ι] (w : ι → mixedSpace K) (t : ι → ℝ) :
    convexMeasureDef_514 w t = ∑ j, t j • w j := rfl

theorem convex_measure_eq_of_ideal_cont_lem (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0)
    (g : mixedSpace K → ℂ) (hg : Continuous g) (C c : ℝ) (hc : 0 < c)
    (hgd : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2))
    (h_norm_eq_hyp_2 : ∀ z, ‖integralDef K g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) (r : K) :
    (Summable fun m : (M : Set K) ↦ g (mixedEmbedding K (r + m))) ∧
    (Summable fun b : Deduction.ZetaLSeriesNs44.matrix_linear_eq_lem_88 (M : Set K) ↦ integralDef K g (mixedEmbedding K b)) ∧
    ∑' m : (M : Set K), g (mixedEmbedding K (r + m)) =
      ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)⁻¹ *
        ∑' b : Deduction.ZetaLSeriesNs44.matrix_linear_eq_lem_88 (M : Set K), integralDef K g (mixedEmbedding K b) *
          exp (((2 * Real.pi * ((Algebra.trace ℚ K (r * b) : ℚ) : ℝ) : ℝ) : ℂ) * I) := by
  set J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 M hM with matrix_eq_zero_lem_168
  set wittSumDef_2 := basisOfFractionalIdeal K J with h_step_hyp_50392
  set e := fractionalIdealLatticeBasis K J with he
  set cd := wittSumDef_2.traceDual with hcd
  have matrix_linear_eq_zero_lem_1192 : ∀ i, e i = mixedEmbedding K (wittSumDef_2 i) := fun i ↦ fractionalIdealLatticeBasis_apply K J i
  set core_arithmetic_le_lem_2538 := sumDef_422 wittSumDef_2 (M : Set K) (ideal_sum_eq_lem_8 M hM) with h_step_hyp_21428
  set polynomial_rings_eq_lem_1208 := sumDef_422 cd (Deduction.ZetaLSeriesNs44.matrix_linear_eq_lem_88 (M : Set K)) (ideal_sum_eq_lem_4 M hM)
    with h_step_hyp_26280
  set β : (Module.Free.ChooseBasisIndex ℤ J → ℤ) → mixedSpace K :=
    fun k ↦ mixedEmbedding K (∑ j, (k j : ℚ) • cd j) with h_step_hyp_31898
  set ψ := convexMeasureDef_514 (fun j ↦ mixedEmbedding K (cd j)) with h_step_hyp_45494
  have h_step_hyp_59594 : ∀ k, ψ (fun i ↦ (k i : ℝ)) = β k := by
    intro k
    simp only [h_step_hyp_45494, sum_eq_lem_386, h_step_hyp_31898, sum_eq_lem_2528]
  have h_norm_mem_hyp_6 : ∀ t i, derivDef_2 K (ψ t) (e i) = t i := by
    intro t i
    have h := sum_eq_lem_422 (K := K) 0 (e i) t (fun j ↦ mixedEmbedding K (cd j))
    rw [zero_add, inj_sum_eq_zero_lem, zero_add] at h
    rw [h_step_hyp_45494, sum_eq_lem_386, h]
    simp only [matrix_linear_eq_zero_lem_1192, witt_subspace_eq_lem_840, hcd, Module.Basis.trace_traceDual_mul]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  have h_inj_hyp_228 : Function.Injective ψ := by
    intro t t' h
    funext i
    rw [← h_norm_mem_hyp_6 t i, ← h_norm_mem_hyp_6 t' i, h]
  have h_le_hyp_5088 : ∀ k i, derivDef_2 K (e i) (β k) = k i := by
    intro k i
    rw [matrix_linear_eq_zero_lem_1192, h_step_hyp_31898, witt_subspace_eq_lem_840, hcd, sum_eq_lem_684]
    simp
  have hgi : Integrable g := integrable_prop_of_cont_exp_lem g hg C c hc hgd
  set F : (Module.Free.ChooseBasisIndex ℤ J → ℝ) → ℂ :=
    fun t ↦ g (mixedEmbedding K r + ∑ i, t i • e i) with h_step_hyp_33128
  have hFc : Continuous F :=
    hg.comp (continuous_const.add (continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).smul continuous_const))
  obtain ⟨C', hC'⟩ := norm_abs_le_of_exp_inj_lem e.equivFun.symm.toLinearMap
    e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
  have h_step_hyp_51402 : ∀ t, ‖F t‖ ≤ C' * ∏ i, ((1 + |t i|) ^ 2)⁻¹ := by
    intro t
    simpa [h_step_hyp_33128, Module.Basis.equivFun_symm_apply] using hC' t
  have hsF : Summable fun k : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦ ‖F (fun i ↦ (k i : ℝ))‖ := by
    have := norm_prop_of_exp_inj_lem e.equivFun.symm.toLinearMap
      e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
    simpa [h_step_hyp_33128, Module.Basis.equivFun_symm_apply] using this
  have h_supp_hyp_2 : Summable fun k : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦ ‖integralDef K g (β k)‖ := by
    have := norm_prop_of_exp_inj_lem ψ h_inj_hyp_228 C c hc 0 (integralDef K g) h_norm_eq_hyp_2
    simp only [zero_add, h_step_hyp_59594] at this
    exact this
  set convex_measure_eq_lem_7024 : ℝ := (volume (ZSpan.fundamentalDomain e)).toReal with h_step_hyp_50998
  have hint : ∀ n : Module.Free.ChooseBasisIndex ℤ J → ℤ,
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) =
        (convex_measure_eq_lem_7024 : ℂ)⁻¹ * exp (((2 * Real.pi * derivDef_2 K (mixedEmbedding K r) (β n) : ℝ) : ℂ) * I) *
          integralDef K g (β n) := by
    intro n
    exact sum_eq_of_integrable_integral_lem e g hgi (mixedEmbedding K r) (β n) n (h_le_hyp_5088 n)
  have hs : Summable fun n : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) := by
    simp_rw [hint]
    refine Summable.of_norm_bounded (h_supp_hyp_2.mul_left ‖(convex_measure_eq_lem_7024 : ℂ)⁻¹‖) fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hP := sum_integral_prop_of_cont_norm_lem F hFc C' h_step_hyp_51402 hs 0
  simp only [zero_add, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one] at hP
  have h_irred_hyp_62 : ∀ k, g (mixedEmbedding K (r + (core_arithmetic_le_lem_2538 k : K))) = F (fun i ↦ (k i : ℝ)) := by
    intro k
    rw [h_step_hyp_21428, sum_eq_lem_2104, map_add, sum_eq_lem_2528, h_step_hyp_33128]
    simp only [matrix_linear_eq_zero_lem_1192]
  have hvol : convex_measure_eq_lem_7024 = ZLattice.covolume (mixedEmbedding.idealLattice K J) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K J),
      measureReal_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [← core_arithmetic_le_lem_2538.summable_iff]
    refine Summable.of_norm ?_
    simpa only [Function.comp_apply, h_irred_hyp_62] using hsF
  · rw [← polynomial_rings_eq_lem_1208.summable_iff]
    refine Summable.of_norm ?_
    simpa only [Function.comp_apply, h_step_hyp_26280, sum_eq_lem_2104, h_step_hyp_31898] using h_supp_hyp_2
  · rw [← core_arithmetic_le_lem_2538.tsum_eq, ← polynomial_rings_eq_lem_1208.tsum_eq]
    simp only [h_irred_hyp_62]
    rw [hP, ← hvol, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hint]
    simp only [h_step_hyp_31898, witt_subspace_eq_lem_840]
    rw [mul_assoc, mul_comm (cexp _)]
    rfl

end Deduction.ZetaLSeriesNs44.ConvexMeasureNs86
