import Mathlib
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.Measure.MeasureIntegralNumberField15
import Proofs.Measure.MeasureIntegralComplex26
import Proofs.Measure.MeasureLinearMapComplexLe
import Proofs.Measure.MeasureIntegrableIntegral73
import Proofs.Measure.MeasureNumberFieldPlaceIff
import Proofs.Measure.MeasureNumberFieldPlaceEq8

namespace AuxNs288.aux_sym_9369.aux_sym_318

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem integrable_of_complex_continuous_lem_2 (g : mixedSpace K → ℂ) (hg : Continuous g) (C c : ℝ)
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

private theorem aux_eq_lem_5136 (x y : mixedSpace K) : aux_sym_71 K x y = aux_sym_71 K y x := by
  unfold aux_sym_71
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm (x.2 _)]

private theorem aux_eq_zero_lem_110 (y : mixedSpace K) : aux_sym_71 K 0 y = 0 := by
  simp [aux_sym_71]

private theorem aux_sym_819 {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K) :
    Function.Injective fun k : ι → ℤ ↦ ∑ j, (k j : ℚ) • v j := by
  intro k k' h
  have h' : v.equivFun.symm (fun j ↦ (k j : ℚ)) = v.equivFun.symm (fun j ↦ (k' j : ℚ)) := by
    simpa [Module.Basis.equivFun_symm_apply] using h
  funext j
  exact_mod_cast congrFun (v.equivFun.symm.injective h') j

private noncomputable def sumDef_160 {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, x = ∑ j, (k j : ℚ) • v j) : (ι → ℤ) ≃ S :=
  Equiv.ofBijective (fun k ↦ ⟨∑ j, (k j : ℚ) • v j, (hS _).2 ⟨k, rfl⟩⟩)
    ⟨fun k k' h ↦ aux_sym_819 v (congrArg Subtype.val h),
     fun x ↦ by obtain ⟨k, hk⟩ := (hS x).1 x.2; exact ⟨k, Subtype.ext hk.symm⟩⟩

private theorem sum_eq_lem_742 {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, x = ∑ j, (k j : ℚ) • v j) (k : ι → ℤ) :
    ((sumDef_160 v S hS k : S) : K) = ∑ j, (k j : ℚ) • v j := rfl

private theorem sum_iff_lem_20 (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (x : K) :
    x ∈ (M : Set K) ↔ ∃ k : Module.Free.ChooseBasisIndex ℤ (Units.mk0 M hM) → ℤ,
      x = ∑ j, (k j : ℚ) • basisOfFractionalIdeal K (Units.mk0 M hM) j := by
  rw [← show x ∈ ((Units.mk0 M hM : FractionalIdeal (𝓞 K)⁰ K) : Set K) ↔ x ∈ (M : Set K) from
    Iff.rfl, ← mem_span_basisOfFractionalIdeal, Submodule.mem_span_range_iff_exists_fun]
  simp_rw [← Int.cast_smul_eq_zsmul ℚ]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

private theorem sum_eq_lem_899 {ι : Type*} [Fintype ι] (v : ι → K) (k : ι → ℤ) :
    mixedEmbedding K (∑ j, (k j : ℚ) • v j) = ∑ j, (k j : ℝ) • mixedEmbedding K (v j) := by
  simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul]

private theorem trace_sum_eq_lem_5 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι ℚ K) (i : ι) (k : ι → ℤ) :
    Algebra.trace ℚ K (v i * ∑ j, (k j : ℚ) • v.traceDual j) = k i := by
  simp [Finset.mul_sum, mul_smul_comm, map_sum, Module.Basis.trace_mul_traceDual]

private noncomputable def linearMapFinsetSumDef_6 {ι : Type*} [Fintype ι] (w : ι → mixedSpace K) :
    (ι → ℝ) →ₗ[ℝ] mixedSpace K where
  toFun t := ∑ j, t j • w j
  map_add' s t := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a t := by simp [Finset.smul_sum, smul_smul]

private theorem sum_eq_lem_114 {ι : Type*} [Fintype ι] (w : ι → mixedSpace K) (t : ι → ℝ) :
    linearMapFinsetSumDef_6 w t = ∑ j, t j • w j := rfl

theorem trace_complex_of_continuous_lem (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0)
    (g : mixedSpace K → ℂ) (hg : Continuous g) (C c : ℝ) (hc : 0 < c)
    (hgd : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2))
    (h_step_6755 : ∀ z, ‖integralComplexExpDef K g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) (r : K) :
    (Summable fun m : (M : Set K) ↦ g (mixedEmbedding K (r + m))) ∧
    (Summable fun b : AuxNs288.aux_sym_9369.aux_decl_175 (M : Set K) ↦ integralComplexExpDef K g (mixedEmbedding K b)) ∧
    ∑' m : (M : Set K), g (mixedEmbedding K (r + m)) =
      ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)⁻¹ *
        ∑' b : AuxNs288.aux_sym_9369.aux_decl_175 (M : Set K), integralComplexExpDef K g (mixedEmbedding K b) *
          exp (((2 * Real.pi * ((Algebra.trace ℚ K (r * b) : ℚ) : ℝ) : ℝ) : ℂ) * I) := by
  set J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 M hM with aux_sym_5952
  set aux_sym_9925 := basisOfFractionalIdeal K J with h_step_44602
  set e := fractionalIdealLatticeBasis K J with he
  set cd := aux_sym_9925.traceDual with hcd
  have aux_sym_7719 : ∀ i, e i = mixedEmbedding K (aux_sym_9925 i) := fun i ↦ fractionalIdealLatticeBasis_apply K J i
  set aux_eq_lem_6057 := sumDef_160 aux_sym_9925 (M : Set K) (sum_iff_lem_20 M hM) with h_step_18952
  set aux_eq_lem_3000 := sumDef_160 cd (AuxNs288.aux_sym_9369.aux_decl_175 (M : Set K)) (sum_iff_lem_16 M hM)
    with h_step_23224
  set β : (Module.Free.ChooseBasisIndex ℤ J → ℤ) → mixedSpace K :=
    fun k ↦ mixedEmbedding K (∑ j, (k j : ℚ) • cd j) with h_step_28129
  set ψ := linearMapFinsetSumDef_6 (fun j ↦ mixedEmbedding K (cd j)) with h_step_40154
  have h_step_52740 : ∀ k, ψ (fun i ↦ (k i : ℝ)) = β k := by
    intro k
    simp only [h_step_40154, sum_eq_lem_114, h_step_28129, sum_eq_lem_899]
  have h_step_17533 : ∀ t i, aux_sym_71 K (ψ t) (e i) = t i := by
    intro t i
    have h := sum_eq_lem_133 (K := K) 0 (e i) t (fun j ↦ mixedEmbedding K (cd j))
    rw [zero_add, aux_eq_zero_lem_110, zero_add] at h
    rw [h_step_40154, sum_eq_lem_114, h]
    simp only [aux_sym_7719, trace_eq_lem_19, hcd, Module.Basis.trace_traceDual_mul]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  have h_step_38371 : Function.Injective ψ := by
    intro t t' h
    funext i
    rw [← h_step_17533 t i, ← h_step_17533 t' i, h]
  have h_step_18296 : ∀ k i, aux_sym_71 K (e i) (β k) = k i := by
    intro k i
    rw [aux_sym_7719, h_step_28129, trace_eq_lem_19, hcd, trace_sum_eq_lem_5]
    simp
  have hgi : Integrable g := integrable_of_complex_continuous_lem_2 g hg C c hc hgd
  set F : (Module.Free.ChooseBasisIndex ℤ J → ℝ) → ℂ :=
    fun t ↦ g (mixedEmbedding K r + ∑ i, t i • e i) with h_step_29193
  have hFc : Continuous F :=
    hg.comp (continuous_const.add (continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).smul continuous_const))
  obtain ⟨C', hC'⟩ := norm_prod_le_of_linear_map_lem e.equivFun.symm.toLinearMap
    e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
  have h_step_45528 : ∀ t, ‖F t‖ ≤ C' * ∏ i, ((1 + |t i|) ^ 2)⁻¹ := by
    intro t
    simpa [h_step_29193, Module.Basis.equivFun_symm_apply] using hC' t
  have hsF : Summable fun k : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦ ‖F (fun i ↦ (k i : ℝ))‖ := by
    have := norm_of_linear_map_complex_lem e.equivFun.symm.toLinearMap
      e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
    simpa [h_step_29193, Module.Basis.equivFun_symm_apply] using this
  have h_step_9443 : Summable fun k : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦ ‖integralComplexExpDef K g (β k)‖ := by
    have := norm_of_linear_map_complex_lem ψ h_step_38371 C c hc 0 (integralComplexExpDef K g) h_step_6755
    simp only [zero_add, h_step_52740] at this
    exact this
  set aux_sym_10069 : ℝ := (volume (ZSpan.fundamentalDomain e)).toReal with h_step_45158
  have hint : ∀ n : Module.Free.ChooseBasisIndex ℤ J → ℤ,
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) =
        (aux_sym_10069 : ℂ)⁻¹ * exp (((2 * Real.pi * aux_sym_71 K (mixedEmbedding K r) (β n) : ℝ) : ℂ) * I) *
          integralComplexExpDef K g (β n) := by
    intro n
    exact measure_integral_of_integrable_lem e g hgi (mixedEmbedding K r) (β n) n (h_step_18296 n)
  have hs : Summable fun n : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) := by
    simp_rw [hint]
    refine Summable.of_norm_bounded (h_step_9443.mul_left ‖(aux_sym_10069 : ℂ)⁻¹‖) fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hP := integral_complex_of_continuous_lem_4 F hFc C' h_step_45528 hs 0
  simp only [zero_add, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one] at hP
  have h_step_34492 : ∀ k, g (mixedEmbedding K (r + (aux_eq_lem_6057 k : K))) = F (fun i ↦ (k i : ℝ)) := by
    intro k
    rw [h_step_18952, sum_eq_lem_742, map_add, sum_eq_lem_899, h_step_29193]
    simp only [aux_sym_7719]
  have hvol : aux_sym_10069 = ZLattice.covolume (mixedEmbedding.idealLattice K J) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K J),
      measureReal_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [← aux_eq_lem_6057.summable_iff]
    refine Summable.of_norm ?_
    simpa only [Function.comp_apply, h_step_34492] using hsF
  · rw [← aux_eq_lem_3000.summable_iff]
    refine Summable.of_norm ?_
    simpa only [Function.comp_apply, h_step_23224, sum_eq_lem_742, h_step_28129] using h_step_9443
  · rw [← aux_eq_lem_6057.tsum_eq, ← aux_eq_lem_3000.tsum_eq]
    simp only [h_step_34492]
    rw [hP, ← hvol, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hint]
    simp only [h_step_28129, trace_eq_lem_19]
    rw [mul_assoc, mul_comm (cexp _)]
    rfl

end AuxNs288.aux_sym_9369.aux_sym_318
