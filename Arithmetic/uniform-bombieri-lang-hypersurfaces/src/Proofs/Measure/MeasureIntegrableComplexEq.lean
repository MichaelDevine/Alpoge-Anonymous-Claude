import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs5112

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate Manifold
open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_sym_3547 aux_sym_310 aux_sym_1609 aux_decl_1015 auxDef_8083 compactDef_5)

theorem aux_sym_9169 {n : ℕ} {K O : Set (AuxStruct22 n)} (hK : IsCompact K) (hO : IsOpen O) (h_step_25852 : K ⊆ O) :
    ∃ ζ : AuxStruct22 n → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ O ∧
      ∀ y ∈ K, ∀ᶠ z in 𝓝 y, ζ z = 1 := by
  obtain ⟨δ, hδ, h_step_31048⟩ := hK.exists_cthickening_subset_open hO h_step_25852
  have hint : K ⊆ interior (cthickening δ K) :=
    (self_subset_thickening hδ K).trans (thickening_subset_interior_cthickening δ K)
  obtain ⟨f, hf1, aux_sym_706, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, AuxStruct22 n)
    (n := ⊤) hK.isClosed hint
  have hsupp : tsupport f ⊆ cthickening δ K := by
    refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    by_contra h
    exact hx (aux_sym_706 x h)
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, ?_, hsupp.trans h_step_31048, ?_⟩
  · exact (hK.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport _) hsupp
  · intro y hy
    exact (eventually_nhdsSet_iff_forall.mp hf1) y hy

theorem eq_zero_of_complex_nhds_lem_4 {n : ℕ} {g : AuxStruct22 n → ℂ} {y : AuxStruct22 n} {c : ℂ} (h : g =ᶠ[𝓝 y] fun _ => c)
    (v : AuxStruct22 n) : aux_sym_310 g y v = 0 ∧ aux_sym_1609 g y v = 0 := by
  have hf : fderiv ℝ g y = 0 := by rw [h.fderiv_eq]; exact fderiv_const_apply c
  simp [AuxNs5459.aux_sym_310, AuxNs5459.aux_sym_1609, hf]

theorem continuous_of_complex_lem_7 (hF : ComplexDerivNormStruct) {n : ℕ} {g : AuxStruct22 n → ℂ} (hg : ContDiff ℝ ∞ g)
    (aux_sym_8786 : HasCompactSupport g) (v : AuxStruct22 n) :
    Continuous (fun y => aux_sym_310 g y v) ∧ HasCompactSupport (fun y => aux_sym_310 g y v) ∧
      Continuous (fun y => aux_sym_1609 g y v) ∧ HasCompactSupport (fun y => aux_sym_1609 g y v) := by
  have hs : ∀ y, y ∉ tsupport g → aux_sym_310 g y v = 0 ∧ aux_sym_1609 g y v = 0 := fun y hy =>
    eq_zero_of_complex_nhds_lem_4 ((notMem_tsupport_iff_eventuallyEq.mp hy).trans (by rfl)) v
  refine ⟨continuous_iff_continuousAt.2 fun y => (hF.smooth n g y v hg.contDiffAt).1.continuousAt,
    aux_sym_8786.mono' fun y hy => ?_,
    continuous_iff_continuousAt.2 fun y => (hF.smooth n g y v hg.contDiffAt).2.continuousAt,
    aux_sym_8786.mono' fun y hy => ?_⟩
  · by_contra h; exact hy (hs y h).1
  · by_contra h; exact hy (hs y h).2

theorem aux_sym_7285 {n : ℕ} {f g : AuxStruct22 n → ℂ} (hf : MemLp f 2) (hg : Continuous g)
    (aux_sym_8786 : HasCompactSupport g) : Integrable (fun y => f y * g y) :=
  hf.integrable_mul (hg.memLp_of_hasCompactSupport aux_sym_8786 (p := 2))

theorem of_complex_continuous_lem_6 {n : ℕ} {f g : AuxStruct22 n → ℂ} (hg : Continuous g) (aux_sym_8786 : HasCompactSupport g)
    (hf : MemLp f 2) : MemLp (fun y => g y * f y) 2 :=
  (hg.memLp_top_of_hasCompactSupport aux_sym_8786 volume).fun_mul hf

theorem aux_decl_21 (aux_sym_6199 : AuxStruct41) (hW : integrableIntegralComplexDef_3) : measureIntegrableIntegralDef := by
  intro n O φ τ α b hO hφ hτ hα hb h_step_40068 aux_sym_2075
  obtain ⟨h_step_52148, h_step_13612, h_step_55849, h_step_31128⟩ := hτ
  obtain ⟨ζ, h_step_40534, h_step_42071, h_step_46549, hζ1⟩ := aux_sym_9169 h_step_13612 hO h_step_55849
  obtain ⟨ζ', h_step_48955, h_step_27645, h_step_44405, h_step_14840⟩ := aux_sym_9169 h_step_42071 hO h_step_46549
  have hF := aux_sym_6199.first
  have hS := aux_sym_6199.second
  set h_step_38300 : AuxStruct22 n → ℂ := fun y => ((ζ y : ℝ) : ℂ) with h_step_37191
  have h_step_23594 : ContDiff ℝ ∞ h_step_38300 := Complex.ofRealCLM.contDiff.comp h_step_40534
  have h_step_6249 : HasCompactSupport h_step_38300 := h_step_42071.comp_left Complex.ofReal_zero
  have hout : ∀ y, y ∉ tsupport ζ → ζ y = 0 ∧ ∀ v, aux_sym_310 h_step_38300 y v = 0 ∧ aux_sym_1609 h_step_38300 y v = 0 :=
    fun y hy => ⟨image_eq_zero_of_notMem_tsupport hy, fun v => eq_zero_of_complex_nhds_lem_4 (c := 0)
      ((notMem_tsupport_iff_eventuallyEq.mp hy).mono fun z hz => by simp [h_step_37191, hz]) v⟩
  have aux_sym_7472 : ∀ y ∈ tsupport τ, ζ y = 1 ∧ ∀ v, aux_sym_310 h_step_38300 y v = 0 ∧ aux_sym_1609 h_step_38300 y v = 0 :=
    fun y hy => ⟨(hζ1 y hy).self_of_nhds, fun v => eq_zero_of_complex_nhds_lem_4 (c := 1)
      ((hζ1 y hy).mono fun z hz => by simp [h_step_37191, hz]) v⟩
  set h_step_10656 : AuxStruct22 n → ℝ := fun y => ζ' y * φ y with h_step_15229
  have hφt : ContDiff ℝ ∞ h_step_10656 := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ O
    · exact h_step_48955.contDiffAt.mul (hφ.contDiffAt (hO.mem_nhds hy))
    · have h0 : h_step_10656 =ᶠ[𝓝 y] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hy (h_step_44405 h)).mono fun z hz => by
          simp [h_step_15229, show ζ' z = 0 from hz]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have h_step_18152 : ∀ y ∈ tsupport ζ, h_step_10656 =ᶠ[𝓝 y] φ := fun y hy =>
    (h_step_14840 y hy).mono fun z hz => by simp [h_step_15229, hz]
  set h_step_12955 := O.indicator α with h_step_31059
  set aux_sym_7225 := O.indicator b with h_step_40883
  have h_step_50855 : MemLp h_step_12955 2 := (memLp_indicator_iff_restrict hO.measurableSet).2 hα
  have hbO : MemLp aux_sym_7225 2 := (memLp_indicator_iff_restrict hO.measurableSet).2 hb
  have h_step_25795 : ∀ j, MemLp (fun y => h_step_12955 y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' h_step_50855
  set c : Fin n → AuxStruct22 n → ℂ := fun j y => (Real.exp (-h_step_10656 y) : ℂ) * aux_sym_310 h_step_38300 y (aux_decl_1015 j) with h_step_12036
  have hc : ∀ j, Continuous (c j) ∧ HasCompactSupport (c j) := fun j => by
    obtain ⟨h1, h2, -, -⟩ := continuous_of_complex_lem_7 hF h_step_23594 h_step_6249 (aux_decl_1015 j)
    exact ⟨(Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφt.continuous.neg)).mul h1,
      h2.mul_left⟩
  set h_step_10788 : AuxStruct22 n → AuxStruct22 n := fun y => h_step_38300 y • h_step_12955 y with h_step_13640
  set aux_sym_3823 : AuxStruct22 n → ℂ := fun y => h_step_38300 y * aux_sym_7225 y + ∑ j, c j y * h_step_12955 y j with h_step_5471
  set γ : Fin n → Fin n → AuxStruct22 n → ℂ :=
    fun j k y => aux_sym_1609 h_step_38300 y (aux_decl_1015 j) * h_step_12955 y k - aux_sym_1609 h_step_38300 y (aux_decl_1015 k) * h_step_12955 y j with h_step_9741
  have hαt : MemLp h_step_10788 2 := (h_step_23594.continuous.memLp_top_of_hasCompactSupport h_step_6249 volume).smul h_step_50855
  have h_step_2718 : ∀ j, MemLp (fun y => h_step_10788 y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' hαt
  have hbt : MemLp aux_sym_3823 2 := (of_complex_continuous_lem_6 h_step_23594.continuous h_step_6249 hbO).add
    (memLp_finsetSum _ fun j _ => of_complex_continuous_lem_6 (hc j).1 (hc j).2 (h_step_25795 j))
  have hγ : ∀ j k, MemLp (γ j k) 2 := fun j k => by
    obtain ⟨-, -, hj1, hj2⟩ := continuous_of_complex_lem_7 hF h_step_23594 h_step_6249 (aux_decl_1015 j)
    obtain ⟨-, -, aux_sym_6640, aux_sym_969⟩ := continuous_of_complex_lem_7 hF h_step_23594 h_step_6249 (aux_decl_1015 k)
    exact (of_complex_continuous_lem_6 hj1 hj2 (h_step_25795 k)).sub (of_complex_continuous_lem_6 aux_sym_6640 aux_sym_969 (h_step_25795 j))
  obtain ⟨R, hR⟩ : ∃ R, tsupport ζ ⊆ closedBall 0 R := h_step_42071.isBounded.subset_closedBall 0
  have h_step_806 : ∀ y : AuxStruct22 n, R < ‖y‖ → y ∉ tsupport ζ := fun y hy h => by
    have := hR h
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have h_step_48735 : tsupport h_step_38300 ⊆ tsupport ζ := tsupport_comp_subset Complex.ofReal_zero ζ
  have h_step_33851 : integralComplexDef_12 univ h_step_10788 γ := by
    intro θ hθ j k
    simp only [Measure.restrict_univ]
    set ψ : AuxStruct22 n → ℂ := fun z => θ z * h_step_38300 z with h_step_55570
    have hψ : auxDef_8083 O ψ :=
      (hS.parts n O θ h_step_38300 (aux_decl_1015 j) hO hθ.1.contDiffOn ⟨h_step_23594, h_step_6249, h_step_48735.trans h_step_46549⟩).1
    have hc0 := h_step_40068 ψ hψ j k
    simp only [Pi.zero_apply, zero_mul, integral_zero] at hc0
    have hdψ : ∀ y v, aux_sym_1609 ψ y v = θ y * aux_sym_1609 h_step_38300 y v + aux_sym_1609 θ y v * h_step_38300 y := fun y v =>
      (hF.ring n θ h_step_38300 y v (hθ.1.differentiable (by simp) y)
        (h_step_23594.differentiable (by simp) y)).2.2.2.2.2
    have hA : ∀ y, O.indicator (fun y => α y k * aux_sym_1609 ψ y (aux_decl_1015 j) - α y j * aux_sym_1609 ψ y (aux_decl_1015 k)) y
        = γ j k y * θ y + (h_step_10788 y k * aux_sym_1609 θ y (aux_decl_1015 j) - h_step_10788 y j * aux_sym_1609 θ y (aux_decl_1015 k)) := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy]
        simp only [h_step_9741, h_step_13640, h_step_31059, indicator_of_mem hy, hdψ, Pi.smul_apply, smul_eq_mul]
        ring
      · rw [indicator_of_notMem hy]
        simp [h_step_9741, h_step_13640, h_step_31059, indicator_of_notMem hy]
    have hi1 : Integrable (fun y => γ j k y * θ y) := aux_sym_7285 (hγ j k) hθ.1.continuous hθ.2.1
    have aux_sym_3241 : Integrable (fun y => h_step_10788 y k * aux_sym_1609 θ y (aux_decl_1015 j) - h_step_10788 y j * aux_sym_1609 θ y (aux_decl_1015 k)) := by
      obtain ⟨-, -, hj1, hj2⟩ := continuous_of_complex_lem_7 hF hθ.1 hθ.2.1 (aux_decl_1015 j)
      obtain ⟨-, -, aux_sym_6640, aux_sym_969⟩ := continuous_of_complex_lem_7 hF hθ.1 hθ.2.1 (aux_decl_1015 k)
      exact (aux_sym_7285 (h_step_2718 k) hj1 hj2).sub (aux_sym_7285 (h_step_2718 j) aux_sym_6640 aux_sym_969)
    rw [← integral_indicator hO.measurableSet] at hc0
    simp only [hA] at hc0
    rw [integral_add hi1 aux_sym_3241] at hc0
    linear_combination hc0
  have h_step_37375 : integralComplexSumDef univ (fun y => Real.exp (-h_step_10656 y) • h_step_10788 y) aux_sym_3823 := by
    intro θ hθ
    simp only [Measure.restrict_univ]
    set ψ : AuxStruct22 n → ℂ := fun z => θ z * h_step_38300 z with h_step_55570
    have hψ : auxDef_8083 O ψ :=
      (hS.parts n O θ h_step_38300 0 hO hθ.1.contDiffOn ⟨h_step_23594, h_step_6249, h_step_48735.trans h_step_46549⟩).1
    have aux_sym_6653 := aux_sym_2075 ψ hψ
    have hdψ : ∀ y v, aux_sym_310 ψ y v = θ y * aux_sym_310 h_step_38300 y v + aux_sym_310 θ y v * h_step_38300 y := fun y v =>
      (hF.ring n θ h_step_38300 y v (hθ.1.differentiable (by simp) y)
        (h_step_23594.differentiable (by simp) y)).2.2.2.2.1
    set S : AuxStruct22 n → ℂ := fun y => ∑ j, h_step_12955 y j * (c j y * θ y) with h_step_25761
    have hP : ∀ y, O.indicator (fun y => b y * ψ y) y = aux_sym_7225 y * (h_step_38300 y * θ y) := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy, h_step_40883, indicator_of_mem hy, h_step_55570]
        ring
      · rw [indicator_of_notMem hy, h_step_40883, indicator_of_notMem hy, zero_mul]
    have hQ : ∀ y, O.indicator (fun y => ∑ j, (Real.exp (-φ y) • α y) j * aux_sym_310 ψ y (aux_decl_1015 j)) y
        = (∑ j, (Real.exp (-h_step_10656 y) • h_step_10788 y) j * aux_sym_310 θ y (aux_decl_1015 j)) + S y := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy]
        by_cases hz : y ∈ tsupport ζ
        · have he : h_step_10656 y = φ y := (h_step_18152 y hz).self_of_nhds
          simp only [h_step_25761, h_step_12036, h_step_13640, h_step_31059, indicator_of_mem hy, he, hdψ,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
          ring
        · obtain ⟨h1, h2⟩ := hout y hz
          have h3 : h_step_38300 y = 0 := by simp [h_step_37191, h1]
          simp only [h_step_25761, h_step_12036, h_step_13640, hdψ, (h2 _).1, h3, mul_zero, zero_mul, add_zero,
            smul_zero, zero_smul, Pi.zero_apply, Finset.sum_const_zero]
      · rw [indicator_of_notMem hy]
        simp [h_step_25761, h_step_13640, h_step_31059, indicator_of_notMem hy]
    have h_step_48538 : ∀ y, aux_sym_3823 y * θ y = aux_sym_7225 y * (h_step_38300 y * θ y) + S y := by
      intro y
      simp only [h_step_5471, h_step_25761, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    have h_step_20903 : Integrable (fun y => aux_sym_7225 y * (h_step_38300 y * θ y)) :=
      aux_sym_7285 hbO (h_step_23594.continuous.mul hθ.1.continuous) hθ.2.1.mul_left
    have aux_sym_6936 : Integrable S := integrable_finsetSum _ fun j _ =>
      aux_sym_7285 (h_step_25795 j) ((hc j).1.mul hθ.1.continuous) (hc j).2.mul_right
    have h_step_43384 : Integrable (fun y => ∑ j, (Real.exp (-h_step_10656 y) • h_step_10788 y) j * aux_sym_310 θ y (aux_decl_1015 j)) :=
      integrable_finsetSum _ fun j _ => by
        obtain ⟨h1, h2, -, -⟩ := continuous_of_complex_lem_7 hF hθ.1 hθ.2.1 (aux_decl_1015 j)
        have hg : Continuous (fun y => ((Real.exp (-h_step_10656 y) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφt.continuous.neg)
        refine (aux_sym_7285 (g := fun y => ((Real.exp (-h_step_10656 y) : ℝ) : ℂ) * aux_sym_310 θ y (aux_decl_1015 j)) (h_step_2718 j)
          (hg.mul h1) h2.mul_left).congr (ae_of_all _ fun y => ?_)
        simp only
        rw [Pi.smul_apply, Complex.real_smul]
        ring
    simp_rw [h_step_48538]
    rw [integral_add h_step_20903 aux_sym_6936]
    rw [← integral_indicator hO.measurableSet, ← integral_indicator hO.measurableSet] at aux_sym_6653
    simp only [hP, hQ] at aux_sym_6653
    rw [integral_add h_step_43384 aux_sym_6936] at aux_sym_6653
    linear_combination aux_sym_6653
  have aux_sym_7917 : ∀ y, R < ‖y‖ → h_step_10788 y = 0 ∧ aux_sym_3823 y = 0 ∧ ∀ j k, γ j k y = 0 := by
    intro y hy
    have h := hout y (h_step_806 y hy)
    refine ⟨?_, ?_, fun j k => ?_⟩
    · simp [h_step_13640, h_step_37191, h.1]
    · have h3 : h_step_38300 y = 0 := by simp [h_step_37191, h.1]
      simp only [h_step_5471, h_step_12036,   h3, (h.2 _).1, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero]
    · simp [h_step_9741, (h.2 _).2]
  have h_step_17180 : ∀ y, τ y ≠ 0 → ∀ j k, γ j k y = 0 := by
    intro y hy j k
    have h := aux_sym_7472 y (subset_tsupport _ (Function.mem_support.2 hy))
    simp [h_step_9741, (h.2 _).2]
  have hW' := hW n h_step_10656 τ h_step_10788 aux_sym_3823 γ R hφt h_step_52148 h_step_31128 hαt hbt hγ aux_sym_7917 h_step_17180 h_step_33851 h_step_37375
  have heq : ∀ y, aux_sym_3781 τ h_step_10656 y (h_step_10788 y) (aux_sym_3823 y) = aux_sym_3781 τ φ y (α y) (b y) := by
    intro y
    by_cases hy : y ∈ tsupport τ
    · obtain ⟨h1, h2⟩ := aux_sym_7472 y hy
      have h_step_33697 : y ∈ O := h_step_55849 hy
      have ha : h_step_10788 y = α y := by simp [h_step_13640, h_step_37191, h1, h_step_31059, indicator_of_mem h_step_33697]
      have hb' : aux_sym_3823 y = b y := by
        have h3 : h_step_38300 y = 1 := by simp [h_step_37191, h1]
        simp only [h_step_5471, h_step_12036, h3, (h2 _).1, mul_zero, zero_mul, Finset.sum_const_zero,
          add_zero, one_mul, h_step_40883, indicator_of_mem h_step_33697]
      rw [ha, hb']
      have h_step_27777 : y ∈ tsupport ζ := subset_tsupport _ (by simp [h1])
      exact (hS.complex_fld_4 n τ τ h_step_10656 φ y (α y) (b y)).1 EventuallyEq.rfl (h_step_18152 y h_step_27777)
    · rw [(hS.complex_fld_4 n τ τ h_step_10656 h_step_10656 y (h_step_10788 y) (aux_sym_3823 y)).2 hy,
        (hS.complex_fld_4 n τ τ φ φ y (α y) (b y)).2 hy]
  simp only [heq] at hW'
  have h0 : ∀ y ∉ O, aux_sym_3781 τ φ y (α y) (b y) = 0 := fun y hy =>
    (hS.complex_fld_4 n τ τ φ φ y (α y) (b y)).2 fun h => hy (h_step_55849 h)
  refine ⟨hW'.1.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  exact hW'.2

end AuxNs5112


theorem AuxNs5112 : auxDef_6407 := by
  exact aux_sym_5167.aux_sym_7962.AuxNs289.AuxNs5112.aux_decl_21

end aux_sym_5167.aux_sym_7962.AuxNs289
