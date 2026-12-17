import Proofs.General.AuxLemmas649

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex WithLp
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376

variable {N n : ℕ}

private lemma eq_of_nhds_lem_4 {f g : AuxStruct22 N → ℝ} {y : AuxStruct22 N} (h : f =ᶠ[𝓝 y] g) (v : AuxStruct22 N) :
    aux_sym_3547 f y v = aux_sym_3547 g y v := by
  have h' : fderiv ℝ f =ᶠ[𝓝 y] fderiv ℝ g := h.eventuallyEq_nhds.mono fun z hz => hz.fderiv_eq
  simp only [aux_sym_3547, h'.fderiv_eq]

private lemma aux_eq_lem_15540 {f g : AuxStruct22 N → ℝ} {y : AuxStruct22 N} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y)
    (v : AuxStruct22 N) : aux_sym_3547 (fun z => f z + g z) y v = aux_sym_3547 f y v + aux_sym_3547 g y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hg1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z :=
    (hf1.and hg1).mono fun z hz => fderiv_add hz.1 hz.2
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    (hf2.hasFDerivAt.add hg2.hasFDerivAt).fderiv
  simp only [aux_sym_3547, h.fderiv_eq, e, FunLike.coe_add, Pi.add_apply]
  ring

private lemma aux_eq_lem_3933 {f : AuxStruct22 N → ℝ} {y : AuxStruct22 N} (hf : ContDiffAt ℝ 2 f y) (a : ℝ) (v : AuxStruct22 N) :
    aux_sym_3547 (fun z => a * f z) y v = a * aux_sym_3547 f y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun z => a * f z) =ᶠ[𝓝 y] fun z => a • fderiv ℝ f z :=
    hf1.mono fun z hz => fderiv_const_mul hz a
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : fderiv ℝ (fun z => a • fderiv ℝ f z) y = a • fderiv ℝ (fderiv ℝ f) y :=
    (hf2.hasFDerivAt.const_smul a).fderiv
  simp only [aux_sym_3547, h.fderiv_eq, e, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma aux_eq_lem_15146 (f : AuxStruct22 N → ℝ) (y : AuxStruct22 N) (a : ℝ) (v : AuxStruct22 N) :
    aux_sym_3547 (fun z => f z + a) y v = aux_sym_3547 f y v := by
  have h : fderiv ℝ (fun z => f z + a) = fderiv ℝ f := funext fun x => fderiv_add_const a
  simp only [aux_sym_3547, h]

private def aux_sym_4324 (y z : AuxStruct22 N) : ℝ :=
  1 - ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2 / (‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2)

private lemma norm_eq_lem_50 (z : AuxStruct22 N) : aux_sym_1914 z = ‖toLp 2 z‖ ^ 2 := by
  simp [aux_sym_1914, EuclideanSpace.norm_sq_eq]

private lemma aux_eq_lem_2454 (c : ℂ) (z : AuxStruct22 N) : aux_sym_1914 (c • z) = ‖c‖ ^ 2 * aux_sym_1914 z := by
  simp [aux_sym_1914, mul_pow, Finset.mul_sum]

private lemma eq_of_complex_lem_555 (y z : AuxStruct22 N) {c : ℂ} (hc : c ≠ 0) : aux_sym_4324 y (c • z) = aux_sym_4324 y z := by
  have hc' : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hc)
  simp only [aux_sym_4324, toLp_smul, inner_smul_right, norm_smul, norm_mul, mul_pow, mul_assoc]
  rw [mul_div_mul_left _ _ hc']

private lemma aux_eq_zero_lem_1745 {y : AuxStruct22 N} (hy : y ≠ 0) : aux_sym_4324 y y = 0 := by
  have hY : toLp 2 y ≠ 0 := by simpa using hy
  have h : ‖toLp 2 y‖ ≠ 0 := norm_ne_zero_iff.2 hY
  have hn : ‖inner ℂ (toLp 2 y) (toLp 2 y)‖ = ‖toLp 2 y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [aux_sym_4324, hn, show (‖toLp 2 y‖ ^ 2) ^ 2 = ‖toLp 2 y‖ ^ 2 * ‖toLp 2 y‖ ^ 2 by ring,
    div_self (mul_ne_zero (pow_ne_zero 2 h) (pow_ne_zero 2 h)), sub_self]

private lemma aux_le_lem_807 (y z : AuxStruct22 N) : 0 ≤ aux_sym_4324 y z := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (toLp 2 y) (toLp 2 z)
  have h2 : ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2 ≤ ‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2 := by
    rw [← mul_pow, mul_comm]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [aux_sym_4324, sub_nonneg]
  exact div_le_one_of_le₀ h2 (by positivity)

private lemma aux_lem_31887 (y : AuxStruct22 N) : ContDiffOn ℝ ∞ (aux_sym_4324 y) {0}ᶜ := by
  by_cases hy : y = 0
  · subst hy
    have h0 : aux_sym_4324 (0 : AuxStruct22 N) = fun _ => 1 := by funext z; simp [aux_sym_4324]
    rw [h0]
    exact contDiffOn_const
  have hY : ‖toLp 2 y‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hy)
  have h1 : ContDiff ℝ ∞ (fun z : AuxStruct22 N => toLp 2 z) := PiLp.contDiff_toLp
  have h2 : ContDiff ℝ ∞ (fun z : AuxStruct22 N => inner ℂ (toLp 2 y) (toLp 2 z)) := contDiff_const.inner ℂ h1
  have h3 : ContDiff ℝ ∞ (fun z : AuxStruct22 N => ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2) := (contDiff_norm_sq ℂ).comp h2
  have h4 : ContDiff ℝ ∞ (fun z : AuxStruct22 N => ‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2) :=
    ((contDiff_norm_sq ℂ).comp h1).mul contDiff_const
  refine contDiffOn_const.sub (h3.contDiffOn.div h4.contDiffOn fun z hz => ?_)
  have aux_sym_5944 : ‖toLp 2 z‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hz)
  positivity

private lemma complex_norm_ne_zero_lem_11 {y z : AuxStruct22 N} (hy : y ≠ 0) (hz : aux_sym_4324 y z ≤ 1 / 2) :
    ∃ c : ℂ, c ≠ 0 ∧ ‖c • z - y‖ ^ 2 ≤ 2 * aux_sym_1914 y * aux_sym_4324 y z := by
  set Y : EuclideanSpace ℂ (Fin N) := toLp 2 y with h_step_47949
  set Z : EuclideanSpace ℂ (Fin N) := toLp 2 z with h_step_28647
  set p := inner ℂ Y Z with h_step_12248
  have hY : 0 < ‖Y‖ := norm_pos_iff.2 (by simpa [h_step_47949] using hy)
  have hq : 1 / 2 ≤ ‖p‖ ^ 2 / (‖Z‖ ^ 2 * ‖Y‖ ^ 2) := by
    simp only [aux_sym_4324] at hz; linarith
  have aux_sym_5944 : 0 < ‖Z‖ := by
    rcases (norm_nonneg Z).lt_or_eq with h | h
    · exact h
    · rw [← h] at hq; simp at hq; linarith
  have hP : 0 < ‖p‖ := by
    rcases (norm_nonneg p).lt_or_eq with h | h
    · exact h
    · rw [← h] at hq; simp at hq; linarith
  have hp : p ≠ 0 := norm_pos_iff.1 hP
  set c : ℂ := ((‖Y‖ ^ 2 : ℝ) : ℂ) / p with h_step_47321
  have hc : c ≠ 0 := div_ne_zero (by exact_mod_cast (pow_pos hY 2).ne') hp
  refine ⟨c, hc, ?_⟩
  have hsup : ‖c • z - y‖ ≤ ‖c • Z - Y‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have := PiLp.norm_apply_le (c • Z - Y) i
    simpa [h_step_47949, h_step_28647] using this
  have h_step_7252 : ‖c‖ = ‖Y‖ ^ 2 / ‖p‖ := by
    rw [h_step_47321, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hY 2)]
  have hinner : RCLike.re (inner ℂ (c • Z) Y) = ‖Y‖ ^ 2 := by
    rw [inner_smul_left, ← inner_conj_symm, ← map_mul, h_step_47321, div_mul_cancel₀ _ hp]
    norm_cast
  have aux_sym_4200 : ‖c • Z - Y‖ ^ 2 = ‖Y‖ ^ 2 * ‖Y‖ ^ 2 * ‖Z‖ ^ 2 / ‖p‖ ^ 2 - ‖Y‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, hinner, norm_smul, h_step_7252]
    field_simp
    ring
  have h_step_36865 : aux_sym_1914 y = ‖Y‖ ^ 2 := norm_eq_lem_50 y
  rw [h_step_36865]
  set q := ‖p‖ ^ 2 / (‖Z‖ ^ 2 * ‖Y‖ ^ 2) with h_step_4024
  have hs : aux_sym_4324 y z = 1 - q := rfl
  have aux_sym_1386 : q ≤ 1 := by linarith [aux_le_lem_807 y z]
  have h_step_27044 : 0 < q := by linarith
  have h_step_2030 : ‖Y‖ ^ 2 * ‖Y‖ ^ 2 * ‖Z‖ ^ 2 / ‖p‖ ^ 2 - ‖Y‖ ^ 2 = ‖Y‖ ^ 2 * (1 - q) / q := by
    rw [h_step_4024]
    field_simp
  have h_step_7688 : ‖Y‖ ^ 2 * (1 - q) / q ≤ 2 * ‖Y‖ ^ 2 * (1 - q) := by
    rw [div_le_iff₀ h_step_27044]
    have h1 : 0 ≤ ‖Y‖ ^ 2 * (1 - q) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  calc ‖c • z - y‖ ^ 2 ≤ ‖c • Z - Y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsup 2
    _ = _ := aux_sym_4200
    _ = _ := h_step_2030
    _ ≤ _ := h_step_7688
    _ = _ := by rw [hs]

private lemma le_of_finset_lem_137 (hSup : complexEventuallyNhdsDef_28) (hMin : auxDef_2125) (C : aux_sym_1527 N n) (δ : ℝ) (hn : 0 < n)
    {ι : Type} (s : Finset ι) (φ : ι → AuxStruct22 N → ℝ) : (∀ i ∈ s, C.auxDef_8313 δ (φ i)) →
    ∀ η > 0, ∃ χ, C.auxDef_8313 δ χ ∧ ∀ i ∈ s, ∀ z ∈ C.aux_sym_8060, χ z ≤ φ i z + η := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ η _
    obtain ⟨c, hc⟩ := (hSup N n C δ hn).1
    exact ⟨_, hc, by simp⟩
  | insert a s ha ih =>
    intro hφ η hη
    obtain ⟨χ₀, hχ₀, hle⟩ := ih (fun i hi => hφ i (Finset.mem_insert_of_mem hi)) (η / 2) (half_pos hη)
    have ha' := hφ a (Finset.mem_insert_self a s)
    obtain ⟨χ, hχ, h_step_3596⟩ :=
      hMin N n C δ χ₀ (φ a) (η / 2) hn (half_pos hη) hχ₀ ha'.1 fun z hz _ => ha'.2 z hz
    refine ⟨χ, hχ, fun i hi z hz => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · linarith [(h_step_3596 z hz).2]
    · linarith [(h_step_3596 z hz).1, hle i hi z hz]

private lemma aux_lt_lem_788 {z : AuxStruct22 N} (hz : z ≠ 0) : 0 < aux_sym_1914 z := by
  rw [norm_eq_lem_50]
  have : toLp 2 z ≠ 0 := by simpa using hz
  positivity

theorem aux_lem_8714 : auxDef_13480 := by
  intro _ h_step_28269 h_step_41740 aux_sym_9179 hSup hMin N n C δ ψ y hn hψ hy aux_sym_8976
  have hyp : y ∈ C.aux_sym_8060 := by
    obtain ⟨_, hF, -⟩ := hy
    exact hF.1
  have hy0 : y ≠ 0 := hyp.1
  have aux_sym_3318 : ∀ z ∈ C.aux_sym_8060, ∀ c : ℂ, c ≠ 0 → c • z ∈ C.aux_sym_8060 := fun z hz c hc =>
    (((h_step_41740 N n C.toCone).2.2 z hz).1 c hc).1
  have hopen : ∀ z : AuxStruct22 N, z ≠ 0 → ({0}ᶜ : Set (AuxStruct22 N)) ∈ 𝓝 z := fun z hz =>
    isOpen_compl_singleton.mem_nhds hz
  obtain ⟨h_step_565, aux_sym_6897, hloc⟩ := (hSup N n C δ hn).2.2.2 ψ hψ {y} (Set.singleton_subset_iff.2 hyp)
    isCompact_singleton fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hy
  rw [nhdsSet_singleton, Metric.eventually_nhds_iff] at hloc
  obtain ⟨ρ₁, h_step_44265, hloc⟩ := hloc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at aux_sym_8976
  obtain ⟨ρ₂, h_step_49900, aux_sym_8976⟩ := aux_sym_8976
  set ρ := min ρ₁ ρ₂ with hρ
  have h_step_4685 : 0 < ρ := lt_min h_step_44265 h_step_49900
  have hny : 0 < aux_sym_1914 y := aux_lt_lem_788 hy0
  set r₂ := min (1 / 2) (ρ ^ 2 / (4 * aux_sym_1914 y)) with hr₂
  have h_step_53650 : 0 < r₂ := lt_min (by norm_num) (by positivity)
  have h_step_14277 : r₂ ≤ 1 / 2 := min_le_left _ _
  set r₁ := r₂ / 2 with hr₁
  have h_step_50502 : 0 < r₁ := by positivity
  have h_step_42453 : ∀ z ∈ C.aux_sym_8060, aux_sym_4324 y z ≤ r₂ → ∃ c : ℂ, c ≠ 0 ∧ c • z ∈ C.aux_sym_8060 ∧ dist (c • z) y < ρ := by
    intro z hz h_step_5611
    obtain ⟨c, hc, hle⟩ := complex_norm_ne_zero_lem_11 hy0 (h_step_5611.trans h_step_14277)
    refine ⟨c, hc, aux_sym_3318 z hz c hc, ?_⟩
    rw [dist_eq_norm]
    have h1 : 2 * aux_sym_1914 y * aux_sym_4324 y z ≤ ρ ^ 2 / 2 := by
      calc 2 * aux_sym_1914 y * aux_sym_4324 y z ≤ 2 * aux_sym_1914 y * (ρ ^ 2 / (4 * aux_sym_1914 y)) := by
            gcongr; exact h_step_5611.trans (min_le_right _ _)
        _ = ρ ^ 2 / 2 := by field_simp; ring
    nlinarith [norm_nonneg (c • z - y)]
  have h_step_29869 : auxDef_262 (aux_sym_4324 y) := ⟨aux_lem_31887 y, fun c z hc => eq_of_complex_lem_555 y z hc⟩
  obtain ⟨aux_sym_8675, hbg⟩ := (aux_sym_9179 N n C δ _ h_step_29869).2.1
  set σ := h_step_565 / (|aux_sym_8675| + 1) with h_step_55035
  have hσ : 0 < σ := by positivity
  have h_step_2280 : σ ≤ h_step_565 := div_le_self aux_sym_6897.le (by linarith [abs_nonneg aux_sym_8675])
  have h_step_55865 : σ * |aux_sym_8675| ≤ h_step_565 := by
    rw [h_step_55035, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg aux_sym_8675]
  set ε := σ * r₁ / 8 with h_step_14735
  have hε : 0 < ε := by positivity
  obtain ⟨K, h_step_23840⟩ : ∃ K : Set (AuxStruct22 N), K = {z ∈ C.aux_sym_8060 | aux_sym_1914 z = 1} ∩ aux_sym_4324 y ⁻¹' Icc r₁ r₂ :=
    ⟨_, rfl⟩
  have hK : IsCompact K := by
    have hK0 : IsCompact {z ∈ C.aux_sym_8060 | aux_sym_1914 z = 1} := (h_step_41740 N n C.toCone).1
    have hsub : {z ∈ C.aux_sym_8060 | aux_sym_1914 z = 1} ⊆ {0}ᶜ := fun z hz => hz.1.1
    have aux_sym_446 : IsClosed K := h_step_23840 ▸
      ((aux_lem_31887 y).continuousOn.mono hsub).preimage_isClosed_of_isClosed hK0.isClosed isClosed_Icc
    exact hK0.of_isClosed_subset aux_sym_446 (h_step_23840 ▸ inter_subset_left)
  have hcov : ∀ z ∈ K, ∃ φ, C.auxDef_8313 δ φ ∧ φ z < ψ z + ε := by
    intro z hz
    rw [h_step_23840] at hz
    obtain ⟨c, hc, hcz, hdist⟩ := h_step_42453 z hz.1.1 hz.2.2
    obtain ⟨φ, hφ, hlt⟩ := aux_sym_8976 (hdist.trans_le (min_le_right _ _)) hcz ε hε
    refine ⟨φ, hφ, ?_⟩
    rwa [hφ.1.2 c z hc, hψ.2 c z hc] at hlt
  choose! Φ hΦ h_step_33764 using hcov
  obtain ⟨t, aux_sym_9582, h_step_12115⟩ := hK.elim_nhds_subcover (fun z => {w | Φ z w < ψ w + ε}) fun z hz => by
    have h_step_18726 : z ≠ 0 := by rw [h_step_23840] at hz; exact hz.1.1.1
    have h1 : ContinuousAt (Φ z) z := (hΦ z hz).1.1.continuousOn.continuousAt (hopen z h_step_18726)
    have h2 : ContinuousAt ψ z := hψ.1.continuousOn.continuousAt (hopen z h_step_18726)
    exact h1.eventually_lt (h2.add continuousAt_const) (h_step_33764 z hz)
  obtain ⟨χ, hχ, h_step_3596⟩ := le_of_finset_lem_137 hSup hMin C δ hn t Φ (fun i hi => hΦ i (aux_sym_9582 i hi)) ε hε
  have h_step_11559 : ∀ z ∈ C.aux_sym_8060, r₁ ≤ aux_sym_4324 y z → aux_sym_4324 y z ≤ r₂ → χ z < ψ z + 2 * ε := by
    intro z hz h1 h2
    have aux_sym_1930 : 0 < aux_sym_1914 z := aux_lt_lem_788 hz.1
    have hs : 0 < Real.sqrt (aux_sym_1914 z) := Real.sqrt_pos.2 aux_sym_1930
    obtain ⟨c, h_step_47321⟩ : ∃ c : ℂ, c = (((Real.sqrt (aux_sym_1914 z))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
    have hc : c ≠ 0 := by rw [h_step_47321]; exact_mod_cast (inv_pos.2 hs).ne'
    have hcz : c • z ∈ K := by
      rw [h_step_23840]
      refine ⟨⟨aux_sym_3318 z hz c hc, ?_⟩, ?_⟩
      · rw [aux_eq_lem_2454, h_step_47321, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), inv_pow,
          Real.sq_sqrt aux_sym_1930.le, inv_mul_cancel₀ aux_sym_1930.ne']
      · show aux_sym_4324 y (c • z) ∈ Icc r₁ r₂
        rw [eq_of_complex_lem_555 y z hc]
        exact ⟨h1, h2⟩
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 (h_step_12115 hcz)
    have h3 := h_step_3596 i hi (c • z) (aux_sym_3318 z hz c hc)
    have h4 : Φ i (c • z) < ψ (c • z) + ε := hwi
    rw [hχ.1.2 c z hc] at h3
    rw [hψ.2 c z hc] at h4
    linarith
  obtain ⟨h_step_15697, h_step_4491⟩ := (aux_sym_9179 N n C δ ψ hψ).2.1
  obtain ⟨h_step_27342, h_step_10808⟩ := (aux_sym_9179 N n C δ χ hχ.1).2.1
  set M := |h_step_15697| + |h_step_27342| + 4 * ε + ε + 1 with hM
  have aux_sym_7333 : 0 ≤ M := by positivity
  obtain ⟨aux_sym_10216, h_step_44352⟩ : ∃ f : AuxStruct22 N → ℝ, f = fun z => Real.smoothTransition ((aux_sym_4324 y z - r₁) / (r₂ - r₁)) :=
    ⟨_, rfl⟩
  have h_step_6617 : ContDiffOn ℝ ∞ aux_sym_10216 {0}ᶜ := h_step_44352 ▸
    Real.smoothTransition.contDiff.comp_contDiffOn (((aux_lem_31887 y).sub contDiffOn_const).div_const _)
  have h_step_7933 : ∀ z, 0 ≤ aux_sym_10216 z := fun z => by rw [h_step_44352]; exact Real.smoothTransition.nonneg _
  have hr : 0 < r₂ - r₁ := by rw [hr₁]; linarith
  obtain ⟨ψ', h_step_47358⟩ : ∃ f : AuxStruct22 N → ℝ, f = fun z => ψ z + σ * aux_sym_4324 y z + M * aux_sym_10216 z - 4 * ε := ⟨_, rfl⟩
  have h_step_11897 : auxDef_262 ψ' := by
    refine ⟨h_step_47358 ▸ ((hψ.1.add (contDiffOn_const.mul (aux_lem_31887 y))).add
      (contDiffOn_const.mul h_step_6617)).sub contDiffOn_const, fun c z hc => ?_⟩
    rw [h_step_47358, h_step_44352]
    simp only [hψ.2 c z hc, eq_of_complex_lem_555 y z hc]
  have h_step_28198 : ∀ z ∈ C.aux_sym_8060, ψ' z ≤ χ z + ε → C.auxDef_2433 δ ψ' z := by
    intro z hz hle
    have hg0 := aux_le_lem_807 y z
    rcases lt_or_ge (aux_sym_4324 y z) r₁ with h1 | h1
    · obtain ⟨c, hc, hcz, hdist⟩ := h_step_42453 z hz (h1.le.trans (by rw [hr₁]; linarith))
      have hw0 : c • z ≠ 0 := hcz.1
      have h_step_41195 : aux_sym_4324 y (c • z) < r₁ := by rw [eq_of_complex_lem_555 y z hc]; exact h1
      have h_step_45524 : ψ (c • z) - h_step_565 ≤ ψ' (c • z) := by
        rw [h_step_47358]
        simp only
        have h2 := mul_nonneg hσ.le (aux_le_lem_807 y (c • z))
        have h3 := mul_nonneg aux_sym_7333 (h_step_7933 (c • z))
        have h4 : 4 * ε ≤ h_step_565 := by
          rw [h_step_14735, hr₁]
          nlinarith
        linarith
      have aux_sym_398 : ψ' =ᶠ[𝓝 (c • z)] fun u => (ψ u + σ * aux_sym_4324 y u) + -(4 * ε) := by
        have hcont : ContinuousAt (aux_sym_4324 y) (c • z) :=
          (aux_lem_31887 y).continuousOn.continuousAt (hopen _ hw0)
        filter_upwards [hcont.eventually_lt continuousAt_const h_step_41195] with u hu
        have h2 : aux_sym_10216 u = 0 := by
          rw [h_step_44352]
          exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
        rw [h_step_47358]
        simp only [h2]
        ring
      have h_step_5535 : ContDiffAt ℝ 2 ψ (c • z) := (hψ.1.contDiffAt (hopen _ hw0)).of_le (WithTop.coe_le_coe.2 le_top)
      have hg2 : ContDiffAt ℝ 2 (aux_sym_4324 y) (c • z) :=
        ((aux_lem_31887 y).contDiffAt (hopen _ hw0)).of_le (WithTop.coe_le_coe.2 le_top)
      have h_step_2902 : ∀ V, C.AuxNs410 (c • z) V →
          aux_sym_3547 ψ' (c • z) V ≤ aux_sym_3547 ψ (c • z) V + h_step_565 * aux_decl_566 (c • z) V := by
        intro V _
        rw [eq_of_nhds_lem_4 aux_sym_398, aux_eq_lem_15146,
          aux_eq_lem_15540 h_step_5535 (g := fun u => σ * aux_sym_4324 y u) (contDiffAt_const.mul hg2), aux_eq_lem_3933 hg2]
        have hF := (((h_step_28269 N 0).2 (c • z) hw0).2 V).2.1
        have hb := ((hbg (c • z) hcz).2 V).2.1
        have h5 : aux_sym_3547 (aux_sym_4324 y) (c • z) V ≤ |aux_sym_8675| * aux_decl_566 (c • z) V :=
          (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self aux_sym_8675) hF))
        have aux_sym_10106 : σ * aux_sym_3547 (aux_sym_4324 y) (c • z) V ≤ h_step_565 * aux_decl_566 (c • z) V :=
          calc _ ≤ σ * (|aux_sym_8675| * aux_decl_566 (c • z) V) := mul_le_mul_of_nonneg_left h5 hσ.le
            _ = (σ * |aux_sym_8675|) * aux_decl_566 (c • z) V := by ring
            _ ≤ h_step_565 * aux_decl_566 (c • z) V := mul_le_mul_of_nonneg_right h_step_55865 hF
        linarith
      have hw := hloc (hdist.trans_le (min_le_left _ _)) hcz ψ' h_step_45524 h_step_2902
      have h2 := ((hSup N n C δ hn).2.2.1 ψ' h_step_11897 (c • z) hcz).1 c⁻¹ (inv_ne_zero hc) hw
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
    · exfalso
      rw [h_step_47358] at hle
      simp only at hle
      rcases le_or_gt (aux_sym_4324 y z) r₂ with h2 | h2
      · have h3 := h_step_11559 z hz h1 h2
        have h4 : σ * r₁ ≤ σ * aux_sym_4324 y z := mul_le_mul_of_nonneg_left h1 hσ.le
        have h5 := mul_nonneg aux_sym_7333 (h_step_7933 z)
        linarith
      · have h3 : aux_sym_10216 z = 1 := by
          rw [h_step_44352]
          exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).2 (by linarith))
        rw [h3] at hle
        have h4 := (h_step_4491 z hz).1
        have h5 := (h_step_10808 z hz).1
        have aux_sym_10106 := mul_nonneg hσ.le hg0
        have h7 := neg_abs_le (ψ z)
        have h_step_21241 := le_abs_self (χ z)
        have h_step_256 := le_abs_self h_step_15697
        have h_step_42554 := le_abs_self h_step_27342
        have h_step_11541 := abs_le.1 h4
        have h12 := abs_le.1 h5
        linarith [h_step_11541.1, h12.2]
  obtain ⟨χ', hχ', h_step_24154⟩ := hMin N n C δ χ ψ' ε hn hε hχ h_step_11897 h_step_28198
  refine ⟨χ', hχ', ?_⟩
  have h1 := (h_step_24154 y hyp).2
  have hgy : aux_sym_4324 y y = 0 := aux_eq_zero_lem_1745 hy0
  have hsy : aux_sym_10216 y = 0 := by
    rw [h_step_44352]
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
  rw [h_step_47358] at h1
  simp only [hgy, hsy] at h1
  linarith

end aux_sym_5167.AuxNs5459.AuxNs376
