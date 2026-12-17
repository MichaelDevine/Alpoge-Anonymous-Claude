import Proofs.General.AuxLemmas407
import Proofs.Calculus.ComplexDerivNhdsLe

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459

open AuxNs3344.AuxNs2622.ComplexDerivNs4

private def integralDef_14 (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.smoothTransition s

private def aux_sym_1565 (a t : ℝ) : ℝ := 2 * integralDef_14 (Real.log (a + 2 - t)⁻¹)

private def auxDef_10021 (a K t : ℝ) : ℝ := K * integralDef_14 ((a + 2 - t)⁻¹ - 1 / 2)

private lemma deriv_lem_36 (x : ℝ) : HasDerivAt integralDef_14 (Real.smoothTransition x) x :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma aux_lem_24329 : ContDiff ℝ ∞ integralDef_14 := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (deriv_lem_36 x).differentiableAt, ?_⟩
  have h : deriv integralDef_14 = Real.smoothTransition := funext fun x => (deriv_lem_36 x).deriv
  rw [h]
  exact Real.smoothTransition.contDiff

private lemma aux_eq_zero_lem_2005 {x : ℝ} (hx : x ≤ 0) : integralDef_14 x = 0 := by
  unfold integralDef_14
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  intro s hs
  rw [Set.uIcc_of_ge hx] at hs
  exact Real.smoothTransition.zero_of_nonpos hs.2

private lemma aux_le_lem_7673 (x : ℝ) : 0 ≤ integralDef_14 x := by
  rcases le_total x 0 with hx | hx
  · rw [aux_eq_zero_lem_2005 hx]
  · exact intervalIntegral.integral_nonneg hx fun s _ => Real.smoothTransition.nonneg s

private lemma aux_le_lem_9994 {x : ℝ} (hx : 0 ≤ x) : integralDef_14 x ≤ x := by
  have h := intervalIntegral.integral_mono_on hx
    (Real.smoothTransition.continuous.intervalIntegrable 0 x)
    (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
    (fun s _ => Real.smoothTransition.le_one s)
  unfold integralDef_14
  simpa using h

private lemma aux_le_lem_6620 {c x : ℝ} (hc : 0 ≤ c) (hx : c ≤ x) :
    Real.smoothTransition c * (x - c) ≤ integralDef_14 x := by
  unfold integralDef_14
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..c, Real.smoothTransition s :=
    intervalIntegral.integral_nonneg hc fun s _ => Real.smoothTransition.nonneg s
  have h2 := intervalIntegral.integral_mono_on hx
    (intervalIntegrable_const (c := Real.smoothTransition c) (μ := volume))
    (Real.smoothTransition.continuous.intervalIntegrable c x)
    (fun s hs => Real.smoothTransition.monotone hs.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
  rw [mul_comm]
  linarith

private lemma aux_le_lem_8350 (x : ℝ) : x - 1 ≤ integralDef_14 x := by
  rcases le_total x 1 with hx | hx
  · linarith [aux_le_lem_7673 x]
  · have h := aux_le_lem_6620 zero_le_one hx
    rwa [Real.smoothTransition.one, one_mul] at h

private lemma deriv_lem_17 {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (fun s => (a + 2 - s)⁻¹) (((a + 2 - t)⁻¹) ^ 2) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  have h := ((hasDerivAt_id' t).const_sub (a + 2)).inv hd
  convert h using 1
  rw [inv_pow, neg_neg, one_div]

private lemma deriv_log_lem {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (fun s => Real.log (a + 2 - s)⁻¹) (a + 2 - t)⁻¹ t := by
  have hd : 0 < a + 2 - t := by linarith
  have h := (deriv_lem_17 ht).log (inv_pos.mpr hd).ne'
  convert h using 1
  field_simp

private lemma deriv_log_lem_3 {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (aux_sym_1565 a)
      (2 * (Real.smoothTransition (Real.log (a + 2 - t)⁻¹) * (a + 2 - t)⁻¹)) t :=
  ((deriv_lem_36 _).comp t (deriv_log_lem ht)).const_mul 2

private lemma deriv_lem_32 {a K t : ℝ} (ht : t < a + 2) :
    HasDerivAt (auxDef_10021 a K)
      (K * (Real.smoothTransition ((a + 2 - t)⁻¹ - 1 / 2) * ((a + 2 - t)⁻¹) ^ 2)) t :=
  ((deriv_lem_36 _).comp t ((deriv_lem_17 ht).sub_const (1 / 2))).const_mul K

private lemma aux_lem_14737 {a t : ℝ} (ht : t < a + 2) : ContDiffAt ℝ ∞ (aux_sym_1565 a) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  have hu : (a + 2 - t)⁻¹ ≠ 0 := inv_ne_zero hd
  exact contDiffAt_const.mul (aux_lem_24329.contDiffAt.comp t
    (((contDiffAt_const.sub contDiffAt_id).inv hd).log hu))

private lemma aux_lem_15980 {a K t : ℝ} (ht : t < a + 2) : ContDiffAt ℝ ∞ (auxDef_10021 a K) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  exact contDiffAt_const.mul (aux_lem_24329.contDiffAt.comp t
    (((contDiffAt_const.sub contDiffAt_id).inv hd).sub contDiffAt_const))

private lemma aux_eq_zero_lem_1505 {a t : ℝ} (ht : t ≤ a + 1) : aux_sym_1565 a t = 0 := by
  unfold aux_sym_1565
  rw [aux_eq_zero_lem_2005, mul_zero]
  rw [Real.log_inv, neg_nonpos]
  exact Real.log_nonneg (by linarith)

private lemma aux_eq_zero_lem_1956 {a K t : ℝ} (ht : t ≤ a) : auxDef_10021 a K t = 0 := by
  unfold auxDef_10021
  rw [aux_eq_zero_lem_2005, mul_zero]
  have h : (a + 2 - t)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
  linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]

private lemma aux_le_lem_4301 (a t : ℝ) : 0 ≤ aux_sym_1565 a t :=
  mul_nonneg zero_le_two (aux_le_lem_7673 _)

private lemma exp_le_lem_28 {a t : ℝ} (ht : t < a + 2) :
    ((a + 2 - t)⁻¹) ^ 2 ≤ Real.exp 2 * Real.exp (aux_sym_1565 a t) := by
  have hu : 0 < (a + 2 - t)⁻¹ := inv_pos.mpr (by linarith)
  have hk : aux_sym_1565 a t = 2 * integralDef_14 (Real.log (a + 2 - t)⁻¹) := rfl
  have hl := aux_le_lem_8350 (Real.log (a + 2 - t)⁻¹)
  calc ((a + 2 - t)⁻¹) ^ 2
      = Real.exp (Real.log (a + 2 - t)⁻¹) * Real.exp (Real.log (a + 2 - t)⁻¹) := by
        rw [Real.exp_log hu]; ring
    _ = Real.exp (Real.log (a + 2 - t)⁻¹ + Real.log (a + 2 - t)⁻¹) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 + aux_sym_1565 a t) := Real.exp_le_exp.mpr (by rw [hk]; linarith)
    _ = Real.exp 2 * Real.exp (aux_sym_1565 a t) := Real.exp_add _ _

private lemma aux_lem_8487 {a M t : ℝ} (hM : 0 ≤ M) (ht : t < a + 2) :
    let K := (8 * M + 4) / Real.smoothTransition (1 / 2)
    2 * aux_sym_1565 a t ≤ auxDef_10021 a K t ∧
    2 * deriv (aux_sym_1565 a) t ^ 2 * M ≤ deriv (auxDef_10021 a K) t ∧
    0 ≤ deriv (auxDef_10021 a K) t ∧ 0 ≤ deriv (deriv (auxDef_10021 a K)) t := by
  intro K
  have hc₀ : 0 < Real.smoothTransition (1 / 2) := Real.smoothTransition.pos_of_pos (by norm_num)
  have hK : 0 ≤ K := div_nonneg (by linarith) hc₀.le
  have hKc : K * Real.smoothTransition (1 / 2) = 8 * M + 4 := div_mul_cancel₀ _ hc₀.ne'
  set u := (a + 2 - t)⁻¹ with h_step_24134
  have hu : 0 < u := inv_pos.mpr (by linarith)
  set L := Real.log u with h_step_16739
  have h_step_3109 := Real.smoothTransition.nonneg (u - 1 / 2)
  have h_step_7901 := Real.smoothTransition.nonneg L
  have h_step_44963 := Real.smoothTransition.le_one L
  have hχ' : deriv (auxDef_10021 a K) t = K * (Real.smoothTransition (u - 1 / 2) * u ^ 2) :=
    (deriv_lem_32 ht).deriv
  have hκ' : deriv (aux_sym_1565 a) t = 2 * (Real.smoothTransition L * u) :=
    (deriv_log_lem_3 ht).deriv
  have h_step_18977 : 0 ≤ deriv (auxDef_10021 a K) t := by
    rw [hχ']; exact mul_nonneg hK (mul_nonneg h_step_3109 (sq_nonneg _))
  have aux_sym_398 : deriv (auxDef_10021 a K) =ᶠ[𝓝 t]
      fun s => K * (Real.smoothTransition ((a + 2 - s)⁻¹ - 1 / 2) * ((a + 2 - s)⁻¹) ^ 2) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (deriv_lem_32 hs).deriv
  have h_step_33362 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u - 1 / 2)) (u - 1 / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have hD := ((h_step_33362.comp t ((deriv_lem_17 ht).sub_const (1 / 2))).mul
    ((deriv_lem_17 ht).pow 2)).const_mul K
  have hmono := Real.smoothTransition.monotone.deriv_nonneg (x := u - 1 / 2)
  refine ⟨?_, ?_, h_step_18977, ?_⟩
  · by_cases h_step_25146 : L ≤ 0
    · rw [show aux_sym_1565 a t = 0 from by
        show 2 * integralDef_14 L = 0
        rw [aux_eq_zero_lem_2005 h_step_25146, mul_zero]]
      rw [mul_zero]
      exact mul_nonneg hK (aux_le_lem_7673 _)
    · have h_step_25146 := not_le.mp h_step_25146
      have hu1 : 1 ≤ u := by
        by_contra h
        exact absurd (Real.log_nonpos hu.le (not_le.mp h).le) (not_le.mpr h_step_25146)
      have h1 : integralDef_14 L ≤ L := aux_le_lem_9994 h_step_25146.le
      have h2 : L ≤ u - 1 := Real.log_le_sub_one_of_pos hu
      have h3 := aux_le_lem_6620 (c := 1 / 2) (x := u - 1 / 2) (by norm_num) (by linarith)
      have h4 : K * (Real.smoothTransition (1 / 2) * (u - 1 / 2 - 1 / 2)) ≤ K * integralDef_14 (u - 1 / 2) :=
        mul_le_mul_of_nonneg_left h3 hK
      have h5 : K * (Real.smoothTransition (1 / 2) * (u - 1 / 2 - 1 / 2)) = (8 * M + 4) * (u - 1) := by
        rw [← mul_assoc, hKc]; ring
      show 2 * (2 * integralDef_14 L) ≤ K * integralDef_14 (u - 1 / 2)
      nlinarith
  · rw [hκ', hχ']
    by_cases h_step_25146 : L ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos h_step_25146]
      simp only [zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg hK (mul_nonneg h_step_3109 (sq_nonneg _))
    · have h_step_25146 := not_le.mp h_step_25146
      have hu1 : 1 ≤ u := by
        by_contra h
        exact absurd (Real.log_nonpos hu.le (not_le.mp h).le) (not_le.mpr h_step_25146)
      have h_step_12413 : Real.smoothTransition (1 / 2) ≤ Real.smoothTransition (u - 1 / 2) :=
        Real.smoothTransition.monotone (by linarith)
      have hsq : Real.smoothTransition L ^ 2 ≤ 1 := pow_le_one₀ h_step_7901 h_step_44963
      have h1 : K * (Real.smoothTransition (1 / 2) * u ^ 2) ≤ K * (Real.smoothTransition (u - 1 / 2) * u ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_12413 (sq_nonneg _)) hK
      have h2 : K * (Real.smoothTransition (1 / 2) * u ^ 2) = (8 * M + 4) * u ^ 2 := by
        rw [← mul_assoc, hKc]
      have h3 : Real.smoothTransition L ^ 2 * (u ^ 2 * M) ≤ u ^ 2 * M :=
        mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) hM) hsq
      have h4 : 2 * (2 * (Real.smoothTransition L * u)) ^ 2 * M =
          8 * (Real.smoothTransition L ^ 2 * (u ^ 2 * M)) := by ring
      rw [h4]
      nlinarith [sq_nonneg u]
  · have hD' : HasDerivAt
        (fun s => K * (Real.smoothTransition ((a + 2 - s)⁻¹ - 1 / 2) * ((a + 2 - s)⁻¹) ^ 2)) _ t := hD
    rw [aux_sym_398.deriv_eq, hD'.deriv]
    refine mul_nonneg hK (add_nonneg ?_ ?_)
    · exact mul_nonneg (mul_nonneg hmono (sq_nonneg _)) (sq_nonneg _)
    · exact mul_nonneg (Real.smoothTransition.nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu.le _)) (sq_nonneg _))

variable {n : ℕ}

private lemma deriv_norm_le_lem_5 : ∃ B, ∀ x, ‖deriv Real.smoothTransition x‖ ≤ B := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  refine hcont.bounded_above_of_compact_support (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_)
  intro x hx
  rw [mem_Icc, not_and_or] at hx
  rcases hx with hx | hx
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (not_le.1 hx)] with z hz
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    rw [this.deriv_eq]
    simp
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds (not_le.1 hx)] with z hz
      exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
    rw [this.deriv_eq]
    simp

private lemma complex_deriv_le_of_compact_lem {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {ρ : AuxStruct22 n → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a : ℝ} (hS : IsCompact {y ∈ Ω | ρ y ≤ a + 2}) :
    ∃ (η : ℕ → AuxStruct22 n → ℝ) (b : ℝ), (∀ k, auxDef_8083 {y ∈ Ω | ρ y < a + 2} fun z => (η k z : ℂ)) ∧
      (∀ k z, η k z ∈ Icc (0 : ℝ) 1) ∧ ∀ y ∈ {y ∈ Ω | ρ y < a + 2},
        (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (aux_sym_1565 a (ρ y))) ∧
          ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1 := by
  obtain ⟨B, hB⟩ := deriv_norm_le_lem_5
  have h_step_43467 : ContinuousOn ρ Ω := hρ.continuousOn
  obtain ⟨B₁, hB₁⟩ := hS.exists_bound_of_continuousOn
    ((hρ.continuousOn_fderiv_of_isOpen h_step_54887 (by simp)).mono fun y (hy : y ∈ {y ∈ Ω | ρ y ≤ a + 2}) => hy.1)
  set U := {y ∈ Ω | ρ y < a + 2} with h_step_6651
  have hU : IsOpen U := h_step_43467.isOpen_inter_preimage h_step_54887 isOpen_Iio
  have hpos : ∀ y ∈ U, 0 < a + 2 - ρ y := fun y hy => by linarith [hy.2]
  have h_step_43135 : ∀ y ∈ U, ContDiffAt ℝ ∞ ρ y := fun y hy => (hρ y hy.1).contDiffAt (h_step_54887.mem_nhds hy.1)
  have aux_sym_5417 : ∀ y ∈ U, ContDiffAt ℝ ∞ (fun z => -Real.log (a + 2 - ρ z)) y := fun y hy =>
    ((contDiffAt_const.sub (h_step_43135 y hy)).log (hpos y hy).ne').neg
  obtain ⟨f, hfeq⟩ : ∃ f : ℕ → AuxStruct22 n → ℝ,
      ∀ k, f k = fun z => 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) := ⟨_, fun _ => rfl⟩
  have hf : ∀ k, ∀ y ∈ U, ContDiffAt ℝ ∞ (f k) y := fun k y hy => by
    rw [hfeq]
    exact contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp y ((aux_sym_5417 y hy).sub contDiffAt_const))
  obtain ⟨aux_sym_2312, hKc⟩ : ∃ aux_sym_2312 : ℕ → Set (AuxStruct22 n),
      ∀ k, aux_sym_2312 k = {y ∈ Ω | ρ y ≤ a + 2} ∩ ρ ⁻¹' Iic (a + 2 - Real.exp (-((k : ℝ) + 1))) := ⟨_, fun _ => rfl⟩
  have h_step_12622 : ∀ k, IsClosed (aux_sym_2312 k) := fun k => by
    rw [hKc]
    exact (h_step_43467.mono fun y (hy : y ∈ {y ∈ Ω | ρ y ≤ a + 2}) => hy.1).preimage_isClosed_of_isClosed
      hS.isClosed isClosed_Iic
  have h_step_45815 : ∀ k, IsCompact (aux_sym_2312 k) := fun k =>
    hS.of_isClosed_subset (h_step_12622 k) (by rw [hKc]; exact inter_subset_left)
  have hKU : ∀ k, aux_sym_2312 k ⊆ U := fun k y hy => by
    rw [hKc] at hy
    have h1 := Real.exp_pos (-((k : ℝ) + 1))
    have h2 : ρ y ≤ a + 2 - Real.exp (-((k : ℝ) + 1)) := hy.2
    exact ⟨hy.1.1, by linarith⟩
  obtain ⟨η, h_step_13428⟩ : ∃ η : ℕ → AuxStruct22 n → ℝ, ∀ k, η k = U.indicator (f k) := ⟨_, fun _ => rfl⟩
  have aux_sym_6647 : ∀ k z, z ∉ aux_sym_2312 k → η k z = 0 := by
    intro k z hz
    rw [h_step_13428]
    by_cases h_step_25586 : z ∈ U
    · rw [Set.indicator_of_mem h_step_25586, hfeq]
      have hlt : a + 2 - Real.exp (-((k : ℝ) + 1)) < ρ z := by
        by_contra h
        rw [hKc] at hz
        exact hz ⟨⟨h_step_25586.1, h_step_25586.2.le⟩, not_lt.1 h⟩
      have h1 : a + 2 - ρ z < Real.exp (-((k : ℝ) + 1)) := by linarith
      have h2 : Real.log (a + 2 - ρ z) < -((k : ℝ) + 1) := (Real.log_lt_iff_lt_exp (hpos z h_step_25586)).2 h1
      show 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) = 0
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    · simp [h_step_25586]
  have h_step_31929 : ∀ k, ∀ y ∈ U, η k =ᶠ[𝓝 y] f k := fun k y hy => by
    filter_upwards [hU.mem_nhds hy] with z hz
    rw [h_step_13428]
    exact Set.indicator_of_mem hz _
  have h_step_50076 : ∀ k, ContDiff ℝ ∞ (η k) := by
    intro k
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact (hf k z hz).congr_of_eventuallyEq (h_step_31929 k z hz)
    · have h_step_43403 : z ∉ aux_sym_2312 k := fun h => hz (hKU k h)
      have : η k =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(h_step_12622 k).isOpen_compl.mem_nhds h_step_43403] with w hw
        exact aux_sym_6647 k w hw
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨η, B ^ 2 * B₁ ^ 2 * Real.exp 2, fun k => ⟨?_, ?_, ?_⟩, fun k z => ?_, fun y hy => ⟨fun k => ?_, ?_⟩⟩
  · simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp (h_step_50076 k)
  · exact HasCompactSupport.intro (h_step_45815 k) fun z hz => by simp [aux_sym_6647 k z hz]
  · refine (closure_minimal ?_ (h_step_12622 k)).trans (hKU k)
    intro z hz
    by_contra h_step_43403
    exact hz (by simp [aux_sym_6647 k z h_step_43403])
  · rw [h_step_13428]
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz, hfeq]
      exact ⟨by linarith [Real.smoothTransition.le_one (-Real.log (a + 2 - ρ z) - k)],
        by linarith [Real.smoothTransition.nonneg (-Real.log (a + 2 - ρ z) - k)]⟩
    · simp [hz]
  · have h_step_25798 : HasFDerivAt ρ (fderiv ℝ ρ y) y := ((h_step_43135 y hy).differentiableAt (by simp)).hasFDerivAt
    have hL : HasFDerivAt (fun z => -Real.log (a + 2 - ρ z)) (-((a + 2 - ρ y)⁻¹ • (0 - fderiv ℝ ρ y))) y :=
      (((hasFDerivAt_const (a + 2) y).sub h_step_25798).log (hpos y hy).ne').neg
    have hF : HasFDerivAt (f k) (-(deriv Real.smoothTransition (-Real.log (a + 2 - ρ y) - k) •
        -((a + 2 - ρ y)⁻¹ • (0 - fderiv ℝ ρ y)))) y := by
      rw [hfeq]
      exact (((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt y
        (hL.sub_const (k : ℝ))).const_sub 1
    have hu : 0 < (a + 2 - ρ y)⁻¹ := inv_pos.2 (hpos y hy)
    have hnorm : ‖fderiv ℝ (η k) y‖ ≤ B * ((a + 2 - ρ y)⁻¹ * B₁) := by
      rw [(h_step_31929 k y hy).fderiv_eq, hF.fderiv]
      simp only [norm_neg, norm_smul, zero_sub, Real.norm_eq_abs, abs_of_pos hu]
      have h1 := hB (-Real.log (a + 2 - ρ y) - k)
      have h2 : ‖fderiv ℝ ρ y‖ ≤ B₁ := hB₁ y ⟨hy.1, hy.2.le⟩
      rw [Real.norm_eq_abs] at h1
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hu.le) (mul_nonneg hu.le (norm_nonneg _)) hB0
    have hsq := exp_le_lem_28 (a := a) (t := ρ y) hy.2
    calc ‖fderiv ℝ (η k) y‖ ^ 2 ≤ (B * ((a + 2 - ρ y)⁻¹ * B₁)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = B ^ 2 * B₁ ^ 2 * ((a + 2 - ρ y)⁻¹) ^ 2 := by ring
      _ ≤ B ^ 2 * B₁ ^ 2 * (Real.exp 2 * Real.exp (aux_sym_1565 a (ρ y))) := by gcongr
      _ = B ^ 2 * B₁ ^ 2 * Real.exp 2 * Real.exp (aux_sym_1565 a (ρ y)) := by ring
  · obtain ⟨k₀, hk₀⟩ := exists_nat_gt (-Real.log (a + 2 - ρ y))
    refine ⟨k₀, ?_⟩
    filter_upwards [hU.mem_nhds hy, (aux_sym_5417 y hy).continuousAt.eventually_lt continuousAt_const hk₀]
      with z hz aux_sym_6646 k hk
    have hzk' : -Real.log (a + 2 - ρ z) < k₀ := aux_sym_6646
    have h_step_3248 : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    rw [h_step_13428, Set.indicator_of_mem hz, hfeq]
    show 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) = 1
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring

private lemma lt_of_compact_exp_lem {U S : Set (AuxStruct22 n)} (hU : IsOpen U) (hUS : U ⊆ S) (hS : IsCompact S)
    {f w : AuxStruct22 n → ℝ} {C : ℝ} (h : ∀ y ∈ U, f y * Real.exp (-w y) ≤ C) : aux_sym_127 U f w < ⊤ := by
  unfold aux_sym_127
  calc ∫⁻ y in U, ENNReal.ofReal (f y * Real.exp (-w y))
      ≤ ∫⁻ _ in U, ENNReal.ofReal C :=
        setLIntegral_mono' hU.measurableSet fun y hy => ENNReal.ofReal_le_ofReal (h y hy)
    _ = ENNReal.ofReal C * volume U := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono hUS).trans_lt hS.measure_lt_top)

private lemma le_of_measurable_exp_lem {U V : Set (AuxStruct22 n)} (hU : MeasurableSet U) (hUV : U ⊆ V)
    {f f' w w' : AuxStruct22 n → ℝ} (h : ∀ y ∈ U, f y * Real.exp (-w y) ≤ f' y * Real.exp (-w' y)) :
    aux_sym_127 U f w ≤ aux_sym_127 V f' w' :=
  (setLIntegral_mono' hU fun y hy => ENNReal.ofReal_le_ofReal (h y hy)).trans (lintegral_mono_set hUV)

theorem aux_lem_17593 : AuxNs2622 := by
  intro hL hT n Ω Q g F φ₀ h_step_54887 hQ h_step_22301 hD
  obtain ⟨h_step_25281, ρ₀, h_step_8417, h_step_31500, h_step_36037⟩ := h_step_54887
  obtain ⟨hg, hφ₀, hF, h_step_6291⟩ := hD
  have hρ : ContDiffOn ℝ ∞ (fun z => ρ₀ z + aux_sym_1914 z) Ω := h_step_8417.add aux_lem_2878.contDiffOn
  have h_step_43467 : ContinuousOn (fun z => ρ₀ z + aux_sym_1914 z) Ω := hρ.continuousOn
  obtain ⟨a, ha⟩ : ∃ a, ∀ y ∈ Q, ρ₀ y + aux_sym_1914 y ≤ a := by
    obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn (h_step_43467.mono h_step_22301)
    exact ⟨C, fun y hy => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC y hy)⟩
  have hS : IsCompact {y ∈ Ω | ρ₀ y + aux_sym_1914 y ≤ a + 2} := by
    have hK := h_step_36037 (a + 2)
    have h_step_26927 : {y ∈ Ω | ρ₀ y + aux_sym_1914 y ≤ a + 2} =
        {y ∈ Ω | ρ₀ y ≤ a + 2} ∩ (fun z => ρ₀ z + aux_sym_1914 z) ⁻¹' Iic (a + 2) := by
      ext y
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by linarith [aux_sym_6697 y]⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
    rw [h_step_26927]
    exact hK.of_isClosed_subset ((h_step_43467.mono fun y hy => hy.1).preimage_isClosed_of_isClosed hK.isClosed
      isClosed_Iic) inter_subset_left
  set Ω' : Set (AuxStruct22 n) := {y ∈ Ω | ρ₀ y + aux_sym_1914 y < a + 2} with h_step_19775
  have h_step_52952 : IsOpen Ω' := h_step_43467.isOpen_inter_preimage h_step_25281 isOpen_Iio
  have h_step_53325 : Ω' ⊆ Ω := fun y hy => hy.1
  have h_step_52705 : Ω' ⊆ {y ∈ Ω | ρ₀ y + aux_sym_1914 y ≤ a + 2} := fun y hy => ⟨hy.1, hy.2.le⟩
  have h_step_30746 : Q ⊆ Ω' := fun y hy => ⟨h_step_22301 hy, by linarith [ha y hy]⟩
  obtain ⟨M₀, h_step_7816⟩ := hS.exists_bound_of_continuousOn
    ((continuous_of_complex_lem_16 h_step_25281 (ofRealCLM.contDiff.comp_contDiffOn hρ)).1.mono fun y hy => hy.1)
  set M := max M₀ 0 with h_step_20107
  have hM : 0 ≤ M := le_max_right _ _
  have hMb : ∀ y ∈ Ω', aux_sym_1914 (fun j => aux_sym_310 (fun z => ((ρ₀ z + aux_sym_1914 z : ℝ) : ℂ)) y (aux_decl_1015 j)) ≤ M := by
    intro y hy
    have := h_step_7816 y (h_step_52705 hy)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  set K := (8 * M + 4) / Real.smoothTransition (1 / 2) with h_step_23840
  have hwc : ∀ y ∈ Ω', 2 * aux_sym_1565 a (ρ₀ y + aux_sym_1914 y) ≤ auxDef_10021 a K (ρ₀ y + aux_sym_1914 y) ∧
      2 * deriv (aux_sym_1565 a) (ρ₀ y + aux_sym_1914 y) ^ 2 * M ≤ deriv (auxDef_10021 a K) (ρ₀ y + aux_sym_1914 y) ∧
      0 ≤ deriv (auxDef_10021 a K) (ρ₀ y + aux_sym_1914 y) ∧
      0 ≤ deriv (deriv (auxDef_10021 a K)) (ρ₀ y + aux_sym_1914 y) := fun y hy => aux_lem_8487 hM hy.2
  have h_step_2562 : ∀ y ∈ Ω, ContDiffAt ℝ ∞ (fun z => ρ₀ z + aux_sym_1914 z) y := fun y hy =>
    (hρ y hy).contDiffAt (h_step_25281.mem_nhds hy)
  have hψ : ContDiffOn ℝ ∞ (fun z => aux_sym_1565 a (ρ₀ z + aux_sym_1914 z)) Ω' := fun y hy =>
    (ContDiffAt.comp (g := aux_sym_1565 a) y (aux_lem_14737 (a := a) hy.2) (h_step_2562 y hy.1)).contDiffWithinAt
  have hχ : ContDiffOn ℝ ∞ (fun z => auxDef_10021 a K (ρ₀ z + aux_sym_1914 z)) Ω' := fun y hy =>
    (ContDiffAt.comp (g := auxDef_10021 a K) y (aux_lem_15980 (a := a) hy.2) (h_step_2562 y hy.1)).contDiffWithinAt
  have hφ : ContDiffOn ℝ ∞ (fun z => φ₀ z + auxDef_10021 a K (ρ₀ z + aux_sym_1914 z)) Ω' :=
    (hφ₀.mono h_step_53325).add hχ
  have h_step_36215 : AuxNs4074 Ω' g F φ₀ :=
    ⟨hg.mono h_step_53325, hφ₀.mono h_step_53325, hF.mono h_step_53325, fun y hy => h_step_6291 y (h_step_53325 hy)⟩
  have h_step_2902 : ∀ y ∈ Ω', ∀ v, aux_sym_3547 φ₀ y v + 2 * aux_sym_1914 (fun j => aux_sym_310 (fun z =>
      ((aux_sym_1565 a (ρ₀ z + aux_sym_1914 z) : ℝ) : ℂ)) y (aux_decl_1015 j)) * aux_sym_1914 v ≤
        aux_sym_3547 (fun z => φ₀ z + auxDef_10021 a K (ρ₀ z + aux_sym_1914 z)) y v := by
    intro y hy v
    have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by simp
    have h_step_16610 : ContDiffAt ℝ ∞ ρ₀ y := (h_step_8417 y hy.1).contDiffAt (h_step_25281.mem_nhds hy.1)
    have h_step_10402 : ContDiffAt ℝ ∞ φ₀ y := (hφ₀ y hy.1).contDiffAt (h_step_25281.mem_nhds hy.1)
    have h_step_12398 : ContDiffAt ℝ ∞ (auxDef_10021 a K) (ρ₀ y + aux_sym_1914 y) := aux_lem_15980 (a := a) hy.2
    have e1 : aux_sym_3547 (fun z => φ₀ z + auxDef_10021 a K (ρ₀ z + aux_sym_1914 z)) y v =
        aux_sym_3547 φ₀ y v + aux_sym_3547 (auxDef_10021 a K ∘ fun z => ρ₀ z + aux_sym_1914 z) y v :=
      aux_eq_lem_15540 (g := auxDef_10021 a K ∘ fun z => ρ₀ z + aux_sym_1914 z) (h_step_10402.of_le h2)
        ((ContDiffAt.comp (g := auxDef_10021 a K) y h_step_12398 (h_step_2562 y hy.1)).of_le h2) v
    have e2 := hL.2.2.1 (AuxStruct22 n) (auxDef_10021 a K) (fun z => ρ₀ z + aux_sym_1914 z) y v ((h_step_2562 y hy.1).of_le h2)
      (h_step_12398.of_le h2)
    have aux_sym_7858 : aux_sym_3547 (fun z => ρ₀ z + aux_sym_1914 z) y v = aux_sym_3547 ρ₀ y v + aux_sym_3547 aux_sym_1914 y v :=
      aux_eq_lem_15540 (h_step_16610.of_le h2) (aux_lem_2878.contDiffAt.of_le h2) v
    have aux_sym_755 : aux_sym_3547 aux_sym_1914 y v = aux_sym_1914 v := (hL.2.2.2 n y v).1
    have h_step_48898 : 0 ≤ aux_sym_3547 ρ₀ y v := h_step_31500 y hy.1 v
    have hdψ : aux_sym_1914 (fun j => aux_sym_310 (fun z => ((aux_sym_1565 a (ρ₀ z + aux_sym_1914 z) : ℝ) : ℂ)) y (aux_decl_1015 j)) =
        deriv (aux_sym_1565 a) (ρ₀ y + aux_sym_1914 y) ^ 2 *
          aux_sym_1914 (fun j => aux_sym_310 (fun z => ((ρ₀ z + aux_sym_1914 z : ℝ) : ℂ)) y (aux_decl_1015 j)) := by
      rw [← complex_eq_lem_647]
      congr 1
      funext j
      exact complex_eq_of_deriv_norm_lem ((h_step_2562 y hy.1).differentiableAt (by simp))
        ((aux_lem_14737 hy.2).differentiableAt (by simp)).hasDerivAt (aux_decl_1015 j)
    obtain ⟨-, aux_sym_5848, h_step_26305, h_step_18870⟩ := hwc y hy
    have h_step_54427 := hMb y hy
    have aux_sym_6589 := aux_sym_6697 v
    have hd := aux_sym_6697 (fun j => aux_sym_310 (fun z => ((ρ₀ z + aux_sym_1914 z : ℝ) : ℂ)) y (aux_decl_1015 j))
    rw [e1, e2, aux_sym_7858, aux_sym_755, hdψ]
    set κ' := deriv (aux_sym_1565 a) (ρ₀ y + aux_sym_1914 y)
    set χ' := deriv (auxDef_10021 a K) (ρ₀ y + aux_sym_1914 y)
    have h5 : 2 * (κ' ^ 2 * aux_sym_1914 (fun j => aux_sym_310 (fun z => ((ρ₀ z + aux_sym_1914 z : ℝ) : ℂ)) y (aux_decl_1015 j))) ≤ χ' := by
      nlinarith [sq_nonneg κ']
    have aux_sym_10106 := mul_le_mul_of_nonneg_right h5 aux_sym_6589
    have h7 : 0 ≤ deriv (deriv (auxDef_10021 a K)) (ρ₀ y + aux_sym_1914 y) *
        ‖aux_sym_310 (fun z => ((ρ₀ z + aux_sym_1914 z : ℝ) : ℂ)) y v‖ ^ 2 := mul_nonneg h_step_18870 (by positivity)
    nlinarith [mul_nonneg h_step_26305 h_step_48898]
  obtain ⟨η, b, h_step_21851, h_step_29774, h_step_20807⟩ := complex_deriv_le_of_compact_lem h_step_25281 hρ hS
  have h_step_39268 : ∀ y, ((fun z => φ₀ z + auxDef_10021 a K (ρ₀ z + aux_sym_1914 z)) -
      2 • fun z => aux_sym_1565 a (ρ₀ z + aux_sym_1914 z)) y =
        φ₀ y + (auxDef_10021 a K (ρ₀ y + aux_sym_1914 y) - 2 * aux_sym_1565 a (ρ₀ y + aux_sym_1914 y)) := by
    intro y
    simp only [Pi.sub_apply, two_smul, Pi.add_apply]
    ring
  have h_step_14254 : ∀ y, ((fun z => φ₀ z + auxDef_10021 a K (ρ₀ z + aux_sym_1914 z)) -
      fun z => aux_sym_1565 a (ρ₀ z + aux_sym_1914 z)) y =
        φ₀ y + (auxDef_10021 a K (ρ₀ y + aux_sym_1914 y) - aux_sym_1565 a (ρ₀ y + aux_sym_1914 y)) := by
    intro y
    simp only [Pi.sub_apply]
    ring
  have aux_sym_3898 : ∀ y ∈ Ω', 0 ≤ auxDef_10021 a K (ρ₀ y + aux_sym_1914 y) - 2 * aux_sym_1565 a (ρ₀ y + aux_sym_1914 y) ∧
      0 ≤ auxDef_10021 a K (ρ₀ y + aux_sym_1914 y) - aux_sym_1565 a (ρ₀ y + aux_sym_1914 y) := by
    intro y hy
    have h1 := (hwc y hy).1
    have h2 := aux_le_lem_4301 a (ρ₀ y + aux_sym_1914 y)
    constructor <;> linarith
  have aux_sym_8786 : ContinuousOn (fun y => ‖g y‖ ^ 2 * Real.exp (-φ₀ y)) Ω :=
    (hg.continuousOn.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn hφ₀.continuousOn.neg)
  obtain ⟨C₁, hC₁⟩ := hS.exists_bound_of_continuousOn (aux_sym_8786.mono fun y hy => hy.1)
  have hdc : ContinuousOn (fun y => (aux_sym_1914 fun j => aux_sym_1609 g y (aux_decl_1015 j)) * Real.exp (-φ₀ y)) Ω :=
    (continuous_of_complex_lem_16 h_step_25281 hg).2.mul (Real.continuous_exp.comp_continuousOn hφ₀.continuousOn.neg)
  obtain ⟨C₂, hC₂⟩ := hS.exists_bound_of_continuousOn (hdc.mono fun y hy => hy.1)
  have hm1 : aux_sym_127 Ω' (fun y => ‖g y‖ ^ 2) ((fun z => φ₀ z + auxDef_10021 a K (ρ₀ z + aux_sym_1914 z)) -
      2 • fun z => aux_sym_1565 a (ρ₀ z + aux_sym_1914 z)) < ⊤ := by
    refine lt_of_compact_exp_lem (C := C₁) h_step_52952 h_step_52705 hS fun y hy => ?_
    rw [h_step_39268]
    calc ‖g y‖ ^ 2 * Real.exp (-(φ₀ y + (auxDef_10021 a K (ρ₀ y + aux_sym_1914 y) - 2 * aux_sym_1565 a (ρ₀ y + aux_sym_1914 y))))
        ≤ ‖g y‖ ^ 2 * Real.exp (-φ₀ y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(aux_sym_3898 y hy).1])) (by positivity)
      _ ≤ C₁ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC₁ y (h_step_52705 hy))
  have aux_sym_3668 : aux_sym_127 Ω' (fun y => aux_sym_1914 fun j => aux_sym_1609 g y (aux_decl_1015 j))
      ((fun z => φ₀ z + auxDef_10021 a K (ρ₀ z + aux_sym_1914 z)) - fun z => aux_sym_1565 a (ρ₀ z + aux_sym_1914 z)) < ⊤ := by
    refine lt_of_compact_exp_lem (C := C₂) h_step_52952 h_step_52705 hS fun y hy => ?_
    rw [h_step_14254]
    calc (aux_sym_1914 fun j => aux_sym_1609 g y (aux_decl_1015 j)) *
          Real.exp (-(φ₀ y + (auxDef_10021 a K (ρ₀ y + aux_sym_1914 y) - aux_sym_1565 a (ρ₀ y + aux_sym_1914 y))))
        ≤ (aux_sym_1914 fun j => aux_sym_1609 g y (aux_decl_1015 j)) * Real.exp (-φ₀ y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(aux_sym_3898 y hy).2])) (aux_sym_6697 _)
      _ ≤ C₂ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC₂ y (h_step_52705 hy))
  obtain ⟨h, hh, h_step_42243⟩ := hT n Ω' g F φ₀ (fun z => φ₀ z + auxDef_10021 a K (ρ₀ z + aux_sym_1914 z))
    (fun z => aux_sym_1565 a (ρ₀ z + aux_sym_1914 z)) h_step_52952 h_step_36215 hφ hψ h_step_2902 ⟨η, b, h_step_21851, h_step_29774, h_step_20807⟩ hm1 aux_sym_3668
  refine ⟨h, hh.mono (interior_subset.trans h_step_30746), ?_⟩
  have h_step_37359 : ∀ y ∈ Q, auxDef_10021 a K (ρ₀ y + aux_sym_1914 y) - 2 * aux_sym_1565 a (ρ₀ y + aux_sym_1914 y) = 0 := by
    intro y hy
    rw [aux_eq_zero_lem_1956 (ha y hy), aux_eq_zero_lem_1505 (by linarith [ha y hy])]
    ring
  calc aux_sym_127 (interior Q) (fun y => ‖g y - h y‖ ^ 2) φ₀
      ≤ aux_sym_127 Ω' (fun y => ‖g y - h y‖ ^ 2) ((fun z => φ₀ z + auxDef_10021 a K (ρ₀ z + aux_sym_1914 z)) -
          2 • fun z => aux_sym_1565 a (ρ₀ z + aux_sym_1914 z)) := by
        refine le_of_measurable_exp_lem isOpen_interior.measurableSet (interior_subset.trans h_step_30746) fun y hy => ?_
        rw [h_step_39268, h_step_37359 y (interior_subset hy), add_zero]
    _ ≤ 2 * aux_sym_127 Ω' F ((fun z => φ₀ z + auxDef_10021 a K (ρ₀ z + aux_sym_1914 z)) -
          2 • fun z => aux_sym_1565 a (ρ₀ z + aux_sym_1914 z)) := h_step_42243
    _ ≤ 2 * aux_sym_127 Ω F φ₀ := by
        gcongr
        refine le_of_measurable_exp_lem h_step_52952.measurableSet h_step_53325 fun y hy => ?_
        rw [h_step_39268]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(aux_sym_3898 y hy).1]))
          (h_step_6291 y (h_step_53325 hy)).1

end aux_sym_5167.AuxNs5459
