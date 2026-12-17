import Proofs.NumberField.NumberFieldPolyFinrank11

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial Filter Topology Finset

theorem tendsto_nhds_eq_of_complex_lem_2 {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ m ∈ range M, z ^ m) atTop
      (𝓝 (if z = 1 then 1 else 0)) := by
  split_ifs with h
  · subst h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with M hM
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Complex.real_smul]
    push_cast
    rw [inv_mul_cancel₀ (by exact_mod_cast hM')]
  · have hb : ∀ M : ℕ, ‖∑ m ∈ range M, z ^ m‖ ≤ 2 / ‖z - 1‖ := by
      intro M
      rw [geom_sum_eq h, norm_div]
      gcongr
      calc ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz]; norm_num
    refine squeeze_zero_norm (a := fun M : ℕ => (M : ℝ)⁻¹ * (2 / ‖z - 1‖)) (fun M => ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hb M) (by positivity)
    · simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 / ‖z - 1‖)

theorem tendsto_nhds_eq_of_complex_lem {ι : Type*} (t : Finset ι) (c z : ι → ℂ)
    (hz : ∀ i ∈ t, ‖z i‖ = 1) :
    Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ m ∈ range M, ∑ i ∈ t, c i * z i ^ m) atTop
      (𝓝 (∑ i ∈ t, if z i = 1 then c i else 0)) := by
  have h : ∀ M : ℕ, (M : ℝ)⁻¹ • ∑ m ∈ range M, ∑ i ∈ t, c i * z i ^ m =
      ∑ i ∈ t, c i * ((M : ℝ)⁻¹ • ∑ m ∈ range M, z i ^ m) := by
    intro M
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, mul_smul_comm]
  simp_rw [h]
  refine tendsto_finsetSum _ fun i hi => ?_
  have := (tendsto_nhds_eq_of_complex_lem_2 (hz i hi)).const_mul (c i)
  convert this using 2
  split_ifs <;> simp

theorem complex_tendsto_of_poly_lem_2 {P : ℂ[X]} {e : ℕ} (h : P.natDegree ≤ e) :
    Tendsto (fun m : ℕ => P.eval (m : ℂ) / (m : ℂ) ^ e) atTop (𝓝 (P.coeff e)) := by
  have hsum : Tendsto (fun m : ℕ => ∑ j ∈ range (e + 1), P.coeff j * ((m : ℂ)⁻¹) ^ (e - j))
      atTop (𝓝 (∑ j ∈ range (e + 1), P.coeff j * (0 : ℂ) ^ (e - j))) :=
    tendsto_finsetSum _ fun j _ => (tendsto_inv_atTop_nhds_zero_nat.pow _).const_mul _
  have aux_sym_1515 : ∑ j ∈ range (e + 1), P.coeff j * (0 : ℂ) ^ (e - j) = P.coeff e := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro j hj aux_sym_8036
      have : e - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simp [zero_pow this]
    · intro he
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self e)) he
  rw [aux_sym_1515] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h), Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h_step_48618 : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit : (m : ℂ) ^ e = (m : ℂ) ^ j * (m : ℂ) ^ (e - j) := by
    rw [← pow_add, Nat.add_sub_cancel' h_step_48618]
  rw [inv_pow, mul_div_assoc, hsplit, div_mul_eq_div_div, div_self (pow_ne_zero _ hm'), one_div]

theorem complex_tendsto_of_poly_lem_3 {P : ℂ[X]} {z : ℂ} (hz : ‖z‖ < 1) (e : ℕ) :
    Tendsto (fun m : ℕ => P.eval (m : ℂ) * z ^ m / (m : ℂ) ^ e) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => P.eval (m : ℂ) * z ^ m) atTop (𝓝 0) := by
    have aux_sym_4200 : ∀ m : ℕ, P.eval (m : ℂ) * z ^ m =
        ∑ j ∈ range (P.natDegree + 1), P.coeff j * ((m : ℂ) ^ j * z ^ m) := by
      intro m
      rw [eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [aux_sym_4200]
    rw [show (0 : ℂ) = ∑ j ∈ range (P.natDegree + 1), P.coeff j * 0 by simp]
    refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := tendsto_pow_const_mul_const_pow_of_abs_lt_one j
      (r := ‖z‖) (by rwa [abs_of_nonneg (norm_nonneg z)])
    simpa [norm_mul, norm_pow, Complex.norm_natCast] using this
  refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp h1)
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [norm_div]
  apply div_le_self (norm_nonneg _)
  rw [norm_pow, Complex.norm_natCast]
  exact one_le_pow₀ (by exact_mod_cast hm)

theorem poly_complex_eq_lem_6 {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hinj : Function.Injective β) (hβ : ∀ i, β i ≠ 0) (hQ : ∀ i, Q i ≠ 0)
    (h_step_38824 : ∀ m : ℕ, (expPolySum_2 β Q m).im = 0) (hs : 0 < s) (h_step_53176 : ¬IsOscillatingClass2 β Q) :
    ∃ i, β i = (aux_sym_10675 β : ℂ) ∧ (Q i).natDegree = dominantDegree_2 β Q := by
  obtain ⟨ρ, h_step_44124⟩ : ∃ ρ, aux_sym_10675 β = ρ := ⟨_, rfl⟩
  obtain ⟨e, h_step_43349⟩ : ∃ e, dominantDegree_2 β Q = e := ⟨_, rfl⟩
  rw [h_step_44124, h_step_43349]
  have hle : ∀ i, ‖β i‖ ≤ ρ := fun i => by
    rw [← h_step_44124, aux_sym_10675]
    have := Finset.le_sup (f := fun i => ‖β i‖₊) (Finset.mem_univ i)
    calc ‖β i‖ = ((‖β i‖₊ : NNReal) : ℝ) := (coe_nnnorm _).symm
      _ ≤ _ := NNReal.coe_le_coe.mpr this
  obtain ⟨i0, -, aux_sym_8999⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hs⟩⟩) fun i => ‖β i‖₊
  have h_step_43689 : ‖β i0‖ = ρ := by
    rw [← h_step_44124, aux_sym_10675, aux_sym_8999, coe_nnnorm]
  have hρ : 0 < ρ := h_step_43689 ▸ norm_pos_iff.mpr (hβ i0)
  have h_step_42259 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hD : dominantIndices_2 β = Finset.univ.filter fun i => ‖β i‖ = ρ := by
    rw [dominantIndices_2, h_step_44124]
  have hmem : ∀ i, i ∈ dominantIndices_2 β ↔ ‖β i‖ = ρ := fun i => by
    rw [hD, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ i)
  obtain ⟨aux_sym_3336, h_step_35094, hj0⟩ := Finset.exists_mem_eq_sup (dominantIndices_2 β)
    ⟨i0, (hmem i0).mpr h_step_43689⟩ fun i => (Q i).natDegree
  have he0 : (Q aux_sym_3336).natDegree = e := by
    rw [← hj0, ← h_step_43349, dominantDegree_2]
  have aux_sym_8921 : ∀ i ∈ dominantIndices_2 β, (Q i).natDegree ≤ e := fun i hi => by
    rw [← h_step_43349, dominantDegree_2]
    exact Finset.le_sup (f := fun i => (Q i).natDegree) hi
  obtain ⟨ω, hω⟩ : ∃ ω : Fin s → ℂ, ∀ i, ω i = β i / ρ := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin s → ℂ, ∀ i, c i = (Q i).coeff e := ⟨_, fun _ => rfl⟩
  obtain ⟨S, h_step_38171⟩ : ∃ S : ℕ → ℂ, ∀ m, S m = ∑ i ∈ dominantIndices_2 β, c i * ω i ^ m :=
    ⟨_, fun _ => rfl⟩
  have h_step_50565 : ∀ i, ‖ω i‖ = ‖β i‖ / ρ := fun i => by
    rw [hω, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have h_step_39489 : ∀ i ∈ dominantIndices_2 β, ‖ω i‖ = 1 := fun i hi => by
    rw [h_step_50565, (hmem i).mp hi, div_self hρ.ne']
  have h_step_17356 : ∀ i ∉ dominantIndices_2 β, ‖ω i‖ < 1 := fun i hi => by
    rw [h_step_50565, div_lt_one hρ]
    exact lt_of_le_of_ne (hle i) fun h => hi ((hmem i).mpr h)
  have h_step_18208 : ∀ i m, β i ^ m = (ρ : ℂ) ^ m * ω i ^ m := fun i m => by
    rw [← mul_pow, hω]
    congr 1
    field_simp
  have hS : ∀ m : ℕ, dominantLeadInternal β Q m = ρ ^ m * (S m).re := by
    intro m
    have h : ∑ i ∈ dominantIndices_2 β, (Q i).coeff e * β i ^ m = ((ρ ^ m : ℝ) : ℂ) * S m := by
      rw [h_step_38171, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h_step_18208, hc]
      push_cast
      ring
    rw [dominantLeadInternal, h_step_43349, h, Complex.re_ofReal_mul]
  have aux_sym_8919 : ∀ m : ℕ, 0 ≤ (S m).re := by
    intro m
    have h0 : 0 ≤ dominantLeadInternal β Q m := not_lt.mp fun h => h_step_53176 ⟨m, h⟩
    rw [hS] at h0
    exact (mul_nonneg_iff_of_pos_left (pow_pos hρ m)).mp h0
  have h_step_31675 : ∀ m : ℕ, (∑ i, (Q i).eval (m : ℂ) * ω i ^ m / (m : ℂ) ^ e).im = 0 := by
    intro m
    have h : ∑ i, (Q i).eval (m : ℂ) * ω i ^ m / (m : ℂ) ^ e =
        expPolySum_2 β Q m / (((m : ℝ) ^ e * ρ ^ m : ℝ) : ℂ) := by
      rw [expPolySum_2, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h_step_18208, show (Q i).eval (m : ℂ) * ((ρ : ℂ) ^ m * ω i ^ m) =
        (Q i).eval (m : ℂ) * ω i ^ m * (ρ : ℂ) ^ m by ring]
      push_cast
      rw [mul_div_mul_right _ _ (pow_ne_zero m h_step_42259)]
    rw [h, Complex.div_ofReal_im, h_step_38824 m, zero_div]
  have hdiff : Tendsto (fun m : ℕ => ∑ i, ((Q i).eval (m : ℂ) * ω i ^ m / (m : ℂ) ^ e -
      if i ∈ dominantIndices_2 β then c i * ω i ^ m else 0)) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ _i : Fin s, (0 : ℂ) by simp]
    refine tendsto_finsetSum _ fun i _ => ?_
    split_ifs with hi
    · have h1 := (complex_tendsto_of_poly_lem_2 (aux_sym_8921 i hi)).sub_const (c i)
      rw [← hc, sub_self] at h1
      rw [tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
      refine h1.congr fun m => ?_
      rw [show (Q i).eval (m : ℂ) * ω i ^ m / (m : ℂ) ^ e - c i * ω i ^ m =
        ((Q i).eval (m : ℂ) / (m : ℂ) ^ e - c i) * ω i ^ m by ring, norm_mul, norm_pow,
        h_step_39489 i hi, one_pow, mul_one]
    · simpa using complex_tendsto_of_poly_lem_3 (P := Q i) (h_step_17356 i hi) e
  have aux_sym_6739 : Tendsto (fun m : ℕ => (S m).im) atTop (𝓝 0) := by
    have h := ((Complex.continuous_im.tendsto 0).comp hdiff).neg
    rw [Complex.zero_im, neg_zero] at h
    refine h.congr fun m => ?_
    rw [Function.comp_apply, Finset.sum_sub_distrib, Complex.sub_im, h_step_31675 m, zero_sub,
      neg_neg, Finset.sum_ite_mem, Finset.univ_inter, h_step_38171]
  have key : ∃ i, β i = (ρ : ℂ) ∧ c i ≠ 0 := by
    by_contra hno
    have hA : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ m ∈ range M, S m) atTop (𝓝 0) := by
      have h := tendsto_nhds_eq_of_complex_lem (dominantIndices_2 β) c ω h_step_39489
      have hz : ∑ i ∈ dominantIndices_2 β, (if ω i = 1 then c i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with h1
        · rw [hω, div_eq_one_iff_eq h_step_42259] at h1
          exact by_contra fun hci => hno ⟨i, h1, hci⟩
        · rfl
      rw [hz] at h
      simp_rw [h_step_38171]
      exact h
    have hB : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ m ∈ range M, (S m).re) atTop (𝓝 0) := by
      have h := (Complex.continuous_re.tendsto 0).comp hA
      rw [Complex.zero_re] at h
      refine h.congr fun M => ?_
      rw [Function.comp_apply, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_sum]
    have hC : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ m ∈ range M, |(S m).im|) atTop (𝓝 0) := by
      have h := aux_sym_6739.abs.cesaro
      rwa [abs_zero] at h
    have hN : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ m ∈ range M, ‖S m‖) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun M : ℕ => (M : ℝ)⁻¹ * ∑ m ∈ range M, (S m).re +
          (M : ℝ)⁻¹ * ∑ m ∈ range M, |(S m).im|)
        (fun M => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
        (fun M => ?_) (by simpa only [add_zero] using hB.add hC)
      rw [← mul_add, ← Finset.sum_add_distrib]
      gcongr with m
      calc ‖S m‖ ≤ |(S m).re| + |(S m).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = (S m).re + |(S m).im| := by rw [abs_of_nonneg (aux_sym_8919 m)]
    have aux_sym_6647 : ∀ j ∈ dominantIndices_2 β, c j = 0 := by
      intro j hj
      have h_step_6383 : ω j ≠ 0 := by
        intro h
        have h1 := h_step_39489 j hj
        rw [h, norm_zero] at h1
        exact zero_ne_one h1
      have hlim := tendsto_nhds_eq_of_complex_lem (dominantIndices_2 β) c (fun i => ω i * (ω j)⁻¹)
        (fun i hi => by rw [norm_mul, norm_inv, h_step_39489 i hi, h_step_39489 j hj, inv_one, mul_one])
      have aux_sym_1515 : ∑ i ∈ dominantIndices_2 β, (if ω i * (ω j)⁻¹ = 1 then c i else 0) = c j := by
        rw [Finset.sum_eq_single j]
        · simp [mul_inv_cancel₀ h_step_6383]
        · intro i _ hij
          rw [ite_eq_right_iff]
          intro h
          refine absurd ?_ hij
          apply hinj
          have h2 : ω i = ω j := by rwa [mul_inv_eq_one₀ h_step_6383] at h
          rwa [hω, hω, div_left_inj' h_step_42259] at h2
        · intro h
          exact absurd hj h
      rw [aux_sym_1515] at hlim
      have h_step_12333 : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ m ∈ range M,
          ∑ i ∈ dominantIndices_2 β, c i * (ω i * (ω j)⁻¹) ^ m) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun M => ?_) hN
        rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
        have h : ∑ i ∈ dominantIndices_2 β, c i * (ω i * (ω j)⁻¹) ^ m = S m * ((ω j)⁻¹) ^ m := by
          rw [h_step_38171, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow]
          ring
        rw [h, norm_mul, norm_pow, norm_inv, h_step_39489 j hj, inv_one, one_pow, mul_one]
      exact tendsto_nhds_unique hlim h_step_12333
    have h := aux_sym_6647 aux_sym_3336 h_step_35094
    rw [hc, ← he0] at h
    exact hQ aux_sym_3336 (Polynomial.leadingCoeff_eq_zero.mp h)
  obtain ⟨i, h_step_34116, hci⟩ := key
  refine ⟨i, h_step_34116, le_antisymm (aux_sym_8921 i ((hmem i).mpr ?_)) ?_⟩
  · rw [h_step_34116, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  · rw [hc] at hci
    exact le_natDegree_of_ne_zero hci

theorem aux_lem_2327 : polyComplexDef_22 := by
  intro k H a u _ r _ s β Q aux_sym_4336 hs h_step_53176
  obtain ⟨hinj, hβ, hQ, hu⟩ := aux_sym_4336
  refine poly_complex_eq_lem_6 hinj hβ hQ (fun m => ?_) hs h_step_53176
  rw [← hu m, Complex.intCast_im]

end aux_sym_5167.AuxNs191.AuxNs80
