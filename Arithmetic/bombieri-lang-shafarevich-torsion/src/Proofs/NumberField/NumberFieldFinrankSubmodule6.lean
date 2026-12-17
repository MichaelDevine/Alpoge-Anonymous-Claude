module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11
public import Proofs.NumberField.NumberFieldIdealRingHomEq
public import Proofs.NumberField.NumberFieldPlaceFinrankLe25

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886

open NumberField IsDedekindDomain Module Height

namespace AuxNs1097

section AuxNs5246

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem aux_lem_26445 (O : Set K) : RegularOnInternal L O (0 : ⋀[K]^g Ω[K⁄L]) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

theorem aux_lem_3403 {O : Set K} {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : RegularOnInternal L O ω₁)
    (h₂ : RegularOnInternal L O ω₂) : RegularOnInternal L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem aux_lem_4640 {O : Set K} (hO : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O) {t : K} (ht : t ∈ O)
    {ω : ⋀[K]^g Ω[K⁄L]} (h : RegularOnInternal L O ω) : RegularOnInternal L O (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨hO _ ht _ (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

theorem alg_hom_iff_lem_39 {R : Type} [CommRing R] [Algebra R L] {ω : ⋀[K]^g Ω[K⁄L]} {c : L} :
    c ∈ smoothMultipliers_2 L R ω ↔ ∀ O, IsSmoothPlaceInternal L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
      RegularOnInternal L O (algebraMap L K c • ω) :=
  Iff.rfl

end AuxNs5246

variable (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] {g : ℕ}

def submoduleDef_119 (ω : ⋀[K']^g Ω[K'⁄L']) : Submodule (𝓞 L') L' where
  carrier := smoothMultipliers_2 L' (𝓞 L') ω
  zero_mem' := alg_hom_iff_lem_39.mpr fun O _ _ => by
    rw [map_zero, zero_smul]
    exact aux_lem_26445 _
  add_mem' := fun {c₁ c₂} h₁ h₂ => alg_hom_iff_lem_39.mpr fun O hO hR => by
    rw [map_add, add_smul]
    exact aux_lem_3403 (alg_hom_iff_lem_39.mp h₁ O hO hR) (alg_hom_iff_lem_39.mp h₂ O hO hR)
  smul_mem' := fun r {c} h => alg_hom_iff_lem_39.mpr fun O hO hR => by
    rw [Algebra.smul_def, map_mul, mul_smul]
    exact aux_lem_4640 (fun x hx y hy => O.mul_mem hx hy) (hR r) (alg_hom_iff_lem_39.mp h O hO hR)

end AuxNs1097

open AuxNs1097 in
public theorem aux_lem_1611 : AuxNs1097 := by
  intro g L K ι _ _ _ _ _ m y a N b hy ha hN hb _ h_step_5457 h_step_29552 h_step_4221
  classical
  obtain ⟨n, hn, y', hy'⟩ : ∃ n : ℕ, n ≠ 0 ∧ ∃ y' : ι → 𝓞 L, ∀ i, (y' i : L) = n * y i := by
    have halg : ∀ i, IsAlgebraic ℤ (y i) := fun i =>
      (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (.of_finite ℚ (y i))
    have hint : ∀ i, IsIntegral ℤ ((∏ j, Algebra.natDenominator (y j)) • y i) := fun i =>
      Algebra.natDenominator_dvd_iff.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact ⟨_, Finset.prod_ne_zero_iff.mpr fun i _ => (halg i).natDenominator_ne_zero,
      fun i => ⟨_, hint i⟩, fun i => nsmul_eq_mul _ _⟩
  have aux_sym_6924 : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h_step_10567 : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_step_44101 : y' ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    refine Function.ne_iff.mpr ⟨i, fun h => hi ?_⟩
    have h' : (n : L) * y i = 0 := by
      rw [← hy' i, h]
      simp
    exact (mul_eq_zero.mp h').resolve_left aux_sym_6924
  have hx0 : a * n ^ 2 * N ≠ 0 := mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ aux_sym_6924)) h_step_10567
  set D : ℕ := finrank ℚ L with hD
  have h_step_19598 : (0 : ℝ) < D := Nat.cast_pos.mpr Module.finrank_pos
  have hcard : ∀ t : ℝ, ∑ _s : L →+* ℂ, t = D * t := fun t => by
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
  have hH : logHeight (fun i => (y' i : L)) = logHeight y := by
    rw [show (fun i => (y' i : L)) = (n : L) • y from funext fun i => by simp [hy' i],
      logHeight_smul_eq_logHeight y aux_sym_6924]
  have hnorm : ∀ (s : L →+* ℂ) (z : L), ‖s (n * z)‖ = n * ‖s z‖ := fun s z => by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  have hA : ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y' i : L)‖) =
      D * Real.log n + ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖) := by
    rw [← hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hy', hnorm]
    rw [← Real.mul_iSup_of_nonneg (Nat.cast_nonneg n), Real.log_mul (Nat.cast_ne_zero.mpr hn)
      (norm_i_sup_lt_of_ring_hom_lem hy s).ne']
  have h_step_49188 : Real.log |((Algebra.norm ℚ (a * n ^ 2 * N) : ℚ) : ℝ)| =
      ∑ s : L →+* ℂ, Real.log ‖s a‖ + 2 * D * Real.log n + D * Real.log N := by
    rw [ring_hom_complex_eq_lem_29 hx0]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have e : ∀ s : L →+* ℂ, Real.log ‖s (a * n ^ 2 * N)‖ = Real.log ‖s a‖ + 2 * Real.log n + Real.log N := fun s => by
      have hsa : ‖s a‖ ≠ 0 := (norm_pos_iff.mpr ((map_ne_zero s).mpr ha)).ne'
      rw [map_mul, map_mul, map_pow, map_natCast, map_natCast, norm_mul, norm_mul, norm_pow,
        Complex.norm_natCast, Complex.norm_natCast, Real.log_mul (mul_ne_zero hsa (pow_ne_zero _ hn'.ne')) hN'.ne',
        Real.log_mul hsa (pow_ne_zero _ hn'.ne'), Real.log_pow]
      push_cast
      ring
    simp only [e, Finset.sum_add_distrib, hcard]
    ring
  have h_step_26873 := ideal_ring_hom_lem h_step_44101
  have h_step_49274 : ∑ s : L →+* ℂ, Real.log ‖s a‖ - 2 * ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖) + D * Real.log b ≤
      ∑ s : L →+* ℂ, Real.log (m.integralRingHomAlgHomDef s).toReal / 2 := by
    have := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h_step_4221 s
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcard] at this
    exact this
  obtain ⟨L₁, _, _, a₀, hPQ⟩ := AuxNs50.aux_decl_400 h_step_5457 h_step_29552
  refine ⟨L₁, inferInstance, inferInstance, a₀, fun L' K' _ _ _ _ _ b₀ hc => ?_⟩
  obtain ⟨⟨c₀, hc₀, h_step_36896⟩, hS⟩ := hPQ L' K' b₀ hc
  letI : Algebra L L' := (b₀.comp a₀).toAlgebra
  have hj : algebraMap L L' = b₀.comp a₀ := rfl
  have h_step_6623 : (algebraMap L' K').comp (b₀.comp a₀) = (algebraMap K K').comp (algebraMap L K) := hc.1.symm
  have aux_sym_7333 : submoduleDef_119 L' K' (m.kaehlerAlgHomCoeffDef L' K') ≠ ⊥ := fun h =>
    h_step_36896 ((Submodule.eq_bot_iff _).mp h c₀ hc₀)
  have hM : ∀ c ∈ submoduleDef_119 L' K' (m.kaehlerAlgHomCoeffDef L' K'), ∀ w : HeightOneSpectrum (𝓞 L'), ∃ i,
      w.valuation L' (c * algebraMap L L' (a * n ^ 2 * N)) ≤ w.valuation L' (algebraMap L L' (y' i)) ^ 2 := by
    intro c hc w
    obtain ⟨i, hi⟩ := hS c hc (b₀.comp a₀) h_step_6623 w
    refine ⟨i, ?_⟩
    have e₁ : c * algebraMap L L' (a * n ^ 2 * N) = c * (b₀.comp a₀) (a * N) * algebraMap L L' n ^ 2 := by
      rw [hj]
      simp only [map_mul, map_pow]
      ring
    have e₂ : algebraMap L L' (y' i) = (b₀.comp a₀) (y i) * algebraMap L L' n := by
      rw [hy' i, map_mul, mul_comm, hj]
    rw [e₁, e₂, map_mul (w.valuation L') (c * _), map_mul (w.valuation L') ((b₀.comp a₀) (y i)), mul_pow,
      map_pow]
    gcongr
  obtain ⟨I, hI0, hIM, h_step_29674⟩ := finrank_submodule_ne_zero_of_alg_hom_lem h_step_44101 hx0 _ aux_sym_7333 hM
  refine ⟨I, hI0, congrArg (fun S : Submodule (𝓞 L') L' => (S : Set L')) hIM, ?_⟩
  have hfin : (finrank ℚ L' : ℝ) = D * finrank L L' := by
    rw [hD, ← Module.finrank_mul_finrank ℚ L L']
    push_cast
    ring
  have h_step_47537 : (0 : ℝ) < finrank L L' := Nat.cast_pos.mpr Module.finrank_pos
  set A := ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖)
  set aux_sym_8460 := ∑ s : L →+* ℂ, Real.log ‖s a‖
  have hX : (2 * A - 2 * logHeight y - aux_sym_8460 - D * Real.log N) / D ≤
      Real.log (FractionalIdeal.absNorm I) / finrank ℚ L' := by
    rw [hfin, div_le_div_iff₀ h_step_19598 (mul_pos h_step_19598 h_step_47537)]
    rw [h_step_26873, hA, hH, h_step_49188] at h_step_29674
    nlinarith
  have hY : (aux_sym_8460 - 2 * A + D * Real.log b) / D ≤ (∑ s : L →+* ℂ, Real.log (m.integralRingHomAlgHomDef s).toReal / 2) / D :=
    div_le_div_of_nonneg_right h_step_49274 h_step_19598.le
  have key : (2 * A - 2 * logHeight y - aux_sym_8460 - D * Real.log N) / D + (aux_sym_8460 - 2 * A + D * Real.log b) / D =
      -(2 * logHeight y / D + Real.log N - Real.log b) := by
    field_simp
    ring
  linarith

end aux_sym_5167.aux_sym_6953.AuxNs4886
