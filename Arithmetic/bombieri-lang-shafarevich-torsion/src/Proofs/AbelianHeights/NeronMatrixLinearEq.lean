module
public import Proofs.AbelianHeights.NeronSchemesCurvesNs466
public import Proofs.CoreArithmetic.NeronCoreArithmeticStruct492
public import Proofs.WittSubspace.WittSubspaceIdealsNsIdealsIdealNormIdeal

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron

open NumberField IsDedekindDomain Module Height

namespace WittSubspaceIdealsNs

section WittSubspaceWeightsNs4

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem matrix_linear_eq_lem_11186 (O : Set K) : RegularOn L O (0 : ⋀[K]^g Ω[K⁄L]) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

theorem matrix_linear_prop_lem_244 {O : Set K} {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : RegularOn L O ω₁)
    (h₂ : RegularOn L O ω₂) : RegularOn L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem abelian_heights_prop_lem_114 {O : Set K} (hO : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O) {t : K} (ht : t ∈ O)
    {ω : ⋀[K]^g Ω[K⁄L]} (h : RegularOn L O ω) : RegularOn L O (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨hO _ ht _ (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

theorem abelian_heights_iff_lem_110 {R : Type} [CommRing R] [Algebra R L] {ω : ⋀[K]^g Ω[K⁄L]} {c : L} :
    c ∈ smoothMultipliers L R ω ↔ ∀ O, IsSmoothPlace L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
      RegularOn L O (algebraMap L K c • ω) :=
  Iff.rfl

end WittSubspaceWeightsNs4

variable (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] {g : ℕ}

def submoduleDef_270 (ω : ⋀[K']^g Ω[K'⁄L']) : Submodule (𝓞 L') L' where
  carrier := smoothMultipliers L' (𝓞 L') ω
  zero_mem' := abelian_heights_iff_lem_110.mpr fun O _ _ => by
    rw [map_zero, zero_smul]
    exact matrix_linear_eq_lem_11186 _
  add_mem' := fun {c₁ c₂} h₁ h₂ => abelian_heights_iff_lem_110.mpr fun O hO hR => by
    rw [map_add, add_smul]
    exact matrix_linear_prop_lem_244 (abelian_heights_iff_lem_110.mp h₁ O hO hR) (abelian_heights_iff_lem_110.mp h₂ O hO hR)
  smul_mem' := fun r {c} h => abelian_heights_iff_lem_110.mpr fun O hO hR => by
    rw [Algebra.smul_def, map_mul, mul_smul]
    exact abelian_heights_prop_lem_114 (fun x hx y hy => O.mul_mem hx hy) (hR r) (abelian_heights_iff_lem_110.mp h O hO hR)

end WittSubspaceIdealsNs

open WittSubspaceIdealsNs in
public theorem abelian_heights_exists_lem_4 : WittSubspaceIdealsNs := by
  intro g L K ι _ _ _ _ _ m y a N b hy ha hN hb _ h_step_hyp_6248 h_eq_hyp_5086 h_mem_hyp_368
  classical
  obtain ⟨n, hn, y', hy'⟩ : ∃ n : ℕ, n ≠ 0 ∧ ∃ y' : ι → 𝓞 L, ∀ i, (y' i : L) = n * y i := by
    have halg : ∀ i, IsAlgebraic ℤ (y i) := fun i =>
      (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (.of_finite ℚ (y i))
    have hint : ∀ i, IsIntegral ℤ ((∏ j, Algebra.natDenominator (y j)) • y i) := fun i =>
      Algebra.natDenominator_dvd_iff.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact ⟨_, Finset.prod_ne_zero_iff.mpr fun i _ => (halg i).natDenominator_ne_zero,
      fun i => ⟨_, hint i⟩, fun i => nsmul_eq_mul _ _⟩
  have prop_fld_1452 : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h_ne_zero_hyp_354 : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_ne_zero_hyp_1612 : y' ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    refine Function.ne_iff.mpr ⟨i, fun h => hi ?_⟩
    have h' : (n : L) * y i = 0 := by
      rw [← hy' i, h]
      simp
    exact (mul_eq_zero.mp h').resolve_left prop_fld_1452
  have hx0 : a * n ^ 2 * N ≠ 0 := mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ prop_fld_1452)) h_ne_zero_hyp_354
  set D : ℕ := finrank ℚ L with hD
  have h_lt_hyp_780 : (0 : ℝ) < D := Nat.cast_pos.mpr Module.finrank_pos
  have hcard : ∀ t : ℝ, ∑ _s : L →+* ℂ, t = D * t := fun t => by
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
  have hH : logHeight (fun i => (y' i : L)) = logHeight y := by
    rw [show (fun i => (y' i : L)) = (n : L) • y from funext fun i => by simp [hy' i],
      logHeight_smul_eq_logHeight y prop_fld_1452]
  have hnorm : ∀ (s : L →+* ℂ) (z : L), ‖s (n * z)‖ = n * ‖s z‖ := fun s z => by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  have hA : ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y' i : L)‖) =
      D * Real.log n + ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖) := by
    rw [← hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hy', hnorm]
    rw [← Real.mul_iSup_of_nonneg (Nat.cast_nonneg n), Real.log_mul (Nat.cast_ne_zero.mpr hn)
      (norm_lt_lem_112 hy s).ne']
  have h_sum_hyp_320 : Real.log |((Algebra.norm ℚ (a * n ^ 2 * N) : ℚ) : ℝ)| =
      ∑ s : L →+* ℂ, Real.log ‖s a‖ + 2 * D * Real.log n + D * Real.log N := by
    rw [log_norm_prop_of_abs_lem hx0]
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
  have h_mem_hyp_2074 := log_height_log_eq_of_ideal_norm_ideal_lem h_ne_zero_hyp_1612
  have h_mem_hyp_3844 : ∑ s : L →+* ℂ, Real.log ‖s a‖ - 2 * ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖) + D * Real.log b ≤
      ∑ s : L →+* ℂ, Real.log (m.IsCoeffNormSumEqPred s).toReal / 2 := by
    have := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h_mem_hyp_368 s
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcard] at this
    exact this
  obtain ⟨L₁, _, _, a₀, hPQ⟩ := Eventually2.core_arithmetic_eq_lem_264 h_step_hyp_6248 h_eq_hyp_5086
  refine ⟨L₁, inferInstance, inferInstance, a₀, fun L' K' _ _ _ _ _ b₀ hc => ?_⟩
  obtain ⟨⟨c₀, hc₀, h_le_hyp_10350⟩, hS⟩ := hPQ L' K' b₀ hc
  letI : Algebra L L' := (b₀.comp a₀).toAlgebra
  have hj : algebraMap L L' = b₀.comp a₀ := rfl
  have h_eq_hyp_1154 : (algebraMap L' K').comp (b₀.comp a₀) = (algebraMap K K').comp (algebraMap L K) := hc.1.symm
  have prop_fld_1538 : submoduleDef_270 L' K' (m.primeSpectrumCoeffDef L' K') ≠ ⊥ := fun h =>
    h_le_hyp_10350 ((Submodule.eq_bot_iff _).mp h c₀ hc₀)
  have hM : ∀ c ∈ submoduleDef_270 L' K' (m.primeSpectrumCoeffDef L' K'), ∀ w : HeightOneSpectrum (𝓞 L'), ∃ i,
      w.valuation L' (c * algebraMap L L' (a * n ^ 2 * N)) ≤ w.valuation L' (algebraMap L L' (y' i)) ^ 2 := by
    intro c hc w
    obtain ⟨i, hi⟩ := hS c hc (b₀.comp a₀) h_eq_hyp_1154 w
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
  obtain ⟨I, hI0, hIM, h_ideal_le_hyp_12⟩ := ideal_norm_ideal_ne_zero_of_prime_spectrum_submodule_lem h_ne_zero_hyp_1612 hx0 _ prop_fld_1538 hM
  refine ⟨I, hI0, congrArg (fun S : Submodule (𝓞 L') L' => (S : Set L')) hIM, ?_⟩
  have hfin : (finrank ℚ L' : ℝ) = D * finrank L L' := by
    rw [hD, ← Module.finrank_mul_finrank ℚ L L']
    push_cast
    ring
  have h_mem_hyp_3708 : (0 : ℝ) < finrank L L' := Nat.cast_pos.mpr Module.finrank_pos
  set A := ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖)
  set MatrixLinearNs2200 := ∑ s : L →+* ℂ, Real.log ‖s a‖
  have hX : (2 * A - 2 * logHeight y - MatrixLinearNs2200 - D * Real.log N) / D ≤
      Real.log (FractionalIdeal.absNorm I) / finrank ℚ L' := by
    rw [hfin, div_le_div_iff₀ h_lt_hyp_780 (mul_pos h_lt_hyp_780 h_mem_hyp_3708)]
    rw [h_mem_hyp_2074, hA, hH, h_sum_hyp_320] at h_ideal_le_hyp_12
    nlinarith
  have hY : (MatrixLinearNs2200 - 2 * A + D * Real.log b) / D ≤ (∑ s : L →+* ℂ, Real.log (m.IsCoeffNormSumEqPred s).toReal / 2) / D :=
    div_le_div_of_nonneg_right h_mem_hyp_3844 h_lt_hyp_780.le
  have key : (2 * A - 2 * logHeight y - MatrixLinearNs2200 - D * Real.log N) / D + (MatrixLinearNs2200 - 2 * A + D * Real.log b) / D =
      -(2 * logHeight y / D + Real.log N - Real.log b) := by
    field_simp
    ring
  linarith

end Arithmetic2.AbelianHeights.Neron
