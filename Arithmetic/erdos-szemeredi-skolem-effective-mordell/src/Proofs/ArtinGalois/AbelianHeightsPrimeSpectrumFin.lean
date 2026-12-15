module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPolyMatrixPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain

private lemma prime_spectrum_fin_place_eq_lem {L : Type} [Field L] [NumberField L] {x : L}
    (hx : x ≠ 0) : ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite, FinitePlace.mk w x = 1 := by
  rw [Filter.eventually_cofinite]
  exact (FinitePlace.hasFiniteMulSupport hx).preimage
    (fun _ _ _ _ h => FinitePlace.mk_eq_iff.mp h)

private lemma prime_spectrum_fin_place_ne_zero_lem {L ι : Type} [Field L] [NumberField L]
    [Finite ι] (y : ι → L) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ∀ c, y c ≠ 0 → FinitePlace.mk w (y c) = 1 := by
  refine Filter.eventually_all.2 fun c => ?_
  by_cases h : y c = 0
  · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
  · exact (prime_spectrum_fin_place_eq_lem h).mono fun _ hw _ => hw

private lemma log_eq_zero_lem_10 {ι : Type} [Finite ι] (f : ι → ℝ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) : Real.log (⨆ i, f i) = 0 := by
  by_cases h : ∃ i, f i = 1
  · obtain ⟨i, hi⟩ := h
    have : Nonempty ι := ⟨i⟩
    have hsup : ⨆ j, f j = 1 := le_antisymm
      (ciSup_le fun j => by rcases hf j with h | h <;> simp [h])
      (hi ▸ le_ciSup (Set.finite_range f).bddAbove i)
    simp [hsup]
  · push Not at h
    have witt_subspace_eq_zero_lem_174 : f = fun _ => 0 := funext fun i => (hf i).resolve_right (h i)
    simp [witt_subspace_eq_zero_lem_174]

private lemma core_arithmetic_prop_lem_2630 {g : ℕ} {K L E E' : Type} [Field K] [Field L]
    [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : AbelianHeightsNs168 K E g)
    (m' : AbelianHeightsNs168 L E' g) (hm : m.Regular2)
    (h_mem_hyp_368 : ∀ s : L →+* ℂ, m'.IsCoeffNormSumEqPred s = m.IsCoeffNormSumEqPred (s.comp (algebraMap K L))) :
    m'.Regular2 := fun s => by
  rw [h_mem_hyp_368]
  exact hm _

private lemma prime_spectrum_ideal_eq_lem_10 {K L : Type} [Field K] [Field L] [Algebra K L]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ w' : HeightOneSpectrum (𝓞 L), w'.asIdeal.under (𝓞 K) = w.asIdeal := by
  obtain ⟨Q, -, hQ, h_mem_hyp_2872⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
    (⊥ : Ideal (𝓞 L)) (by simp [← RingHom.ker_eq_comap_bot])
  refine ⟨⟨Q, hQ, fun hbot => w.ne_bot ?_⟩, h_mem_hyp_2872⟩
  rw [← h_mem_hyp_2872, hbot]
  simp [← RingHom.ker_eq_comap_bot]

private lemma ideal_lt_of_prime_spectrum_lem_8 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w' : HeightOneSpectrum (𝓞 L)) :
    (0 : ℝ) < ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) := by
  have := w'.isPrime
  exact_mod_cast Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)

private lemma artin_galois_lt_lem_550 {r : ℝ} (hr : 0 < r) {x : EReal} (hx : x < 0) :
    (r : EReal) * x < 0 :=
  EReal.mul_neg_iff.2 (Or.inl ⟨EReal.coe_pos.2 hr, hx⟩)

theorem artin_galois_eq_lem_2568 : IsWittSubspaceExistsPred88 := by
  intro h_le_hyp_4390 h_step_hyp_47220 hBC h_le_hyp_8720 hAlg g
  obtain ⟨M₁, hM₁, h₁⟩ := h_le_hyp_4390 g
  obtain ⟨M₂, hM₂, h₂⟩ := hAlg g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_step_hyp_50860 F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨N, N₁, hN, h_step_hyp_55808, hloc⟩ := h₁ M hM ((dvd_mul_right _ _).trans hdvd)
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, core_arithmetic_eq_lem_7230⟩ := h_step_hyp_55808 τ hτ L i y hy hζ h_step_hyp_50860
  have hclosed : ∀ k : mvpolyPolyDef_804 hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (mvpolyPolyDef_804 hM ρ)) :=
    h₂ M hM ((dvd_mul_left _ _).trans hdvd) τ hτ L i y hy h_step_hyp_50860 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_le_hyp_12318, h_step_hyp_4944, hcomp⟩ :=
    h_step_hyp_47220 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ h_step_hyp_50860 hclosed
  obtain ⟨m', h_step_hyp_46074, hcoeff, h_mem_hyp_368⟩ := hBC g L L₁ _ _ φ hcomp m
  have hm' : m'.Regular2 := core_arithmetic_prop_lem_2630 m m' hm h_mem_hyp_368
  have hy₁ : IsAbelianHeightsExistsPred10 i₁ (matrixDef_668 M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨a, ha, hbound⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ h_step_hyp_4944 F₁ ρ₁ h_le_hyp_12318 (core_arithmetic_eq_lem_7230 F₁ ρ₁ h_le_hyp_12318) m' hm'
  have val_fld_4070 : (N : L₁) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_eq_hyp_4600 : ∀ᶠ w' in Filter.cofinite, 0 ≤ m'.PrimeSpectrumInjPrimeSpectrumStruct w' := by
    filter_upwards [prime_spectrum_fin_place_eq_lem ha, prime_spectrum_fin_place_eq_lem val_fld_4070,
      prime_spectrum_fin_place_ne_zero_lem (algebraMap L L₁ ∘ y)] with w' hwa h_le_hyp_9900 hwy
    have hsup : Real.log (⨆ c, FinitePlace.mk w' ((algebraMap L L₁ ∘ y) c)) = 0 := by
      refine log_eq_zero_lem_10 _ fun c => ?_
      by_cases hc : (algebraMap L L₁ ∘ y) c = 0
      · left
        rw [hc, map_zero]
      · exact Or.inr (hwy c hc)
    have := hbound w'
    rw [hwa, h_le_hyp_9900, hsup] at this
    simpa using this
  have hfac := h_le_hyp_8720 g L L₁ _ _ φ hcomp (fun x hx => hclosed x hx.isAlgebraic) m m' hm hm'
    h_step_hyp_46074 hcoeff
  choose p hp using fun w : HeightOneSpectrum (𝓞 L) => prime_spectrum_ideal_eq_lem_10 (L := L₁) w
  have hinj : Function.Injective p := fun w v h =>
    HeightOneSpectrum.ext (by rw [← hp w, ← hp v, h])
  rw [Filter.eventually_cofinite] at h_eq_hyp_4600 ⊢
  refine (h_eq_hyp_4600.preimage hinj.injOn).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, not_le] at hw ⊢
  rw [hfac w (p w) (hp w)]
  exact artin_galois_lt_lem_550 (ideal_lt_of_prime_spectrum_lem_8 (p w)) hw

end Arithmetic2.AbelianHeights
