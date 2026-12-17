module
public import Proofs.NumberField.NumberFieldPlaceMvpoly47

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain

private lemma place_eventually_eq_of_number_field_lem {L : Type} [Field L] [NumberField L] {x : L}
    (hx : x ≠ 0) : ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite, FinitePlace.mk w x = 1 := by
  rw [Filter.eventually_cofinite]
  exact (FinitePlace.hasFiniteMulSupport hx).preimage
    (fun _ _ _ _ h => FinitePlace.mk_eq_iff.mp h)

private lemma place_eventually_ne_zero_of_number_field_lem {L ι : Type} [Field L] [NumberField L]
    [Finite ι] (y : ι → L) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ∀ c, y c ≠ 0 → FinitePlace.mk w (y c) = 1 := by
  refine Filter.eventually_all.2 fun c => ?_
  by_cases h : y c = 0
  · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
  · exact (place_eventually_eq_of_number_field_lem h).mono fun _ hw _ => hw

private lemma log_i_sup_eq_zero_lem {ι : Type} [Finite ι] (f : ι → ℝ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) : Real.log (⨆ i, f i) = 0 := by
  by_cases h : ∃ i, f i = 1
  · obtain ⟨i, hi⟩ := h
    have : Nonempty ι := ⟨i⟩
    have hsup : ⨆ j, f j = 1 := le_antisymm
      (ciSup_le fun j => by rcases hf j with h | h <;> simp [h])
      (hi ▸ le_ciSup (Set.finite_range f).bddAbove i)
    simp [hsup]
  · push Not at h
    have aux_sym_6647 : f = fun _ => 0 := funext fun i => (hf i).resolve_right (h i)
    simp [aux_sym_6647]

private lemma of_ring_hom_alg_hom_lem_33 {g : ℕ} {K L E E' : Type} [Field K] [Field L]
    [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : AuxNs1953 K E g)
    (m' : AuxNs1953 L E' g) (hm : m.AuxNs315)
    (h_step_4221 : ∀ s : L →+* ℂ, m'.integralRingHomAlgHomDef s = m.integralRingHomAlgHomDef (s.comp (algebraMap K L))) :
    m'.AuxNs315 := fun s => by
  rw [h_step_4221]
  exact hm _

private lemma aux_eq_lem_14440 {K L : Type} [Field K] [Field L] [Algebra K L]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ w' : HeightOneSpectrum (𝓞 L), w'.asIdeal.under (𝓞 K) = w.asIdeal := by
  obtain ⟨Q, -, hQ, h_step_37359⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
    (⊥ : Ideal (𝓞 L)) (by simp [← RingHom.ker_eq_comap_bot])
  refine ⟨⟨Q, hQ, fun hbot => w.ne_bot ?_⟩, h_step_37359⟩
  rw [← h_step_37359, hbot]
  simp [← RingHom.ker_eq_comap_bot]

private lemma place_lt_lem_4 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w' : HeightOneSpectrum (𝓞 L)) :
    (0 : ℝ) < ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) := by
  have := w'.isPrime
  exact_mod_cast Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)

private lemma aux_lt_lem_820 {r : ℝ} (hr : 0 < r) {x : EReal} (hx : x < 0) :
    (r : EReal) * x < 0 :=
  EReal.mul_neg_iff.2 (Or.inl ⟨EReal.coe_pos.2 hr, hx⟩)

theorem aux_lem_8355 : auxDef_3969 := by
  intro h_step_16022 h_step_41740 hBC h_step_31185 hAlg g
  obtain ⟨M₁, hM₁, h₁⟩ := h_step_16022 g
  obtain ⟨M₂, hM₂, h₂⟩ := hAlg g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_step_45035 F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨N, N₁, hN, h_step_49430, hloc⟩ := h₁ M hM ((dvd_mul_right _ _).trans hdvd)
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, aux_sym_3246⟩ := h_step_49430 τ hτ L i y hy hζ h_step_45035
  have hclosed : ∀ k : intermediateFieldMvpolyAlgHomDef_5 hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) :=
    h₂ M hM ((dvd_mul_left _ _).trans hdvd) τ hτ L i y hy h_step_45035 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_step_44265, h_step_4356, hcomp⟩ :=
    h_step_41740 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ h_step_45035 hclosed
  obtain ⟨m', h_step_40667, hcoeff, h_step_4221⟩ := hBC g L L₁ _ _ φ hcomp m
  have hm' : m'.AuxNs315 := of_ring_hom_alg_hom_lem_33 m m' hm h_step_4221
  have hy₁ : ringHomComplexDef_4 i₁ (matrixComplexDef_138 M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨a, ha, hbound⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ h_step_4356 F₁ ρ₁ h_step_44265 (aux_sym_3246 F₁ ρ₁ h_step_44265) m' hm'
  have aux_sym_6804 : (N : L₁) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_step_26664 : ∀ᶠ w' in Filter.cofinite, 0 ≤ m'.intermediateFieldNumberFieldIdealDef w' := by
    filter_upwards [place_eventually_eq_of_number_field_lem ha, place_eventually_eq_of_number_field_lem aux_sym_6804,
      place_eventually_ne_zero_of_number_field_lem (algebraMap L L₁ ∘ y)] with w' hwa h_step_35341 hwy
    have hsup : Real.log (⨆ c, FinitePlace.mk w' ((algebraMap L L₁ ∘ y) c)) = 0 := by
      refine log_i_sup_eq_zero_lem _ fun c => ?_
      by_cases hc : (algebraMap L L₁ ∘ y) c = 0
      · left
        rw [hc, map_zero]
      · exact Or.inr (hwy c hc)
    have := hbound w'
    rw [hwa, h_step_35341, hsup] at this
    simpa using this
  have hfac := h_step_31185 g L L₁ _ _ φ hcomp (fun x hx => hclosed x hx.isAlgebraic) m m' hm hm'
    h_step_40667 hcoeff
  choose p hp using fun w : HeightOneSpectrum (𝓞 L) => aux_eq_lem_14440 (L := L₁) w
  have hinj : Function.Injective p := fun w v h =>
    HeightOneSpectrum.ext (by rw [← hp w, ← hp v, h])
  rw [Filter.eventually_cofinite] at h_step_26664 ⊢
  refine (h_step_26664.preimage hinj.injOn).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, not_le] at hw ⊢
  rw [hfac w (p w) (hp w)]
  exact aux_lt_lem_820 (place_lt_lem_4 (p w)) hw

end aux_sym_5167.aux_sym_6953
