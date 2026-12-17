module
public import Proofs.NumberField.NumberFieldPlaceMvpoly47

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain

variable {g : ℕ}

private lemma of_ring_hom_alg_hom_lem_28 {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : AuxNs1953 K E g)
    (m' : AuxNs1953 L E' g) (hm : m.AuxNs315)
    (h_step_4221 : ∀ s : L →+* ℂ, m'.integralRingHomAlgHomDef s = m.integralRingHomAlgHomDef (s.comp (algebraMap K L))) :
    m'.AuxNs315 := fun s => by
  rw [h_step_4221]
  exact hm _

private lemma aux_eq_lem_4226 {K L : Type} [Field K] [Field L] [Algebra K L]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ w' : HeightOneSpectrum (𝓞 L), w'.asIdeal.under (𝓞 K) = w.asIdeal := by
  obtain ⟨Q, -, hQ, h_step_37359⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
    (⊥ : Ideal (𝓞 L)) (by simp [← RingHom.ker_eq_comap_bot])
  refine ⟨⟨Q, hQ, fun h => w.ne_bot ?_⟩, h_step_37359⟩
  rw [← h_step_37359, h]
  simp [← RingHom.ker_eq_comap_bot]

private lemma place_lt_lem_4 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w' : HeightOneSpectrum (𝓞 L)) :
    0 < w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) :=
  Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)

theorem aux_lem_13739 : auxDef_12294 := by
  intro h_step_16022 h_step_41740 h_step_47929 h_step_31185 hAlg g
  obtain ⟨M₁, hM₁, h₁⟩ := h_step_16022 g
  obtain ⟨M₂, hM₂, h₂⟩ := hAlg g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_step_45035 F _ _ ρ hρ m hm w => ?_⟩
  have d₁ : M₁ ∣ M := (dvd_mul_right _ _).trans hdvd
  have d₂ : M₂ ∣ M := (dvd_mul_left _ _).trans hdvd
  obtain ⟨N, N₁, -, h_step_49430, hloc⟩ := h₁ M hM d₁
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, aux_sym_3246⟩ := h_step_49430 τ hτ L i y hy hζ h_step_45035
  have hclosed := h₂ M hM d₂ τ hτ L i y hy h_step_45035 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_step_44265, h_step_4356, hcomp⟩ :=
    h_step_41740 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ h_step_45035 hclosed
  obtain ⟨m', h_step_40667, hcoeff, h_step_4221⟩ := h_step_47929 g L L₁ _ _ φ hcomp m
  have hm' := of_ring_hom_alg_hom_lem_28 m m' hm h_step_4221
  have hy₁ : ringHomComplexDef_4 i₁ (matrixComplexDef_138 M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨a, -, hbound⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ h_step_4356 F₁ ρ₁ h_step_44265 (aux_sym_3246 F₁ ρ₁ h_step_44265) m' hm'
  obtain ⟨w', hw'⟩ := aux_eq_lem_4226 (L := L₁) w
  have heq := h_step_31185 g L L₁ _ _ φ hcomp (fun x hx => hclosed x hx.isAlgebraic) m m' hm hm'
    h_step_40667 hcoeff w w' hw'
  have hpos : (0 : ℝ) <
      ((w'.asIdeal.ramificationIdx (𝓞 L) * w'.asIdeal.inertiaDeg (𝓞 L) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (place_lt_lem_4 w')
  intro hbot
  rw [hbot, EReal.coe_mul_bot_of_pos hpos] at heq
  have hle := hbound w'
  rw [heq, le_bot_iff] at hle
  exact EReal.coe_ne_bot _ hle

end aux_sym_5167.aux_sym_6953
