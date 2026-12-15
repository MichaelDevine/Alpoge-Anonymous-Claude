module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPolyMatrixPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain

variable {g : ℕ}

private lemma artin_galois_prop_lem_1886 {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : AbelianHeightsNs168 K E g)
    (m' : AbelianHeightsNs168 L E' g) (hm : m.Regular2)
    (h_mem_hyp_368 : ∀ s : L →+* ℂ, m'.IsCoeffNormSumEqPred s = m.IsCoeffNormSumEqPred (s.comp (algebraMap K L))) :
    m'.Regular2 := fun s => by
  rw [h_mem_hyp_368]
  exact hm _

private lemma prime_spectrum_ideal_eq_lem {K L : Type} [Field K] [Field L] [Algebra K L]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ w' : HeightOneSpectrum (𝓞 L), w'.asIdeal.under (𝓞 K) = w.asIdeal := by
  obtain ⟨Q, -, hQ, h_mem_hyp_2872⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
    (⊥ : Ideal (𝓞 L)) (by simp [← RingHom.ker_eq_comap_bot])
  refine ⟨⟨Q, hQ, fun h => w.ne_bot ?_⟩, h_mem_hyp_2872⟩
  rw [← h_mem_hyp_2872, h]
  simp [← RingHom.ker_eq_comap_bot]

private lemma ideal_lt_of_prime_spectrum_lem_8 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w' : HeightOneSpectrum (𝓞 L)) :
    0 < w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) :=
  Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)

theorem artin_galois_eq_lem_4230 : IsWittSubspaceExistsPred274 := by
  intro h_le_hyp_4390 h_step_hyp_47220 h_step_hyp_54146 h_le_hyp_8720 hAlg g
  obtain ⟨M₁, hM₁, h₁⟩ := h_le_hyp_4390 g
  obtain ⟨M₂, hM₂, h₂⟩ := hAlg g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_step_hyp_50860 F _ _ ρ hρ m hm w => ?_⟩
  have d₁ : M₁ ∣ M := (dvd_mul_right _ _).trans hdvd
  have d₂ : M₂ ∣ M := (dvd_mul_left _ _).trans hdvd
  obtain ⟨N, N₁, -, h_step_hyp_55808, hloc⟩ := h₁ M hM d₁
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, core_arithmetic_eq_lem_7230⟩ := h_step_hyp_55808 τ hτ L i y hy hζ h_step_hyp_50860
  have hclosed := h₂ M hM d₂ τ hτ L i y hy h_step_hyp_50860 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_le_hyp_12318, h_step_hyp_4944, hcomp⟩ :=
    h_step_hyp_47220 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ h_step_hyp_50860 hclosed
  obtain ⟨m', h_step_hyp_46074, hcoeff, h_mem_hyp_368⟩ := h_step_hyp_54146 g L L₁ _ _ φ hcomp m
  have hm' := artin_galois_prop_lem_1886 m m' hm h_mem_hyp_368
  have hy₁ : IsAbelianHeightsExistsPred10 i₁ (matrixDef_668 M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨a, -, hbound⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ h_step_hyp_4944 F₁ ρ₁ h_le_hyp_12318 (core_arithmetic_eq_lem_7230 F₁ ρ₁ h_le_hyp_12318) m' hm'
  obtain ⟨w', hw'⟩ := prime_spectrum_ideal_eq_lem (L := L₁) w
  have heq := h_le_hyp_8720 g L L₁ _ _ φ hcomp (fun x hx => hclosed x hx.isAlgebraic) m m' hm hm'
    h_step_hyp_46074 hcoeff w w' hw'
  have hpos : (0 : ℝ) <
      ((w'.asIdeal.ramificationIdx (𝓞 L) * w'.asIdeal.inertiaDeg (𝓞 L) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (ideal_lt_of_prime_spectrum_lem_8 w')
  intro hbot
  rw [hbot, EReal.coe_mul_bot_of_pos hpos] at heq
  have hle := hbound w'
  rw [heq, le_bot_iff] at hle
  exact EReal.coe_ne_bot _ hle

end Arithmetic2.AbelianHeights
