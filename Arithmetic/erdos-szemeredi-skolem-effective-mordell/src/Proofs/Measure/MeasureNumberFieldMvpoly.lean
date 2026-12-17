import Proofs.NumberField.NumberFieldMvpolyMatrix3
import Proofs.Measure.MeasureMvpolyMatrix21
import Proofs.General.AuxLemmas320
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly57
import Proofs.NumberField.NumberFieldFinrankIdealLe2
import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndep4
import Proofs.NumberField.NumberFieldFinrankRingHomEq5
import Proofs.NumberField.NumberFieldFinrankRingHomEq6
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace
import Proofs.NumberField.NumberFieldPlaceFinrankEq16
import Proofs.General.AuxLemmas213
import Proofs.NumberField.NumberFieldMvpolyMatrix32

namespace aux_sym_5167.aux_sym_6953

open AuxNs4304

theorem aux_lem_26995 (hP : auxDef_11304) : auxDef_10957 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := aux_lt_lem_1103 g
  obtain ⟨M₂, hM₂, h₂⟩ := hP g
  refine ⟨M₁ * M₂ * aux_sym_408 g,
    Nat.mul_pos (Nat.mul_pos hM₁ hM₂) (aux_lt_lem_1204 g), fun M hM hd => ?_⟩
  obtain ⟨δ, b₀, hb₀, aux_sym_8976, aux_sym_8921, hsep⟩ :=
    h₁ M hM ((Dvd.intro (M₂ * aux_sym_408 g) (by ring)).trans hd)
  obtain ⟨N₁, hN₁, hpres⟩ := h₂ M hM ((Dvd.intro_left M₁ (by ring) :
    M₂ ∣ M₁ * M₂) |>.trans ((Dvd.intro (aux_sym_408 g) rfl).trans hd))
  exact ⟨N₁, δ, b₀, hN₁, hb₀, hpres, aux_sym_8976,
    aux_lem_1341 hM ((Dvd.intro_left _ rfl).trans hd), aux_sym_8921, hsep⟩

theorem aux_lem_15639 : numberFieldFinrankRingHomDef_16 :=
  aux_lem_1964 aux_lem_28203 aux_lem_24865
    aux_lem_25834
    (aux_lem_17203 aux_lem_11807 aux_lem_19383)

theorem aux_lem_10818 (hP : auxDef_11304)
    (hT : matrixRingHomComplexDef_2) : numberFieldMvpolyMatrixDef_29 :=
  aux_lem_19555 (aux_lem_26995 hP) (aux_lem_31820 hT)
    aux_lem_15639


open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module in
theorem aux_lem_13192 (hIn : auxDef_10957) (h_step_25364 : matrixComplexDef_61)
    (h_step_39252 : numberFieldMvpolyMatrixDef_59) (aux_sym_2352 : integralComplexDerivDef_4)
    (h_step_53972 : integralNumberFieldMvpolyDef) (h_step_27307 : auxDef_11318)
    (h_step_17935 : auxDef_13063) (hGE : intermediateFieldNumberFieldAlgHomDef_3) (h_step_40563 : intermediateFieldNumberFieldAlgHomDef_5)
    (h_step_51169 : intermediateFieldNumberFieldKaehlerDef) (h_step_11635 : numberFieldAlgHomComapDef)
    (h_step_9006 : numberFieldAlgHomDef_9) (h_step_11272 : auxDef_13304) (h_step_23409 : intermediateFieldNumberFieldIdealDef_2)
    (h_step_16709 : numberFieldMvpolyMatrixDef_54) (h_step_51366 : mvpolyMatrixRingHomDef_29) (h_step_5444 : matrixDetRingHomDef_8)
    (h_step_5812 : numberFieldPlaceFinrankDef_48) (h_step_41740 : numberFieldMvpolyMatrixDef_34) (h_step_12701 : numberFieldFinrankAlgHomDef_16)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), aux_sym_408 g ∣ M → numberFieldMvpolyMatrixDef_4 g M hM)
    (hBC : numberFieldFinrankRingHomDef_16) : numberFieldMvpolyMatrixDef_29 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := number_field_place_ne_zero_lem_2 hIn h_step_25364 h_step_39252 (h_step_27307 aux_sym_2352 h_step_53972) h_step_17935 hGE h_step_40563
    h_step_51169 h_step_11635 h_step_9006 h_step_11272 h_step_23409 h_step_16709 h_step_51366 h_step_5444 g
  refine ⟨M₁ * aux_sym_408 g, Nat.mul_pos hM₁ (aux_lt_lem_1204 g), fun M hM h_step_53786 d => ?_⟩
  have hdvd : M₁ ∣ M := (dvd_mul_right _ _).trans h_step_53786
  have hrel : aux_sym_408 g ∣ M := (dvd_mul_left _ _).trans h_step_53786
  obtain ⟨N, b, N₁, hN, hb, h_step_49430, hloc⟩ := h₁ M hM hdvd
  refine ⟨d * (Real.log N - Real.log b), fun τ hτ L _ _ i y hd hy hζ h_step_45035 F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, aux_sym_3246⟩ := h_step_49430 τ hτ L i y hy hζ h_step_45035
  have hclosed : ∀ k : intermediateFieldMvpolyAlgHomDef_5 hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) :=
    hAlg g M hM hrel τ hτ L i y hy h_step_45035 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_step_44265, h_step_4356, hcomp⟩ := h_step_41740 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ h_step_45035 hclosed
  obtain ⟨m', hm', hle⟩ := hBC g L L₁ (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (intermediateFieldMvpolyAlgHomDef_5 hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : ringHomComplexDef_4 i₁ (matrixComplexDef_138 M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, h_step_4221⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ h_step_4356 F₁ ρ₁ h_step_44265 (aux_sym_3246 F₁ ρ₁ h_step_44265) m' hm'
  have key := h_step_5812 g L₁ _ m' (aux_sym_10374 g M) _ a N b hy0 ha hN hb hfin h_step_4221
  rw [h_step_12701 L L₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have h_step_7012 : (Module.finrank ℚ L₁ : ℝ) = d * Module.finrank L L₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  apply aux_le_lem_4208 hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [h_step_7012]
  ring

theorem aux_lem_19633 (hIn : auxDef_10957)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), aux_sym_408 g ∣ M → numberFieldMvpolyMatrixDef_4 g M hM)
    (hBC : numberFieldFinrankRingHomDef_16) : numberFieldMvpolyMatrixDef_29 :=
  aux_lem_13192 hIn aux_lem_32920 aux_lem_17465
    aux_lem_17833 aux_lem_13814
    aux_lem_10336 aux_lem_29634
    aux_lem_21332 aux_lem_29652
    (aux_lem_9869 aux_lem_2968 aux_lem_31799
      aux_lem_31305 aux_lem_32067
      aux_lem_29945 aux_lem_2659
      aux_lem_7517 aux_lem_15473
      aux_lem_19759 aux_lem_2809 aux_lem_30644
      aux_lem_32866)
    aux_lem_23569 aux_lem_23431 aux_lem_30832
    aux_lem_10229 aux_lem_29733 aux_lem_7125
    aux_lem_15460 aux_lem_22741 aux_lem_20431
    aux_lem_19184 hAlg hBC

theorem aux_lem_10387 (hP : auxDef_11304)
    (hAC : auxDef_8399) : numberFieldMvpolyMatrixDef_29 :=
  aux_lem_19633 (aux_lem_26995 hP)
    (fun g M hM hd => hAC g M hM (aux_lem_1341 hM hd)) aux_lem_15639

end aux_sym_5167.aux_sym_6953
