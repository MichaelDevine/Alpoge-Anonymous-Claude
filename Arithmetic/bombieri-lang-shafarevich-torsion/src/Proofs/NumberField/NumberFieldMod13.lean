module
public import Proofs.Measure.MeasureNumberFieldPlaceNeZero2
public import Proofs.NumberField.NumberFieldFinrankIdeal8
public import Proofs.Galois.GaloisNumberFieldFinrankLe
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe
public import Proofs.NumberField.NumberFieldFinrankLog14
public import Proofs.General.AuxLemmas357
public import Proofs.Measure.MeasureMvpolyPoly8
public import Proofs.Measure.MeasureGaloisIntermediateField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6654

open NumberField Module

def auxDef_5499 (L : ℕ → ℕ) (δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < b g M ∧ matrixDetComplexDef_7 g M (b g M) ∧ numberFieldMvpolyMatrixDef_49 g M hM (δ g M) ∧
      numberFieldMvpolyMatrixDef_10 g M hM

theorem aux_lem_19549 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {C₂ : ℕ → ℕ → ℕ → ℝ} (h₁ : numberFieldMatrixFinrankDef_7 M₁ C₁) (h₂ : numberFieldMvpolyMatrixDef_31 L C₂) :
    numberFieldMvpolyMatrixDef_9 (fun g n => M₁ g n * L g) (fun g n M d => C₁ g n M d + ⌈C₂ g M d⌉₊) := by
  intro g n
  obtain ⟨hp₁, h₁'⟩ := h₁ g n
  obtain ⟨hp₂, h₂'⟩ := h₂ g
  refine ⟨Nat.mul_pos hp₁ hp₂, fun M hM hdvd d τ hτ K _ _ i y hd hy hζ h_step_45035 F _ _ ρ hρ m hm => ?_⟩
  have a₁ := h₁' M hM ((dvd_mul_right _ _).trans hdvd) d τ hτ K i y hd hy
  have a₂ := h₂' M hM ((dvd_mul_left _ _).trans hdvd) d τ hτ K i y hd hy hζ h_step_45035 F ρ hρ m hm
  refine a₂.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hc := Nat.le_ceil (C₂ g M d)
  push_cast
  linarith

theorem aux_lem_14582 {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hP : auxDef_6070 L₁ N) (hT : auxDef_5499 L₂ δ b) (hR : ∀ g, 0 < R g)
    (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → numberFieldMvpolyMatrixDef_8 g M hM) :
    auxDef_6120 (fun g => L₁ g * L₂ g * R g) N δ b := by
  intro g
  obtain ⟨hp₁, h₁⟩ := hP g
  obtain ⟨hp₂, h₂⟩ := hT g
  refine ⟨Nat.mul_pos (Nat.mul_pos hp₁ hp₂) (hR g), fun M hM hdvd => ?_⟩
  have d₁ : L₁ g ∣ M := (Dvd.intro (L₂ g * R g) (by ring)).trans hdvd
  have d₂ : L₂ g ∣ M := (Dvd.intro (L₁ g * R g) (by ring)).trans hdvd
  have d₃ : R g ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  obtain ⟨hN, h_step_49430⟩ := h₁ M hM d₁
  obtain ⟨hb, h_step_16022, h_step_28045, h_step_7988⟩ := h₂ M hM d₂
  exact ⟨hN, hb, h_step_49430, h_step_16022, hC g M hM d₃, h_step_28045, h_step_7988⟩


theorem aux_lem_17556 {L : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hIn : auxDef_6120 L N δ b) :
    numberFieldMvpolyMatrixDef_31 (fun g => L g * L g) (logSqrtDef_9 N δ b) :=
  aux_lem_2842 L L N δ b hIn (fun g => (hIn g).1) fun g M hM hd =>
    aux_lem_19140 g M hM ((hIn g).2 M hM hd).2.2.2.2.1

theorem aux_lem_13617 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hθ : numberFieldMatrixFinrankDef_7 M₁ C₁) (hIn : auxDef_6120 L N δ b) :
    numberFieldMvpolyMatrixDef_9 (fun g n => M₁ g n * (L g * L g))
      (fun g n M d => C₁ g n M d + ⌈logSqrtDef_9 N δ b g M d⌉₊) :=
  aux_lem_19549 hθ (aux_lem_17556 hIn)

theorem aux_lem_8137 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ} (hθ : numberFieldMatrixFinrankDef_7 M₁ C₁)
    (hIn : auxDef_6120 L N δ b) (hD : galoisIntermediateFieldNumberFieldDef_3 D) (hb : intermediateFieldNumberFieldMatrixDef_7)
    (hgen : intermediateFieldNumberFieldMvpolyDef_17) (h_step_9363 : matrixDetRingHomDef_13) :
    intermediateFieldNumberFieldFinrankDef_20 (finsetSumDef_45 (fun g n => M₁ g n * (L g * L g))
      (fun g n M d => C₁ g n M d + ⌈logSqrtDef_9 N δ b g M d⌉₊) D logDef_144) := by
  have h₅ : algHomDef_47 := aux_sym_2750
  have h_step_1720 := aux_lem_13308 aux_lem_2128
    (aux_lem_23073 aux_lem_2128 aux_lem_28800)
    (aux_lem_16928 aux_lem_8900
      aux_lem_22598)
  have aux_sym_6589 := aux_lem_30436 h_step_9363 aux_lem_15353
    (aux_lem_24858 h_step_9363)
    (aux_lem_9902 (aux_lem_1598 h_step_1720))
  exact aux_lem_5803 _ _ _ _ (aux_lem_13617 hθ hIn) hD
    (aux_lem_20642 aux_lem_19506 aux_lem_3962
      aux_lem_32419 aux_sym_6589 hb hgen h₅)
    (aux_lem_1964 aux_lem_28203 aux_lem_24865
      aux_lem_25834
      (aux_lem_17203 aux_lem_11807 aux_lem_19383))
    aux_lem_20547 h₅
    (aux_lem_977 aux_lem_19506 aux_lem_17499 aux_sym_6589
      hb h₅)

theorem aux_lem_659 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L₁ L₂ R : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ} (hθ : numberFieldMatrixFinrankDef_7 M₁ C₁)
    (hP : auxDef_6070 L₁ N) (hT : auxDef_5499 L₂ δ b) (hR : ∀ g, 0 < R g)
    (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → numberFieldMvpolyMatrixDef_8 g M hM)
    (hD : galoisIntermediateFieldNumberFieldDef_3 D) (hb : intermediateFieldNumberFieldMatrixDef_7) (hgen : intermediateFieldNumberFieldMvpolyDef_17)
    (h_step_9363 : matrixDetRingHomDef_13) :
    intermediateFieldNumberFieldFinrankDef_20 (finsetSumDef_45
      (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈logSqrtDef_9 N δ b g M d⌉₊) D logDef_144) :=
  aux_lem_8137 hθ (aux_lem_14582 hP hT hR hC) hD hb hgen h_step_9363

theorem aux_lem_27849 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {D : ℕ → ℕ → ℕ → ℕ} (hθ : numberFieldMatrixFinrankDef_7 M₁ C₁) (hA : intermediateFieldNumberFieldMatrixDef_9 D) :
    intermediateFieldNumberFieldMatrixDef_2 (fun g n => 8 * M₁ (8 * g) n) D
      (finsetSumDef_135 C₁ D fun D _ => logDef_46 D) :=
  aux_lem_29920 aux_lem_20842 aux_lem_12088 hθ hA

def auxDef_10980 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  intermediateFieldNumberFieldFinrankDef_20 C ∧ intermediateFieldNumberFieldFinsetDef_2 ∧ intermediateFieldNumberFieldFinsetDef

theorem aux_lem_23624 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ}
    (hθ : numberFieldMatrixFinrankDef_7 M₁ C₁) (hP : auxDef_6070 L₁ N) (hT : auxDef_5499 L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → numberFieldMvpolyMatrixDef_8 g M hM)
    (hD : galoisIntermediateFieldNumberFieldDef_3 D) (hb : intermediateFieldNumberFieldMatrixDef_7) (hgen : intermediateFieldNumberFieldMvpolyDef_17)
    (h_step_9363 : matrixDetRingHomDef_13) (h_step_18265 : intermediateFieldNumberFieldFinsetDef_2) (h_step_33234 : intermediateFieldNumberFieldFinsetDef) :
    auxDef_10980 (finsetSumDef_45
      (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈logSqrtDef_9 N δ b g M d⌉₊) D logDef_144) :=
  ⟨aux_lem_659 hθ hP hT hR hC hD hb hgen h_step_9363, h_step_18265, h_step_33234⟩

end aux_sym_5167.aux_sym_6953.AuxNs6654
