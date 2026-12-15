module
public import Proofs.WittSubspace.AbelianHeightsMatrixExists216
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart66
public import Proofs.ArtinGalois.AbelianHeightsIdealNormIdealPart4
public import Proofs.ArtinGalois.AbelianHeightsIdealNormIdeal
public import Proofs.AbelianHeights.AbelianHeightsEqPart5
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic3336
public import Proofs.ComplexAnalytic.AbelianHeightsComplexAnalytic104
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred38

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs3868

open NumberField Module

def IsCoreArithmeticLtPred30 (L : ℕ → ℕ) (δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < b g M ∧ IsMatrixDetNormLePred g M (b g M) ∧ IsMvpolyPolyMatrixLtPred16 g M hM (δ g M) ∧
      IsMvpolyPolyMatrixEqPred4 g M hM

theorem core_arithmetic_eq_lem_15144 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {C₂ : ℕ → ℕ → ℕ → ℝ} (h₁ : IsLogHeightDiscrFinrankLePred2 M₁ C₁) (h₂ : IsMvpolyPolyFinrankExistsPred74 L C₂) :
    IsMvpolyPolyFinrankExistsPred14 (fun g n => M₁ g n * L g) (fun g n M d => C₁ g n M d + ⌈C₂ g M d⌉₊) := by
  intro g n
  obtain ⟨hp₁, h₁'⟩ := h₁ g n
  obtain ⟨hp₂, h₂'⟩ := h₂ g
  refine ⟨Nat.mul_pos hp₁ hp₂, fun M hM hdvd d τ hτ K _ _ i y hd hy hζ h_step_hyp_50860 F _ _ ρ hρ m hm => ?_⟩
  have a₁ := h₁' M hM ((dvd_mul_right _ _).trans hdvd) d τ hτ K i y hd hy
  have a₂ := h₂' M hM ((dvd_mul_left _ _).trans hdvd) d τ hτ K i y hd hy hζ h_step_hyp_50860 F ρ hρ m hm
  refine a₂.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hc := Nat.le_ceil (C₂ g M d)
  push_cast
  linarith

theorem core_arithmetic_eq_lem_11258 {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hP : IsArtinGaloisLtPred34 L₁ N) (hT : IsCoreArithmeticLtPred30 L₂ δ b) (hR : ∀ g, 0 < R g)
    (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → IsMvpolyPolyMatrixExistsPred18 g M hM) :
    IsArtinGaloisLtPred40 (fun g => L₁ g * L₂ g * R g) N δ b := by
  intro g
  obtain ⟨hp₁, h₁⟩ := hP g
  obtain ⟨hp₂, h₂⟩ := hT g
  refine ⟨Nat.mul_pos (Nat.mul_pos hp₁ hp₂) (hR g), fun M hM hdvd => ?_⟩
  have d₁ : L₁ g ∣ M := (Dvd.intro (L₂ g * R g) (by ring)).trans hdvd
  have d₂ : L₂ g ∣ M := (Dvd.intro (L₁ g * R g) (by ring)).trans hdvd
  have d₃ : R g ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  obtain ⟨hN, h_step_hyp_55808⟩ := h₁ M hM d₁
  obtain ⟨hb, h_le_hyp_4390, h_step_hyp_31798, h_step_hyp_9082⟩ := h₂ M hM d₂
  exact ⟨hN, hb, h_step_hyp_55808, h_le_hyp_4390, hC g M hM d₃, h_step_hyp_31798, h_step_hyp_9082⟩


theorem core_arithmetic_eq_lem_13592 {L : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hIn : IsArtinGaloisLtPred40 L N δ b) :
    IsMvpolyPolyFinrankExistsPred74 (fun g => L g * L g) (logSqrtDef_8 N δ b) :=
  witt_subspace_eq_lem_278 L L N δ b hIn (fun g => (hIn g).1) fun g M hM hd =>
    complex_analytic_eq_lem_588 g M hM ((hIn g).2 M hM hd).2.2.2.2.1

theorem core_arithmetic_eq_lem_10520 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hθ : IsLogHeightDiscrFinrankLePred2 M₁ C₁) (hIn : IsArtinGaloisLtPred40 L N δ b) :
    IsMvpolyPolyFinrankExistsPred14 (fun g n => M₁ g n * (L g * L g))
      (fun g n M d => C₁ g n M d + ⌈logSqrtDef_8 N δ b g M d⌉₊) :=
  core_arithmetic_eq_lem_15144 hθ (core_arithmetic_eq_lem_13592 hIn)

theorem core_arithmetic_eq_lem_6284 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ} (hθ : IsLogHeightDiscrFinrankLePred2 M₁ C₁)
    (hIn : IsArtinGaloisLtPred40 L N δ b) (hD : IsPrimeSpectrumFinrankMatrixExistsPred D) (hb : IsMatrixLtPred26)
    (hgen : IsMatrixLtPred40) (h_step_hyp_10650 : MatrixDetStruct26) :
    IsPrimeSpectrumIdealNormIdealLePred6 (artinGaloisDef_528 (fun g n => M₁ g n * (L g * L g))
      (fun g n M d => C₁ g n M d + ⌈logSqrtDef_8 N δ b g M d⌉₊) D logDef_76) := by
  have h₅ : ArtinGaloisStruct130 := schemes_curves_eq_lem_956
  have h_step_hyp_1986 := schemes_curves_eq_lem_1642 schemes_curves_eq_lem_234
    (schemes_curves_eq_lem_2792 schemes_curves_eq_lem_234 schemes_curves_eq_lem_3504)
    (schemes_curves_eq_lem_2088 core_arithmetic_eq_lem_6956
      schemes_curves_eq_lem_2742)
  have core_arithmetic_eq_lem_15176 := core_arithmetic_prop_lem_3580 h_step_hyp_10650 schemes_curves_eq_lem_1900
    (schemes_curves_eq_lem_3030 h_step_hyp_10650)
    (schemes_curves_eq_lem_1214 (schemes_curves_eq_lem_166 h_step_hyp_1986))
  exact core_arithmetic_eq_lem_4474 _ _ _ _ (core_arithmetic_eq_lem_10520 hθ hIn) hD
    (artin_galois_eq_lem_6478 matrix_linear_eq_lem_8244 polynomial_rings_eq_lem_810
      mvpoly_poly_matrix_exists_lem_16 core_arithmetic_eq_lem_15176 hb hgen h₅)
    (core_arithmetic_prop_lem_278 coeff_eq_lem_854 polynomial_rings_eq_lem_5558
      core_arithmetic_eq_lem_19936
      (core_arithmetic_prop_lem_2052 coeff_eq_lem_376 prime_spectrum_eq_lem_8))
    artin_galois_eq_lem_6446 h₅
    (ideal_eq_lem_8 matrix_linear_eq_lem_8244 polynomial_rings_eq_lem_3892 core_arithmetic_eq_lem_15176
      hb h₅)

theorem core_arithmetic_eq_lem_352 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L₁ L₂ R : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ} (hθ : IsLogHeightDiscrFinrankLePred2 M₁ C₁)
    (hP : IsArtinGaloisLtPred34 L₁ N) (hT : IsCoreArithmeticLtPred30 L₂ δ b) (hR : ∀ g, 0 < R g)
    (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → IsMvpolyPolyMatrixExistsPred18 g M hM)
    (hD : IsPrimeSpectrumFinrankMatrixExistsPred D) (hb : IsMatrixLtPred26) (hgen : IsMatrixLtPred40)
    (h_step_hyp_10650 : MatrixDetStruct26) :
    IsPrimeSpectrumIdealNormIdealLePred6 (artinGaloisDef_528
      (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈logSqrtDef_8 N δ b g M d⌉₊) D logDef_76) :=
  core_arithmetic_eq_lem_6284 hθ (core_arithmetic_eq_lem_11258 hP hT hR hC) hD hb hgen h_step_hyp_10650

theorem core_arithmetic_eq_lem_21550 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {D : ℕ → ℕ → ℕ → ℕ} (hθ : IsLogHeightDiscrFinrankLePred2 M₁ C₁) (hA : IsPrimeSpectrumFinrankExistsPred4 D) :
    IsPrimeSpectrumFinrankLePred (fun g n => 8 * M₁ (8 * g) n) D
      (abelianHeightsDef_728 C₁ D fun D _ => logDef_30 D) :=
  abelian_heights_eq_lem_2906 abelian_heights_eq_lem_2024 artin_galois_le_lem_1312 hθ hA

def IsCoreArithmeticLtPred74 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  IsPrimeSpectrumIdealNormIdealLePred6 C ∧ IsPrimeSpectrumExistsPred6 ∧ IsPrimeSpectrumEqPred8

theorem core_arithmetic_eq_lem_18222 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ}
    (hθ : IsLogHeightDiscrFinrankLePred2 M₁ C₁) (hP : IsArtinGaloisLtPred34 L₁ N) (hT : IsCoreArithmeticLtPred30 L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → IsMvpolyPolyMatrixExistsPred18 g M hM)
    (hD : IsPrimeSpectrumFinrankMatrixExistsPred D) (hb : IsMatrixLtPred26) (hgen : IsMatrixLtPred40)
    (h_step_hyp_10650 : MatrixDetStruct26) (h_mem_hyp_1476 : IsPrimeSpectrumExistsPred6) (h_step_hyp_37638 : IsPrimeSpectrumEqPred8) :
    IsCoreArithmeticLtPred74 (artinGaloisDef_528
      (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈logSqrtDef_8 N δ b g M d⌉₊) D logDef_76) :=
  ⟨core_arithmetic_eq_lem_352 hθ hP hT hR hC hD hb hgen h_step_hyp_10650, h_mem_hyp_1476, h_step_hyp_37638⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs3868
