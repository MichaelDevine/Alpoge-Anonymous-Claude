import Proofs.CoreArithmetic.CoreArithmeticNs1780CoreArithmeticEq
import Proofs.CoreArithmetic.AbelianSettingComputableEq
import Proofs.CoreArithmetic.AbelianSettingSchemesCurvesNs966

namespace AbelianSetting

open NumberField Module AbelianVariety Arithmetic2.AbelianHeights.Dual Arithmetic2.AbelianHeights.Neron CategoryTheory AlgebraicGeometry

def AbelianVariety.IsSchemesCurvesEqPred364 {K : Type} [Field K] (A : AbelianVariety K) : Arithmetic2.AbelianHeights.AbelianVariety K :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

def IsSchemesCurvesPropPred38 (c : ℕ → ℕ → ℕ) (p : ∀ (K : Type) [Field K] [NumberField K] (A : Arithmetic2.AbelianHeights.AbelianVariety K),
    Arithmetic2.AbelianHeights.AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim → ℝ → Prop) : Prop :=
  ArtinGaloisStruct670 c fun {K _ A} P q C => A.primeSpectrumDef_2 ≠ 0 → IsDense (submoduleDef_120 P) →
    ∀ m : Arithmetic2.AbelianHeights.AbelianHeightsNs168 K A.IsSchemesCurvesEqPred364.SchemesCurvesStruct8 A.IsSchemesCurvesEqPred364.dim, m.Regular2 →
      ∃ H ≤ C * (1 + Real.log |(discr K : ℝ)|) * q, p K A.IsSchemesCurvesEqPred364 m H

theorem AbelianVariety.ArtinGaloisNs3078.IsSchemesCurvesEqPred364 {K : Ground} [NumberField K] {A : AbelianVariety K} {w} (h : A.ArtinGaloisNs3078 w) :
    A.IsSchemesCurvesEqPred364.IsIdealPrimeSpectrumEqZeroPred w := fun γ hγ ⟨p, _, e, a, b⟩ n P hn o =>
  Additive.toMul.injective (Over.OverMorphism.ext
    ((((IsCombinatoricsGraphIffPred16.1 K).2 A).2.1 w).1 h p e { γ with commutes' := hγ } n P.toMul a b hn o))

theorem schemes_curves_prop_lem_664 {c : ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ} {p} (schemes_curves_prop_lem_1272 : IsIdealNormIdealLogExistsPred c) (h : IsArtinGaloisPropPred154 C p)
    {c' : ℕ → ℕ → ℕ} (e : ∀ g d, c' g d = (g + 1 + C g 0 d) * c g d) : IsSchemesCurvesPropPred38 c' p := by
  obtain rfl : c' = _ := funext₂ e
  intro K _ A m X P q hq g₀ dense f hf
  obtain ⟨S, good, sum⟩ := schemes_curves_prop_lem_1272 K A m X P q hq g₀ dense
  refine ⟨_, ?_, h 0 K A.IsSchemesCurvesEqPred364 S (fun w hw => (good w hw).IsSchemesCurvesEqPred364) f hf⟩
  change (A.primeSpectrumDef_2 / 2 + _ : ℝ) * _ + C A.primeSpectrumDef_2 0 _ ≤ _
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have le := div_le_self (add_nonneg s₀ D₀) d₁
  have low := div_nonneg (add_nonneg s₀ D₀) (zero_le_one.trans d₁)
  push_cast
  generalize (_ + Real.log _) / (finrank ℚ K : ℝ) = t at le low
  generalize ∑ w ∈ S, Real.log _ = s at s₀ sum le
  generalize Real.log _ = D at D₀ le
  have g₁ := Nat.cast_nonneg (α := ℝ) A.primeSpectrumDef_2
  have C₀ := Nat.cast_nonneg (α := ℝ) (C A.primeSpectrumDef_2 0 (finrank ℚ K))
  have key : 1 + t ≤ (1 + D) * (c A.primeSpectrumDef_2 (finrank ℚ K) * q) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key (add_nonneg (add_nonneg g₁ zero_le_one) C₀)]

def schemesCurvesDef_788 (g d : ℕ) : ℕ := (g + 1 + _root_.ack 28 (g + d + 5)) * _root_.ack 9 (g + d + 5)

def IsSchemesCurvesExistsPred130 : Prop := IsSchemesCurvesPropPred38 schemesCurvesDef_788 fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : Arithmetic2.AbelianHeights.AbelianVariety L') [Algebra A.SchemesCurvesStruct8 A'.SchemesCurvesStruct8],
    Arithmetic2.AbelianHeights.IsCompositum (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.SchemesCurvesStruct8 A'.SchemesCurvesStruct8) →
      ∀ 𝒩 : SchemesCurvesNs618 A' (𝓞 L'), 𝒩.IsSchemeExistsPred2 ∨ IsProper 𝒩.hom →
        IsSchemesCurvesPropPred32 m (𝒩.convexMeasureDef_76 (m.primeSpectrumCoeffDef L' A'.SchemesCurvesStruct8)) H

def IsFinrankLePred70 : Prop :=
  IsSchemesCurvesPropPred38 schemesCurvesDef_788 fun K _ _ _ m H => m.mvpolyPolyIdealDef_80 ≤ ((finrank ℚ K * H : ℝ) : EReal)

theorem SchemesCurvesNs966.schemes_curves_eq_lem_248 (h : SchemesCurvesNs966) : IsSchemesCurvesExistsPred130 ∧ IsFinrankLePred70 :=
  ⟨schemes_curves_prop_lem_664 h.2.2.1 Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1780.core_arithmetic_eq_lem_15100 fun _ _ => by rw [schemesCurvesDef_788, add_zero],
    schemes_curves_prop_lem_664 h.2.2.1 Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1780.core_arithmetic_eq_lem_3974 fun _ _ => by rw [schemesCurvesDef_788, add_zero]⟩

end AbelianSetting
