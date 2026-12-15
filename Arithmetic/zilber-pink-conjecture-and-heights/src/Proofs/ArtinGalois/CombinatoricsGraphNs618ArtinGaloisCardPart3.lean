module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs706
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsPred16
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart17
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]

variable {c₂ cF : ℕ} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem artin_galois_prop_of_card_lem_92 (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) {c : ℕ} (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.IsArtinGaloisPropPred120 AlgebraicNumbers a) (hν : (Fintype.card ν : ℝ) ≤ val_fld_3224 ^ 4 + 2)
    {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} (hX : MatrixLinearNs1134 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y)
    (hQ : (AlgebraicNumbers y : ℝ) * sc.T ^ c ≤ AlgebraicNumbers x) (τ : L ≃ₐ[ℚ] L) {MatrixLinearNs298 : ℝ} (h_measurable_hyp_14 : g.β ≤ MatrixLinearNs298) (h_eq_hyp_5570 : MatrixLinearNs298 ≤ g.β * sc.T ^ 2)
    (hint : ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ)
    (val_fld_2332 : ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ MatrixLinearNs298 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ MatrixLinearNs298 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ')) :
    ∃ MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c (CoreArithmeticNs706 x y) Unit (ArtinGaloisStruct256 w AlgebraicNumbers x y) (convexMeasureDef_696 w.D (AlgebraicNumbers y)) (AlgebraicNumbers x) (coreArithmeticDef_1582 AlgebraicNumbers x y),
      IsArtinGaloisPropPred126 x y hxy X a τ MatrixLinearNs298 MatrixLinearNs2022 := by
  exact ArtinGaloisNs1440.artin_galois_prop_of_card_lem_92 K hc hc₂ hK hν hX hxy hQ τ h_measurable_hyp_14 h_eq_hyp_5570 hint val_fld_2332 heq

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {MatrixLinearNs298 : ℝ}
  {MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c (CoreArithmeticNs706 x y) Unit (ArtinGaloisStruct256 w AlgebraicNumbers x y) (convexMeasureDef_696 w.D (AlgebraicNumbers y)) (AlgebraicNumbers x) (coreArithmeticDef_1582 AlgebraicNumbers x y)}

theorem artin_galois_eq_lem_5472 (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) (hK : K.IsArtinGaloisPropPred120 AlgebraicNumbers a) (hX : MatrixLinearNs1134 fun o γ => X γ o)
    (h_step_hyp_56438 : IsArtinGaloisPropPred126 x y hxy X a τ MatrixLinearNs298 MatrixLinearNs2022) {o : ℝ} (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a o) (X' : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers x)) (hX' : MatrixLinearNs1134 X') :
    w.ArtinGaloisNs2986 sc MatrixLinearNs2022.a (fun α => α.elim (w.artinGaloisDef_1058 1 X') fun γ => w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U γ))
      (Λ.IsConvexMeasureExistsPred2 (Function.update X x X')) := by
  exact CombinatoricsGraphNs180.artin_galois_eq_lem_5472 K hK hX h_step_hyp_56438 Λ X' hX'

open scoped Classical in
theorem artin_galois_prop_lem_2512 (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) (hK : K.IsArtinGaloisPropPred120 AlgebraicNumbers a) (hX : MatrixLinearNs1134 fun o γ => X γ o)
    (h_step_hyp_56438 : IsArtinGaloisPropPred126 x y hxy X a τ MatrixLinearNs298 MatrixLinearNs2022) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a' o') :
    w.ArtinGaloisNs2986 sc (MatrixLinearNs2022.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) MatrixLinearNs2022.V (Λ'.IsConvexMeasureExistsPred2 X) := by
  exact CombinatoricsGraphNs180.artin_galois_prop_lem_2512 K hK hX h_step_hyp_56438 ha' Λ'

theorem sum_eq_lem_2038 (h_step_hyp_56438 : IsArtinGaloisPropPred126 x y hxy X a τ MatrixLinearNs298 MatrixLinearNs2022) :
    ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.a (none, τ')) = CombinatoricsGraphNs232.sumDef_86 sc a x := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := h_step_hyp_56438
  simp [hA, IsCoreArithmeticExistsPred320, CombinatoricsGraphNs232.sumDef_86]

theorem sum_eq_lem_2440 (h_step_hyp_56438 : IsArtinGaloisPropPred126 x y hxy X a τ MatrixLinearNs298 MatrixLinearNs2022) :
    ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.a (some (.inr ()), τ')) = CombinatoricsGraphNs232.sumDef_86 sc a y := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := h_step_hyp_56438
  simp [hA, IsCoreArithmeticExistsPred320, CombinatoricsGraphNs232.sumDef_86]

theorem sum_mem_lem_844 (h_step_hyp_56438 : IsArtinGaloisPropPred126 x y hxy X a τ MatrixLinearNs298 MatrixLinearNs2022) :
    ∑ γ : CoreArithmeticNs706 x y, ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.a (some (.inl γ), τ')) =
      ∑ γ ∈ (Finset.univ.erase x).erase y, CombinatoricsGraphNs232.sumDef_86 sc a γ := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := h_step_hyp_56438
  rw [Finset.sum_subtype ((Finset.univ.erase x).erase y) (p := fun γ => γ ≠ x ∧ γ ≠ y)
    (by intro γ; simp [and_comm])]
  · simp [hA, IsCoreArithmeticExistsPred320, CombinatoricsGraphNs232.sumDef_86]
  · infer_instance

variable {lo hi : ℝ}

theorem artin_galois_le_lem_88 (h : IsArtinGaloisEqPred1026 (g := g) a x y τ lo hi) :
    ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ := by
  obtain ⟨A, B, hA, hB, -, -, hM⟩ := h
  intro m μ
  rw [hA, hB]
  simp only [WittSubspaceNs8.convex_measure_eq_lem_2594]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hφ, hle, -, -⟩ := hM i
    by_cases h1 : m < (B τ).f i
    · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hle), hφ]
    · rw [if_neg h1]; exact bot_le
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hφ, -, hle', -⟩ := hM i
    by_cases h1 : m + 1 < (A τ).f i
    · rw [if_pos h1, if_pos (by omega), hφ]
    · rw [if_neg h1]; exact bot_le

theorem artin_galois_ne_lem_112 (h : IsArtinGaloisEqPred1026 (g := g) a x y τ lo hi) : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ') := by
  obtain ⟨A, B, hA, hB, hBA, -, -⟩ := h
  intro τ' hτ'
  rw [hA, hB, hBA τ' hτ']

theorem convex_measure_ne_zero_lem_26 (h : IsArtinGaloisEqPred1026 (g := g) a x y τ lo hi) (hT : 1 ≤ sc.T) (hlo : g.β ≤ lo) (h_measurable_hyp_14 : g.β ≤ MatrixLinearNs298)
    (h_eq_hyp_5570 : MatrixLinearNs298 ≤ lo ∨ MatrixLinearNs298 = g.β) :
    ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ MatrixLinearNs298 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ MatrixLinearNs298 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ := by
  exact ConvexMeasureNs2108.convex_measure_ne_zero_lem_26 h hT hlo h_measurable_hyp_14 h_eq_hyp_5570

theorem convex_measure_eq_lem_3236 (h_step_hyp_56438 : IsArtinGaloisPropPred126 x y hxy X a τ MatrixLinearNs298 MatrixLinearNs2022) (h : IsArtinGaloisEqPred1026 (g := g) a x y τ lo hi) : MatrixLinearNs2022.ConvexMeasureNs1968 lo hi := by
  exact ConvexMeasureNs2108.convex_measure_eq_lem_3236 h_step_hyp_56438 h

theorem convex_measure_le_lem_3100 (h_step_hyp_56438 : IsArtinGaloisPropPred126 x y hxy X a τ MatrixLinearNs298 MatrixLinearNs2022) (h : IsArtinGaloisEqPred1026 (g := g) a x y τ lo hi)
    (hlo : 0 ≤ lo ∧ 0 ≤ hi) : MatrixLinearNs2022.D₁ ≤ MatrixLinearNs2022.MatrixLinearNs298 * hi := by
  exact ConvexMeasureNs2108.convex_measure_le_lem_3100 h_step_hyp_56438 h hlo

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150
