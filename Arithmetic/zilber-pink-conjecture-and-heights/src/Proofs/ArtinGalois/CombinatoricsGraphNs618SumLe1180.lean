module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs3064
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_le_lem_1180 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} (s : Finset σ)
    (u v : σ → X) : dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ k ∈ s, dist (u k) (v k) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

theorem sum_le_lem_1362 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} (s : Finset σ)
    (u : σ → X) : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s u) ≤ ∑ k ∈ s, norm_integral_eq_of_measurable_lem (u k) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hb := convex_measure_eq_lem_7224 (u i) (List.foldr (· ⊞₂ ·) 0 (List.map u l)) (0 : X) 0
    rw [show (0 : X) ⊞₂ 0 = 0 from CoreArithmeticNs3666.convex_measure_eq_lem_2852 0] at hb
    exact hb.trans (add_le_add le_rfl ih)

theorem log_le_of_ncard_lem_2 {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H Z ≤ Real.log N := by
  haveI : Fintype (Set.range Z) := IsConvexMeasureExistsPred82.convex_measure_eq_lem_52.fintype
  obtain ⟨I, hI⟩ := IsConvexMeasureExistsPred82
  let Z₁ : towerBound → Set.range Z := fun o => ⟨Z o, o, rfl⟩
  have hI₁ : DependsOn Z₁ (I : Set CombinatoricsGraphNs16) := fun x y hxy => Subtype.ext (hI hxy)
  have hmono : H Z ≤ H Z₁ := log_card_sum_le_lem_82 ⟨I, hI₁⟩ fun ω ω' h => congrArg Subtype.val h
  have hcard : H Z₁ ≤ Real.log (Fintype.card (Set.range Z)) := by
    rw [CombinatoricsGraphNs104.convex_measure_eq_lem_3884 hI₁]
    exact ComplexAnalyticNs196.log_card_sum_le_lem_20 _
  have hc : Fintype.card (Set.range Z) = (Set.range Z).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [hc] at hcard
  refine hmono.trans (hcard.trans ?_)
  rcases Nat.eq_zero_or_pos (Set.range Z).ncard with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hN)

theorem card_le_lem_434 {h : ConvexMeasureReductionNs L} {κ : Type} [Fintype κ] {Γ : Type} (Z Z' : κ → towerBound → Γ) (IsConvexMeasureExistsPred82 : ∀ α, Loc (Z α))
    (hZ' : ∀ α, Loc (Z' α)) {N : ℕ} (hN : ∀ α, (Set.range (Z α)).ncard ≤ N)
    (hN' : ∀ α, (Set.range (Z' α)).ncard ≤ N) {τ' : ℝ} (h0 : 0 ≤ τ') (h1 : τ' ≤ 1)
    (hτ : ∀ α, card_abs_prod_le_lem (fun o => Z α o ≠ Z' α o) ≤ τ') (t : κ → ℝ≥0) :
    dist (coreArithmeticDef_1216 h.W Z t) (coreArithmeticDef_1216 h.W Z' t) ≤ ∑ α, (t α : ℝ) * (2 * artinGaloisDef_72 τ' (Real.log N)) := by
  unfold coreArithmeticDef_1216
  refine (sum_le_lem_1180 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact mul_le_mul_of_nonneg_left (log_le_of_ncard_lem h.W (IsConvexMeasureExistsPred82 α) (hZ' α) (hN α) (hN' α) h0 h1 (hτ α))
    (NNReal.coe_nonneg _)

theorem log_sqrt_le_of_ncard_lem {h : ConvexMeasureReductionNs L} {κ : Type} [Fintype κ] {Γ : Type} (Z : κ → towerBound → Γ) (IsConvexMeasureExistsPred82 : ∀ α, Loc (Z α)) {N : ℕ}
    (hN1 : 1 ≤ N) (hN : ∀ α, (Set.range (Z α)).ncard ≤ N) (t : κ → ℝ≥0) :
    norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 h.W Z t) ≤ ∑ α, (t α : ℝ) * Real.sqrt (Real.log N) := by
  unfold coreArithmeticDef_1216
  refine (sum_le_lem_1362 _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [convex_measure_eq_lem_6884]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  have h2 := convex_measure_eq_lem_5852 (W := h.W) (IsConvexMeasureExistsPred82 α)
  calc norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 h.W (Z α)) = Real.sqrt (H (Z α)) := by rw [← h2, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
    _ ≤ Real.sqrt (Real.log N) := Real.sqrt_le_sqrt (log_le_of_ncard_lem_2    (IsConvexMeasureExistsPred82 α) (hN α))

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs3064
