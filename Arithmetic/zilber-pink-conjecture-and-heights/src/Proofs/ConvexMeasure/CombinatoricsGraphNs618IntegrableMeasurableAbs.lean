module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod332
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumMem1540
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMem
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart11
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart27
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableEq68
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55
public import Proofs.ConvexMeasure.ConvexMeasureNs878PrimeZmodLePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1962
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : towerBound → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : towerBound → ZMod (p ^ n)}


theorem integrable_prop_of_measurable_abs_lem_20 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ, |f μ| ≤ C) :
    Integrable f (zmodDef_38 p) :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using hC μ)

theorem integrable_eq_of_measurable_lem_12 {f : ℝ → ℝ≥0} (hf : Measurable f) {C : ℝ} (hC : ∀ μ ∈ matrix_linear_eq_lem_80 p, (f μ : ℝ) ≤ C) :
    Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ)) (zmodDef_38 p) := by
  refine integrable_prop_of_measurable_abs_lem_20 (p := p) (measurable_coe_nnreal_real.comp (hf.indicator measurable_eq_lem_68)) (max C 0)
    fun μ => ?_
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, NNReal.abs_eq]
    exact (hC μ hμ).trans (le_max_left _ _)
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

theorem measurable_prime_le_lem_2 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (artinGaloisDef_1432 U) :=
  measurable_real_toNNReal.indicator hU

omit [Fact p.Prime] in
theorem artin_galois_le_of_val_lem (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) (μ : ℝ) : (artinGaloisDef_1432 U μ : ℝ) ≤ p := by
  by_cases hμ : μ ∈ U
  · have h := hUI hμ
    rw [hW.1 p] at h
    simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ, Real.coe_toNNReal _ (by linarith [h.1] : (0 : ℝ) ≤ μ)]
    exact h.2.le
  · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]

theorem integrable_eq_of_measurable_lem_26 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) :
    Integrable (fun μ => (artinGaloisDef_1432 U μ : ℝ)) (zmodDef_38 p) :=
  integrable_prop_of_measurable_abs_lem_20 (p := p) (measurable_coe_nnreal_real.comp (measurable_prime_le_lem_2 hU)) p fun μ => by
    rw [NNReal.abs_eq]; exact artin_galois_le_of_val_lem hW hUI μ

omit [Fact p.Prime] in
theorem integrable_prime_eq_zero_lem {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) {μ : ℝ} (hμ : μ ∉ matrix_linear_eq_lem_80 p) : artinGaloisDef_1432 U μ = 0 := by
  have : μ ∉ U := fun h => hμ (hUI h)
  simp [artinGaloisDef_1432, Set.indicator_of_notMem this]

theorem abs_le_lem_996 (x y x' y' : ℝ≥0) :
    |((x - y : ℝ≥0) : ℝ) - ((x' - y' : ℝ≥0) : ℝ)| ≤ |(x : ℝ) - x'| + |(y : ℝ) - y'| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  rcases le_total ((x : ℝ) - y) 0 with h1 | h1 <;> rcases le_total ((x' : ℝ) - y') 0 with h2 | h2 <;>
    simp only [max_eq_right h1, max_eq_left h1, max_eq_right h2, max_eq_left h2] <;>
    cases abs_cases ((x : ℝ) - x') <;> cases abs_cases ((y : ℝ) - y') <;> cases abs_cases (((x : ℝ) - y) - (x' - y')) <;>
    first | (rw [abs_of_nonneg (by linarith)]; linarith) | (rw [abs_of_nonpos (by linarith)]; linarith) | linarith



theorem convex_measure_prop_of_zmod_lem_156 {L₁ L₂ : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L₁ L₂) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L₁ L₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact ConvexMeasureNs878.sum_zmod_eq_lem_24 hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

omit [W.IsDense] in
theorem convex_measure_lt_of_measurable_lem {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {j : ℕ}
    (hj : j ≤ n) : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 j γ) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact hm
    · exact measurable_const
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact hB μ
    · simp
  · unfold IsPrimeZmodLtPred4; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (Nat.lt_of_succ_lt h1) h2
    · simp
    · exact le_rfl
  · unfold IsPrimeZmodLtPred4; funext μ; simp [show ¬ m < j by omega]

theorem convex_measure_eq_of_zmod_lem_460 {L₁ : towerBound → ZMod (p ^ n)} (hW : IsConvexMeasureIffPred8) (hL : MatrixLinearNs1134 L₁) (t : ℝ≥0) :
    t • IsMvpolyPolyIdealEqZeroPred12 W L₁ = primeZmodDef_20 S n (IsPrimeZmodLtPred4 n fun _ => t) L₁ := by
  have h1 := convex_measure_eq_lem_1766 S hW (le_refl n) hL
  have h_step_hyp_26672 : zmodZmodDef p n ∘ L₁ = L₁ := by funext ω; simp [zmodZmodDef]
  rw [h_step_hyp_26672] at h1
  have hs := artin_galois_mem_lem_746 S (convex_measure_lt_of_measurable_lem (n := n) (γ := fun _ => (1 : ℝ≥0)) measurable_const
    ⟨1, fun _ => le_rfl⟩ le_rfl) t hL
  have he : t • IsPrimeZmodLtPred4 n (fun _ => (1 : ℝ≥0)) = IsPrimeZmodLtPred4 n (fun _ => t) := by
    funext i μ
    simp only [IsPrimeZmodLtPred4, Pi.smul_apply]
    split_ifs <;> simp
  rw [he] at hs
  rw [hs, ← h1]
  rfl

theorem zmod_le_lem_76 {φ : ℕ → ℝ → ℝ≥0} (hφ : ConvexMeasureNs1910 n φ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (hF : ConvexMeasureNs2250 E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : towerBound → Δ'} (hZ' : Indep L Z') :
    t * mass_2 p n φ ≤ tensorLiouvilleDef_126 (t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) (zmodDef_164 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := by
  rw [← zmod_eq_lem_828 S hφ hE v, convex_measure_eq_of_zmod_lem_466 S hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF]
  have h_finrank_le_hyp_46 := convex_measure_prop_of_zmod_lem_156 hF hE
  have h1 := convex_measure_le_lem_3684 (t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) (primeZmodDef_20 S n φ L) (primeZmodDef_20 S n φ L')
  rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, convex_measure_eq_lem_1614 S hφ h_finrank_le_hyp_46.computable_eq_lem_10 hZ'] at h1
  have hu : ConvexMeasureNs956 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) := (convex_measure_eq_lem_6708 (Loc.mvpoly_poly_eq_lem_28 hZ'.1 hZ'.2.1)).convex_measure_eq_lem_7594 (Loc.mvpoly_poly_eq_lem_28 hZ'.1 hZ'.2.1)
  have h2 := core_arithmetic_lt_lem_72 S hφ h_finrank_le_hyp_46.snd hu
  rw [convex_measure_eq_lem_500] at h2
  have ht : (0 : ℝ) ≤ t := t.2
  nlinarith

theorem convex_measure_eq_lem_5362 {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) (t : ℝ≥0) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun _ => t) (artinGaloisDef_1432 U) = t * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) := by
  unfold primeIntegralPrimeDef primeIntegralPrimeDef_2
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ U
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, artinGaloisDef_1432, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]

theorem convex_measure_le_of_zmod_lem_144 {Δ' : Type} {Z' : towerBound → Δ'} (hZ' : Loc Z') (t : ℝ≥0) {b e : ℕ → ℝ → ℝ≥0}
    (hb : ConvexMeasureNs1910 n b) (he : ConvexMeasureNs1910 n e) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (w : OnePoint (ZMod p)) :
    0 ≤ tensorLiouvilleDef_126 (t • IsMvpolyPolyIdealEqZeroPred12 W Z') (zmodDef_164 S n b e E₁ E₂ w) := by
  have hl := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE w).1
  have hu : ConvexMeasureNs956 (IsMvpolyPolyIdealEqZeroPred12 W Z') := (convex_measure_eq_lem_6708 hZ').convex_measure_eq_lem_7594 hZ'
  have h1 := convex_measure_le_lem_3684 (t • IsMvpolyPolyIdealEqZeroPred12 W Z') (primeZmodDef_20 S n b (absZmodDef_14 E₁ E₂ w)) (primeZmodDef_20 S n e (absZmodDef_26 E₁ E₂ w))
  have h2 := core_arithmetic_lt_lem_72 S hb hl.computable_eq_lem_10 hu
  have h3 := core_arithmetic_lt_lem_72 S he hl.snd hu
  rw [convex_measure_eq_lem_500] at h2 h3
  rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_1146] at h1
  have ht : (0 : ℝ) ≤ t := t.2
  have : 0 ≤ (t : ℝ) * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z') (primeZmodDef_20 S n b (absZmodDef_14 E₁ E₂ w)) +
      t * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z') (primeZmodDef_20 S n e (absZmodDef_26 E₁ E₂ w)) := by positivity
  exact this.trans h1

theorem card_le_of_measurable_lem_6 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (h_subset_hyp_240 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (core_arithmetic_eq_lem_15176 : v ∉ N) (hF : ConvexMeasureNs2250 E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : towerBound → Δ'}
    (hZ' : Indep L Z') :
    m * (t * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U)) + ((min t hi.toNNReal : ℝ≥0) : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) *
        (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) (zmodDef_20 S n N U m E₁ E₂) := by
  have h_finrank_le_hyp_46 := convex_measure_prop_of_zmod_lem_156 hF hE
  rw [(convex_measure_eq_zero_lem_1022 hZ').1, convex_measure_eq_lem_5054, convex_measure_eq_of_zmod_lem_460 S hW h_finrank_le_hyp_46.computable_eq_lem_10 t]
  have hb := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (zmodDef_20 S n N U m E₁ E₂) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v)
    (primeZmodDef_20 S n (IsPrimeZmodLtPred4 n fun _ => t) L) (t • IsMvpolyPolyIdealEqZeroPred12 W Z')
  have hgb : ∃ B : ℝ≥0, ∀ μ, artinGaloisDef_1432 U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (h_subset_hyp_240 hμ).2
    · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]⟩
  have hg := card_sum_le_of_measurable_lem_2 S hW hU hUI hm hk hE (t • IsMvpolyPolyIdealEqZeroPred12 W Z')
  have hpos : 0 ≤ (N.card : ℝ)⁻¹ * ∑ w ∈ N, tensorLiouvilleDef_126 (t • IsMvpolyPolyIdealEqZeroPred12 W Z')
      (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
    exact convex_measure_le_of_zmod_lem_144 S hZ'.2.1 t (convex_measure_lt_of_measurable_lem (measurable_prime_le_lem_2 hU) hgb (by omega))
      (convex_measure_lt_of_measurable_lem (measurable_prime_le_lem_2 hU) hgb (by omega)) hE w
  have hpb := convex_measure_prop_of_measurable_card_lem_2 S hW hU hUI hlo h_subset_hyp_240 hm hk hE core_arithmetic_eq_lem_15176 hF (r := fun _ => t) measurable_const
    ⟨t, fun _ => le_rfl⟩ (t := min t hi.toNNReal)
    (by rw [NNReal.coe_min, Real.coe_toNNReal _ hhi]; exact min_le_right _ _) (fun _ _ => min_le_left _ _)
  rw [convex_measure_eq_lem_5362 hUI] at hpb
  linarith


theorem measurable_prop_of_zmod_lem_2 {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (m : ℕ) (hd : ∀ w, Measurable (d w m)) :
    Measurable (sumZmodZmodDef_20 N d m) := by
  unfold sumZmodZmodDef_20
  refine Measurable.real_toNNReal ((Finset.measurable_sum _ fun w _ => ?_).sub (measurable_const.mul measurable_id))
  exact (measurable_const.mul ((measurable_coe_nnreal_real.comp (hd w)).min measurable_id)).sub
    (measurable_coe_nnreal_real.comp (hd w))

omit [Fact p.Prime] in
theorem card_le_of_zmod_lem_22 (hW : IsConvexMeasureIffPred8) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ}
    (hμ : μ ∈ matrix_linear_eq_lem_80 p) : (sumZmodZmodDef_20 N d m μ : ℝ) ≤ N.card * p := by
  rw [hW.1 p] at hμ
  have hμ0 : 0 < μ := by linarith [hμ.1]
  have hμp : μ ≤ p := hμ.2.le
  unfold sumZmodZmodDef_20
  rw [Real.coe_toNNReal']
  refine max_le ?_ (by positivity)
  have hs : ∑ w ∈ N, (2 * min (d w m μ : ℝ) μ - d w m μ) ≤ ∑ w ∈ N, (p : ℝ) :=
    Finset.sum_le_sum fun w _ => by
      have h1 := min_le_left (d w m μ : ℝ) μ
      have h2 := min_le_right (d w m μ : ℝ) μ
      linarith
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  linarith

theorem card_abs_le_of_zmod_lem {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) (μ : ℝ)
    (polynomial_rings_eq_lem_148 : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(sumZmodZmodDef_20 N (a₁ - c₁) m μ : ℝ) - sumZmodZmodDef_20 N (a₂ - c₂) m μ| ≤ N.card * (2 * δ) := by
  refine (abs_sum_le_of_zmod_lem (N := N) (a₁ - c₁) (a₂ - c₂) m μ).trans ?_
  have : ∑ v ∈ N, |((a₁ - c₁) v m μ : ℝ) - (a₂ - c₂) v m μ| ≤ ∑ v ∈ N, 2 * δ :=
    Finset.sum_le_sum fun v _ => by
      simp only [Pi.sub_apply]
      have := abs_le_lem_996 (a₁ v m μ) (c₁ v m μ) (a₂ v m μ) (c₂ v m μ)
      linarith [(polynomial_rings_eq_lem_148 v).1, (polynomial_rings_eq_lem_148 v).2]
  rw [Finset.sum_const, nsmul_eq_mul] at this
  exact this

theorem card_abs_le_of_zmod_lem_8 {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) (μ : ℝ)
    (polynomial_rings_eq_lem_148 : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(primeSumZmodDef_8 N a₁ c₁ m μ : ℝ) - primeSumZmodDef_8 N a₂ c₂ m μ| ≤ N.card * (2 * δ) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (polynomial_rings_eq_lem_148 OnePoint.infty).1
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_ofNat]
    have hg := card_abs_le_of_zmod_lem (N := N) m μ polynomial_rings_eq_lem_148
    have hS : |((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) - ((∑ v ∈ N, (a₂ v m μ + c₂ v m μ) : ℝ≥0) : ℝ)| ≤
        N.card * (2 * δ) := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∑ v ∈ N, |((a₁ v m μ : ℝ) + c₁ v m μ) - (a₂ v m μ + c₂ v m μ)| ≤ ∑ v ∈ N, 2 * δ :=
        Finset.sum_le_sum fun v _ => by
          have h1 := (polynomial_rings_eq_lem_148 v).1
          have h2 := (polynomial_rings_eq_lem_148 v).2
          calc |((a₁ v m μ : ℝ) + c₁ v m μ) - (a₂ v m μ + c₂ v m μ)|
              = |((a₁ v m μ : ℝ) - a₂ v m μ) + (c₁ v m μ - c₂ v m μ)| := by ring_nf
            _ ≤ |(a₁ v m μ : ℝ) - a₂ v m μ| + |(c₁ v m μ : ℝ) - c₂ v m μ| := abs_add_le _ _
            _ ≤ 2 * δ := by linarith
      rw [Finset.sum_const, nsmul_eq_mul] at this
      exact this
    have ht := abs_le_lem_996 (∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) (sumZmodZmodDef_20 N (a₁ - c₁) m μ)
      (∑ v ∈ N, (a₂ v m μ + c₂ v m μ)) (sumZmodZmodDef_20 N (a₂ - c₂) m μ)
    rw [← sub_div, abs_div, abs_two]
    linarith
  · simp only [primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero, abs_zero]
    positivity

theorem convex_measure_le_of_measurable_lem_58 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {MatrixLinearNs730 MatrixLinearNs774 D : ℝ}
    (hCf : ∀ μ ∈ matrix_linear_eq_lem_80 p, (f μ : ℝ) ≤ MatrixLinearNs730) (h_mem_hyp_1704 : ∀ μ ∈ matrix_linear_eq_lem_80 p, (g μ : ℝ) ≤ MatrixLinearNs774) (hD : 0 ≤ D)
    (h : ∀ μ ∈ matrix_linear_eq_lem_80 p, (f μ : ℝ) ≤ g μ + D) :
    primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) ≤ primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) + D * (zmodDef_38 p).real Set.univ := by
  unfold primeIntegralPrimeDef_2
  have hi := (integrable_eq_of_measurable_lem_12 hg h_mem_hyp_1704).add (integrable_const D)
  calc ∫ μ, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) ∂zmodDef_38 p ≤ ∫ μ, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) + D) ∂zmodDef_38 p := by
        refine integral_mono (integrable_eq_of_measurable_lem_12 hf hCf) hi fun μ => ?_
        by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
        · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]; exact h μ hμ
        · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, hD]
    _ = ∫ μ, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) ∂zmodDef_38 p + D * (zmodDef_38 p).real Set.univ := by
        rw [integral_add (integrable_eq_of_measurable_lem_12 hg h_mem_hyp_1704) (integrable_const D), integral_const, smul_eq_mul, mul_comm]

theorem log_le_lem_1536 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {MatrixLinearNs730 MatrixLinearNs774 D : ℝ}
    (hCf : ∀ μ ∈ matrix_linear_eq_lem_80 p, (f μ : ℝ) ≤ MatrixLinearNs730) (h_mem_hyp_1704 : ∀ μ ∈ matrix_linear_eq_lem_80 p, (g μ : ℝ) ≤ MatrixLinearNs774) (hD : 0 ≤ D)
    (h : ∀ μ ∈ matrix_linear_eq_lem_80 p, (f μ : ℝ) ≤ g μ + D) (t : ℝ≥0) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) ≤
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) + D * t * (zmodDef_38 p).real Set.univ := by
  unfold primeIntegralPrimeDef
  have hw : Measurable fun μ : ℝ => min t μ.toNNReal := measurable_const.min measurable_real_toNNReal
  have hwb : ∀ μ, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) ≤ t := fun μ => by
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, NNReal.coe_min]; exact min_le_left _ _
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
  have h_lt_hyp_1256 : Measurable fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) :=
    measurable_coe_nnreal_real.comp (hw.indicator measurable_eq_lem_68)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ {F : ℝ → ℝ≥0} (hF : Measurable F) {C : ℝ} (hC : ∀ μ ∈ matrix_linear_eq_lem_80 p, (F μ : ℝ) ≤ C),
      Integrable (fun μ => ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p F μ * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ)) (zmodDef_38 p) := by
    intro F hF C hC
    refine integrable_prop_of_measurable_abs_lem_20 (p := p) ?_ (max C 0 * t) fun μ => ?_
    · simp only [NNReal.coe_mul]
      exact (measurable_coe_nnreal_real.comp (hF.indicator measurable_eq_lem_68)).mul h_lt_hyp_1256
    · simp only [NNReal.coe_mul, abs_mul, NNReal.abs_eq]
      refine mul_le_mul ?_ (hwb μ) (by positivity) (by positivity)
      by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]; exact (hC μ hμ).trans (le_max_left _ _)
      · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
  have hi := (mvpoly_poly_tot_deg_le_lem_206 hg h_mem_hyp_1704).add (integrable_const (D * t))
  calc ∫ μ, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ) ∂zmodDef_38 p
        ≤ ∫ μ, (((AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ) + D * t) ∂zmodDef_38 p := by
        refine integral_mono (mvpoly_poly_tot_deg_le_lem_206 hf hCf) hi fun μ => ?_
        simp only [NNReal.coe_mul]
        have hw0 : (0 : ℝ) ≤ AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => min t μ.toNNReal) μ := NNReal.coe_nonneg _
        by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
        · have e1 : (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) = f μ := by simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
          have e2 : (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) = g μ := by simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
          rw [e1, e2]
          have := h μ hμ
          have := hwb μ
          nlinarith
        · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
          positivity
    _ = _ := by
        rw [integral_add (mvpoly_poly_tot_deg_le_lem_206 hg h_mem_hyp_1704) (integrable_const _), integral_const, smul_eq_mul]
        simp only [NNReal.coe_mul]
        ring



theorem convex_measure_le_of_measurable_zmod_lem {a₁ c₁ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, ConvexMeasureNs1910 n (a₁ w))
    (hc : ∀ w, ConvexMeasureNs1910 n (c₁ w)) (m : ℕ) :
    Measurable (primeSumZmodDef_8 N a₁ c₁ m) ∧ ∃ C : ℝ, ∀ μ ∈ matrix_linear_eq_lem_80 p, (primeSumZmodDef_8 N a₁ c₁ m μ : ℝ) ≤ C := by
  choose MatrixLinearNs1932 h_step_hyp_42998 using fun w => (ha w).2.1
  choose MatrixLinearNs2072 hBc using fun w => (hc w).2.1
  have hg := measurable_prop_of_zmod_lem_2 (N := N) (d := a₁ - c₁) m fun w => ((ha w).1 m).sub ((hc w).1 m)
  refine ⟨?_, ⟨∑ w ∈ N, ((MatrixLinearNs1932 w : ℝ) + MatrixLinearNs2072 w), fun μ hμ => ?_⟩⟩
  · unfold primeSumZmodDef_8
    refine Measurable.indicator ?_ measurable_eq_lem_68
    have hs : Measurable fun μ => ∑ v ∈ N, (a₁ v m μ + c₁ v m μ) :=
      Finset.measurable_sum N fun w _ => ((ha w).1 m).add ((hc w).1 m)
    exact (hs.sub hg).div_const 2
  · simp only [primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_ofNat]
    have h1 : ((((∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) - sumZmodZmodDef_20 N (a₁ - c₁) m μ : ℝ≥0)) : ℝ) ≤
        ((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 tsub_le_self
    have h2 : ((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) ≤ ∑ w ∈ N, ((MatrixLinearNs1932 w : ℝ) + MatrixLinearNs2072 w) := by
      push_cast
      exact Finset.sum_le_sum fun w _ => add_le_add (NNReal.coe_le_coe.2 (h_step_hyp_42998 w m μ))
        (NNReal.coe_le_coe.2 (hBc w m μ))
    have h3 : (0 : ℝ) ≤ ((((∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) - sumZmodZmodDef_20 N (a₁ - c₁) m μ : ℝ≥0)) : ℝ) :=
      NNReal.coe_nonneg _
    linarith


end AnalyticZeroFree.ConvexMeasureNs1962
