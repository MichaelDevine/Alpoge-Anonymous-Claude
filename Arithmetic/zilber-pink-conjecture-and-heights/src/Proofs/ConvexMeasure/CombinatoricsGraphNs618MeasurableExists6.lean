module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MatrixLinearLin
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableEq68
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableLe24
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConeAbsLe1556
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.ConvexMeasure.MatrixLinearNs370NormalIntegralEq254

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs682
open AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone.ConvexMeasureNs2132

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

omit [W.IsDense] in
theorem measurable_exists_lem_6 {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (artinGaloisDef_1432 U) = artinGaloisDef_1432 U := by
  funext μ
  by_cases hμ : μ ∈ U
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, artinGaloisDef_1432, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · by_cases hμ' : μ ∈ matrix_linear_eq_lem_80 p
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, artinGaloisDef_1432, Set.indicator_of_mem hμ', Set.indicator_of_notMem hμ]
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, artinGaloisDef_1432, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ]

theorem convex_measure_prop_of_measurable_lem_120 {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 n γ) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [IsPrimeZmodLtPred4]
    split_ifs
    exacts [hm, measurable_const]
  · simp only [IsPrimeZmodLtPred4]
    split_ifs
    exacts [hB μ, zero_le]
  · simp only [IsPrimeZmodLtPred4]
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · simp [IsPrimeZmodLtPred4, show ¬i < n by omega]

omit [W.IsDense] in
theorem convex_measure_prop_of_zmod_lem_164 {v : OnePoint (ZMod p)} {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L') :
    IsConvexMeasureEqPred184 L (mvpoly_poly_eq_lem_28 E₁ E₂) ∧ IsConvexMeasureEqPred184 L' (mvpoly_poly_eq_lem_28 E₁ E₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  constructor <;> intro ω ω' h <;> simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h <;> simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, h.1, h.2]

omit [W.IsDense] in
theorem zmod_le_lem_108 {U : Set ℝ} (c : ℝ≥0) : primeIntegralPrimeDef_2 p (c • artinGaloisDef_1432 U) = c * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) := by
  unfold primeIntegralPrimeDef_2
  rw [← integral_const_mul]
  congr 1

theorem convex_measure_le_of_zmod_lem_6 {Δ' : Type} {Z' : towerBound → Δ'} (hZ' : Loc Z') (c : ℝ≥0) {b e : ℕ → ℝ → ℝ≥0}
    (hb : ConvexMeasureNs1910 n b) (he : ConvexMeasureNs1910 n e) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (w : OnePoint (ZMod p)) :
    0 ≤ tensorLiouvilleDef_126 (c • IsMvpolyPolyIdealEqZeroPred12 W Z') (zmodDef_164 S n b e E₁ E₂ w) := by
  have hl := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE w).1
  have hu : ConvexMeasureNs956 (IsMvpolyPolyIdealEqZeroPred12 W Z') := (convex_measure_eq_lem_6708 hZ').convex_measure_eq_lem_7594 hZ'
  have h1 := convex_measure_le_lem_3684 (c • IsMvpolyPolyIdealEqZeroPred12 W Z') (primeZmodDef_20 S n b (absZmodDef_14 E₁ E₂ w)) (primeZmodDef_20 S n e (absZmodDef_26 E₁ E₂ w))
  have h2 := core_arithmetic_lt_lem_72 S hb hl.computable_eq_lem_10 hu
  have h3 := core_arithmetic_lt_lem_72 S he hl.snd hu
  rw [convex_measure_eq_lem_500] at h2 h3
  rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_1146] at h1
  have hc : (0 : ℝ) ≤ c := c.2
  have : 0 ≤ (c : ℝ) * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z') (primeZmodDef_20 S n b (absZmodDef_14 E₁ E₂ w)) +
      c * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z') (primeZmodDef_20 S n e (absZmodDef_26 E₁ E₂ w)) := by positivity
  exact this.trans h1

theorem zmod_eq_lem_444 {M : ConvexMeasureNs826 (AlgClosureLoc6 p)} (u : M.F) : (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) u).ConvexMeasureNs310 := by
  unfold ConvexMeasureNs1422.ConvexMeasureNs310
  simp [ConvexMeasureNs1422.convex_measure_eq_zero_lem_86]

theorem zmod_eq_lem_32 (E : towerBound → ZMod (p ^ n)) : zmodZmodDef p n ∘ E = E := by
  funext ω
  simp [zmodZmodDef]

theorem convex_measure_prop_of_zmod_lem_124 {a : ℕ → ℝ → ℝ≥0} {E : towerBound → ZMod (p ^ n)} (ha : ConvexMeasureNs1910 n a) (hE : MatrixLinearNs1134 E) :
    ConvexMeasureConeNs2 E (primeZmodDef_20 S n a E) := by
  have h := (convex_measure_eq_lem_5850 S ha le_rfl hE).1
  rwa [zmod_eq_lem_32] at h

theorem convex_measure_prop_of_zmod_lem_226 {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (zmodDef_164 S n a c E₁ E₂ v) := by
  have hl := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE v).1
  have h1 : IsConvexMeasureEqPred184 (absZmodDef_14 E₁ E₂ v) (mvpoly_poly_eq_lem_28 E₁ E₂) := by
    intro ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    cases v with
    | infty => simp [absZmodDef_14, h.2]
    | coe s => simp [absZmodDef_14, h.1, h.2]
  have h2 : IsConvexMeasureEqPred184 (absZmodDef_26 (p := p) E₁ E₂ v) (mvpoly_poly_eq_lem_28 E₁ E₂) := by
    intro ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    cases v with
    | infty => simp [absZmodDef_26, h.1]
    | coe s => simp [absZmodDef_26, h.2]
  exact (closed_abs_eq_lem_2 _).1.box _ ((convex_measure_prop_of_zmod_lem_124 S ha hl.computable_eq_lem_10).mono h1) _ ((convex_measure_prop_of_zmod_lem_124 S hc hl.snd).mono h2)

theorem convex_measure_prop_of_measurable_disjoint_lem_6 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ}
    (hm : m < n) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {I J : Finset CombinatoricsGraphNs16} (hI : DependsOn (mvpoly_poly_eq_lem_28 E₁ E₂) (I : Set CombinatoricsGraphNs16))
    (hIJ : Disjoint I J) (w : OnePoint (ZMod p)) :
    FilteredRingGrading.WittSubspacePointsNs4 (WittSubspaceNs122.top W (WittSubspaceNs122.core_arithmetic_le_lem_6 J)) (WittSubspaceNs122.mvpoly_poly_eq_lem_14 W (WittSubspaceNs122.core_arithmetic_le_lem_6 J))
      (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w) := by
  have hb := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m) (by omega)
  apply WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20
  rw [ConvexMeasureNs878.convex_measure_iff_lem_262]
  exact ((convex_measure_prop_of_zmod_lem_226 S hb he hE w).convex_measure_prop_lem_1182 hI).IsTensorLiouvilleLtPred hIJ.symm

def zmodDef_338 (S : WittSubspaceNs1120 D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : towerBound → ZMod (p ^ n)) (c : ℝ≥0) {M : ℕ} (Z : towerBound → Fin M → ZMod (p ^ n)) : CurveReduction p W.M :=
  (N.card : ℝ≥0)⁻¹ • zmodDef_324 N fun w =>
    zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W Z

theorem convex_measure_eq_of_measurable_disjoint_lem_10 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (c : ℝ≥0) {I J : Finset CombinatoricsGraphNs16} {M : ℕ}
    {Z : towerBound → Fin M → ZMod (p ^ n)} (h_step_hyp_30584 : MatrixLinearNs1134 Z) (h_step_hyp_49800 : (WittSubspaceNs122.core_arithmetic_le_lem_6 J).Is Z) (hI : DependsOn (mvpoly_poly_eq_lem_28 E₁ E₂) (I : Set CombinatoricsGraphNs16))
    (hIJ : Disjoint I J) :
    zmodDef_338 S n N U m E₁ E₂ c Z = zmodDef_20 S n N U m E₁ E₂ ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (c • IsMvpolyPolyIdealEqZeroPred12 W Z) := by
  classical
  have core_arithmetic_exists_lem_758 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  unfold zmodDef_338 zmodDef_20 zmodDef_324
  rw [← h_step_hyp_49800.top (W := W)]
  rw [sum_mem_lem_514 p (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) _ (WittSubspaceNs122.matrix_linear_eq_lem_3368 (WittSubspaceNs122.core_arithmetic_le_lem_6 J))
    (fun v _ => convex_measure_prop_of_measurable_disjoint_lem_6 S hW hU hUI hm hE hI hIJ _) (fun _ => c)]
  rw [convex_measure_eq_lem_5054, Finset.sum_const, Finset.card_map, ← ConvexMeasureNs1422.convex_measure_eq_zero_lem_714, smul_smul, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ core_arithmetic_exists_lem_758, one_mul]



theorem convex_measure_eq_lem_5382 {f : ℕ → ℝ → ℝ≥0} (θ : ℝ≥0) (hf : ConvexMeasureNs1910 n f) : ConvexMeasureNs1910 n (θ • f) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hf
  refine ⟨fun i => (hm i).const_smul θ, ⟨θ * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

theorem convex_measure_eq_lem_2504 {f g : ℕ → ℝ → ℝ≥0} (hf : ConvexMeasureNs1910 n f) (hg : ConvexMeasureNs1910 n g) : ConvexMeasureNs1910 n (f + g) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hf
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hg
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩,
    fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => ?_⟩
  simp [hz i hi, hz' i hi]

omit [W.IsDense] in
theorem convex_measure_prop_lem_992 (c : ℝ≥0) {Γ : Type} [Fintype Γ] {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    ConvexMeasureConeNs2 Z (c • IsMvpolyPolyIdealEqZeroPred12 W Z) :=
  (closed_abs_eq_lem_2 Z).1.smul c _ (convex_measure_eq_zero_lem_496.polynomial_rings_exists_lem IsConvexMeasureExistsPred82)

theorem convex_measure_prop_of_measurable_zmod_lem_2 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ}
    (hm : m < n) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (c : ℝ≥0) {M : ℕ} {Z : towerBound → Fin M → ZMod (p ^ n)}
    (hT : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) Z)) (s' : OnePoint (AlgClosureLoc6 p)) :
    ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) Z) ((zmodDef_338 S n N U m E₁ E₂ c Z).convex_measure_eq_lem_120 s') := by
  classical
  have h_step_hyp_21332 : MatrixLinearNs1134 Z := (convex_measure_iff_lem_102.1 hT).2.1
  have hb := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m) (by omega)
  have h_step_hyp_14216 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 E₁ E₂) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) Z) := fun ω ω' h => congrArg Prod.fst h
  have h_le_hyp_10418 : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) Z) := fun ω ω' h => congrArg Prod.snd h
  have hl : ∀ w, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) Z)
      (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W Z) := by
    intro w
    have h_log_height_eq_hyp_10 := matrix_linear_prop_of_zmod_lem_22 (p := p) hE w
    have h1 : IsConvexMeasureEqPred184 (absZmodDef_14 E₁ E₂ w) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) Z) := fun ω ω' h =>
      congrArg Prod.fst (h_log_height_eq_hyp_10.2.1 ω ω' (h_step_hyp_14216 ω ω' h))
    have h2 : IsConvexMeasureEqPred184 (absZmodDef_26 (p := p) E₁ E₂ w) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) Z) := fun ω ω' h =>
      congrArg Prod.snd (h_log_height_eq_hyp_10.2.1 ω ω' (h_step_hyp_14216 ω ω' h))
    have f1 := ((convex_measure_eq_lem_180 S hb).eqv.polynomial_rings_exists_lem h_log_height_eq_hyp_10.1.computable_eq_lem_10).mono h1
    have f2 := ((convex_measure_eq_lem_180 S he).eqv.polynomial_rings_exists_lem h_log_height_eq_hyp_10.1.snd).mono h2
    have linear_recurrence_eq_lem_228 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) Z) (c • IsMvpolyPolyIdealEqZeroPred12 W Z) :=
      ((convex_measure_prop_lem_992 c h_step_hyp_21332)).mono h_le_hyp_10418
    unfold zmodDef_164 convexMeasureDef_462
    exact (closed_abs_eq_lem_2 _).1.box _ ((closed_abs_eq_lem_2 _).1.box _ f1 _ f2) _ linear_recurrence_eq_lem_228
  unfold zmodDef_338 zmodDef_324
  rw [ConvexMeasureNs1422.convex_measure_le_lem_1786, convex_measure_eq_lem_6696]
  exact (closed_abs_eq_lem_2 _).1.smul _ _ (PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs688.core_arithmetic_prop_of_prime_lem_54 (fun v _ => hl _) s')

theorem convex_measure_prop_of_measurable_card_lem_34 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {lo hi : ℝ}
    (h_subset_hyp_240 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L') {t θ : ℝ≥0}
    (h_ne_zero_hyp_728 : (θ : ℝ) * hi = t) {Δ : Type} {T : towerBound → Δ} (hT : Loc T) (h_ne_zero_hyp_832 : IsConvexMeasureEqPred184 L T) (h_step_hyp_52532 : IsConvexMeasureEqPred184 L' T)
    (η : CurveReduction p W.M) (hη : ∀ s', ConvexMeasureConeNs2 T (η.convex_measure_eq_lem_120 s')) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v)
        (θ • zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) η ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (t • primeZmodDef_20 S n (IsPrimeZmodLtPred4 n (U.indicator 1)) L ⊞₂
        θ • primeZmodDef_20 S n (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) L') η := by
  classical
  set ε : ℝ≥0 := (N.card : ℝ≥0)⁻¹ with h_step_hyp_16728
  have core_arithmetic_exists_lem_758 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have prop_fld_734 : ε ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hε2 : ε ≤ 1 - ε := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub prop_fld_734, h_step_hyp_16728, NNReal.coe_inv, NNReal.coe_natCast]
    have : (N.card : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) core_arithmetic_exists_lem_758
    push_cast
    linarith
  have h_step_hyp_24618 := convex_measure_prop_of_measurable_lem_122 hW hU hUI hm ε
  have h_step_hyp_49208 := convex_measure_prop_of_measurable_lem_40 hW hU hUI hm prop_fld_734
  have hint : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, IsZmodLtPred2 U m ε i μ ≤ IsConvexMeasureLtPred24 U m ε i μ ∧
      IsConvexMeasureLtPred24 U m ε (i + 1) μ ≤ IsZmodLtPred2 U m ε i μ := by
    intro i μ _
    simp only [IsConvexMeasureLtPred24, IsZmodLtPred2]
    constructor <;> split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first
      | exact le_rfl
      | exact zero_le
      | omega
      | exact mul_le_mul_of_nonneg_right hε2 zero_le
      | exact mul_le_of_le_one_left zero_le tsub_le_self
  have h_finrank_le_hyp_46 := ConvexMeasureNs2250.matrix_linear_prop_of_lin_indep_zmod_lem_2 hE hF
  have hL : MatrixLinearNs1134 L := MatrixLinearNs1134.computable_eq_lem_10 h_finrank_le_hyp_46
  have hL' : MatrixLinearNs1134 L' := MatrixLinearNs1134.snd h_finrank_le_hyp_46
  have h_step_hyp_25244 : Indep L L' := MatrixLinearNs1134.mvpoly_poly_val_le_lem h_finrank_le_hyp_46
  have h_eq_hyp_3992 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have h_eq_hyp_4536 := convex_measure_prop_of_measurable_lem_120 (n := n) h_eq_hyp_3992 h1b
  have h_prod_mem_hyp_38 := convex_measure_eq_lem_5382 θ h_step_hyp_24618
  have h_step_hyp_8320 := convex_measure_eq_lem_5382 θ h_step_hyp_49208
  have h_step_hyp_23630 := convex_measure_eq_lem_5382 t h_eq_hyp_4536
  have key : ∀ μ ∈ U, θ * μ.toNNReal ≤ t := by
    intro μ hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, ← h_ne_zero_hyp_728]
    have h_le_hyp_6454 := (h_subset_hyp_240 hμ).2
    rcases le_total μ 0 with h | h
    · rw [Real.toNNReal_of_nonpos h]
      have : (0 : ℝ) ≤ θ * hi := by rw [h_ne_zero_hyp_728]; exact t.2
      simpa using this
    · rw [Real.coe_toNNReal _ h]
      exact mul_le_mul_of_nonneg_left h_le_hyp_6454 θ.2
  have hle : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, (θ • IsConvexMeasureLtPred24 U m ε) i μ ≤ (t • IsPrimeZmodLtPred4 n (U.indicator 1)) i μ := by
    intro i μ _
    simp only [Pi.smul_apply, smul_eq_mul, IsConvexMeasureLtPred24, IsPrimeZmodLtPred4]
    by_cases hμ : μ ∈ U
    · have hg : artinGaloisDef_1432 U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      have hk' := key μ hμ
      split_ifs with h1 h2 h3 h4
      · simp only [hg, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]; exact hk'
      · omega
      · simp only [Pi.smul_apply, smul_eq_mul, hg, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
        calc θ * ((1 - ε) * μ.toNNReal) ≤ θ * μ.toNNReal :=
              mul_le_mul_of_nonneg_left (mul_le_of_le_one_left zero_le tsub_le_self) zero_le
          _ ≤ t := hk'
      · omega
      · simp
      · simp
    · have hg : artinGaloisDef_1432 U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp [hg]
  have hxR : ConvexMeasureStruct116 fun E => primeZmodDef_20 S n (θ • IsConvexMeasureLtPred24 U m ε) E ⊞₂ primeZmodDef_20 S n (t • IsPrimeZmodLtPred4 n (U.indicator 1)) E := by
    refine ConvexMeasureStruct116.mk (Eqv.box (convex_measure_eq_lem_180 S h_prod_mem_hyp_38).eqv (convex_measure_eq_lem_180 S h_step_hyp_23630).eqv) fun E hE => ?_
    rw [← convex_measure_eq_lem_6886 S h_prod_mem_hyp_38 h_step_hyp_23630 hE]
    exact (convex_measure_eq_lem_180 S (convex_measure_eq_lem_2504 h_prod_mem_hyp_38 h_step_hyp_23630)).coreArithmeticDef_824 E hE
  rw [convex_measure_eq_of_zmod_lem_466 S h_step_hyp_24618 h_step_hyp_49208 hint hE hF, convex_measure_eq_lem_5054, ← artin_galois_mem_lem_746 S h_step_hyp_24618 θ hL, ← artin_galois_mem_lem_746 S h_step_hyp_49208 θ hL',
    ← artin_galois_mem_lem_746 S h_eq_hyp_4536 t hL]
  exact convex_measure_le_lem_3886 η _ hT hη hL h_step_hyp_25244 h_ne_zero_hyp_832 h_step_hyp_52532 (convex_measure_eq_lem_180 S h_prod_mem_hyp_38) (convex_measure_eq_lem_180 S h_step_hyp_23630) hxR (submodule_le_lem_94 S h_prod_mem_hyp_38 h_step_hyp_23630 hle)
    (submodule_le_lem_94 S h_step_hyp_23630 h_step_hyp_23630 fun _ _ _ => le_rfl) ((convex_measure_eq_lem_180 S h_step_hyp_8320).coreArithmeticDef_824 L' hL') ((convex_measure_eq_lem_180 S h_step_hyp_8320).eqv.polynomial_rings_exists_lem hL')

theorem convex_measure_prop_of_measurable_disjoint_lem_10 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {v : OnePoint (ZMod p)} (core_arithmetic_eq_lem_15176 : v ∉ N)
    {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L') (c t : ℝ≥0) {I J : Finset CombinatoricsGraphNs16} {M : ℕ}
    {Z : towerBound → Fin M → ZMod (p ^ n)} (h_step_hyp_21332 : MatrixLinearNs1134 Z) (h_step_hyp_49800 : (WittSubspaceNs122.core_arithmetic_le_lem_6 J).Is Z)
    (hI : DependsOn (mvpoly_poly_eq_lem_28 E₁ E₂) (I : Set CombinatoricsGraphNs16)) (hIJ : Disjoint I J) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (t • primeZmodDef_20 S n (IsPrimeZmodLtPred4 n (U.indicator 1)) L) (zmodDef_338 S n N U m E₁ E₂ c Z) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (t • primeZmodDef_20 S n (IsPrimeZmodLtPred4 n (U.indicator 1)) L) (zmodDef_20 S n N U m E₁ E₂) := by
  classical
  have core_arithmetic_exists_lem_758 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  set B := WittSubspaceNs122.core_arithmetic_le_lem_6 J with h_step_hyp_21066
  set x := t • primeZmodDef_20 S n (IsPrimeZmodLtPred4 n (U.indicator 1)) L with h_step_hyp_6264
  set ξ := zmodDef_20 S n N U m E₁ E₂ with h_step_hyp_45016
  have hF' : zmodDef_338 S n N U m E₁ E₂ c Z = ξ ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (c • WittSubspaceNs122.top W B) := by
    rw [convex_measure_eq_of_measurable_disjoint_lem_10 S hW hU hUI hm hk hE c h_step_hyp_21332 h_step_hyp_49800 hI hIJ, h_step_hyp_49800.top (W := W)]
  have h_exists_hyp_268 : ξ = zmodDef_338 S n N U m E₁ E₂ c Z ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (c • WittSubspaceNs122.mvpoly_poly_eq_lem_14 W B) := by
    have complex_analytic_eq_lem_858 := WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := W) B
    have h_witt_le_hyp := fun w => convex_measure_prop_of_measurable_disjoint_lem_6 S hW hU hUI hm hE hI hIJ (J := J) w
    have val_fld_5684 : ∀ w, zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w =
        (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w ⊞₂ c • WittSubspaceNs122.top W B) ⊞₂
          c • WittSubspaceNs122.mvpoly_poly_eq_lem_14 W B := fun w =>
      ((complex_analytic_eq_lem_858.smul c).convex_measure_eq_lem_4070 (complex_analytic_eq_lem_858.convex_measure_eq_lem_2440 (h_witt_le_hyp w) c)).symm
    have h_step_hyp_43184 : ∀ w, FilteredRingGrading.WittSubspacePointsNs4 (WittSubspaceNs122.mvpoly_poly_eq_lem_14 W B) (WittSubspaceNs122.top W B)
        (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w ⊞₂ c • WittSubspaceNs122.top W B) := fun w =>
      (complex_analytic_eq_lem_858.convex_measure_eq_lem_6714 (h_witt_le_hyp w) (complex_analytic_eq_lem_858.convex_measure_eq_lem_3316 complex_analytic_eq_lem_858.convex_measure_eq_lem_3640 c)).symm
    rw [h_step_hyp_45016]
    unfold zmodDef_338 zmodDef_20 zmodDef_324
    rw [← h_step_hyp_49800.top (W := W)]
    conv_lhs => rw [show (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂
        (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) = fun v =>
        (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂
          c • WittSubspaceNs122.top W B) ⊞₂ (fun _ => c) v • WittSubspaceNs122.mvpoly_poly_eq_lem_14 W B from funext fun v => val_fld_5684 _]
    rw [sum_mem_lem_514 p (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) _ complex_analytic_eq_lem_858.symm (fun v _ => h_step_hyp_43184 _) (fun _ => c)]
    rw [convex_measure_eq_lem_5054, Finset.sum_const, Finset.card_map, ← ConvexMeasureNs1422.convex_measure_eq_zero_lem_714, smul_smul, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ core_arithmetic_exists_lem_758, one_mul]
  have hfin : ξ.ConvexMeasureNs310 := convex_measure_prop_of_measurable_card_lem S hW hU hUI hm hk hE
  have h_abs_exists_hyp_2 : (zmodDef_338 S n N U m E₁ E₂ c Z).ConvexMeasureNs310 := by
    rw [hF']
    exact hfin.box (zmod_eq_lem_444 _)
  have hD := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_2942 {linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v} (fun _ => x) h_abs_exists_hyp_2 (zmod_eq_lem_444 (c • WittSubspaceNs122.mvpoly_poly_eq_lem_14 W B))
  rw [← h_exists_hyp_268] at hD
  have hD0 := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_2942 (∅ : Finset (OnePoint (AlgClosureLoc6 p))) (fun _ => x) hfin (zmod_eq_lem_444 (c • WittSubspaceNs122.top W B))
  rw [← hF'] at hD0
  rw [ConvexMeasureNs1422.sum_le_lem_1438] at hD hD0
  unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs at hD hD0
  simp at hD hD0
  have h_step_hyp_15964 : DependsOn L (I : Set CombinatoricsGraphNs16) := by
    obtain ⟨g, hg, rfl, rfl, -⟩ := hF
    intro ω ω' h
    have h2 := hI h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h2
    simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, h2.1, h2.2]
  have hL : MatrixLinearNs1134 L := MatrixLinearNs1134.computable_eq_lem_10 (ConvexMeasureNs2250.matrix_linear_prop_of_lin_indep_zmod_lem_2 hE hF)
  have h_eq_hyp_3992 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hx := convex_measure_prop_of_measurable_lem_120 (n := n) h_eq_hyp_3992 h1b
  have hoff : ConvexMeasureNs352 W J (primeZmodDef_20 S n (IsPrimeZmodLtPred4 n (U.indicator 1)) L) :=
    ((convex_measure_prop_of_zmod_lem_124 S hx hL).convex_measure_prop_lem_1182 h_step_hyp_15964).IsTensorLiouvilleLtPred hIJ.symm
  have hon : ConvexMeasureConeNs26 J (WittSubspaceNs122.mvpoly_poly_eq_lem_14 W B) := ConvexMeasureNs878.convex_measure_iff_lem_40.1 (WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := W) B).2
  have h0 : tensorLiouvilleDef_126 (WittSubspaceNs122.mvpoly_poly_eq_lem_14 W B) (primeZmodDef_20 S n (IsPrimeZmodLtPred4 n (U.indicator 1)) L) = 0 :=
    convex_measure_eq_zero_lem_664 (WittSubspaceNs122.coreArithmeticDef_824 (W := W) B).2 hon hoff
  have hip : tensorLiouvilleDef_126 x (c • WittSubspaceNs122.mvpoly_poly_eq_lem_14 W B) = 0 := by
    rw [h_step_hyp_6264, convex_measure_eq_lem_5064, convex_measure_eq_lem_1146, convex_measure_eq_lem_500, h0]
    simp
  linarith

end AnalyticZeroFree.ConvexMeasureNs682
