module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableExists6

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
private theorem convex_measure_eq_lem_4996 (g : convexMeasureDef_312) (y : W.M.F) :
    g • y = ConvexMeasureNs826.matrix_linear_prop_lem_2170 (W.act.hom g) (fun A => W.prop_fld_1460 g Unit A) y := by
  show W.matrix_linear_eq_lem_120 g y = _
  apply FilteredRingGrading.ext
  funext a
  rw [ConvexMeasureNs826.convex_measure_eq_lem_6416, ConvexMeasureNs210.convex_measure_eq_lem_2926]

omit [W.IsDense] in
private theorem convex_measure_eq_lem_2034 (g : convexMeasureDef_312) (N' : Finset (OnePoint (AlgClosureLoc6 p))) (z : OnePoint (AlgClosureLoc6 p) → W.M.F)
    (s : OnePoint (AlgClosureLoc6 p)) : g • convexMeasureDef_844 p N' z s = convexMeasureDef_844 p N' (fun v => g • z v) s := by
  simp only [convex_measure_eq_lem_4996]
  rw [convex_measure_prop_lem_1358]

omit [W.IsDense] in
private theorem convex_measure_eq_lem_296 (g : convexMeasureDef_312) (x y : W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  W.convex_measure_eq_lem_4974 g x y

omit [W.IsDense] in
private theorem zmod_ne_lem_56 (g : convexMeasureDef_312) (c : ℝ≥0) (x : W.M.F) : g • (c • x) = c • (g • x) :=
  W.convex_measure_eq_lem_4068 g c x

omit [W.IsDense] in
private theorem convex_measure_prop_of_zmod_lem_148 (hn : 1 ≤ n) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : w ≠ v)
    {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L') : ConvexMeasureNs2250 E₁ E₂ w (absZmodDef_14 E₁ E₂ w) L := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨g, -, rfl, -, u, hu⟩ := hF
  obtain ⟨ω₁, h₁⟩ := MatrixLinearNs1134.surjective hE ((1, 0) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  obtain ⟨ω₂, h₂⟩ := MatrixLinearNs1134.surjective hE ((0, 1) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  have a₁ : E₁ ω₁ = 1 := congrArg Prod.fst h₁
  have b₁ : E₂ ω₁ = 0 := congrArg Prod.snd h₁
  have a₂ : E₁ ω₂ = 0 := congrArg Prod.fst h₂
  have b₂ : E₂ ω₂ = 1 := congrArg Prod.snd h₂
  have e₁ := hu ω₁
  have e₂ := hu ω₂
  have hc : ∀ x : ZMod p, zmodZmodDef_58 p 0 ((x.val : ℕ) : ZMod (p ^ (n + 1))) = x := by
    intro x
    rw [zmod_eq_lem_938, map_natCast, ZMod.natCast_zmod_val]
  have hc' : ∀ x : ZMod p, zmodZmodDef_58 p 0 (x.cast : ZMod (p ^ (n + 1))) = x := by
    intro x
    rw [← ZMod.natCast_val, hc]
  have core_arithmetic_eq_lem_3242 : zmodZmodDef_58 p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by rw [zmod_eq_lem_938, map_one]
  have core_arithmetic_exists_lem_828 : zmodZmodDef_58 p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by rw [zmod_eq_lem_938, map_zero]
  refine ⟨Matrix.of ![absZmodDef_14 (p := p) (Ω := Fin 2) (fun i => if i = 0 then 1 else 0)
    (fun i => if i = 0 then 0 else 1) w, g 0], ?_, ?_, rfl, 1, fun ω => by simp⟩
  · rw [prime_zmod_iff_lem_2, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a₁, b₁, a₂, b₂,
      mul_one, mul_zero, add_zero, zero_add] at e₁ e₂
    have hsub : ∀ x y : ZMod (p ^ (n + 1)), zmodZmodDef_58 p 0 (x - y) = zmodZmodDef_58 p 0 x - zmodZmodDef_58 p 0 y := by
      intro x y
      simp only [zmod_eq_lem_938, map_sub]
    rw [hsub, zmod_le_lem_16, zmod_le_lem_16, e₁, e₂]
    induction w using OnePoint.rec with
    | infty =>
      induction v using OnePoint.rec with
      | infty => exact absurd rfl hvw
      | coe s =>
        simp [absZmodDef_14, a₁, b₁, core_arithmetic_eq_lem_3242, core_arithmetic_exists_lem_828]
    | coe s' =>
      induction v using OnePoint.rec with
      | infty =>
        simp [absZmodDef_14, b₁, b₂, core_arithmetic_eq_lem_3242, core_arithmetic_exists_lem_828, hc']
      | coe s =>
        have hs : s' ≠ s := fun h => hvw (by rw [h])
        simp [absZmodDef_14, a₁, b₁, a₂, b₂, core_arithmetic_eq_lem_3242, hc']
        intro h
        have h' : (u : ZMod p) * (s - s') = 0 := by linear_combination h
        rcases mul_eq_zero.1 h' with h'' | h''
        · exact u.ne_zero h''
        · exact hs (sub_eq_zero.1 h'').symm
  · funext ω
    induction w using OnePoint.rec with
    | infty => simp [matrix_linear_prop_of_mvpoly_poly_lem_16, absZmodDef_14, Fin.sum_univ_two]
    | coe s' => simp [matrix_linear_prop_of_mvpoly_poly_lem_16, absZmodDef_14, Fin.sum_univ_two]

private theorem convex_measure_prop_of_zmod_lem_78 (hn : 1 ≤ n) {b e : ℕ → ℝ → ℝ≥0} (hb : ConvexMeasureNs1910 n b) (he : ConvexMeasureNs1910 n e)
    (hint : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {ϱ : ℝ≥0} (h_le_hyp_8832 : ∀ μ ∈ matrix_linear_eq_lem_80 p, b 0 μ ≤ ϱ)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : w ≠ v) {L L' : towerBound → ZMod (p ^ n)}
    (hF : ConvexMeasureNs2250 E₁ E₂ v L L') {M : ℕ} {Z : towerBound → Fin M → ZMod (p ^ n)} (hT : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) Z))
    (σ : convexMeasureDef_312) (h_step_hyp_33240 : convex_measure_eq_lem_1760 σ L = L) (h_step_hyp_32206 : convex_measure_eq_lem_1760 σ Z = Z) (κ : (Fin M → ZMod (p ^ n)) → ZMod (p ^ n))
    (h_step_hyp_59742 : convex_measure_eq_lem_1760 σ (absZmodDef_14 E₁ E₂ w) = fun ω => absZmodDef_14 E₁ E₂ w ω + κ (Z ω)) :
    σ • (zmodDef_164 S n b e E₁ E₂ w ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z) = zmodDef_164 S n b e E₁ E₂ w ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z := by
  have h_step_hyp_10708 := convex_measure_prop_of_zmod_lem_148 hn hE hvw hF
  have h_step_hyp_27468 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (absZmodDef_14 E₁ E₂ w) L) := ConvexMeasureNs2250.matrix_linear_prop_of_lin_indep_zmod_lem_2 hE h_step_hyp_10708
  have hX : MatrixLinearNs1134 (absZmodDef_14 E₁ E₂ w) := h_step_hyp_27468.computable_eq_lem_10
  have hL : MatrixLinearNs1134 L := h_step_hyp_27468.snd
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := hT.snd
  have h_step_hyp_30520 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z := hT.mvpoly_poly_val_le_lem
  have hfX := (convex_measure_prop_of_zmod_lem_164 h_step_hyp_10708).1
  have h_le_hyp_8228 := (convex_measure_prop_of_zmod_lem_164 h_step_hyp_10708).2
  have h_step_hyp_51132 : Indep Z (mvpoly_poly_eq_lem_28 L (absZmodDef_14 E₁ E₂ w)) :=
    h_step_hyp_30520.symm.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z) fun ω ω' h => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      exact ⟨h_le_hyp_8228 ω ω' (by simp [mvpoly_poly_eq_lem_28, h.1, h.2]), hfX ω ω' (by simp [mvpoly_poly_eq_lem_28, h.1, h.2])⟩
  have h_step_hyp_23440 : Indep L (mvpoly_poly_eq_lem_28 Z (absZmodDef_14 E₁ E₂ w)) := (h_step_hyp_51132.convex_measure_eq_lem_18 h_step_hyp_27468.mvpoly_poly_val_le_lem.symm).2
  have hXZ : Indep (absZmodDef_14 E₁ E₂ w) Z := h_step_hyp_30520.mono hfX (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
  have hX' : MatrixLinearNs1134 (fun ω => absZmodDef_14 E₁ E₂ w ω + κ (Z ω)) :=
    (MatrixLinearNs1134.matrix_linear_eq_lem_2346 (convex_measure_iff_lem_102.2 ⟨hX, IsConvexMeasureExistsPred82, hXZ⟩) κ).computable_eq_lem_10
  have h_step_hyp_39978 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z (absZmodDef_14 E₁ E₂ w)) (ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z) :=
    (convex_measure_prop_lem_992 ϱ IsConvexMeasureExistsPred82).mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 Z _)
  have h_step_hyp_4484 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z (absZmodDef_14 E₁ E₂ w)) (primeZmodDef_20 S n b (absZmodDef_14 E₁ E₂ w)) :=
    ((convex_measure_eq_lem_180 S hb).eqv.polynomial_rings_exists_lem hX).mono (CombinatoricsGraphNs104.inj_eq_lem_156 _ _)
  have h_step_hyp_9244 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z (absZmodDef_14 E₁ E₂ w)) (primeZmodDef_20 S n b fun ω => absZmodDef_14 E₁ E₂ w ω + κ (Z ω)) :=
    ((convex_measure_eq_lem_180 S hb).eqv.polynomial_rings_exists_lem hX').mono fun ω ω' h => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hN : ConvexMeasureConeNs14 (primeZmodDef_20 S n e L) := (convex_measure_eq_lem_180 S he).coreArithmeticDef_824 L hL
  have h_step_hyp_57888 : ConvexMeasureConeNs2 L (primeZmodDef_20 S n e L) := (convex_measure_eq_lem_180 S he).eqv.polynomial_rings_exists_lem hL
  rw [convex_measure_eq_of_zmod_lem_466 S hb he hint hE h_step_hyp_10708, convex_measure_eq_lem_296, convex_measure_eq_lem_296, zmod_ne_lem_56,
    (convex_measure_eq_lem_180 S hb).eqv σ _ hX, h_step_hyp_59742, (convex_measure_eq_lem_180 S he).eqv σ L hL, h_step_hyp_33240, convex_measure_eq_zero_lem_496 σ Z IsConvexMeasureExistsPred82, h_step_hyp_32206,
    convex_measure_eq_lem_5090 (primeZmodDef_20 S n b _) (primeZmodDef_20 S n e L), ← (convex_measure_eq_lem_3186 h_step_hyp_23440 hN h_step_hyp_57888 h_step_hyp_9244 h_step_hyp_39978).2,
    convex_measure_eq_of_zmod_lem_312 S κ hb h_le_hyp_8832 hX hXZ, (convex_measure_eq_lem_3186 h_step_hyp_23440 hN h_step_hyp_57888 h_step_hyp_4484 h_step_hyp_39978).2, convex_measure_eq_lem_5090 (primeZmodDef_20 S n e L)]

private theorem convex_measure_prop_of_zmod_lem_110 {b e : ℕ → ℝ → ℝ≥0} (hb : ConvexMeasureNs1910 n b) (he : ConvexMeasureNs1910 n e)
    (hint : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {ϱ : ℝ≥0} (h_le_hyp_12028 : ∀ μ ∈ matrix_linear_eq_lem_80 p, e 0 μ ≤ ϱ)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : towerBound → ZMod (p ^ n)}
    (hF : ConvexMeasureNs2250 E₁ E₂ v L L') {M : ℕ} {Z : towerBound → Fin M → ZMod (p ^ n)} (hT : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) Z))
    (σ : convexMeasureDef_312) (h_step_hyp_33240 : convex_measure_eq_lem_1760 σ L = L) (h_step_hyp_32206 : convex_measure_eq_lem_1760 σ Z = Z) (κ : (Fin M → ZMod (p ^ n)) → ZMod (p ^ n))
    (h_step_hyp_60038 : convex_measure_eq_lem_1760 σ L' = fun ω => L' ω + κ (Z ω)) :
    σ • (zmodDef_164 S n b e E₁ E₂ v ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z) = zmodDef_164 S n b e E₁ E₂ v ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z := by
  have h_finrank_le_hyp_46 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L') := ConvexMeasureNs2250.matrix_linear_prop_of_lin_indep_zmod_lem_2 hE hF
  have hL : MatrixLinearNs1134 L := h_finrank_le_hyp_46.computable_eq_lem_10
  have hL' : MatrixLinearNs1134 L' := h_finrank_le_hyp_46.snd
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := hT.snd
  have h_step_hyp_30520 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z := hT.mvpoly_poly_val_le_lem
  have h_le_hyp_8228 := (convex_measure_prop_of_zmod_lem_164 hF).1
  have h_mem_hyp_1030 := (convex_measure_prop_of_zmod_lem_164 hF).2
  have h_step_hyp_49030 : Indep Z (mvpoly_poly_eq_lem_28 L L') :=
    h_step_hyp_30520.symm.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z) fun ω ω' h => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      exact ⟨h_le_hyp_8228 ω ω' (by simp [mvpoly_poly_eq_lem_28, h.1, h.2]), h_mem_hyp_1030 ω ω' (by simp [mvpoly_poly_eq_lem_28, h.1, h.2])⟩
  have h_step_hyp_33836 : Indep L (mvpoly_poly_eq_lem_28 Z L') := (h_step_hyp_49030.convex_measure_eq_lem_18 h_finrank_le_hyp_46.mvpoly_poly_val_le_lem).2
  have h_step_hyp_5020 : Indep L' Z := h_step_hyp_30520.mono h_mem_hyp_1030 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
  have hY' : MatrixLinearNs1134 (fun ω => L' ω + κ (Z ω)) := (MatrixLinearNs1134.matrix_linear_eq_lem_2346 (convex_measure_iff_lem_102.2 ⟨hL', IsConvexMeasureExistsPred82, h_step_hyp_5020⟩) κ).computable_eq_lem_10
  have h_step_hyp_39978 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z L') (ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z) := (convex_measure_prop_lem_992 ϱ IsConvexMeasureExistsPred82).mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 Z _)
  have h_step_hyp_46140 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z L') (primeZmodDef_20 S n e L') := ((convex_measure_eq_lem_180 S he).eqv.polynomial_rings_exists_lem hL').mono (CombinatoricsGraphNs104.inj_eq_lem_156 _ _)
  have h_step_hyp_36624 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z L') (primeZmodDef_20 S n e fun ω => L' ω + κ (Z ω)) :=
    ((convex_measure_eq_lem_180 S he).eqv.polynomial_rings_exists_lem hY').mono fun ω ω' h => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hN : ConvexMeasureConeNs14 (primeZmodDef_20 S n b L) := (convex_measure_eq_lem_180 S hb).coreArithmeticDef_824 L hL
  have h_step_hyp_57888 : ConvexMeasureConeNs2 L (primeZmodDef_20 S n b L) := (convex_measure_eq_lem_180 S hb).eqv.polynomial_rings_exists_lem hL
  rw [convex_measure_eq_of_zmod_lem_466 S hb he hint hE hF, convex_measure_eq_lem_296, convex_measure_eq_lem_296, zmod_ne_lem_56,
    (convex_measure_eq_lem_180 S hb).eqv σ L hL, h_step_hyp_33240, (convex_measure_eq_lem_180 S he).eqv σ L' hL', h_step_hyp_60038, convex_measure_eq_zero_lem_496 σ Z IsConvexMeasureExistsPred82, h_step_hyp_32206,
    ← (convex_measure_eq_lem_3186 h_step_hyp_33836 hN h_step_hyp_57888 h_step_hyp_36624 h_step_hyp_39978).2, convex_measure_eq_of_zmod_lem_312 S κ he h_le_hyp_12028 hL' h_step_hyp_5020, (convex_measure_eq_lem_3186 h_step_hyp_33836 hN h_step_hyp_57888 h_step_hyp_46140 h_step_hyp_39978).2]

theorem convex_measure_prop_of_measurable_card_lem_44 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {lo hi : ℝ}
    (hlo : 0 < lo) (h_subset_hyp_240 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L') (t θ : ℝ≥0)
    {I J : Finset CombinatoricsGraphNs16} {M : ℕ} (hM : 1 ≤ M) {Z : towerBound → Fin M → ZMod (p ^ n)} (h_step_hyp_21332 : MatrixLinearNs1134 Z)
    (h_step_hyp_49800 : (WittSubspaceNs122.core_arithmetic_le_lem_6 J).Is Z) (hI : DependsOn (mvpoly_poly_eq_lem_28 E₁ E₂) (I : Set CombinatoricsGraphNs16)) (hIJ : Disjoint I J) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (t • primeZmodDef_20 S n (IsPrimeZmodLtPred4 n (U.indicator 1)) L ⊞₂
        θ • primeZmodDef_20 S n (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) L') (zmodDef_338 S n N U m E₁ E₂ hi.toNNReal Z) -
      hi.toNNReal * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W L') (θ • primeZmodDef_20 S n (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) L') -
      norm_integral_eq_of_measurable_lem (θ • primeZmodDef_20 S n (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) L') *
        dist (zmodDef_338 S n N U m E₁ E₂ hi.toNNReal Z) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W Z)) / √(M : ℝ) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (t • primeZmodDef_20 S n (IsPrimeZmodLtPred4 n (U.indicator 1)) L)
        (zmodDef_338 S n N U m E₁ E₂ hi.toNNReal Z) := by
  classical
  have hn : 1 ≤ n := by omega
  have hF₀ := hF
  have h_finrank_le_hyp_46 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L') := ConvexMeasureNs2250.matrix_linear_prop_of_lin_indep_zmod_lem_2 hE hF
  have hL : MatrixLinearNs1134 L := h_finrank_le_hyp_46.computable_eq_lem_10
  have hL' : MatrixLinearNs1134 L' := h_finrank_le_hyp_46.snd
  have h_step_hyp_30520 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z :=
    convex_measure_prop_of_disjoint_lem_2 hI (CombinatoricsGraphNs104.card_eq_lem_652 h_step_hyp_49800) hIJ
  have hT : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) Z) := convex_measure_iff_lem_102.2 ⟨hE, h_step_hyp_21332, h_step_hyp_30520⟩
  obtain ⟨g, hg, h_ideal_mem_hyp_64, h_eq_hyp_6856, -⟩ := hF₀
  have hgh : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg
  have h_step_hyp_62632 : g 0 0 * g⁻¹ 0 1 + g 0 1 * g⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hgh 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have core_arithmetic_eq_lem_17624 : g 1 0 * g⁻¹ 0 1 + g 1 1 * g⁻¹ 1 1 = 1 := by
    have := congrFun (congrFun hgh 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h_step_hyp_28444 : DependsOn (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) Z) ((I ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
    have h1 := hI.mono (show ((I : Set CombinatoricsGraphNs16)) ⊆ ((I ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) by simp)
    have h2 := (CombinatoricsGraphNs104.card_eq_lem_652 h_step_hyp_49800).mono
      (show ((J : Set CombinatoricsGraphNs16)) ⊆ ((I ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) by simp)
    intro x y hxy
    exact Prod.ext (h1 hxy) (h2 hxy)
  have hex : ∀ j : Fin M, ∃ σ : convexMeasureDef_312, convex_measure_eq_lem_1760 σ (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) Z) =
      mvpoly_poly_eq_lem_28 (fun ω => mvpoly_poly_eq_lem_28 E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z := by
    intro j
    have hT' := MatrixLinearNs1134.matrix_linear_eq_lem_2346 hT fun z => (g⁻¹ 0 1 * z j, g⁻¹ 1 1 * z j)
    have h_step_hyp_4554 : DependsOn (mvpoly_poly_eq_lem_28 (fun ω => mvpoly_poly_eq_lem_28 E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z)
        ((I ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
      intro x y hxy
      have h := h_step_hyp_28444 hxy
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      rw [h.1.1, h.1.2, h.2]
      simp
    obtain ⟨σ, -, hσ⟩ := conj h_step_hyp_28444 h_step_hyp_4554 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 hT hT')
    exact ⟨σ, hσ⟩
  choose σ hσ using hex
  have h_step_hyp_15786 : ∀ j, convex_measure_eq_lem_1760 (σ j) E₁ = fun ω => E₁ ω + g⁻¹ 0 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.1) (hσ j)
  have h_lt_hyp_2044 : ∀ j, convex_measure_eq_lem_1760 (σ j) E₂ = fun ω => E₂ ω + g⁻¹ 1 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.2) (hσ j)
  have h_step_hyp_32206 : ∀ j, convex_measure_eq_lem_1760 (σ j) Z = Z := fun j => funext fun ω => congrArg (fun f => (f ω).2) (hσ j)
  have h_step_hyp_33240 : ∀ j, convex_measure_eq_lem_1760 (σ j) L = L := by
    intro j
    funext ω
    have e1 := congrFun (h_step_hyp_15786 j) ω
    have e2 := congrFun (h_lt_hyp_2044 j) ω
    simp only [convex_measure_eq_lem_1760, Function.comp_apply] at e1 e2 ⊢
    rw [h_ideal_mem_hyp_64]
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * h_step_hyp_62632
  have h_step_hyp_60038 : ∀ j, convex_measure_eq_lem_1760 (σ j) L' = fun ω => L' ω + Z ω j := by
    intro j
    funext ω
    have e1 := congrFun (h_step_hyp_15786 j) ω
    have e2 := congrFun (h_lt_hyp_2044 j) ω
    simp only [convex_measure_eq_lem_1760, Function.comp_apply] at e1 e2 ⊢
    rw [h_eq_hyp_6856]
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * core_arithmetic_eq_lem_17624
  have h_step_hyp_59742 : ∀ j w, convex_measure_eq_lem_1760 (σ j) (absZmodDef_14 E₁ E₂ w) = fun ω => absZmodDef_14 E₁ E₂ w ω +
      absZmodDef_14 (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * Z ω j := by
    intro j w
    funext ω
    have e1 := congrFun (h_step_hyp_15786 j) ω
    have e2 := congrFun (h_lt_hyp_2044 j) ω
    simp only [convex_measure_eq_lem_1760, Function.comp_apply] at e1 e2
    induction w using OnePoint.rec with
    | infty => simpa [convex_measure_eq_lem_1760, absZmodDef_14] using e2
    | coe s =>
      simp only [convex_measure_eq_lem_1760, Function.comp_apply, absZmodDef_14, e1, e2]
      ring
  have hb := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ ≤ IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ ∧
      IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) (i + 1) μ ≤ IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ := by
    intro i μ _
    simp only [IsPrimeZmodLtPred4]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have val_fld_1074 : ∀ μ, artinGaloisDef_1432 U μ ≤ hi.toNNReal := fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (h_subset_hyp_240 hμ).2
    · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]
  have polynomial_rings_eq_lem_496 : ∀ μ ∈ matrix_linear_eq_lem_80 p, IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) 0 μ ≤ hi.toNNReal := fun μ _ => by
    simp only [IsPrimeZmodLtPred4, Nat.succ_pos m, ite_true]
    exact val_fld_1074 μ
  have he0 : ∀ μ ∈ matrix_linear_eq_lem_80 p, IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) 0 μ ≤ hi.toNNReal := fun μ _ => by
    simp only [IsPrimeZmodLtPred4]
    split_ifs
    · exact val_fld_1074 μ
    · exact zero_le
  have h_step_hyp_5032 : ∀ j s', σ j • (zmodDef_338 S n N U m E₁ E₂ hi.toNNReal Z).convex_measure_eq_lem_120 s' =
      (zmodDef_338 S n N U m E₁ E₂ hi.toNNReal Z).convex_measure_eq_lem_120 s' := by
    intro j s'
    unfold zmodDef_338 zmodDef_324
    have val_fld_5684 : ∀ w : OnePoint (ZMod p), σ j • (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w ⊞₂
        hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W Z) = zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w ⊞₂
        hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W Z := by
      intro w
      by_cases hwv : w = v
      · rw [hwv]
        exact convex_measure_prop_of_zmod_lem_110 S hb he hint he0 hE hF hT (σ j) (h_step_hyp_33240 j) (h_step_hyp_32206 j) (fun z => z j) (h_step_hyp_60038 j)
      · exact convex_measure_prop_of_zmod_lem_78 S hn hb he hint polynomial_rings_eq_lem_496 hE hwv hF hT (σ j) (h_step_hyp_33240 j) (h_step_hyp_32206 j)
          (fun z => absZmodDef_14 (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * z j) (h_step_hyp_59742 j w)
    rw [ConvexMeasureNs1422.convex_measure_le_lem_1786, convex_measure_eq_lem_6696, zmod_ne_lem_56, convex_measure_eq_lem_2034, convex_measure_eq_zero_lem_892 p _ _ _ _ fun x _ => val_fld_5684 _]
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hpe := convex_measure_prop_of_measurable_lem_40 hW hU hUI hm hε
  have h_eq_hyp_846 := convex_measure_eq_lem_5382 θ hpe
  have h_eq_hyp_3992 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hx := convex_measure_prop_of_measurable_lem_120 (n := n) h_eq_hyp_3992 h1b
  have hxt := convex_measure_eq_lem_5382 t hx
  have h_mem_hyp_1030 := (convex_measure_prop_of_zmod_lem_164 hF).2
  have h_le_hyp_8228 := (convex_measure_prop_of_zmod_lem_164 hF).1
  have h_step_hyp_8226 : Indep L' Z := h_step_hyp_30520.mono h_mem_hyp_1030 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
  have hYW : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L' Z) := convex_measure_iff_lem_102.2 ⟨hL', h_step_hyp_21332, h_step_hyp_8226⟩
  have h_step_hyp_49030 : Indep Z (mvpoly_poly_eq_lem_28 L L') :=
    h_step_hyp_30520.symm.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z) fun ω ω' h => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      exact ⟨h_le_hyp_8228 ω ω' (by simp [mvpoly_poly_eq_lem_28, h.1, h.2]), h_mem_hyp_1030 ω ω' (by simp [mvpoly_poly_eq_lem_28, h.1, h.2])⟩
  have h_eq_hyp_4546 : Indep L (mvpoly_poly_eq_lem_28 L' Z) :=
    ((h_step_hyp_49030.convex_measure_eq_lem_18 h_finrank_le_hyp_46.mvpoly_poly_val_le_lem).2).mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 L) fun ω ω' h => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
  have key := convex_measure_prop_lem_1266 (zmodDef_338 S n N U m E₁ E₂ hi.toNNReal Z) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) hM hYW h_eq_hyp_4546
    ((convex_measure_eq_lem_180 S hxt).coreArithmeticDef_824 L hL) ((convex_measure_eq_lem_180 S hxt).eqv.polynomial_rings_exists_lem hL) (convex_measure_eq_lem_180 S h_eq_hyp_846) hi.toNNReal σ h_step_hyp_33240 h_step_hyp_60038 h_step_hyp_5032
  rw [artin_galois_mem_lem_746 S hx t hL, artin_galois_mem_lem_746 S hpe θ hL'] at key
  exact key

end AnalyticZeroFree.ConvexMeasureNs682
