module

public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs720ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs720CardLe50
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs230LogCardLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs572
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_594 (E : SchemesCurvesNs564 L) {m r r' q : ℕ} (h : E.SchemesCurvesNs40 m r q) (hr : r' ≤ r) : E.SchemesCurvesNs40 m r' q :=
  ⟨h.1, le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right E.p.1.P.prop.pos hr)) h.2.1, h.2.2⟩

theorem artin_galois_le_lem_1716 (E : SchemesCurvesNs564 L) {m r q : ℕ} (h : E.SchemesCurvesNs40 m r q) : (q : ℝ) ≤ E.top := by
  have h_le_hyp_814 : 0 < E.Υ := pow_pos E.p.1.P.prop.pos _
  rcases h.2.2 with h' | h'
  · exact_mod_cast (Nat.le_mul_of_pos_right q h_le_hyp_814).trans h'
  · exact_mod_cast h'.le

open Classical in
theorem artin_galois_le_lem_64 (E : SchemesCurvesNs564 L) (f : ArtinGaloisNs950 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.sumDef_312 f V ≤ E.matrix_linear_eq_lem_60 f := by
  unfold sumDef_312 matrix_linear_eq_lem_60
  rw [← Finset.sum_product' (f := fun τ j => f τ j)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

def IsArtinGaloisLtPred18 (f : ArtinGaloisNs950 L) : ConvexMeasureNs1294 L := fun τ j k => if k < f τ j then 1 else 0

theorem sum_le_lem_316 (E : SchemesCurvesNs564 L) (f : ArtinGaloisNs950 L) : E.convex_measure_ne_zero_lem_166 (IsArtinGaloisLtPred18 f) = E.IsSubmoduleIffPred f := by
  funext τ k μ
  unfold convex_measure_ne_zero_lem_166 IsSubmoduleIffPred IsArtinGaloisLtPred18
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem sum_le_lem_1362 {Y : Type} [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y] {κ : Type} (s : Finset κ)
    (u : κ → Y) : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s u) ≤ ∑ i ∈ s, norm_integral_eq_of_measurable_lem (u i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (AnalyticZeroFree.CombinatoricsGraphNs230.combinatorics_graph_le_lem_520 _ _).trans (add_le_add le_rfl ih)

theorem card_le_lem_698 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → ConvexMeasureNs884 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) → (∀ i, MatrixLinearNs1134 (X i)) →
      norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) ≤ Fintype.card ν * (2 * E.Z ^ 2) := by
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs720.artin_galois_le_lem_3040 (L := L)
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs720.artin_galois_le_lem_3208 (L := L)
  refine ⟨c₁ + c₂, fun E hE ν _ _ m a q _ X ha hX => ?_⟩
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hT : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [E.sc.artin_galois_le_lem_1846])
  have hi : ∀ i, norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) ≤ 2 * E.Z ^ 2 := by
    intro i
    rw [← ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S]
    have hsq := h₁ E (hE.mono (by omega)) m (q i) (a i) (X i) (ha i) (hX i)
    have hg := h₂ E (hE.mono (by omega)) m (a i) (ha i).2.2.2.1 (ha i).2.2.1
    have h0 := convex_measure_eq_zero_lem_728 (E.core_arithmetic_le_lem_14 (a i) (q i) (X i))
    have h_step_hyp_1252 : E.Z ^ 3 + 1 ≤ (2 * E.Z ^ 2) ^ 2 := by nlinarith
    nlinarith
  rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S]
  unfold artinGaloisDef_332
  refine (sum_le_lem_1362 _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hi i).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ]

theorem artin_galois_eq_of_matrix_lem_88 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) {r r' : ℕ} (hr : r' ≤ r) {q' : ℕ}
    (W : towerBound → convexMeasureDef_696 E.w.D q') {q : ι → ℕ} (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (i : ι) (o : towerBound)
    (h : E.tensor_liouville_le_lem_2 r W o = E.matrixDef_884 G r X i o) : E.tensor_liouville_le_lem_2 r' W o = E.matrixDef_884 G r' X i o := by
  funext d
  have hd := congrArg (ZMod.castHom (pow_dvd_pow E.P hr) (ZMod (E.P ^ r'))) (congrFun h d)
  simpa [tensor_liouville_le_lem_2, matrixDef_884, zmodDef_370, Finset.sum_apply, map_sum, map_zsmul, map_intCast,
    ZMod.cast_mul (pow_dvd_pow E.P hr), ZMod.cast_intCast (pow_dvd_pow E.P hr)] using hd

theorem artin_galois_eq_of_matrix_lem_86 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q q' : ι → ℕ}
    (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (X' : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i)) (i : ι) (o : towerBound)
    (h : ∀ j, G i j ≠ 0 → E.tensor_liouville_le_lem_2 r (X j) o = E.tensor_liouville_le_lem_2 r (X' j) o) : E.matrixDef_884 G r X i o = E.matrixDef_884 G r X' i o := by
  unfold matrixDef_884
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : G i j = 0
  · simp [hj]
  · rw [h j hj]

theorem core_arithmetic_eq_lem_13464 {μ : Type} [DecidableEq μ] {G : Matrix (Option μ) (Option μ) ℤ} (hG : G = 1 ∨ G = IsMatrixNePred2 μ)
    (i j : Option μ) (h : G i j ≠ 0) : j = i ∨ j = none := by
  rcases hG with rfl | rfl
  · by_contra hc
    push_neg at hc
    exact h (Matrix.one_apply_ne (Ne.symm hc.1))
  · unfold IsMatrixNePred2 at h
    split_ifs at h with h'
    · rcases h' with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr h'.2
    · exact absurd rfl h

theorem artin_galois_eq_lem_6960 (E : SchemesCurvesNs564 L) (r : ℕ) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (i : Option Empty) (ω : towerBound) :
    E.matrixDef_884 1 r (fun _ : Option Empty => X) i ω = E.tensor_liouville_le_lem_2 r X ω := by
  cases i with
  | some e => exact e.elim
  | none =>
    have hd : (default : Option Empty) = none := rfl
    simp [matrixDef_884, Fintype.sum_option, hd]

theorem artin_galois_le_lem_2734 (E : SchemesCurvesNs564 L) {κ k : ℕ} {N : ℝ} (hN : N ≤ E.Z ^ κ) (x y x' y' : E.S.R.F)
    (hx : dist x x' ≤ (E.Z ^ (k + κ + 4))⁻¹) (hy : dist y y' ≤ (E.Z ^ (k + κ + 4))⁻¹)
    (hnx : norm_integral_eq_of_measurable_lem x ≤ N * (2 * E.Z ^ 2)) (hny : norm_integral_eq_of_measurable_lem y' ≤ N * (2 * E.Z ^ 2))
    (h : tensorLiouvilleDef_126 x' y' ≤ (E.Z ^ (k + κ + 4))⁻¹) : tensorLiouvilleDef_126 x y ≤ (E.Z ^ k)⁻¹ := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  set ε := (E.Z ^ (k + κ + 4))⁻¹
  set C := N * (2 * E.Z ^ 2)
  have e1 : tensorLiouvilleDef_126 x y ≤ tensorLiouvilleDef_126 x y' + C * ε := by
    have := abs_le.1 (abs_le_lem_896 x y y')
    nlinarith [convex_measure_eq_zero_lem_728 x, dist_nonneg (x := y) (y := y')]
  have e2 : tensorLiouvilleDef_126 x y' ≤ tensorLiouvilleDef_126 x' y' + C * ε := by
    have h' := abs_le_lem_896 y' x x'
    rw [convex_measure_eq_lem_500 y' x, convex_measure_eq_lem_500 y' x'] at h'
    have := abs_le.1 h'
    nlinarith [convex_measure_eq_zero_lem_728 y', dist_nonneg (x := x) (y := x')]
  have hC : 1 + 2 * C ≤ E.Z ^ κ * E.Z ^ 4 := by
    have h_sqrt_le_hyp_14 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
    have : C ≤ E.Z ^ κ * (2 * E.Z ^ 2) := mul_le_mul_of_nonneg_right hN (by positivity)
    have h4 : 1 + 4 * E.Z ^ 2 ≤ E.Z ^ 4 := by
      have hz2 : 10000 ≤ E.Z ^ 2 := by nlinarith
      rw [show E.Z ^ 4 = E.Z ^ 2 * E.Z ^ 2 by ring]
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ E.Z ^ κ)
    nlinarith
  have hε : ε = (E.Z ^ k)⁻¹ / (E.Z ^ κ * E.Z ^ 4) := by
    simp only [ε]
    rw [pow_add, pow_add]
    ring
  calc tensorLiouvilleDef_126 x y ≤ tensorLiouvilleDef_126 x' y' + 2 * C * ε := by linarith
    _ ≤ ε + 2 * C * ε := by linarith
    _ = (E.Z ^ k)⁻¹ * (1 + 2 * C) / (E.Z ^ κ          * E.Z ^ 4) := by rw [hε]; ring
    _ ≤ (E.Z ^ k)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hC (by        positivity)

theorem artin_galois_le_lem_58 (E : SchemesCurvesNs564 L) (k : ℕ) (hcR : k + 8 ≤ E.matrixDef_284) (hZT : E.Z ≤ E.sc.T) :
    E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ E.g.β * (E.Z ^ (k + 3))⁻¹ := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
  have h_le_hyp_2972 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) E.exp_eventually_lem_18.1.2.2.2.1
  have he0 := E.sc.polynomial_rings_lt_lem_40
  have h_le_hyp_1658 : E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 6) ≤ 1 := by
    have h1 : E.Z ^ (k + 6) ≤ E.sc.T ^ (k + 6) := pow_le_pow_left₀ (by linarith) hZT _
    have h2 : E.sc.T ^ (k + 8) ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ (by linarith) hcR
    have h3 : E.sc.e * E.sc.T ^ E.matrixDef_284 ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]; exact he
    calc E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 6) ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 6) := by gcongr
      _ = E.sc.e * E.sc.T ^ (k + 8) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.matrixDef_284 := by gcongr
      _ ≤ 1 := h3
  have h_lt_hyp_1880 : (E.Z ^ (k + 3))⁻¹ = E.Z ^ 3 / E.Z ^ (k + 6) := by
    rw [show k + 6 = (k + 3) + 3 by omega, pow_add E.Z (k + 3) 3,
      div_mul_cancel_right₀ (by positivity : E.Z ^ 3 ≠ 0)]
  rw [h_lt_hyp_1880]
  have hpos : 0 < E.Z ^ (k + 6) := by positivity
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ 1 / E.Z ^ (k + 6) := by
    rw [le_div_iff₀ hpos]; linarith [h_le_hyp_1658]
  calc E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ 1 / E.Z ^ (k + 6) * (E.g.β * E.Z ^ 3) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (by positivity))
    _ = E.g.β * (E.Z ^ 3 / E.Z ^ (k + 6)) := by ring

theorem card_le_lem_332 (E : SchemesCurvesNs564 L) (k : ℕ) (hβ : 1 ≤ E.g.β) :
    (E.IsSumProdNeZeroPred.card : ℝ) * (2 * (E.g.β * (E.Z ^ (k + 3))⁻¹)) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hcard := ArtinGaloisNs1624.card_le_lem_596 E
  have h_lt_hyp_1880 : (E.Z ^ (k + 3))⁻¹ = (E.Z ^ k)⁻¹ / E.Z ^ 3 := by rw [pow_add, mul_inv, div_eq_mul_inv]
  rw [h_lt_hyp_1880]
  have h1 : (E.IsSumProdNeZeroPred.card : ℝ) * 2 ≤ E.Z ^ 3 := by nlinarith
  have core_arithmetic_exists_lem_758 : 0 < (E.Z ^ k)⁻¹ := by positivity
  rw [show (E.IsSumProdNeZeroPred.card : ℝ) * (2 * (E.g.β * ((E.Z ^ k)⁻¹ / E.Z ^ 3))) =
    E.g.β * (E.Z ^ k)⁻¹ * ((E.IsSumProdNeZeroPred.card : ℝ) * 2 / E.Z ^ 3) by ring]
  have h2 : (E.IsSumProdNeZeroPred.card : ℝ) * 2 / E.Z ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  exact le_trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) core_arithmetic_exists_lem_758.le)) (le_of_eq (mul_one _))

theorem artin_galois_le_lem_1562 (E : SchemesCurvesNs564 L) (f : ArtinGaloisNs950 L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    ArtinGaloisNs1624.IsConvexMeasureLtPred22 E f A τ j ≤ f τ j := by
  simp only [ArtinGaloisNs1624.IsConvexMeasureLtPred22]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem artin_galois_eq_zero_lem_682 (E : SchemesCurvesNs564 L) (f : ArtinGaloisNs950 L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    (hj : E.CoreArithmeticNs2718 ≤ j) : ArtinGaloisNs1624.IsConvexMeasureLtPred22 E f A τ j = 0 := by
  simp only [ArtinGaloisNs1624.IsConvexMeasureLtPred22]
  rw [if_neg (fun h => absurd h.1 (by omega))]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs572

end
