module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1584
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1318

theorem sum_le_lem_1366 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} (t : Finset σ)
    (f : σ → X) (z : X) : ∑ q ∈ t, tensorLiouvilleDef_126 (f q) z ≤ tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 t f) z := by
  have key : ∀ l : List σ, (l.map fun q => tensorLiouvilleDef_126 (f q) z).sum ≤ tensorLiouvilleDef_126 ((l.map f).foldr (· ⊞₂ ·) 0) z := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have h := convex_measure_le_lem_3684 z (f q) ((l.map f).foldr (· ⊞₂ ·) 0)
      rw [convex_measure_eq_lem_500 z (f q), convex_measure_eq_lem_500 z, convex_measure_eq_lem_500 z] at h
      linarith
  have e : ∑ q ∈ t, tensorLiouvilleDef_126 (f q) z = (t.toList.map fun q => tensorLiouvilleDef_126 (f q) z).sum := by
    exact (Finset.sum_map_toList t _).symm
  rw [e]
  exact key t.toList

theorem artin_galois_prop_lem_2144 (E : SchemesCurvesNs564 L) {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ}
    [∀ i, NeZero (q i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (h : E.IsArtinGaloisPropPred54 X) (i : ν) : MatrixLinearNs1134 (X i) :=
  PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.comp h (f := fun x : (∀ j, convexMeasureDef_696 E.w.D (q j)) => x i)
    (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun j => convexMeasureDef_696 E.w.D (q j)) i) (Function.surjective_eval i))

theorem artin_galois_le_lem_2882 (E : SchemesCurvesNs564 L) (k κ : ℕ) (hE : E.ConvexMeasureSitesNs2 (k + 2 * κ + 2)) :
    E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ) ≤ 1 := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
  have he0 := E.sc.polynomial_rings_lt_lem_40
  have hZT : E.Z ≤ E.sc.T := by
    have h1 : E.Z ≤ E.Z ^ (k + 2 * κ + 2) := le_self_pow₀ (by linarith) (by omega)
    exact le_trans h1 hE.2.1
  have h1 : E.Z ^ (k + 2 * κ) ≤ E.sc.T ^ (k + 2 * κ) := pow_le_pow_left₀ (by linarith) hZT _
  have h2 : E.sc.T ^ (k + 2 * κ + 2) ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ (by linarith) hE.1
  have h3 : E.sc.e * E.sc.T ^ E.matrixDef_284 ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  calc E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ) ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 2 * κ) := by gcongr
    _ = E.sc.e * E.sc.T ^ (k + 2 * κ + 2) := by ring
    _ ≤ E.sc.e * E.sc.T ^ E.matrixDef_284 := by gcongr
    _ ≤ 1 := h3

theorem card_le_lem_62 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (m : ℕ) (a : ι → ConvexMeasureNs884 L)
      (b : ι' → ConvexMeasureNs884 L) (q : ι → ℕ) (q' : ι' → ℕ) [∀ i, NeZero (q i)] [∀ j, NeZero (q' j)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (Y : ∀ j, towerBound → convexMeasureDef_696 E.w.D (q' j)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (Fintype.card ι' : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) →
      (∀ j, E.ArtinGaloisNs1154 m (b j) (q' j)) → E.IsArtinGaloisPropPred54 X → E.IsArtinGaloisPropPred54 Y →
      -(E.Z ^ k)⁻¹ ≤ tensorLiouvilleDef_126 (E.artinGaloisDef_332 a q X) (E.artinGaloisDef_332 b q' Y) := by
  intro κ k
  refine ⟨k + 2 * κ + 2, ?_⟩
  intro E hE ι ι' _ _ _ _ m a b q q' _ _ X Y hι hι' hFa h_step_hyp_11026 hX hY
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have hg : ∀ i j, -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) (E.ℛ.matrix_linear_exists_lem_470 (b j) (q' j) (Y j)) := by
    intro i j
    have core_arithmetic_prop_lem_2528 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (a i) :=
      ⟨(hFa i).1, (hFa i).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (hFa i).2.2.2.1⟩
    have val_prod_le_lem_4 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (b j) :=
      ⟨(h_step_hyp_11026 j).1, (h_step_hyp_11026 j).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (h_step_hyp_11026 j).2.2.2.1⟩
    exact ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_le_lem_1428 E.ℛ hc1 core_arithmetic_prop_lem_2528 val_prod_le_lem_4 (hFa i).2.2.2.2 (h_step_hyp_11026 j).2.2.2.2
      (artin_galois_prop_lem_2144 E X hX i) (artin_galois_prop_lem_2144 E Y hY j)
  have artin_galois_le_lem_3434 : ∀ i, -((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
      tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) (E.artinGaloisDef_332 b q' Y) := by
    intro i
    have h := sum_le_lem_1366 Finset.univ (fun j => E.ℛ.matrix_linear_exists_lem_470 (b j) (q' j) (Y j)) (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i))
    have hs : ∑ _j : ι', -(E.sc.e * E.sc.T ^ 2) ≤
        ∑ j : ι', tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 (b j) (q' j) (Y j)) (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) :=
      Finset.sum_le_sum fun j _ => by rw [convex_measure_eq_lem_500]; exact hg i j
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    rw [convex_measure_eq_lem_500]
    show _ ≤ tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun j => E.ℛ.matrix_linear_exists_lem_470 (b j) (q' j) (Y j)) _
    linarith
  have core_arithmetic_eq_lem_7230 : -((Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2))) ≤
      tensorLiouvilleDef_126 (E.artinGaloisDef_332 a q X) (E.artinGaloisDef_332 b q' Y) := by
    have h := sum_le_lem_1366 Finset.univ (fun i => E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) (E.artinGaloisDef_332 b q' Y)
    have hs : ∑ _i : ι, -((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
        ∑ i : ι, tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) (E.artinGaloisDef_332 b q' Y) :=
      Finset.sum_le_sum fun i _ => artin_galois_le_lem_3434 i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    show _ ≤ tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun i => E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) _
    linarith
  have h_step_hyp_47216 := artin_galois_le_lem_2882 E k κ hE
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.polynomial_rings_lt_lem_40; positivity
  have h_lt_hyp_1880 : 0 < E.Z ^ k := by positivity
  have hcc : (Fintype.card ι : ℝ) * (Fintype.card ι' : ℝ) ≤ E.Z ^ κ * E.Z ^ κ :=
    mul_le_mul hι hι' (by positivity) (by positivity)
  have h_eq_hyp_322 : (Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ (E.Z ^ k)⁻¹ := by
    have h1 : (Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
        E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcc hε0
    have h2 : E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) =
        (E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ)) / E.Z ^ k := by
      field_simp; ring
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ 1 / E.Z ^ k := div_le_div_of_nonneg_right h_step_hyp_47216 h_lt_hyp_1880.le
      _ = (E.Z ^ k)⁻¹ := one_div _
  linarith

theorem card_le_lem_174 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (m : ℕ) (a : ι → ConvexMeasureNs884 L)
      (b : ι' → ConvexMeasureNs884 L) (q : ι → ℕ) (q' : ι' → ℕ) [∀ i, NeZero (q i)] [∀ j, NeZero (q' j)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (Y : ∀ j, towerBound → convexMeasureDef_696 E.w.D (q' j)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (Fintype.card ι' : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) →
      (∀ j, E.ArtinGaloisNs1154 m (b j) (q' j)) → E.IsArtinGaloisPropPred54 X → E.IsArtinGaloisPropPred54 Y →
      -(E.Z ^ k)⁻¹ ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 b q' Y)) := by
  intro κ k
  obtain ⟨c, h⟩ := card_le_lem_62 (L := L) κ k
  refine ⟨c, fun E hE ι ι' _ _ _ _ m a b q q' _ _ X Y hι hι' hFa h_step_hyp_11026 hX hY => ?_⟩
  have h1 := h E hE m a b q q' X Y hι hι' hFa h_step_hyp_11026 hX hY
  have h2 := AnalyticZeroFree.Field.CoreArithmeticNs2216.convex_measure_le_lem_922 E.S.res (E.artinGaloisDef_332 a q X) (E.artinGaloisDef_332 b q' Y)
  exact le_trans h1 h2

theorem abs_le_lem_1522 {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * a + δ) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h
  have h1 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hb' : b ≤ a + δ := by linarith [(abs_le.mp h).1]
  calc |a - b| * (a + b) ≤ δ * (a + b) := mul_le_mul_of_nonneg_right h (add_nonneg ha hb)
    _ ≤ δ * (2 * a + δ) := mul_le_mul_of_nonneg_left (by linarith) hδ

theorem artin_galois_le_lem_484 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] {x y y' : X} {δ : ℝ} (h : dist y y' ≤ δ) :
    tensorLiouvilleDef_126 x y - δ * (norm_integral_eq_of_measurable_lem x + 2 * norm_integral_eq_of_measurable_lem y + δ) ≤ tensorLiouvilleDef_126 x y' := by
  have hn : |norm_integral_eq_of_measurable_lem y - norm_integral_eq_of_measurable_lem y'| ≤ δ := by
    unfold norm_integral_eq_of_measurable_lem; exact le_trans (abs_dist_sub_le y y' 0) h
  have hd : |dist x y - dist x y'| ≤ δ := by
    rw [dist_comm x y, dist_comm x y']; exact le_trans (abs_dist_sub_le y y' x) h
  have hx : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg
  have hy : 0 ≤ norm_integral_eq_of_measurable_lem y := dist_nonneg
  have h1 := abs_le_lem_1522 hy (dist_nonneg : (0 : ℝ) ≤ dist y' 0) hn
  have h2 := abs_le_lem_1522 (dist_nonneg : (0 : ℝ) ≤ dist x y) dist_nonneg hd
  have hxy : dist x y ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
    unfold norm_integral_eq_of_measurable_lem; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
  have hδ : 0 ≤ δ := le_trans dist_nonneg h
  have h2' : |dist x y ^ 2 - dist x y' ^ 2| ≤ δ * (2 * (norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y) + δ) :=
    le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hδ)
  unfold tensorLiouvilleDef_126
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2').1
  unfold norm_integral_eq_of_measurable_lem at e1 e2 ⊢
  nlinarith [e1, e2]

end ArtinGaloisNs1318

end ArtinDedekindLSeries.SchemesCurvesNs564

end
