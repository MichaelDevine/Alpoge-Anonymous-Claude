module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart110
public import Proofs.ArtinGalois.SchemesCurvesNs564Star
public import Proofs.ArtinGalois.SchemesCurvesNs564IdealNormIdeal
public import Proofs.CoreArithmetic.CoreArithmeticNs2344AbsLe872
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisStruct138
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs616
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem artin_galois_eq_lem_6086 {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L} (S : ConvexMeasureIncNs h c p) (g : SchemesCurvesNs400 CombinatoricsGraphNs16)
    (y : h.W.M.F) : S.zmodZmodDef (g • y) = g • S.zmodZmodDef y := by
  refine FilteredRingGrading.convex_measure_le_lem_124 (D := Set.univ) dense_univ fun a _ => ?_
  show (FilteredRingGrading.convex_measure_prop_lem_10 _ _ _ _).step a = (ConvexMeasureNs826.matrix_linear_prop_lem_2170 (S.convexMeasureDef_382.hom g) (S.convexMeasureDef_382.matrixLinearDef_900 g Unit) (FilteredRingGrading.convex_measure_prop_lem_10 _ _ _ _)).step a
  rw [FilteredRingGrading.convex_measure_eq_lem_466, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_2926, ConvexMeasureNs826.convex_measure_eq_lem_6416, FilteredRingGrading.convex_measure_eq_lem_466]
  exact S.convex_measure_eq_zero_lem_36 g (y.step a)

private theorem artin_galois_eq_lem_9412 {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L} (S : ConvexMeasureIncNs h c p) (g : SchemesCurvesNs400 CombinatoricsGraphNs16)
    (z : S.R.F) : norm_integral_eq_of_measurable_lem (g • z) = norm_integral_eq_of_measurable_lem z := by
  have h0 : g • (0 : S.R.F) = 0 := ConvexMeasureNs826.convex_measure_eq_zero_lem_734 (S.convexMeasureDef_382.hom g) (S.convexMeasureDef_382.matrixLinearDef_900 g Unit)
  unfold norm_integral_eq_of_measurable_lem
  conv_lhs => rw [← h0]
  exact _root_.dist_smul g z 0

private theorem artin_galois_eq_lem_7506 {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L} (S : ConvexMeasureIncNs h c p) (g : SchemesCurvesNs400 CombinatoricsGraphNs16)
    (z z' : S.R.F) : tensorLiouvilleDef_126 (g • z) (g • z') = tensorLiouvilleDef_126 z z' := by
  unfold tensorLiouvilleDef_126
  rw [artin_galois_eq_lem_9412, artin_galois_eq_lem_9412, _root_.dist_smul]

omit [NumberField L] [IsGalois ℚ L] in
private theorem artin_galois_eq_lem_2340 (A : ConvexMeasureNs210 L) {σ : Type} (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (s : Finset σ) (u : σ → A.M.F) :
    g • core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s fun i => g • u i := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => simp only [List.map_nil, List.foldr_nil]; rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_zero_lem_490]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_4974, ← ConvexMeasureNs210.convex_measure_eq_lem_14, ← ConvexMeasureNs210.convex_measure_eq_lem_14, ih]

open Classical in
theorem core_arithmetic_exists_lem_1016 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → ArtinGaloisNs950 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.CoreArithmeticNs114 m r₁ F → E.CoreArithmeticNs114 m r₂ F' → E.IsArtinGaloisNeZeroPred16 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.SchemesCurvesNs40 m (r₁ + r₂) Q →
      E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, ConvexMeasureNs1540 E.w E.sc m (q z)) → E.IsArtinGaloisPropPred54 X → j₁ < E.CoreArithmeticNs2718 → j₂ < E.CoreArithmeticNs2718 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    (E.w.zmodDef_188 1 (X x) fun o => (0 : 𝓞 L) * E.w.artinGaloisDef_1058 1 (X y) o) = X x ∧ ∀ u : 𝓞 L,
      norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => u * E.w.artinGaloisDef_1058 1 (X y) o)))) = norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X)) ∧
      norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => u * E.w.artinGaloisDef_1058 1 (X y) o)))) = norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X)) ∧
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => u * E.w.artinGaloisDef_1058 1 (X y) o)))) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => u * E.w.artinGaloisDef_1058 1 (X y) o)))) =
        tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X)) := by
  intro κ
  refine ⟨0, ?_⟩
  intro E _ ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _ hm1 _ hmn _ hF hF' _ hxy _ _ ht _ _ _ _ _ _ h_step_hyp_14174 matrix_eq_zero_lem_168 _ _
    _ _ _
  refine ⟨?_, fun u => ?_⟩
  · funext o
    simp only [zero_mul, coreArithmeticDef_818, core_arithmetic_eq_zero_lem_828, add_zero]
  let b := E.w.matrix_linear_eq_of_mvpoly_poly_lem 1
  let Φ : (∀ z, convexMeasureDef_696 E.w.D (q z)) ≃ (∀ z, convexMeasureDef_696 E.w.D (q z)) :=
    { toFun := fun v => Function.update v x (v x + zmodDef_370 b (q x) (u * core_arithmetic_iff_lem_206 b (v y)))
      invFun := fun v => Function.update v x (v x - zmodDef_370 b (q x) (u * core_arithmetic_iff_lem_206 b (v y)))
      left_inv := fun v => by
        funext z
        by_cases hz : z = x
        · subst hz; simp [Function.update_of_ne (Ne.symm hxy)]
        · simp [Function.update_of_ne hz]
      right_inv := fun v => by
        funext z
        by_cases hz : z = x
        · subst hz; simp [Function.update_of_ne (Ne.symm hxy)]
        · simp [Function.update_of_ne hz] }
  set X' := Function.update X x (E.w.zmodDef_188 1 (X x) fun o => u * E.w.artinGaloisDef_1058 1 (X y) o) with hX'
  have hW : (fun o z => X' z o) = fun o => Φ (fun z => X z o) := by
    funext o z
    by_cases hz : z = x
    · subst hz; simp [X', Φ, coreArithmeticDef_818, b]
    · simp [X', Φ, Function.update_of_ne hz]
  have hJ' : MatrixLinearNs1134 (fun o z => X' z o) := by
    rw [hW]; exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 matrix_eq_zero_lem_168 Φ
  obtain ⟨g, hg⟩ := MatrixLinearNs1134.conj matrix_eq_zero_lem_168 hJ'
  have h_ne_zero_hyp_186 : ∀ z, convex_measure_eq_lem_1760 g (X z) = X' z := fun z => by
    funext o
    exact congrFun (congrFun hg o) z
  have hU : ∀ z, MatrixLinearNs1134 (X z) := (convex_measure_iff_lem_316.1 matrix_eq_zero_lem_168).1
  have hsum : ∀ a : ι → ConvexMeasureNs884 L, (∀ z, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (a z)) → E.artinGaloisDef_332 a q X' = g • E.artinGaloisDef_332 a q X := by
    intro a ha
    unfold SchemesCurvesNs564.artinGaloisDef_332
    rw [artin_galois_eq_lem_2340]
    congr 1
    funext z
    rw [← h_ne_zero_hyp_186 z]
    exact (E.ℛ.eqv (ha z) (h_step_hyp_14174 z) g (X z) (hU z)).symm
  have h_eq_hyp_1204 : ∀ f : ArtinGaloisNs950 L, (∀ τ j, f τ j ≤ m) → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (E.IsSubmoduleIffPred f) := fun f hf =>
    ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ArtinGaloisNs1624.convex_measure_le_lem_3034 E hf⟩
  have h1 := hsum (fun z => E.IsSubmoduleIffPred (F (t z).1)) fun z => h_eq_hyp_1204 _ (hF.2.2 _ (ht z).1)
  have h2 := hsum (fun z => E.IsSubmoduleIffPred (F' (t z).2)) fun z => h_eq_hyp_1204 _ (hF'.2.2 _ (ht z).2)
  rw [h1, h2, artin_galois_eq_lem_6086, artin_galois_eq_lem_6086, artin_galois_eq_lem_9412, artin_galois_eq_lem_9412, artin_galois_eq_lem_7506]
  exact ⟨rfl, rfl, rfl⟩

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs616

end
