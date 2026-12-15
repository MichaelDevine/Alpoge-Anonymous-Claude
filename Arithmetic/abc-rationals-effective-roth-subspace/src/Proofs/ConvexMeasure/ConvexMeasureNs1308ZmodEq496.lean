module

public import Proofs.ConvexMeasure.ConvexMeasureNs1308CoreArithmeticEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1308CoreArithmeticLe
public import Proofs.ConvexMeasure.MatrixLinearNs370IncConvexMeasureNs1988Part2
import Proofs.ConvexMeasure.MatrixLinearNs370SumLe470

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open CoreArithmeticNs3666

section ConvexMeasureNs1482
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem zmod_eq_lem_496 {s : Sc} (B : Box q q') {E₀ : towerBound → ZMod m} (h₀ : ConvexMeasureNs1482 s E₀ (core_arithmetic_iff_lem_206 B.Y)) :
    ∃ E : towerBound → ZMod m, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) ∧ Indep B.X (mvpoly_poly_eq_lem_28 B.Y E) ∧ ∀ v, convex_measure_eq_lem_1760 (B.g v) E = E := by
  classical
  have val_fld_3066 : Loc B.Y := ⟨_, zmod_le_lem_72 _ _⟩
  have unit : Indep E₀ fun _ => () := ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [card_abs_prod_le_lem]⟩
  obtain ⟨E, U, hd, hE, -, sum_ne_zero_of_abs_lem, artinGaloisDef_1418⟩ := disjoint_exists_lem_30 (V := matrixLinearDef_666 m (core_arithmetic_iff_lem_206 B.Y))
    (val_fld_3066.convex_measure_eq_lem_7476 fun _ _ e => by simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, e]) h₀.1 unit B.I
  have h_step_hyp_48936 : IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 B.Y (IsPrimeLePred116 U)) := fun _ _ e => artinGaloisDef_1418 _ _ <| by
    simp only [mvpoly_poly_eq_lem_28, matrixLinearDef_666, core_arithmetic_iff_lem_206, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  refine ⟨E, ⟨hE, sum_ne_zero_of_abs_lem.trans h₀.2⟩, ?_, fun v => combinatorics_graph_eq_lem_6082 h_step_hyp_48936 (funext fun ω => Prod.ext
    (congrFun (B.mvpolyPolyDef_312 v) ω) (congrFun (Renaming.combinatorics_graph_eq_of_disjoint_lem_20 (B.core_arithmetic_eq_lem_22754 v) hd (convex_measure_eq_lem_6710 U)) ω))⟩
  refine (convex_measure_prop_of_disjoint_lem_2 (Z' := mvpoly_poly_eq_lem_28 B.Y (IsPrimeLePred116 U)) (I' := insert (val_iff_lem_8 q' B.val_fld_2586) U) (zmod_le_lem_72 _ _)
    (fun ω ω' h => Prod.ext (zmod_le_lem_72 _ _ fun n hn => h n ?_) (convex_measure_eq_lem_6710 U fun n hn => h n ?_)) ?_).mono
    core_arithmetic_eq_lem_17244 (core_arithmetic_eq_lem_21136 convex_measure_eq_lem_7102 h_step_hyp_48936)
  · simp [show n = _ by simpa using hn]
  · simp [Finset.mem_coe.1 hn]
  · rw [Finset.disjoint_singleton_left, Finset.mem_insert, not_or]
    exact ⟨B.ne, Finset.disjoint_left.1 hd (by simp)⟩

theorem convex_measure_le_lem_1206 {A B C : towerBound → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B + card_abs_prod_le_lem C :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | C ω}) h).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem zmod_ne_lem_46 {X : towerBound → ZMod q} {Y : towerBound → ZMod q'} {E : towerBound → ZMod m} (hX : MatrixLinearNs1134 X) (hi : Indep X Y) (v : ℕ) :
    card_abs_prod_le_lem (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠ ((mvpolyPolyDef_12 X (fun ω => v * core_arithmetic_iff_lem_206 Y ω) ω).val : ZMod m)) ≤
      card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 Y) ω) + v * q' / q := by
  have wrap := convex_measure_ne_lem_50 (V := fun ω => v * core_arithmetic_iff_lem_206 Y ω) (m := v * q') hX
    (hi.mono core_arithmetic_eq_lem_17244 fun _ _ e => by simp only [core_arithmetic_iff_lem_206, e]) fun ω => by
      have : ((Y ω).val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt _).le
      simp only [core_arithmetic_iff_lem_206, Int.cast_mul, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      gcongr
  refine (convex_measure_le_lem_1206 fun ω h => ?_).trans (add_le_add le_rfl wrap)
  by_contra! e
  have cast := congrArg (Int.cast : ℤ → ZMod m) e.2
  simp only [core_arithmetic_iff_lem_206, Int.cast_add, Int.cast_mul, Int.cast_natCast] at cast
  exact h (by simp only [e.1, matrixLinearDef_666, core_arithmetic_iff_lem_206, Int.cast_natCast, cast])
end ConvexMeasureNs1482

theorem zmod_ne_lem_22 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.matrix_linear_le_lem_4 n C₀ (k + 1)) (s.matrix_linear_le_lem_4 n C₀ k), ∃ E : towerBound → ZMod ((p.1 : ℕ) ^ n), ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) ∧
      Indep B.X (mvpoly_poly_eq_lem_28 B.Y E) ∧ (∀ v, convex_measure_eq_lem_1760 (B.g v) E = E) ∧ ∀ v ≤ s.convexMeasureDef_254 C₀ + 1,
      card_abs_prod_le_lem (fun ω => tensor_liouville_le_lem_2 p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ tensor_liouville_le_lem_2 p.1 n (mvpolyPolyDef_12 B.X (fun ω => v * core_arithmetic_iff_lem_206 B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [zmod_le_lem_88 n (C₀ := C₀) (by omega), ArtinGaloisNs1154.hat, convex_measure_le_lem_2012 n h₀, convex_measure_eventually_lem_42 2] with s submoduleDef_50 hat wrap matrix_eq_zero_lem_168 p k hk B
  obtain ⟨hX, hY, hi⟩ := convex_measure_iff_lem_102.1 (B.deriv_norm_eventually_lem (s.convex_measure_le_lem_1610 _ _ _) (s.convex_measure_le_lem_1610 _ _ _))
  obtain ⟨E₀, h_step_hyp_40588⟩ := hat (submoduleDef_50 _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, h_step_hyp_43428, mvpolyPolyDef_420⟩ := zmod_eq_lem_496 B h_step_hyp_40588
  refine ⟨E, hE, h_step_hyp_43428, mvpolyPolyDef_420, fun v core_arithmetic_eq_lem_15176 => (zmod_ne_lem_46 hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.convexMeasureDef_254 C₀ + 1 : ℕ) * (s.matrix_linear_le_lem_4 n C₀ k : ℝ)) / s.matrix_linear_le_lem_4 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)

theorem convex_measure_ne_lem_86 (n C₀ : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense]
    (T : TowerConstants W n s.lam s.IsConvexMeasureLePred), ∀ j < n, ∀ L L', MatrixLinearNs1134 L → MatrixLinearNs1134 L' → card_abs_prod_le_lem (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [convex_measure_le_lem_1010 2, log_le_lem_566 n C₀, convex_measure_le_lem_580, convex_measure_eventually_lem_46 8, convex_measure_eventually_lem_42 2] with s coreArithmeticDef_620 log ⟨_, hi⟩ hl matrix_eq_zero_lem_168 p W _
    T j hj L L' hL hL' h
  have det_eq_lem_278 : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have sum_ne_zero_of_abs_lem := log_card_le_lem_190 (T.prop_fld_360 j hj).eqv (val_iff_lem.1 (T.core_arithmetic_eq_lem_5852 j hj)) hL hL' h det_eq_lem_278
  have sumDef_256 := coreArithmeticDef_620 _ _ (by positivity) le_rfl (log p)
  have small : s.convexMeasureDef_126 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at sum_ne_zero_of_abs_lem
  refine sum_ne_zero_of_abs_lem.trans (le_trans ?_ (sumDef_256.trans small))
  gcongr
  nlinarith

theorem convex_measure_le_lem_3312 (n C₀ : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense]
    (T : TowerConstants W n s.lam s.IsConvexMeasureLePred), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
    dist (MatrixLinearNs1182 T j E₁ E₂ c) ((MatrixLinearNs1182 T j E₁ E₂ c).convex_measure_le_lem_8 a) ≤ s.convexMeasureDef_126 17 := by
  filter_upwards [convex_measure_le_lem_368 17, convex_measure_le_lem_580, convex_measure_le_lem_2518, convex_measure_eventually_lem_10 (1600 * (n + 1))] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := convex_measure_eq_lem_7176 hE c
  obtain ⟨h₁, h₂, -⟩ := convex_measure_iff_lem_102.1 hL
  have hG : norm_integral_eq_of_measurable_lem (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.prop_fld_1926 j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : norm_integral_eq_of_measurable_lem (MatrixLinearNs1182 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (convex_measure_eq_zero_lem_728 _) (by linarith)
    linarith [convex_measure_le_lem_1508 (T.q j (mvpolyPolyDef_42 E₁ E₂ c)) (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j E₂), convex_measure_eq_lem_6884 (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam) (T.G j E₂),
      T.prop_fld_494 j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.prop_fld_890 j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]

theorem convex_measure_le_lem_3898 : ∀ᶠ s : Sc in val_eq_lem_8, ∀ {L : Type} [CoreArithmeticExtendNs4 L] (x : FilteredRingGrading L) (a : ℝ≥0), ConvexMeasureExactNs2 x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * norm_integral_eq_of_measurable_lem x ^ 2 ≤ a ^ 2 → convexMeasureDef_912 s.IsConvexMeasureLePred s.lam * dist x (x.convex_measure_le_lem_8 a) ≤ s.convexMeasureDef_126 17 := by
  filter_upwards [convex_measure_le_lem_368 19, convex_measure_eventually_lem_106 2 1 17, convex_measure_le_lem_580, convex_measure_le_lem_2518] with s clip convexMeasureDef_126 ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have sum_ne_zero_of_abs_lem := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi sum_ne_zero_of_abs_lem dist_nonneg (by linarith)).trans (by simpa using convexMeasureDef_126)

theorem log_card_sum_le_lem {p : ℕ} [Fact p.Prime] [NeZero p] {CoreArithmeticNs632 : primeZmodDef_40 p} {n : ℕ} {lam η : ℝ} (S : ConvexMeasureIncNs CoreArithmeticNs632 n lam η)
    (L : ConvexMeasureNs832 S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0}
    {r : ℕ} {π R : ℝ} (val_fld_2606 : 0 < ϑ) (hν : CoreArithmeticNs48 ν π) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R)
    (hr : R + ϑ ≤ r * ϑ) (g : ι → convexMeasureDef_312) {w : S.W.M.F} (hw : ConvexMeasureExactNs w R) {surjDef_24 : CoreArithmeticNs632.M.F} (hz : IsConvexMeasureEqPred84 surjDef_24 ϑ (r * ϑ))
    {ξ : FilteredRingGrading L.S} (hξ : L.ConvexMeasureNs24 ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → dist (injDef_116 CoreArithmeticNs632.mass ν ϑ r (fun i => g i • surjDef_24) σ 0) (S.convexMeasureDef_4 (L.artin_galois_eventually_lem_124 0 ξ)) ≤
        √(err σ) + dist surjDef_24 (S.convexMeasureDef_4 w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := convex_measure_nonempty_lem_8 CoreArithmeticNs632.M CoreArithmeticNs632.mass
  have pos : (0 : ℝ) < ϑ := val_fld_2606
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have width : 2 * (r * ϑ) * π ≤ ϑ := by
    have : r * π ≤ r ^ 3 * π := by gcongr; exact le_self_pow₀ hr₁ (by norm_num)
    nlinarith
  have IsConvexMeasureLePred64 : ∀ i, IsConvexMeasureEqPred84 (g i • surjDef_24) ϑ (r * ϑ) := fun i => (convex_measure_prop_lem_1528 (g i)).2 hz
  have range : ∀ i, ConvexMeasureExactNs (g i • w) R := fun i => (convex_measure_prop_lem_1528 (δ := 0) (g i)).1 hw
  have range' : ∀ i, ConvexMeasureExactNs (S.convexMeasureDef_4 (g i • w)) (r * ϑ) := fun i => ConvexMeasureExactNs.mono (R := R)
    ⟨(congrArg (S.φ.app Unit) (range i).1).trans (map_top _), fun a ha =>
      (congrArg (S.φ.app Unit) ((range i).2 a ha)).trans (map_bot _)⟩ (by linarith)
  obtain ⟨ξ₁, h₁, -⟩ := L'.core_arithmetic_exists_of_closed_abs_lem hν pos (by positivity) width _ fun i => (IsConvexMeasureLePred64 i).2
  obtain ⟨ξ₂, h₂, -⟩ := L'.core_arithmetic_exists_of_closed_abs_lem hν pos (by positivity) width _ range'
  obtain ⟨err, e₀, e₁, e₂⟩ := inj_le_lem_8 CoreArithmeticNs632.mass L' val_fld_2606 hν hπ IsConvexMeasureLePred64 h₁
  refine ⟨err, e₀, e₁, fun σ hσ => ?_⟩
  have IsSumZmodLePred8 : dist ξ₁ ξ₂ ≤ dist surjDef_24 (S.convexMeasureDef_4 w) := (h₁.IsSumZmodLePred8 h₂).trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => by rw [S.convex_measure_eq_lem_6066, _root_.dist_smul]
  have compare : dist (S.convexMeasureDef_4 (L.artin_galois_eventually_lem_124 0 ξ)) (L'.artin_galois_eventually_lem_124 0 ξ₂) ≤ 9 * √r * ϑ :=
    convex_measure_prop_lem_452 S.W.mass CoreArithmeticNs632.mass S.φ S.matrixLinearDef_900 L L' val_fld_2606 hν hπ hR hr range hξ h₂ 0
  linarith [dist_triangle4_right (injDef_116 CoreArithmeticNs632.mass ν ϑ r (fun i => g i • surjDef_24) σ 0) (S.convexMeasureDef_4 (L.artin_galois_eventually_lem_124 0 ξ)) (L'.artin_galois_eventually_lem_124 0 ξ₁)
    (L'.artin_galois_eventually_lem_124 0 ξ₂), Real.le_sqrt_of_sq_le (e₂ σ hσ 0), L'.convex_measure_iff_lem_216 0 ξ₁ ξ₂]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
