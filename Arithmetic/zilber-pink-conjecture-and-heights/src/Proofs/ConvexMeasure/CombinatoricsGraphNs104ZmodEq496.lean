module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticLePart4
public import Proofs.ConvexMeasure.MatrixLinearNs370IncConvexMeasureNs1988Part4
import Proofs.ConvexMeasure.MatrixLinearNs370SumLe470Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (convex_measure_prop_lem_56)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Loc
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Loc (convex_measure_eq_lem_7476)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Loc
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506 (abs_zmod_le_lem_14 convex_measure_eq_lem_7102 convex_measure_eq_lem_5114)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (IsConvexMeasureEqPred84 convex_measure_eventually_lem_106 convex_measure_nonempty_lem_8 disjoint_exists_lem_30 injDef_116 convex_measure_prop_lem_452)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (inj_le_lem_8 convex_measure_prop_lem_1216)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308 (convex_measure_eq_lem_6710 convex_measure_le_lem_1508)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open CoreArithmeticNs3666

section ConvexMeasureNs1482
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem zmod_eq_lem_496 {s : Sc} (B : Box q q') {E₀ : towerBound → ZMod m} (h₀ : ConvexMeasureNs1482 s E₀ (core_arithmetic_iff_lem_206 B.Y)) :
    ∃ E : towerBound → ZMod m, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) ∧ Indep B.X (mvpoly_poly_eq_lem_28 B.Y E) ∧ ∀ v, convex_measure_eq_lem_1760 (B.g v) E = E := by
  obtain ⟨E, U, hd, hu, -, hp, hf⟩ := disjoint_exists_lem_30 (Z := fun _ => ()) (V := matrixLinearDef_666 m (core_arithmetic_iff_lem_206 B.Y))
    (Loc.convex_measure_eq_lem_7476 (Z := B.Y) ⟨_, zmod_le_lem_72 _ _⟩ fun ω ω' h => by simp [matrixLinearDef_666, core_arithmetic_iff_lem_206, h]) h₀.1
    ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun _ _ => by simp [card_abs_prod_le_lem]⟩ B.I
  have hF : IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 B.Y (IsPrimeLePred116 U)) := fun ω ω' h => hf ω ω' (by simp_all [matrixLinearDef_666, core_arithmetic_iff_lem_206, Prod.ext_iff])
  have h_mem_hyp_2866 : Disjoint {val_iff_lem_8 q B.val_fld_4726} ({val_iff_lem_8 q' B.val_fld_2586} ∪ U) := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_singleton.2 B.ne, Finset.disjoint_of_subset_left (by simp) hd⟩
  refine ⟨E, ⟨hu, hp.trans h₀.2⟩, ConvexMeasureNs506.convex_measure_eq_lem_5114 (convex_measure_prop_of_disjoint_lem_2 (zmod_le_lem_72 _ _)
    (CombinatoricsGraphNs104.convex_measure_prop_lem_56 (zmod_le_lem_72 _ _) (convex_measure_eq_lem_6710 U)) h_mem_hyp_2866)
    (core_arithmetic_eq_lem_21136 (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _) hF), fun v => ConvexMeasureNs1908.convex_measure_eq_lem_7710 ?_ hF⟩
  show mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 (B.g v) B.Y) (convex_measure_eq_lem_1760 (B.g v) (IsPrimeLePred116 U)) = _
  rw [B.mvpolyPolyDef_312, Renaming.combinatorics_graph_eq_of_disjoint_lem_20 (B.core_arithmetic_eq_lem_22754 v) hd (convex_measure_eq_lem_6710 U)]

theorem convex_measure_le_lem_1206 {A B C : towerBound → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B + card_abs_prod_le_lem C :=
  (measureReal_mono fun ω hω => h ω hω).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem zmod_ne_lem_46 {X : towerBound → ZMod q} {Y : towerBound → ZMod q'} {E : towerBound → ZMod m} (hX : MatrixLinearNs1134 X)
    (hi : Indep X Y) (v : ℕ) :
    card_abs_prod_le_lem (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠
      ((mvpolyPolyDef_12 X (fun ω => v * core_arithmetic_iff_lem_206 Y ω) ω).val : ZMod m)) ≤
      card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 Y) ω) + v * q' / q := by
  refine (convex_measure_le_lem_1206 fun ω h => ?_).trans (add_le_add le_rfl
    (convex_measure_ne_lem_50 (V := fun ω => (v : ℤ) * core_arithmetic_iff_lem_206 Y ω) hX (ConvexMeasureNs506.convex_measure_eq_lem_5114 hi fun ω ω' h => by
      simp [core_arithmetic_iff_lem_206, h]) fun ω => ?_))
  · by_contra! hc
    have h2 := congrArg (fun z : ℤ => (z : ZMod m)) hc.2
    simp only [core_arithmetic_iff_lem_206, matrixLinearDef_666] at h2 hc ⊢
    push_cast at h2
    exact h (by rw [hc.1]; exact_mod_cast h2.symm)
  · rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (ConvexMeasureNs506.abs_zmod_le_lem_14 Y ω) (Nat.cast_nonneg v)

end ConvexMeasureNs1482

theorem zmod_ne_lem_22 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (k : ℕ),
    k ≠ 0 → ∀ B : Box (s.matrix_linear_le_lem_4 n C₀ (k + 1)) (s.matrix_linear_le_lem_4 n C₀ k), ∃ E : towerBound → ZMod ((p.1 : ℕ) ^ n),
      ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) ∧ Indep B.X (mvpoly_poly_eq_lem_28 B.Y E) ∧ (∀ v, convex_measure_eq_lem_1760 (B.g v) E = E) ∧ ∀ v ≤ s.convexMeasureDef_254 C₀ + 1,
      card_abs_prod_le_lem (fun ω => tensor_liouville_le_lem_2 p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠
        tensor_liouville_le_lem_2 p.1 n (mvpolyPolyDef_12 B.X (fun ω => v * core_arithmetic_iff_lem_206 B.Y ω) ω)) ≤ s.J⁻¹ ^ 3 := by
  filter_upwards [zmod_le_lem_88 n (C₀ := C₀) (by omega), ArtinGaloisNs1154.hat, convex_measure_le_lem_2012 n h₀, convex_measure_eventually_lem_42 2]
    with s h_eq_hyp_5914 h_eq_hyp_4374 hw matrix_eq_zero_lem_168 p k hk B
  have : ∀ k, NeZero (s.matrix_linear_le_lem_4 n C₀ k) := fun k => ⟨by have := s.convex_measure_le_lem_1610 n C₀ k; omega⟩
  obtain ⟨hX, hY, hXY⟩ := convex_measure_iff_lem_102.1 (B.deriv_norm_eventually_lem (s.convex_measure_le_lem_1610 ..) (s.convex_measure_le_lem_1610 ..))
  obtain ⟨E₀, h_step_hyp_40588⟩ := h_eq_hyp_4374 (h_eq_hyp_5914 _ B.Y (Nat.le_add_right_of_le (Nat.le_self_pow hk _)) hY) p
  obtain ⟨E, hE, hi, hg⟩ := zmod_eq_lem_496 B h_step_hyp_40588
  refine ⟨E, hE, hi, hg, fun v core_arithmetic_eq_lem_15176 => (zmod_ne_lem_46 hX hXY v).trans ?_⟩
  have hx : s.J⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact matrix_eq_zero_lem_168)
  have := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 core_arithmetic_eq_lem_15176)
    (Nat.cast_nonneg (s.matrix_linear_le_lem_4 n C₀ k))) (Nat.cast_nonneg _)).trans (hw k)
  nlinarith [hE.2, mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ s.J⁻¹ ^ 3)]

theorem convex_measure_ne_lem_86 (n C₀ : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense]
    (T : TowerConstants W n s.lam s.IsConvexMeasureLePred), ∀ j < n, ∀ L L', MatrixLinearNs1134 L → MatrixLinearNs1134 L' →
    card_abs_prod_le_lem (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 → dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [convex_measure_le_lem_1010 1, log_le_lem_566 n C₀, convex_measure_le_lem_580, convex_measure_eventually_lem_42 2, convex_measure_eventually_lem_46 8]
    with s hf diff_on_diff_exists_lem_8 hw matrix_eq_zero_lem_168 hl p W _ T j hj L L' hL hL' hτ
  have hJ' : s.J⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact matrix_eq_zero_lem_168)
  have hd := log_card_le_lem_190 (T.prop_fld_360 j hj).eqv (ϱ := convexMeasureDef_912 s.IsConvexMeasureLePred s.lam)
    (fun E E' hE => by rw [T.core_arithmetic_eq_lem_5852 j hj E E' hE, dist_self]) hL hL' hτ
    ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans hJ')
  have h1 := hf _ _ (by positivity) le_rfl (diff_on_diff_exists_lem_8 p)
  have hR := mul_le_mul_of_nonneg_right hw.2 (Real.sqrt_nonneg
    (Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * Real.log (((p.1 : ℕ) ^ n : ℕ))))
  have hi : s.lam⁻¹ ≤ 1 / 8 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact hl)
  push_cast [ZMod.card, Sc.convexMeasureDef_126, pow_one] at hd hR h1 ⊢
  nlinarith

theorem convex_measure_le_lem_3312 (n C₀ : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense]
    (T : TowerConstants W n s.lam s.IsConvexMeasureLePred), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 →
    ∀ E₁ E₂ c, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
    dist (MatrixLinearNs1182 T j E₁ E₂ c) ((MatrixLinearNs1182 T j E₁ E₂ c).convex_measure_le_lem_8 a) ≤ s.convexMeasureDef_126 17 := by
  filter_upwards [convex_measure_le_lem_368 17, convex_measure_le_lem_580, convex_measure_eventually_lem_10 (1600 * ((n : ℝ) + 1)), convex_measure_eventually_lem_46 0, convex_measure_eventually_lem_10 0]
    with s hc hw core_arithmetic_eq_lem_4152 hl ht p W _ T j hj a ha ha' E₁ E₂ c h
  have hE := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 h c)
  have h_step_hyp_55716 : norm_integral_eq_of_measurable_lem (T.G j E₂) ≤ √(n + 1) := (Real.le_sqrt (convex_measure_eq_zero_lem_728 _) (by positivity)).2 (by
    rw [(T.prop_fld_1926 j hj.le E₂ hE.2.1).1]
    nlinarith [mul_le_mul_of_nonneg_left hw.1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
      (Nat.cast_le.2 hj.le : (j : ℝ) ≤ n)])
  have hn : norm_integral_eq_of_measurable_lem (MatrixLinearNs1182 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := (convex_measure_le_lem_1508 _ _).trans (by
    rw [convex_measure_eq_lem_6884]
    nlinarith [T.prop_fld_494 j hj _ hE.1, mul_le_mul hw.2 h_step_hyp_55716 (convex_measure_eq_zero_lem_728 _) (by linarith)])
  have hs : 40 * √(n + 1 : ℝ) ≤ √s.t :=
    (Real.le_sqrt (by positivity) ht).2 (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  have h3 : s.lam * (√s.t * √s.t) = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]
  exact hc _ a (T.prop_fld_890 j hj _ _ (convex_measure_eq_lem_7176 h c)) ha' (by
    nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 10 * √s.t),
      mul_le_mul_of_nonneg_left hs (mul_nonneg (by linarith : 0 ≤ s.lam) (Real.sqrt_nonneg s.t))])

theorem convex_measure_le_lem_3898 : ∀ᶠ s : Sc in val_eq_lem_8, ∀ {L : Type} [CoreArithmeticExtendNs4 L] (x : FilteredRingGrading L) (a : ℝ≥0), ConvexMeasureExactNs2 x →
    (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * norm_integral_eq_of_measurable_lem x ^ 2 ≤ a ^ 2 → convexMeasureDef_912 s.IsConvexMeasureLePred s.lam * dist x (x.convex_measure_le_lem_8 a) ≤ s.convexMeasureDef_126 17 := by
  filter_upwards [convex_measure_le_lem_368 19, convex_measure_le_lem_580, convex_measure_eventually_lem_106 2 1 17, convex_measure_eventually_lem_10 0, convex_measure_eventually_lem_46 1]
    with s hc hw hti ht hl L _ x a hx ha h
  have := convex_measure_eq_zero_lem_728 x
  have hd := hc x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (pow_le_pow_iff_left₀ (by positivity) a.2 two_ne_zero).1 (by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; norm_num; exact h)
  calc (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam : ℝ) * dist x (x.convex_measure_le_lem_8 a) ≤ 2 * s.lam * s.convexMeasureDef_126 19 :=
        mul_le_mul hw.2 hd dist_nonneg (by linarith)
    _ ≤ s.convexMeasureDef_126 17 := by simpa using hti

theorem log_card_sum_le_lem {p : ℕ} [Fact p.Prime] [NeZero p] {CoreArithmeticNs632 : primeZmodDef_40 p} {n : ℕ} {lam η : ℝ}
    (S : ConvexMeasureIncNs CoreArithmeticNs632 n lam η) (L : ConvexMeasureNs832 S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι]
    {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0} {r : ℕ} {π R : ℝ} (val_fld_2606 : 0 < ϑ) (hν : CoreArithmeticNs48 ν π)
    (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ) (g : ι → convexMeasureDef_312)
    {w : S.W.M.F} (hw : ConvexMeasureExactNs w R) {surjDef_24 : CoreArithmeticNs632.M.F} (hz : IsConvexMeasureEqPred84 surjDef_24 ϑ (r * ϑ)) {ξ : FilteredRingGrading L.S}
    (hξ : L.ConvexMeasureNs24 ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) →
        dist (injDef_116 CoreArithmeticNs632.mass ν ϑ r (fun i => g i • surjDef_24) σ 0) (S.convexMeasureDef_4 (L.artin_galois_eventually_lem_124 0 ξ)) ≤
        √(err σ) + dist surjDef_24 (S.convexMeasureDef_4 w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := convex_measure_nonempty_lem_8 CoreArithmeticNs632.M CoreArithmeticNs632.mass
  have h_step_hyp_13212 : (0 : ℝ) < ϑ := val_fld_2606
  have h_le_hyp_5428 : (r : ℝ) ≤ r ^ 3 := by exact_mod_cast Nat.le_self_pow (by norm_num) r
  have h_le_hyp_15444 : 2 * r * π ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_5428 hπ₀]
  have h2 : 2 * (r * (ϑ : ℝ)) * π ≤ ϑ := by nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_15444 h_step_hyp_13212.le]
  have h2' : 2 * R * π ≤ ϑ := by nlinarith [mul_le_mul_of_nonneg_right hr hπ₀]
  have h_norm_sum_le_hyp_2 : ∀ i, IsConvexMeasureEqPred84 (g i • surjDef_24) ϑ (r * ϑ) := fun i => (convex_measure_prop_lem_1528 (g i)).2 hz
  have hwr : ∀ i, ConvexMeasureExactNs (g i • w) R := fun i => (convex_measure_prop_lem_1528 (g i) (δ := 0)).1 hw
  obtain ⟨h_step_hyp_30086, ha, -⟩ := L'.core_arithmetic_exists_of_closed_abs_lem hν h_step_hyp_13212 (by positivity) h2 _ fun i => (h_norm_sum_le_hyp_2 i).2
  obtain ⟨h_step_hyp_30534, hb, -⟩ := L'.core_arithmetic_exists_of_closed_abs_lem hν h_step_hyp_13212 hR h2' (fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 S.φ S.matrixLinearDef_900 (g i • w))
    fun i => (convex_measure_prop_lem_1216 _ S.matrixLinearDef_900 (S.φ.app Unit).map_top' (δ := 0)).1 (hwr i)
  obtain ⟨err, e0, coreArithmeticDef_222, coreArithmeticDef_430⟩ := inj_le_lem_8 CoreArithmeticNs632.mass L' val_fld_2606 hν hπ h_norm_sum_le_hyp_2 ha
  refine ⟨err, e0, coreArithmeticDef_222, fun σ hσ => (dist_triangle4 _ (L'.artin_galois_eventually_lem_124 0 h_step_hyp_30086) (L'.artin_galois_eventually_lem_124 0 h_step_hyp_30534) _).trans ?_⟩
  have d2 : dist (L'.artin_galois_eventually_lem_124 0 h_step_hyp_30086) (L'.artin_galois_eventually_lem_124 0 h_step_hyp_30534) ≤ dist surjDef_24 (S.convexMeasureDef_4 w) :=
    (L'.convex_measure_iff_lem_216 0 h_step_hyp_30086 h_step_hyp_30534).trans <| (ha.IsSumZmodLePred8 hb).trans_eq <| by
      simp only [S.convex_measure_eq_lem_3386, _root_.dist_smul]; exact Finset.expect_const Finset.univ_nonempty _
  have d3 : dist (L'.artin_galois_eventually_lem_124 0 h_step_hyp_30534) (S.convexMeasureDef_4 (L.artin_galois_eventually_lem_124 0 ξ)) ≤ 9 * √r * ϑ := (dist_comm _ _).trans_le
    (convex_measure_prop_lem_452 S.W.mass CoreArithmeticNs632.mass S.φ S.matrixLinearDef_900 L L' val_fld_2606 hν hπ hR hr hwr hξ hb 0)
  linarith [(le_abs_self _).trans (Real.abs_le_sqrt (coreArithmeticDef_430 σ hσ 0))]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
