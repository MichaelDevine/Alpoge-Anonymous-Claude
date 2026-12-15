module
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.CombinatoricsGraph.FieldSumExists184
public import Proofs.CombinatoricsGraph.FieldCombinatoricsGraphExists
public import Proofs.CoreArithmetic.FieldMvpolyPolyMvpoly
public import Proofs.CoreArithmetic.FieldNormLePoly
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmod64

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

def idealDef_266 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q : ℕ} (x : convexMeasureDef_696 D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (core_arithmetic_iff_lem_206 b x), injDef_126 Ω x)

theorem combinatorics_graph_prop_of_ideal_norm_ideal_lem {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : MatrixLinearBoxNs b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (h_step_hyp_36930 : 𝔫 ≠ ⊥) (h_ideal_le_hyp_16 : 𝔫 ≤ Ideal.span {π}) {PolynomialRingsNs748 : ℝ}
    (h_le_hyp_3060 : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ PolynomialRingsNs748) (h_le_hyp_9978 : 1 ≤ PolynomialRingsNs748) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (h_lt_hyp_56 : NumberField.house ((π : L)⁻¹) ≤ R) {Ω : ℕ} (h_step_hyp_61992 : 1 ≤ Ω)
    {q CoreArithmeticNs3878 : ℕ} [NeZero q] [NeZero CoreArithmeticNs3878] {X'' : towerBound → convexMeasureDef_696 D q} {Y₀ : towerBound → convexMeasureDef_696 D CoreArithmeticNs3878} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X'' Y₀)) :
    let X : towerBound → convexMeasureDef_696 D q := fun ω => X'' ω - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b (Y₀ ω))
    let τ₀ : ℝ := 10 * c ^ 5 * (R * CoreArithmeticNs3878 / q + R * ((Ω : ℝ) + PolynomialRingsNs748) / CoreArithmeticNs3878 + PolynomialRingsNs748 / Ω)
    ∃ (C : towerBound → ℕ) (Y' : towerBound → convexMeasureDef_696 D CoreArithmeticNs3878), IsConvexMeasureEqPred184 C (mvpoly_poly_eq_lem_28 X'' Y₀) ∧ Indep C X'' ∧ IsConvexMeasureEqPred184 Y' (mvpoly_poly_eq_lem_28 X Y₀) ∧
      IsConvexMeasureEqPred184 Y₀ (mvpoly_poly_eq_lem_28 X Y') ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y') ∧
      ∃ (f : convexMeasureDef_696 D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × convexMeasureDef_696 D CoreArithmeticNs3878)
        (g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × convexMeasureDef_696 D CoreArithmeticNs3878 → convexMeasureDef_696 D q × ℕ),
        card_abs_prod_le_lem (fun ω => f (X'' ω, C ω) ≠ (idealDef_266 b 𝔫 Ω (X ω), Y' ω)) ≤ τ₀ ∧
        card_abs_prod_le_lem (fun ω => g (idealDef_266 b 𝔫 Ω (X ω), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀ := by
  intro X τ₀
  classical
  have hc1 : 1 ≤ c := hb.one_le
  have hdc : (Fintype.card D : ℝ) ≤ c := hb.card_le
  have h_mem_hyp_882 : (π : L) ≠ 0 := (NumberField.RingOfIntegers.coe_ne_zero_iff).2 hπ
  have hR1 : 1 ≤ R :=
    le_trans (NumberField.one_le_house_of_isIntegral (NumberField.RingOfIntegers.isIntegral_coe π) h_mem_hyp_882) hR
  have polynomial_rings_eq_lem_1442 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h_ne_zero_hyp_1646 : 0 < CoreArithmeticNs3878 := Nat.pos_of_ne_zero (NeZero.ne CoreArithmeticNs3878)
  have h_lin_indep_hyp_28 : Indep X'' Y₀ := (convex_measure_iff_lem_102.1 hU).2.2
  have h_step_hyp_49382 : MatrixLinearNs1134 X'' := (convex_measure_iff_lem_102.1 hU).1
  let e1 : convexMeasureDef_696 D q × convexMeasureDef_696 D CoreArithmeticNs3878 ≃ convexMeasureDef_696 D q × convexMeasureDef_696 D CoreArithmeticNs3878 :=
    { toFun := fun p => (p.1 - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b p.2), p.2)
      invFun := fun p => (p.1 + zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b p.2), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h_step_hyp_51954 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y₀) := hU.comp (convex_measure_eq_lem_4216 e1)
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℕ, c * PolynomialRingsNs748 ≤ t ∧ (t : ℝ) < c * PolynomialRingsNs748 + 1 :=
    ⟨⌈c * PolynomialRingsNs748⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by nlinarith)⟩
  by_cases h_card_eq_hyp_62 : 2 * t < Ω
  swap
  · have h1 : (1 : ℝ) ≤ τ₀ :=
      CoreArithmeticNs1298.core_arithmetic_le_lem_3116 hc1 (by linarith) h_le_hyp_9978 ht' h_step_hyp_61992 (by omega) polynomial_rings_eq_lem_1442 h_ne_zero_hyp_1646
    exact ⟨fun _ => 0, Y₀, fun _ _ _ => rfl,
      h_lin_indep_hyp_28.symm.mono (fun _ _ _ => rfl) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 X''),
      CombinatoricsGraphNs104.inj_eq_lem_156 _ _, CombinatoricsGraphNs104.inj_eq_lem_156 _ _, h_step_hyp_51954, fun _ => 0, fun _ => 0,
      (CombinatoricsGraphNs104.convex_measure_le_lem_142 _).trans h1, (CombinatoricsGraphNs104.convex_measure_le_lem_142 _).trans h1⟩
  obtain ⟨rep, hrep, h_step_hyp_32888⟩ := hb.core_arithmetic_exists_of_abs_lem h_step_hyp_36930
  have h_step_hyp_21500 : ∀ r, coreArithmeticDef_548 b (rep r) ≤ t := by
    intro r
    have h1 : (coreArithmeticDef_548 b (rep r) : ℝ) ≤ t :=
      (h_step_hyp_32888 r).trans ((mul_le_mul_of_nonneg_left h_le_hyp_3060 (by linarith)).trans ht)
    exact_mod_cast h1
  have h_card_eq_hyp_42 : (Fintype.card (convexMeasureDef_696 D CoreArithmeticNs3878) : ℝ) = (CoreArithmeticNs3878 : ℝ) ^ Fintype.card D := by
    simp [convexMeasureDef_696, Fintype.card_fun, ZMod.card]
  have h_step_hyp_32208 : ∀ x : convexMeasureDef_696 D q, ∃ (H : convexMeasureDef_696 D CoreArithmeticNs3878 → ℕ) (I : (D → ℤ) × (𝓞 L ⧸ 𝔫) → ℕ)
      (J : ℕ → (D → ℤ) × (𝓞 L ⧸ 𝔫)),
      (∃ e : convexMeasureDef_696 D CoreArithmeticNs3878 ≃ Fin (Fintype.card (convexMeasureDef_696 D CoreArithmeticNs3878)),
        ∀ y, H y = (e y : ℕ) / ⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊) ∧
      (((Finset.univ.filter fun y => ¬ (CoreArithmeticNs1298.IsIdealPropPred28 b π 𝔫 Ω CoreArithmeticNs3878 t x (CoreArithmeticNs1298.IsLogNeZeroPred b π 𝔫 Ω x y) ∧
          J (H y) = CoreArithmeticNs1298.IsLogNeZeroPred b π 𝔫 Ω x y ∧ I (CoreArithmeticNs1298.IsLogNeZeroPred b π 𝔫 Ω x y) = H y)).card : ℕ) : ℝ) ≤
        (2 * c ^ 4 * R * (Ω + t + 1) / CoreArithmeticNs3878 +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫))) * Fintype.card (convexMeasureDef_696 D CoreArithmeticNs3878) := by
    intro x
    have hg := CoreArithmeticNs1298.combinatorics_graph_prop_of_ideal_norm_ideal_lem_2 hb hπ h_step_hyp_36930 h_ideal_le_hyp_16 h_le_hyp_3060 h_le_hyp_9978 hR h_lt_hyp_56 ht h_card_eq_hyp_62 (CoreArithmeticNs3878 := CoreArithmeticNs3878) x
    dsimp only at hg
    obtain ⟨hs1, hsa, h_step_hyp_26934, h_step_hyp_23802⟩ := hg
    exact combinatorics_graph_exists_of_card_lem_6 (CoreArithmeticNs1298.IsLogNeZeroPred b π 𝔫 Ω x) (CoreArithmeticNs1298.IsIdealPropPred28 b π 𝔫 Ω CoreArithmeticNs3878 t x) hs1 hsa h_step_hyp_26934
      (by rw [h_card_eq_hyp_42]; exact h_step_hyp_23802)
  choose H I J h_mem_hyp_2294 h_step_hyp_39952 using h_step_hyp_32208
  choose E hE using h_mem_hyp_2294
  let matrix_linear_eq_lem_9940 : convexMeasureDef_696 D q × convexMeasureDef_696 D CoreArithmeticNs3878 ≃ convexMeasureDef_696 D q × convexMeasureDef_696 D CoreArithmeticNs3878 :=
    { toFun := fun p => (p.1, p.2 + zmodDef_370 b CoreArithmeticNs3878 (CoreArithmeticNs1298.idealDef_292 b 𝔫 rep Ω π p.1))
      invFun := fun p => (p.1, p.2 - zmodDef_370 b CoreArithmeticNs3878 (CoreArithmeticNs1298.idealDef_292 b 𝔫 rep Ω π p.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let Φ : convexMeasureDef_696 D q × convexMeasureDef_696 D CoreArithmeticNs3878 ≃ convexMeasureDef_696 D q × Fin (Fintype.card (convexMeasureDef_696 D CoreArithmeticNs3878)) :=
    { toFun := fun p => (p.1, E p.1 p.2)
      invFun := fun p => (p.1, (E p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let C : towerBound → ℕ := fun ω => H (X'' ω) (Y₀ ω)
  let Y' : towerBound → convexMeasureDef_696 D CoreArithmeticNs3878 := fun ω => Y₀ ω + zmodDef_370 b CoreArithmeticNs3878 (CoreArithmeticNs1298.idealDef_292 b 𝔫 rep Ω π (X ω))
  have hW : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 b (X ω) ≠ CoreArithmeticNs1298.idealDef_164 b π (X'' ω) (Y₀ ω)) ≤
      Fintype.card D * ⌊c ^ 3 * R * CoreArithmeticNs3878⌋₊ / q := by
    have hind : Indep X'' (fun ω => -(π * core_arithmetic_iff_lem_206 b (Y₀ ω))) :=
      h_lin_indep_hyp_28.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 X'') (fun ω ω' h => by
        have h' : Y₀ ω = Y₀ ω' := h
        show -(π * core_arithmetic_iff_lem_206 b (Y₀ ω)) = -(π * core_arithmetic_iff_lem_206 b (Y₀ ω'))
        rw [h'])
    have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
    have hB : ∀ ω, coreArithmeticDef_548 b (-(π * core_arithmetic_iff_lem_206 b (Y₀ ω))) ≤ ⌊c ^ 3 * R * CoreArithmeticNs3878⌋₊ := by
      intro ω
      apply Nat.le_floor
      have hneg : coreArithmeticDef_548 b (-(π * core_arithmetic_iff_lem_206 b (Y₀ ω))) = coreArithmeticDef_548 b (π * core_arithmetic_iff_lem_206 b (Y₀ ω)) := by
        simp [coreArithmeticDef_548]
      rw [hneg]
      have h1 := hb.core_arithmetic_le_lem_2758 π (core_arithmetic_iff_lem_206 b (Y₀ ω))
      have h2 : (coreArithmeticDef_548 b (core_arithmetic_iff_lem_206 b (Y₀ ω)) : ℝ) ≤ CoreArithmeticNs3878 := by exact_mod_cast (core_arithmetic_lt_lem_790 b (Y₀ ω)).le
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hR hc3) h2 (Nat.cast_nonneg _)
        (mul_nonneg hc3 (by linarith)))
    refine le_trans (ConvexMeasureNs540.convex_measure_le_lem_3416 ?_) (card_ne_lem_10 b h_step_hyp_49382 hind hB)
    intro ω hω heq
    apply hω
    have hX : X ω = coreArithmeticDef_818 b (X'' ω) (-(π * core_arithmetic_iff_lem_206 b (Y₀ ω))) := by
      show X'' ω - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b (Y₀ ω)) = X'' ω + zmodDef_370 b q (-(π * core_arithmetic_iff_lem_206 b (Y₀ ω)))
      rw [← ideal_iff_lem_4, ← ideal_iff_lem_4, map_neg, sub_eq_add_neg]
    rw [hX, heq]
    simp [CoreArithmeticNs1298.idealDef_164, sub_eq_add_neg]
  have hF : card_abs_prod_le_lem (fun ω => ¬ (CoreArithmeticNs1298.IsIdealPropPred28 b π 𝔫 Ω CoreArithmeticNs3878 t (X'' ω) (CoreArithmeticNs1298.IsLogNeZeroPred b π 𝔫 Ω (X'' ω) (Y₀ ω)) ∧
      J (X'' ω) (H (X'' ω) (Y₀ ω)) = CoreArithmeticNs1298.IsLogNeZeroPred b π 𝔫 Ω (X'' ω) (Y₀ ω) ∧
      I (X'' ω) (CoreArithmeticNs1298.IsLogNeZeroPred b π 𝔫 Ω (X'' ω) (Y₀ ω)) = H (X'' ω) (Y₀ ω))) ≤
      2 * c ^ 4 * R * (Ω + t + 1) / CoreArithmeticNs3878 +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫)) := by
    let P : convexMeasureDef_696 D q × convexMeasureDef_696 D CoreArithmeticNs3878 → Prop := fun p =>
      ¬ (CoreArithmeticNs1298.IsIdealPropPred28 b π 𝔫 Ω CoreArithmeticNs3878 t p.1 (CoreArithmeticNs1298.IsLogNeZeroPred b π 𝔫 Ω p.1 p.2) ∧
        J p.1 (H p.1 p.2) = CoreArithmeticNs1298.IsLogNeZeroPred b π 𝔫 Ω p.1 p.2 ∧
        I p.1 (CoreArithmeticNs1298.IsLogNeZeroPred b π 𝔫 Ω p.1 p.2) = H p.1 p.2)
    have hpr := CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hU P
    refine (le_of_eq hpr).trans ?_
    unfold ComplexAnalyticNs196.card_abs_prod_le_lem
    have hp1 := Fintype.card_pos (α := convexMeasureDef_696 D q)
    have hp2 := Fintype.card_pos (α := convexMeasureDef_696 D CoreArithmeticNs3878)
    rw [Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq (b := ∑ x : convexMeasureDef_696 D q, (((Finset.univ.filter fun y => P (x, y)).card : ℕ) : ℝ)) ?_) ?_
    · rw [← Nat.cast_sum]
      congr 1
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
      all_goals exact Finset.sum_congr rfl fun y _ => by congr
    calc ∑ x : convexMeasureDef_696 D q, (((Finset.univ.filter fun y => P (x, y)).card : ℕ) : ℝ)
        ≤ ∑ _x : convexMeasureDef_696 D q, (2 * c ^ 4 * R * (Ω + t + 1) / CoreArithmeticNs3878 +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫))) * Fintype.card (convexMeasureDef_696 D CoreArithmeticNs3878) :=
          Finset.sum_le_sum fun x _ => h_step_hyp_39952 x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_le_hyp_1950 : (0 : ℝ) < Ideal.absNorm 𝔫 := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => h_step_hyp_36930 (Ideal.absNorm_eq_zero_iff.1 h))
  have h_le_hyp_2188 : card_abs_prod_le_lem _ ≤ τ₀ := (ConvexMeasureNs540.convex_measure_ne_lem_36 _ _).trans ((add_le_add hW hF).trans (by
    rw [← add_assoc]
    exact CoreArithmeticNs1298.norm_le_of_poly_log_height_lem hc1 hdc hR1 h_le_hyp_9978 h_le_hyp_1950 ht ht' h_card_eq_hyp_62 polynomial_rings_eq_lem_1442 h_ne_zero_hyp_1646))
  let f : convexMeasureDef_696 D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × convexMeasureDef_696 D CoreArithmeticNs3878 := fun p =>
    (CoreArithmeticNs1298.idealIdealDef_68 (J p.1 p.2),
      zmodDef_370 b CoreArithmeticNs3878 (CoreArithmeticNs1298.IsCoreArithmeticExistsPred214 π (core_arithmetic_iff_lem_206 b p.1 - CoreArithmeticNs1298.IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (CoreArithmeticNs1298.idealIdealDef_68 (J p.1 p.2)))))
  let g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × convexMeasureDef_696 D CoreArithmeticNs3878 → convexMeasureDef_696 D q × ℕ := fun p =>
    (zmodDef_370 b q (CoreArithmeticNs1298.IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω p.1 + π * core_arithmetic_iff_lem_206 b p.2),
      I (zmodDef_370 b q (CoreArithmeticNs1298.IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω p.1 + π * core_arithmetic_iff_lem_206 b p.2)) (CoreArithmeticNs1298.idealIdealDef_56 p.1))
  refine ⟨C, Y', ?_, ?_, ?_, ?_, ?_, f, g, le_trans (ConvexMeasureNs540.convex_measure_le_lem_3416 ?_) h_le_hyp_2188,
    le_trans (ConvexMeasureNs540.convex_measure_le_lem_3416 ?_) h_le_hyp_2188⟩
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show H (X'' ω) (Y₀ ω) = H (X'' ω') (Y₀ ω')
    rw [h1, h2]
  · have polynomial_rings_le_lem_644 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X'' fun ω => E (X'' ω) (Y₀ ω)) := hU.comp (convex_measure_eq_lem_4216 Φ)
    refine (convex_measure_iff_lem_102.1 polynomial_rings_le_lem_644).2.2.symm.mono ?_ (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 X'')
    intro ω ω' h
    have h' : E (X'' ω) (Y₀ ω) = E (X'' ω') (Y₀ ω') := h
    show H (X'' ω) (Y₀ ω) = H (X'' ω') (Y₀ ω')
    rw [hE, hE, h']
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show Y₀ ω + zmodDef_370 b CoreArithmeticNs3878 (CoreArithmeticNs1298.idealDef_292 b 𝔫 rep Ω π (X ω)) =
      Y₀ ω' + zmodDef_370 b CoreArithmeticNs3878 (CoreArithmeticNs1298.idealDef_292 b 𝔫 rep Ω π (X ω'))
    rw [h1, h2]
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h2' : Y₀ ω + zmodDef_370 b CoreArithmeticNs3878 (CoreArithmeticNs1298.idealDef_292 b 𝔫 rep Ω π (X ω)) =
        Y₀ ω' + zmodDef_370 b CoreArithmeticNs3878 (CoreArithmeticNs1298.idealDef_292 b 𝔫 rep Ω π (X ω')) := h2
    rw [h1] at h2'
    exact add_right_cancel h2'
  · exact (hU.comp (convex_measure_eq_lem_4216 e1)).comp (convex_measure_eq_lem_4216 matrix_linear_eq_lem_9940)
  · intro ω coeff_ne_zero_of_val_lem
    by_contra hc
    push_neg at hc
    obtain ⟨hw, hgd, matrix_eq_zero_lem_168, hI⟩ := hc
    obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := CoreArithmeticNs1298.core_arithmetic_eq_of_ideal_lem_2 b hπ h_ideal_le_hyp_16 hrep h_step_hyp_21500 h_step_hyp_61992 (X'' ω) (Y₀ ω) hw
    apply coeff_ne_zero_of_val_lem
    show (CoreArithmeticNs1298.idealIdealDef_68 (J (X'' ω) (H (X'' ω) (Y₀ ω))),
      zmodDef_370 b CoreArithmeticNs3878 (CoreArithmeticNs1298.IsCoreArithmeticExistsPred214 π (core_arithmetic_iff_lem_206 b (X'' ω) -
        CoreArithmeticNs1298.IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (CoreArithmeticNs1298.idealIdealDef_68 (J (X'' ω) (H (X'' ω) (Y₀ ω))))))) =
      (idealDef_266 b 𝔫 Ω (X ω), Y' ω)
    rw [matrix_eq_zero_lem_168]
    exact Prod.ext log_sum_prod_exists_lem abelian_heights_eq_lem_2914.symm
  · intro ω coeff_ne_zero_of_val_lem
    by_contra hc
    push_neg at hc
    obtain ⟨hw, hgd, matrix_eq_zero_lem_168, hI⟩ := hc
    obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := CoreArithmeticNs1298.core_arithmetic_eq_of_ideal_lem_2 b hπ h_ideal_le_hyp_16 hrep h_step_hyp_21500 h_step_hyp_61992 (X'' ω) (Y₀ ω) hw
    apply coeff_ne_zero_of_val_lem
    have hY' : Y' ω = zmodDef_370 b CoreArithmeticNs3878 (CoreArithmeticNs1298.IsCoreArithmeticExistsPred214 π (core_arithmetic_iff_lem_206 b (X'' ω) -
        CoreArithmeticNs1298.IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (CoreArithmeticNs1298.idealIdealDef_68 (CoreArithmeticNs1298.IsLogNeZeroPred b π 𝔫 Ω (X'' ω) (Y₀ ω))))) := abelian_heights_eq_lem_2914
    have hr : idealDef_266 b 𝔫 Ω (X ω) = CoreArithmeticNs1298.idealIdealDef_68 (CoreArithmeticNs1298.IsLogNeZeroPred b π 𝔫 Ω (X'' ω) (Y₀ ω)) := log_sum_prod_exists_lem.symm
    have hx : zmodDef_370 b q (CoreArithmeticNs1298.IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (idealDef_266 b 𝔫 Ω (X ω)) + π * core_arithmetic_iff_lem_206 b (Y' ω)) = X'' ω := by
      rw [hY', hr]
      exact val_fld_1812 hgd
    have hl : CoreArithmeticNs1298.idealIdealDef_56 (idealDef_266 b 𝔫 Ω (X ω)) = CoreArithmeticNs1298.IsLogNeZeroPred b π 𝔫 Ω (X'' ω) (Y₀ ω) := m1
    show (zmodDef_370 b q (CoreArithmeticNs1298.IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (idealDef_266 b 𝔫 Ω (X ω)) + π * core_arithmetic_iff_lem_206 b (Y' ω)),
      I (zmodDef_370 b q (CoreArithmeticNs1298.IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (idealDef_266 b 𝔫 Ω (X ω)) + π * core_arithmetic_iff_lem_206 b (Y' ω)))
        (CoreArithmeticNs1298.idealIdealDef_56 (idealDef_266 b 𝔫 Ω (X ω)))) = (X'' ω, C ω)
    rw [hx, hl]
    exact Prod.ext rfl hI

end AnalyticZeroFree.Field
