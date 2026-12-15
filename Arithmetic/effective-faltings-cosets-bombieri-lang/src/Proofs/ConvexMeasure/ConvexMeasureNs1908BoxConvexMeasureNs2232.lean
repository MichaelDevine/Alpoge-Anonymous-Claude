module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
open CoreArithmeticNs3666 ConvexMeasureNs506

structure ConvexMeasureNs2232 (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  core_arithmetic_eq_lem_9458 : 2 ≤ q'
  submoduleDef_50 : ∀ X : towerBound → ZMod q, MatrixLinearNs1134 X → ∃ E : towerBound → ZMod m, MatrixLinearNs1134 E ∧ card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 X) ω) ≤ 2 * s.J⁻¹ ^ 5
  matrix_linear_exists_of_submodule_lem : ∀ Y : towerBound → ZMod q', MatrixLinearNs1134 Y → ∃ E : towerBound → ZMod m, MatrixLinearNs1134 E ∧ card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

theorem zmod_eq_lem_934 {q : ℕ} (X : towerBound → ZMod q) : IsConvexMeasureEqPred184 (core_arithmetic_iff_lem_206 X) X := by tac_step_22

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
abbrev zmodDef_102 (v : ℕ) : towerBound → ZMod q := convex_measure_eq_lem_1760 (B.g v) B.X
omit [NeZero q] [NeZero q'] in
theorem convex_measure_eq_lem_5402 {Δ : Type} {Z : towerBound → Δ} (hX : IsConvexMeasureEqPred184 B.X Z) (hY : IsConvexMeasureEqPred184 B.Y Z) (v : ℕ) : IsConvexMeasureEqPred184 (zmodDef_102 B v) Z :=
  fun ω ω' e => by simp only [zmodDef_102, B.mvpolyPolyDef_502, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, hX ω ω' e, hY ω ω' e]
omit [NeZero q] [NeZero q'] in
theorem convex_measure_eq_lem_3412 (v : ℕ) : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 B.X B.Y) (mvpoly_poly_eq_lem_28 B.Y (zmodDef_102 B v)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  simp only [zmodDef_102, B.mvpolyPolyDef_502, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, e₁, add_left_inj] at e₂
  exact Prod.ext e₂ e₁
omit [NeZero q] [NeZero q'] in
theorem convex_measure_prop_lem_300 {X : Type} [MulAction convexMeasureDef_312 X] {z : X} (hz : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z) (v : ℕ) :
    ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) (B.g v • z) := (hz.smul (B.g v)).mono
  (core_arithmetic_eq_lem_21136 (convex_measure_eq_lem_5402 B (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _) v) 
    (convex_measure_eq_lem_1398 (fun ω ω' e => (congrFun (B.mvpolyPolyDef_312 v) ω).trans (e.trans (congrFun (B.mvpolyPolyDef_312 v) ω').symm)) (inj_eq_lem_156 _ _)))
omit [NeZero q] [NeZero q'] in
theorem convex_measure_eq_of_zmod_lem_136 {g : convexMeasureDef_312} {X₀ : towerBound → ZMod q} (hX : convex_measure_eq_lem_1760 g B.X = fun ω => B.X ω + X₀ ω) (hY : convex_measure_eq_lem_1760 g B.Y = B.Y)
    (v : ℕ) : convex_measure_eq_lem_1760 g (zmodDef_102 B v) = fun ω => zmodDef_102 B v ω + X₀ ω := funext fun ω => by
  have e₁ : B.X (g.1.symm ω) = B.X ω + X₀ ω := congrFun hX ω
  have e₂ : B.Y (g.1.symm ω) = B.Y ω := congrFun hY ω
  rw [zmodDef_102, B.mvpolyPolyDef_502]
  simp only [convex_measure_eq_lem_1760, Function.comp_apply, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, e₁, e₂]
  ring

variable (h : ConvexMeasureNs2232 s m q q')
include h
theorem ConvexMeasureNs2232.convex_measure_eq_lem_2300 (v : ℕ) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodDef_102 B v) B.Y) := by
  have := (B.deriv_norm_eventually_lem h.two h.core_arithmetic_eq_lem_9458).convex_measure_eq_lem_1760 (B.g v)
  rwa [show convex_measure_eq_lem_1760 (B.g v) (mvpoly_poly_eq_lem_28 B.X B.Y) = mvpoly_poly_eq_lem_28 (zmodDef_102 B v) (convex_measure_eq_lem_1760 (B.g v) B.Y) from rfl, B.mvpolyPolyDef_312] at this
theorem ConvexMeasureNs2232.convex_measure_ne_lem_22 : 0 ≤ s.J⁻¹ ^ 5 := le_trans (by positivity) h.wrap
theorem ConvexMeasureNs2232.convex_measure_ne_lem_50 {v : ℕ} (core_arithmetic_eq_lem_15176 : v ≤ 6) :
    card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (zmodDef_102 B v) ω ≠ core_arithmetic_iff_lem_206 B.X ω + v * core_arithmetic_iff_lem_206 B.Y ω) ≤ s.J⁻¹ ^ 5 := by
  obtain ⟨h_step_hyp_17554, -, i⟩ := convex_measure_iff_lem_102.1 (B.deriv_norm_eventually_lem h.two h.core_arithmetic_eq_lem_9458)
  rw [zmodDef_102, B.mvpolyPolyDef_502]
  refine (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_ne_lem_50 h_step_hyp_17554 (convex_measure_eq_lem_5114 i (by tac_step_22)) (m := 6 * q') fun ω => ?_).trans h.wrap
  rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
  exact mul_le_mul (by exact_mod_cast core_arithmetic_eq_lem_15176) (abs_zmod_le_lem_14 _ ω) (abs_nonneg _) (by norm_num)
theorem ConvexMeasureNs2232.convex_measure_ne_of_zmod_lem_22 {E₁ E₂ : towerBound → ZMod m} {a b : ℝ} (h₁ : card_abs_prod_le_lem (fun ω => E₁ ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 B.X) ω) ≤ a)
    (h₂ : card_abs_prod_le_lem (fun ω => E₂ ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 B.Y) ω) ≤ b) {v : ℕ} (core_arithmetic_eq_lem_15176 : v ≤ 6) :
    card_abs_prod_le_lem (fun ω => mvpolyPolyDef_42 E₁ E₂ v ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (zmodDef_102 B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  convex_measure_le_lem_1206 (convex_measure_ne_lem_36 h₁ h₂) (h.convex_measure_ne_lem_50 B core_arithmetic_eq_lem_15176) fun ω e e' => by
    simp only [not_or, not_not, matrixLinearDef_666] at e e' ⊢
    simp [mvpolyPolyDef_42, e.1, e.2, e']
theorem ConvexMeasureNs2232.convex_measure_ne_of_zmod_lem_2 {E E₂ : towerBound → ZMod m} {a b : ℝ} (h₁ : card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (zmodDef_102 B 6)) ω) ≤ a)
    (h₂ : card_abs_prod_le_lem (fun ω => E₂ ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 B.Y) ω) ≤ b) :
    card_abs_prod_le_lem (fun ω => mvpolyPolyDef_42 E E₂ (-6) ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  convex_measure_le_lem_1206 (convex_measure_ne_lem_36 h₁ h₂) (h.convex_measure_ne_lem_50 B le_rfl) fun ω e e' => by
    simp only [not_or, not_not, matrixLinearDef_666] at e e' ⊢
    simp [mvpolyPolyDef_42, e.1, e.2, e']
theorem ConvexMeasureNs2232.convex_measure_eq_of_zmod_lem_154 {E : towerBound → ZMod m} {v : ℕ} (hE : ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 (zmodDef_102 B v))) : ConvexMeasureNs1482 s (convex_measure_eq_lem_1760 (B.g v)⁻¹ E) (core_arithmetic_iff_lem_206 B.X) := by
  have := hE.convex_measure_eq_lem_1760 ((convex_measure_iff_lem_102.1 (h.convex_measure_eq_lem_2300 B v)).1.1.convex_measure_eq_lem_7476 (zmod_eq_lem_934 _)) (B.g v)⁻¹
  rwa [show convex_measure_eq_lem_1760 (B.g v)⁻¹ (core_arithmetic_iff_lem_206 (zmodDef_102 B v)) = core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 (B.g v)⁻¹ (zmodDef_102 B v)) from rfl, convex_measure_exists_lem_26] at this
theorem ConvexMeasureNs2232.zmod_eq_lem_1110 : Loc (core_arithmetic_iff_lem_206 B.Y) := (B.deriv_norm_eventually_lem h.two h.core_arithmetic_eq_lem_9458).1.convex_measure_eq_lem_7476 (by tac_step_22)
theorem ConvexMeasureNs2232.convex_measure_eq_of_zmod_lem_502 {E : towerBound → ZMod m} (hE : ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y)) (v : ℕ) : ConvexMeasureNs1482 s (convex_measure_eq_lem_1760 (B.g v)⁻¹ E) (core_arithmetic_iff_lem_206 B.Y) := by
  have := hE.convex_measure_eq_lem_1760 (h.zmod_eq_lem_1110 B) (B.g v)⁻¹
  rwa [show convex_measure_eq_lem_1760 (B.g v)⁻¹ (core_arithmetic_iff_lem_206 B.Y) = core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 (B.g v)⁻¹ B.Y) from rfl,
    show convex_measure_eq_lem_1760 (B.g v)⁻¹ B.Y = B.Y from (congrArg _ (B.mvpolyPolyDef_312 v).symm).trans (convex_measure_exists_lem_26 _ _)] at this
end Box

theorem zmod_ne_lem_70 (v : Fin 3) : convexMeasureDef_106 v ≤ 6 := by revert v; decide
theorem convex_measure_ne_of_zmod_lem_6 {s : Sc} {m : ℕ} [NeZero m] {E E' : towerBound → ZMod m} {V : towerBound → ℤ} (h : ConvexMeasureNs1482 s E V) (h' : ConvexMeasureNs1482 s E' V) :
    card_abs_prod_le_lem (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 :=
  two_mul (s.J⁻¹ ^ 4) ▸ convex_measure_le_lem_1206 h.2 h'.2 fun _ e e' => not_not.2 ((not_not.1 e).trans (not_not.1 e').symm)
theorem convex_measure_prop_of_zmod_lem_8 {s : Sc} {m : ℕ} [NeZero m] {E : towerBound → ZMod m} {V : towerBound → ℤ} (h : ConvexMeasureNs1482 s E V) {Δ : Type}
    {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hV : IsConvexMeasureEqPred184 V Z) {g : convexMeasureDef_312} (hg : convex_measure_eq_lem_1760 g Z = Z) : ConvexMeasureNs1482 s (convex_measure_eq_lem_1760 g E) V :=
  convex_measure_eq_lem_7710 hg hV ▸ h.convex_measure_eq_lem_1760 (IsConvexMeasureExistsPred82.convex_measure_eq_lem_7476 hV) g

theorem convex_measure_eventually_lem_170 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ p : PolynomialRingsNs922 C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [convex_measure_eventually_lem_42 7] with s matrix_eq_zero_lem_168 p
  exact_mod_cast (matrix_eq_zero_lem_168.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem convex_measure_prop_lem_884 (n C₀ : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ p : PolynomialRingsNs922 C₀ s.J,
    ConvexMeasureSitesNs2 ((p.1 : ℕ) ^ n) s.lam s.IsConvexMeasureLePred (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [convex_measure_le_lem_2518, convex_measure_le_lem_1010 1, convex_measure_eventually_lem_10 (n * (C₀ + 1)), convex_measure_le_lem_3816 1 2, convex_measure_eventually_lem_46 80, convex_measure_eventually_lem_42 2] with
    s ⟨ht, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ coreArithmeticDef_620 hn hl h80 matrix_eq_zero_lem_168 p
  have h_lt_hyp_1466 : 0 < s.J := by linarith
  have h_ne_zero_hyp_608 : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have log_fld_4 : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  have artinGaloisDef_934 : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * s.t) := by gcongr
      _ ≤ s.t ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨h_ne_zero_hyp_608.le, by unfold Sc.IsConvexMeasureLePred; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, artinGaloisDef_934⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith [show Real.log s.J = s.t from rfl]))
      (inv_le_one_of_one_le₀ (by linarith [show Real.log s.J = s.t from rfl]))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := coreArithmeticDef_620 _ _ (by positivity) share (artinGaloisDef_934.trans (by linarith))
    rw [Sc.convexMeasureDef_126, pow_one, pow_one, ← le_div_iff₀' h_ne_zero_hyp_608] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem convex_measure_le_lem_858 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    ConvexMeasureNs2232 s ((p.1 : ℕ) ^ n) (s.matrix_linear_le_lem_4 n C₀ k') (s.matrix_linear_le_lem_4 n C₀ k) := by
  filter_upwards [zmod_le_lem_88 n (C₀ := C₀) (by omega), convex_measure_le_lem_2348 n (C₀ := C₀) (by omega), convex_measure_eventually_lem_42 18] with
    s submoduleDef_50 ⟨_, _, base⟩ matrix_eq_zero_lem_168 p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.ArtinGaloisStruct12 n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have core_arithmetic_le_lem_4752 : ∀ i, 1 ≤ i → s.ArtinGaloisStruct12 n C₀ ≤ s.matrix_linear_le_lem_4 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.convex_measure_le_lem_1610 _ _ _, s.convex_measure_le_lem_1610 _ _ _, fun X hX => (submoduleDef_50 _ X (core_arithmetic_le_lem_4752 k' (by omega)) hX).2 p,
    fun Y hY => (submoduleDef_50 _ Y (core_arithmetic_le_lem_4752 k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.matrix_linear_le_lem_4 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.matrix_linear_le_lem_4, Sc.matrix_linear_le_lem_4]
    push_cast
    have pow : (1 : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k * s.ArtinGaloisStruct12 n C₀ := by gcongr
      _ ≤ (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
