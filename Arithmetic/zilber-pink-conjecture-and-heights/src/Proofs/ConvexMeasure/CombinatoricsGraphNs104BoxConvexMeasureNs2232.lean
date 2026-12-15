module

public import Proofs.ConvexMeasure.ConvexMeasureNs1908ConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (convex_measure_eq_lem_7102 inj_eq_lem_156 convex_measure_eq_lem_6298 convex_measure_eq_lem_7358)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 (convex_measure_exists_lem_26)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (PolynomialRingsNs922 val_eq_lem_8 convex_measure_le_lem_3066 convex_measure_eventually_lem_42 convex_measure_le_lem_1010 convex_measure_le_lem_3816)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eventually_lem_46 convex_measure_eventually_lem_10 zmod_le_lem_88 convex_measure_ne_lem_50 matrixLinearDef_666)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Sc (t)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
open CoreArithmeticNs3666 ConvexMeasureNs506

structure ConvexMeasureNs2232 (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  core_arithmetic_eq_lem_9458 : 2 ≤ q'
  submoduleDef_50 : ∀ X : towerBound → ZMod q, MatrixLinearNs1134 X → ∃ E : towerBound → ZMod m, MatrixLinearNs1134 E ∧
    card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 X) ω) ≤ 2 * s.J⁻¹ ^ 5
  matrix_linear_exists_of_submodule_lem : ∀ Y : towerBound → ZMod q', MatrixLinearNs1134 Y → ∃ E : towerBound → ZMod m, MatrixLinearNs1134 E ∧
    card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

theorem zmod_eq_lem_934 {q : ℕ} (X : towerBound → ZMod q) : IsConvexMeasureEqPred184 (core_arithmetic_iff_lem_206 X) X :=
  fun _ _ e => congrArg (fun x : ZMod q => (x.val : ℤ)) e

theorem convex_measure_prop_of_zmod_lem_8 {s : Sc} {m : ℕ} [NeZero m] {E : towerBound → ZMod m} {V : towerBound → ℤ} (h : ConvexMeasureNs1482 s E V)
    {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hV : IsConvexMeasureEqPred184 V Z) {g : convexMeasureDef_312} (hg : convex_measure_eq_lem_1760 g Z = Z) :
    ConvexMeasureNs1482 s (convex_measure_eq_lem_1760 g E) V :=
  convex_measure_eq_lem_7710 hg hV ▸ h.convex_measure_eq_lem_1760 (IsConvexMeasureExistsPred82.convex_measure_eq_lem_7476 hV) g

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
abbrev zmodDef_102 (v : ℕ) : towerBound → ZMod q := convex_measure_eq_lem_1760 (B.g v) B.X
omit [NeZero q] [NeZero q'] in
theorem convex_measure_eq_lem_5402 {Δ : Type} {Z : towerBound → Δ} (hX : IsConvexMeasureEqPred184 B.X Z) (hY : IsConvexMeasureEqPred184 B.Y Z) (v : ℕ) :
    IsConvexMeasureEqPred184 (zmodDef_102 B v) Z := by
  rw [zmodDef_102, B.mvpolyPolyDef_502 v]
  exact fun ω ω' e => congrArg₂ (fun x (y : ZMod q') => x + ((v * y.val : ℤ) : ZMod q))
    (hX ω ω' e) (hY ω ω' e)

omit [NeZero q] [NeZero q'] in
theorem convex_measure_eq_lem_3412 (v : ℕ) : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 B.X B.Y) (mvpoly_poly_eq_lem_28 B.Y (zmodDef_102 B v)) := by
  intro ω ω' e
  have e₁ : artinGaloisDef_50 q' B.val_fld_2586 ω = artinGaloisDef_50 q' B.val_fld_2586 ω' := congrArg Prod.fst e
  have e₂ : zmodDef_102 B v ω = zmodDef_102 B v ω' := congrArg Prod.snd e
  rw [zmodDef_102, B.mvpolyPolyDef_502 v] at e₂
  simp only [mvpolyPolyDef_12, core_arithmetic_iff_lem_206, e₁] at e₂
  exact Prod.ext (add_right_cancel e₂) e₁

omit [NeZero q] [NeZero q'] in
theorem convex_measure_prop_lem_300 {X : Type} [MulAction convexMeasureDef_312 X] {z : X} (hz : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z) (v : ℕ) :
    ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) (B.g v • z) := by
  refine (hz.smul (B.g v)).mono fun ω ω' e => Prod.ext
    (convex_measure_eq_lem_5402 B (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _) (CombinatoricsGraphNs104.inj_eq_lem_156 _ _) v ω ω' e) ?_
  have hY := congrFun (B.mvpolyPolyDef_312 v)
  exact (hY ω).trans ((congrArg Prod.snd e).trans (hY ω').symm)

omit [NeZero q] [NeZero q'] in
theorem convex_measure_eq_of_zmod_lem_136 {g : convexMeasureDef_312} {X₀ : towerBound → ZMod q} (hX : convex_measure_eq_lem_1760 g B.X = fun ω => B.X ω + X₀ ω)
    (hY : convex_measure_eq_lem_1760 g B.Y = B.Y) (v : ℕ) : convex_measure_eq_lem_1760 g (zmodDef_102 B v) = fun ω => zmodDef_102 B v ω + X₀ ω := by
  funext ω
  have e := congrFun (B.mvpolyPolyDef_502 v)
  have hY' : artinGaloisDef_50 q' B.val_fld_2586 (g.1.symm ω) = artinGaloisDef_50 q' B.val_fld_2586 ω := congrFun hY ω
  have hX' : artinGaloisDef_50 q B.val_fld_4726 (g.1.symm ω) = artinGaloisDef_50 q B.val_fld_4726 ω + X₀ ω := congrFun hX ω
  change convex_measure_eq_lem_1760 (B.g v) (artinGaloisDef_50 q B.val_fld_4726) (g.1.symm ω) = convex_measure_eq_lem_1760 (B.g v) (artinGaloisDef_50 q B.val_fld_4726) ω + X₀ ω
  rw [e, e]
  simp only [mvpolyPolyDef_12, core_arithmetic_iff_lem_206, hY', hX']
  ring

variable (h : ConvexMeasureNs2232 s m q q')
include h
theorem ConvexMeasureNs2232.convex_measure_eq_lem_2300 (v : ℕ) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodDef_102 B v) B.Y) := by
  have e : mvpoly_poly_eq_lem_28 (zmodDef_102 B v) B.Y = convex_measure_eq_lem_1760 (B.g v) (mvpoly_poly_eq_lem_28 B.X B.Y) :=
    funext fun ω => Prod.ext rfl (congrFun (B.mvpolyPolyDef_312 v) ω).symm
  exact e ▸ (B.deriv_norm_eventually_lem h.two h.core_arithmetic_eq_lem_9458).convex_measure_eq_lem_1760 (B.g v)

theorem ConvexMeasureNs2232.convex_measure_ne_lem_22 : 0 ≤ s.J⁻¹ ^ 5 := le_trans (by positivity) h.wrap

theorem ConvexMeasureNs2232.convex_measure_ne_lem_50 {v : ℕ} (core_arithmetic_eq_lem_15176 : v ≤ 6) :
    card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (zmodDef_102 B v) ω ≠ core_arithmetic_iff_lem_206 B.X ω + v * core_arithmetic_iff_lem_206 B.Y ω) ≤ s.J⁻¹ ^ 5 := by
  obtain ⟨hX, -, hi⟩ := convex_measure_iff_lem_102.1 (B.deriv_norm_eventually_lem h.two h.core_arithmetic_eq_lem_9458)
  have hb : ∀ ω, |((v * core_arithmetic_iff_lem_206 B.Y ω : ℤ) : ℝ)| ≤ 6 * q' := fun ω => by
    push_cast; rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast core_arithmetic_eq_lem_15176) (abs_zmod_le_lem_14 _ _) (abs_nonneg _) (by norm_num)
  rw [zmodDef_102, B.mvpolyPolyDef_502 v]
  exact (MatrixLinearNs370.convex_measure_ne_lem_50 hX (convex_measure_eq_lem_5114 hi fun _ _ e => by simp only [core_arithmetic_iff_lem_206, e]) hb).trans h.wrap

theorem ConvexMeasureNs2232.convex_measure_ne_of_zmod_lem_22 {E₁ E₂ : towerBound → ZMod m} {a b : ℝ} (h₁ : card_abs_prod_le_lem (fun ω => E₁ ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 B.X) ω) ≤ a)
    (h₂ : card_abs_prod_le_lem (fun ω => E₂ ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 B.Y) ω) ≤ b) {v : ℕ} (core_arithmetic_eq_lem_15176 : v ≤ 6) :
    card_abs_prod_le_lem (fun ω => mvpolyPolyDef_42 E₁ E₂ v ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (zmodDef_102 B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 := by
  refine convex_measure_le_lem_1206 (convex_measure_ne_lem_36 h₁ h₂) (h.convex_measure_ne_lem_50 B core_arithmetic_eq_lem_15176) fun ω n₁ n₂ => ?_
  push Not at n₁ n₂ ⊢
  simp only [mvpolyPolyDef_42, n₁.1, n₁.2, matrixLinearDef_666, n₂]; push_cast; ring

theorem ConvexMeasureNs2232.convex_measure_ne_of_zmod_lem_2 {E E₂ : towerBound → ZMod m} {a b : ℝ}
    (h₁ : card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (zmodDef_102 B 6)) ω) ≤ a)
    (h₂ : card_abs_prod_le_lem (fun ω => E₂ ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 B.Y) ω) ≤ b) :
    card_abs_prod_le_lem (fun ω => mvpolyPolyDef_42 E E₂ (-6) ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 := by
  refine convex_measure_le_lem_1206 (convex_measure_ne_lem_36 h₁ h₂) (h.convex_measure_ne_lem_50 B le_rfl) fun ω n₁ n₂ => ?_
  push Not at n₁ n₂ ⊢
  simp only [mvpolyPolyDef_42, n₁.1, n₁.2, matrixLinearDef_666, n₂]; push_cast; ring

theorem ConvexMeasureNs2232.convex_measure_eq_of_zmod_lem_154 {E : towerBound → ZMod m} {v : ℕ} (hE : ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 (zmodDef_102 B v))) :
    ConvexMeasureNs1482 s (convex_measure_eq_lem_1760 (B.g v)⁻¹ E) (core_arithmetic_iff_lem_206 B.X) := by
  have := hE.convex_measure_eq_lem_1760 ((CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (h.convex_measure_eq_lem_2300 B v)).1.comp fun x => (x.val : ℤ)) (B.g v)⁻¹
  rwa [show convex_measure_eq_lem_1760 (B.g v)⁻¹ (core_arithmetic_iff_lem_206 (zmodDef_102 B v)) = core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 (B.g v)⁻¹ (zmodDef_102 B v)) from rfl, convex_measure_exists_lem_26] at this

theorem ConvexMeasureNs2232.zmod_eq_lem_1110 : Loc (core_arithmetic_iff_lem_206 B.Y) :=
  (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (B.deriv_norm_eventually_lem h.two h.core_arithmetic_eq_lem_9458)).1.comp fun x => (x.val : ℤ)

theorem ConvexMeasureNs2232.convex_measure_eq_of_zmod_lem_502 {E : towerBound → ZMod m} (hE : ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y)) (v : ℕ) :
    ConvexMeasureNs1482 s (convex_measure_eq_lem_1760 (B.g v)⁻¹ E) (core_arithmetic_iff_lem_206 B.Y) :=
  convex_measure_prop_of_zmod_lem_8 hE (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (B.deriv_norm_eventually_lem h.two h.core_arithmetic_eq_lem_9458)).1 (zmod_eq_lem_934 _)
    ((congrArg (convex_measure_eq_lem_1760 (B.g v)⁻¹) (B.mvpolyPolyDef_312 v).symm).trans (convex_measure_exists_lem_26 _ _))

end Box

theorem zmod_ne_lem_70 (v : Fin 3) : convexMeasureDef_106 v ≤ 6 := by
  fin_cases v <;> simp [convexMeasureDef_106]

theorem convex_measure_ne_of_zmod_lem_6 {s : Sc} {m : ℕ} [NeZero m] {E E' : towerBound → ZMod m} {V : towerBound → ℤ} (h : ConvexMeasureNs1482 s E V)
    (h' : ConvexMeasureNs1482 s E' V) : card_abs_prod_le_lem (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 := by
  refine (convex_measure_le_lem_1206 h.2 h'.2 fun ω n₁ n₂ (n : E ω ≠ E' ω) => ?_).trans_eq (by ring)
  exact n ((not_not.1 n₁).trans (not_not.1 n₂).symm)

theorem convex_measure_eventually_lem_170 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ p : PolynomialRingsNs922 C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [convex_measure_eventually_lem_42 7] with s matrix_eq_zero_lem_168 p
  exact_mod_cast matrix_eq_zero_lem_168.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1)

private theorem convex_measure_le_lem_3636 {l S : ℝ} (hl : 5 ≤ l) (hS0 : 0 ≤ S) (h : l ^ 2 * S ≤ l⁻¹ ^ 2) :
    4 * S ≤ (20 * l)⁻¹ := by
  have h4 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ l ^ 2)
  rw [← mul_assoc, ← pow_add, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow] at h4
  rw [← one_div, le_div_iff₀ (by positivity)]
  have h_ne_zero_hyp_608 := mul_nonneg hS0 (by linarith : 0 ≤ l)
  have h_log_le_hyp_540 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 3) h_ne_zero_hyp_608
  norm_num at h_log_le_hyp_540 h4
  nlinarith

theorem convex_measure_prop_lem_884 (n C₀ : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ p : PolynomialRingsNs922 C₀ s.J,
    ConvexMeasureSitesNs2 ((p.1 : ℕ) ^ n) s.lam s.IsConvexMeasureLePred (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [convex_measure_le_lem_1010 2, convex_measure_eventually_lem_42 2, convex_measure_eventually_lem_46 5, convex_measure_eventually_lem_10 (n * (C₀ + 1) + 1), convex_measure_le_lem_3816 1 2,
    convex_measure_le_lem_3066 1 1] with s hF matrix_eq_zero_lem_168 hl ht hlt h_eq_hyp_502 p
  have hi : 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact matrix_eq_zero_lem_168
  have matrix_linear_eq_zero_lem_1390 : 0 ≤ s.J⁻¹ := by positivity
  have hτ : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by nlinarith [pow_nonneg matrix_linear_eq_zero_lem_1390 3]
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ n * (C₀ + 1) := by positivity
  have h1 : 1 ≤ Real.log s.J := by unfold Sc.t at ht; linarith
  have hN : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    have := Real.log_le_log (by exact_mod_cast p.1.2.pos)
      (p.2.2.trans (by rw [pow_succ']; gcongr) : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1))
    rw [Real.log_pow] at this
    rw [ZMod.card, Nat.cast_pow, Real.log_pow, sq]; unfold Sc.t at *
    push_cast at this ⊢
    nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨by linarith, sq_nonneg _,
    pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h1),
    ⟨by nlinarith [pow_le_of_le_one matrix_linear_eq_zero_lem_1390 (by linarith) (show 3 ≠ 0 by norm_num)], convex_measure_le_lem_3636 hl
    (Real.sqrt_nonneg _) (hF _ _ (by positivity) hτ (hN.trans (by linarith)))⟩,
    Real.sqrt_le_iff.2 ⟨by linarith, hN⟩⟩

theorem convex_measure_le_lem_858 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (k k' : ℕ),
    1 ≤ k → k < k' → ConvexMeasureNs2232 s ((p.1 : ℕ) ^ n) (s.matrix_linear_le_lem_4 n C₀ k') (s.matrix_linear_le_lem_4 n C₀ k) := by
  filter_upwards [zmod_le_lem_88 n (by omega : 1 ≤ C₀), convex_measure_eventually_lem_42 8] with s hs matrix_eq_zero_lem_168 p k k' hk hk'
  have h_lt_hyp_1466 : 0 < s.J := by linarith
  have hb : ∀ j, j ≠ 0 → s.ArtinGaloisStruct12 n C₀ ≤ s.matrix_linear_le_lem_4 n C₀ j := fun j hj =>
    (Nat.le_self_pow hj _).trans (Nat.le_add_right _ 2)
  have hB : s.J ^ 20 ≤ (s.ArtinGaloisStruct12 n C₀ : ℝ) :=
    (pow_le_pow_right₀ (by linarith) (by nlinarith)).trans (Nat.le_ceil _)
  have hB1 : (1 : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ := (one_le_pow₀ (by linarith)).trans hB
  have hq : (s.ArtinGaloisStruct12 n C₀ : ℝ) * (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k ≤ (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k' := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hB1 hk'
  have hc : 18 ≤ s.J⁻¹ ^ 5 * s.ArtinGaloisStruct12 n C₀ := by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) matrix_eq_zero_lem_168 15, pow_pos h_lt_hyp_1466 5]
  refine ⟨s.convex_measure_le_lem_1610 _ _ _, s.convex_measure_le_lem_1610 _ _ _, fun X hX => (hs _ X (hb k' (by omega)) hX).2 p,
    fun Y hY => (hs _ Y (hb k (by omega)) hY).2 p, ?_, ?_⟩
  · simp only [Sc.matrix_linear_le_lem_4]; push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ s.J⁻¹ ^ 5),
      mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k),
      one_le_pow₀ (n := k) hB1, (by positivity : 0 ≤ s.J⁻¹ ^ 5)]
  · have h_dvd_hyp_98 : 8 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h_lt_hyp_1466]; exact matrix_eq_zero_lem_168
    rw [pow_succ]; nlinarith [pow_nonneg (inv_nonneg.2 h_lt_hyp_1466.le) 4]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
