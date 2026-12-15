module

public import Proofs.CoreArithmetic.CoreArithmeticNs1348CoreArithmeticEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart8

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs1348
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {K : Type} [Field K] (W : ConvexMeasureNs210 K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem matrix_linear_eq_of_matrix_abs_lem {Γ : Type} (Z : towerBound → Γ) : convexMeasureDef_462 W l Z = l • IsMvpolyPolyIdealEqZeroPred12 W Z := rfl

omit [Field K] in
theorem core_arithmetic_eq_of_surj_lem_8 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E)
    (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b) (combinatorics_graph_eq_lem_462 : Function.Surjective f) : MatrixLinearNs1134 fun ω => f (E ω) :=
  h.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.mk' f add) combinatorics_graph_eq_lem_462)

section ConvexMeasureNs564
variable {U V : towerBound → ZMod q}

theorem log_card_zmod_eq_lem (h : MatrixLinearNs1134 U) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_462 W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [convex_measure_eq_lem_7586 W l h.1, h.H, ZMod.card]

omit [Field K] in
theorem convex_measure_eq_lem_792 (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U V)) : MatrixLinearNs1134 (U + V) :=
  core_arithmetic_eq_of_surj_lem_8 h (fun a => a.1 + a.2) (fun _ _ => add_add_add_comm _ _ _ _) fun c => ⟨(c, 0), add_zero c⟩

theorem core_arithmetic_eq_lem_4076 (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U V)) : convexMeasureDef_462 W l U ⊞₂ convexMeasureDef_462 W l V = convexMeasureDef_462 W l (mvpoly_poly_eq_lem_28 U V) := by
  rw [matrix_linear_eq_of_matrix_abs_lem, matrix_linear_eq_of_matrix_abs_lem, matrix_linear_eq_of_matrix_abs_lem, (convex_measure_eq_zero_lem_1022 (convex_measure_iff_lem_102.1 h).2.2).1, convex_measure_eq_lem_5054]

theorem core_arithmetic_eq_lem_8650 (ho : Odd q) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U V)) :
    convexMeasureDef_462 W l (U - V) ⊞₂ convexMeasureDef_462 W l (U + V) = convexMeasureDef_462 W l U ⊞₂ convexMeasureDef_462 W l V := by
  have two : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 ho)
  let f : ZMod q × ZMod q → ZMod q × ZMod q := fun a => (a.1 - a.2, a.1 + a.2)
  have inj : Function.Injective f := fun a b e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    exact Prod.ext (two.mul_left_cancel (by linear_combination h₁ + h₂))
      (two.mul_left_cancel (by linear_combination h₂ - h₁))
  have deriv_norm_eventually_lem : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (U - V) (U + V)) := core_arithmetic_eq_of_surj_lem_8 h f
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) (Finite.surjective_of_injective inj)
  rw [core_arithmetic_eq_lem_4076 W l deriv_norm_eventually_lem, core_arithmetic_eq_lem_4076 W l h, matrix_linear_eq_of_matrix_abs_lem, matrix_linear_eq_of_matrix_abs_lem]
  exact congrArg _ (convex_measure_eq_lem_5488 (fun _ _ e => congrArg f e) fun _ _ e => inj e)

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem core_arithmetic_eq_of_zmod_lem_96 {U' V' : towerBound → ZMod q} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U V)) (h' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U' V')) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 p (convexMeasureDef_462 W l U') (convexMeasureDef_462 W l (U' + V')) (convexMeasureDef_462 W l V')) =
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 p (convexMeasureDef_462 W l U) (convexMeasureDef_462 W l (U + V)) (convexMeasureDef_462 W l V)) := by
  obtain ⟨g, hg⟩ := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
  obtain rfl : convex_measure_eq_lem_1760 g U = U' := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : convex_measure_eq_lem_1760 g V = V' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨hU, hV, -⟩ := convex_measure_iff_lem_102.1 h
  rw [← convex_measure_le_lem_3772 W g l hU.1, ← convex_measure_le_lem_3772 W g l hV.1, show convex_measure_eq_lem_1760 g U + convex_measure_eq_lem_1760 g V = convex_measure_eq_lem_1760 g (U + V) from rfl,
    ← convex_measure_le_lem_3772 W g l (convex_measure_eq_lem_792 h).1, ← core_arithmetic_eq_zero_lem_752, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, ← _root_.dist_smul g (det_eq_lem_342 p _ _ _), convex_measure_eq_zero_lem_972]
end ConvexMeasureNs564

section WittSubspaceNs1054
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem core_arithmetic_eq_lem_13042 (a : ℕ) : IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_50 q a) = W.F (ConvexMeasureNs406.F (coreArithmeticDef_826 {val_iff_lem_8 q a})) :=
  congrArg (fun Y => W.F (ConvexMeasureNs406.F Y)) (convex_measure_lt_lem_230 hq a)

theorem core_arithmetic_ne_lem_20 (a : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (convexMeasureDef_462 W l (artinGaloisDef_50 q a)) (l • convexMeasureDef_424 W {val_iff_lem_8 q a}) := by
  rw [matrix_linear_eq_of_matrix_abs_lem, core_arithmetic_eq_lem_13042 hq]
  exact (W.convex_measure_eq_lem_4324 _).smul l

theorem core_arithmetic_prop_lem_788 {a b : ℕ} (h : a ≠ b) :
    FilteredRingGrading.WittSubspacePointsNs4 (convexMeasureDef_462 W l (artinGaloisDef_50 q a)) (l • convexMeasureDef_424 W {val_iff_lem_8 q a}) (convexMeasureDef_462 W l (artinGaloisDef_50 q b)) := by
  have hd : Disjoint ({val_iff_lem_8 q a} : Finset CombinatoricsGraphNs16) {val_iff_lem_8 q b} :=
    Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)
  have polynomial_rings_prop_lem_2038 := W.convex_measure_prop_of_disjoint_lem ConvexMeasureNs406.combinatorics_graph_prop_lem_654 (ConvexMeasureNs406.convex_measure_eq_lem_6660 (Y := coreArithmeticDef_826 {val_iff_lem_8 q b}) le_rfl) hd
  rw [ConvexMeasureNs406.add_comm', ConvexMeasureNs406.convex_measure_eq_lem_310] at polynomial_rings_prop_lem_2038
  rw [matrix_linear_eq_of_matrix_abs_lem, matrix_linear_eq_of_matrix_abs_lem, core_arithmetic_eq_lem_13042 hq, core_arithmetic_eq_lem_13042 hq]
  exact (W.convex_measure_eq_lem_4324 _).convex_measure_eq_lem_2440 ((W.convex_measure_eq_lem_4324 _).convex_measure_eq_lem_3316 polynomial_rings_prop_lem_2038 l) l
end WittSubspaceNs1054

def sum_eq_lem_32 (X Y Z : towerBound → ZMod q) : Fin 4 → Fin 4 → towerBound → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z], ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem log_zmod_le_lem_8 (X Y Z : towerBound → ZMod q) (i j : Fin 4) : sum_eq_lem_32 X Y Z i j = sum_eq_lem_32 X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl

variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem log_le_of_zmod_lem_14 (hq : 2 ≤ q) (ho : Odd q) {U V : towerBound → ZMod q} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U V)) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 2 (convexMeasureDef_462 W l U) (convexMeasureDef_462 W l (U + V)) (convexMeasureDef_462 W l V)) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have deriv_norm_eventually_lem : MatrixLinearNs1134 fun ω (α : Fin 3) => artinGaloisDef_50 q α ω := convex_measure_eq_lem_5760 hq Fin.valEmbedding
  set X := artinGaloisDef_50 q 0
  set Y := artinGaloisDef_50 q 1
  set Z := artinGaloisDef_50 q 2
  have p₀ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X - Z) (Y - X)) := core_arithmetic_eq_of_surj_lem_8 deriv_norm_eventually_lem (fun w => (w 0 - w 2, w 1 - w 0))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)) fun c => ⟨![0, c.2, -c.1], by simp⟩
  have p₁ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X - Z) (Y + Z)) := core_arithmetic_eq_of_surj_lem_8 deriv_norm_eventually_lem (fun w => (w 0 - w 2, w 1 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.1, c.2, 0], by simp⟩
  have p₂ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (Y - Z) (X + Z)) := core_arithmetic_eq_of_surj_lem_8 deriv_norm_eventually_lem (fun w => (w 1 - w 2, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.2, c.1, 0], by simp⟩
  have p₃ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (Y - X) (X + Z)) := core_arithmetic_eq_of_surj_lem_8 deriv_norm_eventually_lem (fun w => (w 1 - w 0, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![0, c.1, c.2], by simp⟩
  have h_step_hyp_47392 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Z) := core_arithmetic_eq_of_surj_lem_8 deriv_norm_eventually_lem (fun w => (w 0, w 2)) (fun _ _ => rfl) fun c => ⟨![c.1, 0, c.2], rfl⟩
  have h_step_hyp_33452 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y Z) := core_arithmetic_eq_of_surj_lem_8 deriv_norm_eventually_lem (fun w => (w 1, w 2)) (fun _ _ => rfl) fun c => ⟨![0, c.1, c.2], rfl⟩
  have h_step_hyp_8298 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y X) := core_arithmetic_eq_of_surj_lem_8 deriv_norm_eventually_lem (fun w => (w 1, w 0)) (fun _ _ => rfl) fun c => ⟨![c.2, c.1, 0], rfl⟩
  have t₀ := core_arithmetic_eq_of_zmod_lem_96 W l 2 h p₀
  have t₁ := core_arithmetic_eq_of_zmod_lem_96 W l 2 h p₁
  have t₂ := core_arithmetic_eq_of_zmod_lem_96 W l 2 h p₂
  have t₃ := core_arithmetic_eq_of_zmod_lem_96 W l 2 h p₃
  rw [show X - Z + (Y - X) = Y - Z by ring] at t₀
  rw [show X - Z + (Y + Z) = Y + X by ring] at t₁
  rw [show Y - Z + (X + Z) = Y + X by ring] at t₂
  rw [show Y - X + (X + Z) = Y + Z by ring] at t₃
  have fst : ∀ {A B : towerBound → ZMod q}, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B) → CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_462 W l A) ^ 2 = l ^ 2 * Real.log q :=
    fun h => log_card_zmod_eq_lem W l (convex_measure_iff_lem_102.1 h).1
  have snd : ∀ {A B : towerBound → ZMod q}, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B) → CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_462 W l B) ^ 2 = l ^ 2 * Real.log q :=
    fun h => log_card_zmod_eq_lem W l (convex_measure_iff_lem_102.1 h).2.1
  have matrix_linear_eq_zero_lem_1342 : ∀ {A B : towerBound → ZMod q}, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B) → CoreArithmeticNs3666.tensorLiouvilleDef_126 (convexMeasureDef_462 W l A) (convexMeasureDef_462 W l B) = 0 := fun h => by
    rw [matrix_linear_eq_of_matrix_abs_lem, matrix_linear_eq_of_matrix_abs_lem, convex_measure_le_lem_1476, (convex_measure_eq_zero_lem_1022 (convex_measure_iff_lem_102.1 h).2.2).2, mul_zero]
  have h₀ := core_arithmetic_eq_lem_17900 2 (core_arithmetic_ne_lem_20 (W := W) l hq 0) (core_arithmetic_ne_lem_20 l hq 1) (core_arithmetic_ne_lem_20 l hq 2)
    (core_arithmetic_prop_lem_788 l hq (by decide)) (core_arithmetic_prop_lem_788 l hq (by decide)) (core_arithmetic_prop_lem_788 l hq (by decide))
    ((CoreArithmeticNs3666.convex_measure_eq_lem_500 _ _).trans (matrix_linear_eq_zero_lem_1342 h_step_hyp_8298)) ((CoreArithmeticNs3666.convex_measure_eq_lem_500 _ _).trans (matrix_linear_eq_zero_lem_1342 h_step_hyp_47392))
    ((CoreArithmeticNs3666.convex_measure_eq_lem_500 _ _).trans (matrix_linear_eq_zero_lem_1342 h_step_hyp_33452))
  have count := convex_measure_prop_lem_1516 W.mass (fun i j => convexMeasureDef_462 W l (sum_eq_lem_32 X Y Z i j)) fun i j => by rw [log_zmod_le_lem_8]
  simp only [sum_eq_lem_32, Matrix.cons_val] at count
  rw [t₀, t₁, t₂, t₃, core_arithmetic_eq_lem_8650 W l ho h_step_hyp_47392, core_arithmetic_eq_lem_8650 W l ho h_step_hyp_33452, core_arithmetic_eq_lem_8650 W l ho h_step_hyp_8298,
    convex_measure_eq_lem_5090 (convexMeasureDef_462 W l Y) (convexMeasureDef_462 W l X), h₀, convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_le_lem_3988, matrix_linear_eq_zero_lem_1342 h_step_hyp_47392, matrix_linear_eq_zero_lem_1342 h_step_hyp_33452,
    CoreArithmeticNs3666.convex_measure_eq_lem_500, matrix_linear_eq_zero_lem_1342 h_step_hyp_8298, fst h_step_hyp_47392, fst h_step_hyp_33452, snd h_step_hyp_47392, fst p₀, fst p₂, fst p₃, snd p₁, snd p₂,
    log_card_zmod_eq_lem W l (convex_measure_eq_lem_792 h_step_hyp_8298)] at count
  linarith

end PlacedTensorLiouville.Heights.CoreArithmeticNs1348
