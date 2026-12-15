module

public import Proofs.CoreArithmetic.HeightsCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights
export _root_.PlacedTensorLiouville.Heights (convex_measure_prop_lem_1516)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights.CoreArithmeticNs1348
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.Heights
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville.MatrixLinearNs370
variable {K : Type} [Field K] (W : ConvexMeasureNs210 K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem matrix_linear_eq_of_matrix_abs_lem {Γ : Type} (Z : towerBound → Γ) : convexMeasureDef_462 W l Z = l • IsMvpolyPolyIdealEqZeroPred12 W Z := rfl
omit [Field K] in
theorem core_arithmetic_eq_of_surj_lem_8 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ]
    {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b)
    (combinatorics_graph_eq_lem_462 : Function.Surjective f) : MatrixLinearNs1134 fun ω => f (E ω) :=
  h.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.mk' f add) combinatorics_graph_eq_lem_462)
section ConvexMeasureNs564
variable {U V : towerBound → ZMod q}

theorem log_card_zmod_eq_lem (h : MatrixLinearNs1134 U) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_462 W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [convex_measure_eq_lem_7586 W l h.1, h.H, ZMod.card]
omit [Field K] in
theorem convex_measure_eq_lem_792 (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U V)) : MatrixLinearNs1134 (U + V) :=
  core_arithmetic_eq_of_surj_lem_8 h (fun x => x.1 + x.2) (fun a b => add_add_add_comm a.1 b.1 a.2 b.2)
    fun c => ⟨(c, 0), add_zero c⟩
theorem core_arithmetic_eq_lem_4076 (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U V)) : convexMeasureDef_462 W l U ⊞₂ convexMeasureDef_462 W l V = convexMeasureDef_462 W l (mvpoly_poly_eq_lem_28 U V) := by
  rw [matrix_linear_eq_of_matrix_abs_lem, matrix_linear_eq_of_matrix_abs_lem, matrix_linear_eq_of_matrix_abs_lem, (convex_measure_eq_zero_lem_1022 (convex_measure_iff_lem_102.1 h).2.2).1, convex_measure_eq_lem_5054]
theorem core_arithmetic_eq_lem_8650 (ho : Odd q) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U V)) :
    convexMeasureDef_462 W l (U - V) ⊞₂ convexMeasureDef_462 W l (U + V) = convexMeasureDef_462 W l U ⊞₂ convexMeasureDef_462 W l V := by
  have two : IsUnit (2 : ZMod q) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 q).2 ho.coprime_two_left
  have inj : Function.Injective fun x : ZMod q × ZMod q => (x.1 - x.2, x.1 + x.2) := fun x y e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (two.mul_left_cancel (by linear_combination e.1 + e.2))
      (two.mul_left_cancel (by linear_combination e.2 - e.1))
  have h' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (U - V) (U + V)) := core_arithmetic_eq_of_surj_lem_8 h _ (fun _ _ => by ext <;> simp <;> abel)
    (Finite.injective_iff_surjective.1 inj)
  rw [core_arithmetic_eq_lem_4076 W l h, core_arithmetic_eq_lem_4076 W l h', convexMeasureDef_462, convexMeasureDef_462]
  congr 3
  exact Setoid.ext fun x y => inj.eq_iff (a := mvpoly_poly_eq_lem_28 U V x) (b := mvpoly_poly_eq_lem_28 U V y)
variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem core_arithmetic_eq_of_zmod_lem_96 {U' V' : towerBound → ZMod q} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U V)) (h' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U' V')) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 p (convexMeasureDef_462 W l U') (convexMeasureDef_462 W l (U' + V')) (convexMeasureDef_462 W l V')) =
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 p (convexMeasureDef_462 W l U) (convexMeasureDef_462 W l (U + V)) (convexMeasureDef_462 W l V)) := by
  obtain ⟨g, rfl, rfl⟩ :=
    CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 h.1 h'.1 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 h h')
  rw [show convex_measure_eq_lem_1760 g U + convex_measure_eq_lem_1760 g V = convex_measure_eq_lem_1760 g (U + V) from rfl, ← convex_measure_le_lem_3772 W g l (convex_measure_eq_lem_792 h).1,
    ← convex_measure_le_lem_3772 W g l (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h).1,
    ← convex_measure_le_lem_3772 W g l (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h).1, ← core_arithmetic_eq_zero_lem_752, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem]
  exact (congrArg (dist _) (convex_measure_eq_zero_lem_972 g).symm).trans (dist_smul g _ 0)
end ConvexMeasureNs564

section WittSubspaceNs1054
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem core_arithmetic_eq_lem_13042 (a : ℕ) : IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_50 q a) = W.F (ConvexMeasureNs406.F (coreArithmeticDef_826 {val_iff_lem_8 q a})) := by
  rw [IsMvpolyPolyIdealEqZeroPred12, CombinatoricsGraphNs104.convex_measure_iff_lem_158.1 (convex_measure_lt_lem_230 hq a)]
theorem core_arithmetic_ne_lem_20 (a : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (convexMeasureDef_462 W l (artinGaloisDef_50 q a)) (l • convexMeasureDef_424 W {val_iff_lem_8 q a}) := by
  rw [matrix_linear_eq_of_matrix_abs_lem, core_arithmetic_eq_lem_13042 hq]
  exact (W.convex_measure_eq_lem_4324 _).smul l
private theorem core_arithmetic_eq_zero_lem_960 {a b : ℕ} (h : a ≠ b) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (convexMeasureDef_462 W l (artinGaloisDef_50 q a)) (convexMeasureDef_462 W l (artinGaloisDef_50 q b)) = 0 := by
  rw [matrix_linear_eq_of_matrix_abs_lem, matrix_linear_eq_of_matrix_abs_lem, core_arithmetic_eq_lem_13042 hq, core_arithmetic_eq_lem_13042 hq, convex_measure_le_lem_1476, W.convex_measure_eq_zero_of_disjoint_lem_6 (ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl)
    (ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl) (Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)), mul_zero]
theorem core_arithmetic_prop_lem_788 {a b : ℕ} (h : a ≠ b) :
    FilteredRingGrading.WittSubspacePointsNs4 (convexMeasureDef_462 W l (artinGaloisDef_50 q a)) (l • convexMeasureDef_424 W {val_iff_lem_8 q a}) (convexMeasureDef_462 W l (artinGaloisDef_50 q b)) := by
  rw [(core_arithmetic_ne_lem_20 l hq a).polynomial_rings_iff_lem_330, core_arithmetic_eq_zero_lem_960 l hq h.symm, matrix_linear_eq_of_matrix_abs_lem, core_arithmetic_eq_lem_13042 hq, convex_measure_le_lem_1476, convexMeasureDef_424,
    W.convex_measure_eq_zero_of_disjoint_lem_6 (ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl) (ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top)
      (Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e).symm), mul_zero, zero_add]
end WittSubspaceNs1054

def sum_eq_lem_32 (X Y Z : towerBound → ZMod q) : Fin 4 → Fin 4 → towerBound → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z],
    ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem log_zmod_le_lem_8 (X Y Z : towerBound → ZMod q) (i j : Fin 4) : sum_eq_lem_32 X Y Z i j = sum_eq_lem_32 X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl
variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem log_le_of_zmod_lem_14 (hq : 2 ≤ q) (ho : Odd q) {U V : towerBound → ZMod q} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U V)) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 2 (convexMeasureDef_462 W l U) (convexMeasureDef_462 W l (U + V)) (convexMeasureDef_462 W l V)) ^ 2 ≤
      9 / 2 * (l ^ 2 * Real.log q) := by
  have hT : MatrixLinearNs1134 fun ω (α : Fin 3) => ![artinGaloisDef_50 q 0, artinGaloisDef_50 q 1, artinGaloisDef_50 q 2] α ω := by
    convert convex_measure_eq_lem_5760 hq (Fin.valEmbedding (n := 3)) using 1
    funext ω α
    fin_cases α <;> rfl
  have R := core_arithmetic_eq_lem_17900 2 (core_arithmetic_ne_lem_20 (W := W) l hq 0) (core_arithmetic_ne_lem_20 l hq 1) (core_arithmetic_ne_lem_20 l hq 2)
    (core_arithmetic_prop_lem_788 l hq (by decide : 1 ≠ 0)) (core_arithmetic_prop_lem_788 l hq (by decide : 2 ≠ 0))
    (core_arithmetic_prop_lem_788 l hq (by decide : 2 ≠ 1)) (core_arithmetic_eq_zero_lem_960 l hq (by decide : 0 ≠ 1))
    (core_arithmetic_eq_zero_lem_960 l hq (by decide : 2 ≠ 0)) (core_arithmetic_eq_zero_lem_960 l hq (by decide : 2 ≠ 1))
  have h_ne_hyp_432 := core_arithmetic_eq_zero_lem_960 (W := W) l hq (by decide : 0 ≠ 1)
  have h_ne_hyp_2 := core_arithmetic_eq_zero_lem_960 (W := W) l hq (by decide : 0 ≠ 2)
  have i₁₂ := core_arithmetic_eq_zero_lem_960 (W := W) l hq (by decide : 1 ≠ 2)
  generalize artinGaloisDef_50 q 0 = X at *
  generalize artinGaloisDef_50 q 1 = Y at *
  generalize artinGaloisDef_50 q 2 = Z at *
  have P₀ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X - Z) (Y - X)) := core_arithmetic_eq_of_surj_lem_8 hT (fun v => (v 0 - v 2, v 1 - v 0))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![0, c.2, -c.1], by ext <;> simp⟩
  have P₁ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X - Z) (Y + Z)) := core_arithmetic_eq_of_surj_lem_8 hT (fun v => (v 0 - v 2, v 1 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![c.1, c.2, 0], by ext <;> simp⟩
  have P₂ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (Y - Z) (X + Z)) := core_arithmetic_eq_of_surj_lem_8 hT (fun v => (v 1 - v 2, v 0 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![c.2, c.1, 0], by ext <;> simp⟩
  have P₃ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (Y - X) (X + Z)) := core_arithmetic_eq_of_surj_lem_8 hT (fun v => (v 1 - v 0, v 0 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![0, c.1, c.2], by ext <;> simp⟩
  have A : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Z) := core_arithmetic_eq_of_surj_lem_8 hT (fun v => (v 0, v 2)) (fun _ _ => rfl)
    fun c => ⟨![c.1, 0, c.2], rfl⟩
  have B : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y Z) := core_arithmetic_eq_of_surj_lem_8 hT (fun v => (v 1, v 2)) (fun _ _ => rfl)
    fun c => ⟨![0, c.1, c.2], rfl⟩
  have C : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y X) := core_arithmetic_eq_of_surj_lem_8 hT (fun v => (v 1, v 0)) (fun _ _ => rfl)
    fun c => ⟨![c.2, c.1, 0], rfl⟩
  have e₀ := core_arithmetic_eq_of_zmod_lem_96 W l 2 h P₀
  have e₁ := core_arithmetic_eq_of_zmod_lem_96 W l 2 h P₁
  have e₂ := core_arithmetic_eq_of_zmod_lem_96 W l 2 h P₂
  have e₃ := core_arithmetic_eq_of_zmod_lem_96 W l 2 h P₃
  rw [show X - Z + (Y - X) = Y - Z by abel] at e₀
  rw [show X - Z + (Y + Z) = Y + X by abel] at e₁
  rw [show Y - Z + (X + Z) = Y + X by abel] at e₂
  rw [show Y - X + (X + Z) = Y + Z by abel] at e₃
  have c := convex_measure_prop_lem_1516 W.mass (fun i j => convexMeasureDef_462 W l (sum_eq_lem_32 X Y Z i j))
    fun i j => congrArg (convexMeasureDef_462 W l) (log_zmod_le_lem_8 X Y Z i j)
  simp only [sum_eq_lem_32, Matrix.cons_val] at c
  rw [core_arithmetic_eq_lem_8650 W l ho A, core_arithmetic_eq_lem_8650 W l ho B, core_arithmetic_eq_lem_8650 W l ho C,
    convex_measure_eq_lem_5090 (convexMeasureDef_462 W l Y) (convexMeasureDef_462 W l X), R, e₀, e₁, e₂, e₃] at c
  have n := fun {E : towerBound → ZMod q} (hE : MatrixLinearNs1134 E) => log_card_zmod_eq_lem W l hE
  linarith [convex_measure_le_lem_3988 (convexMeasureDef_462 W l X) (convexMeasureDef_462 W l Z), convex_measure_le_lem_3988 (convexMeasureDef_462 W l Y) (convexMeasureDef_462 W l Z),
    convex_measure_le_lem_3988 (convexMeasureDef_462 W l X) (convexMeasureDef_462 W l Y), n (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 A),
    n (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 A), n (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 B),
    n (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 P₀), n (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 P₀),
    n (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 P₁), n (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 P₂),
    n (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 P₂), n (convex_measure_eq_lem_792 C)]
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights.CoreArithmeticNs1348
