module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart18
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic1216Part3
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs3634
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n : ℕ}

def CombinatoricsGraphNs282 (x y : ConvexMeasureNs1340 W n) : Prop :=
  ∀ L L', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem convex_measure_eq_lem_7176 {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : ℤ) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 E₁ E₂ s) E₂) :=
  hE.matrix_linear_eq_lem_2346 fun e => (s : ZMod (p ^ n)) * e

variable {x y z : ConvexMeasureNs1340 W n}
theorem CombinatoricsGraphNs282.smul (h : CombinatoricsGraphNs282 x y) (c : ℝ≥0) : CombinatoricsGraphNs282 (ConvexMeasureNs1340.mul c x) (ConvexMeasureNs1340.mul c y) :=
  fun L L' hL => by simp only [ConvexMeasureNs1340.mul]; rw [← convex_measure_eq_lem_5054, h L L' hL, convex_measure_eq_lem_5054]

theorem CombinatoricsGraphNs282.combinatorics_graph_eq_of_zmod_lem_118 (h : CombinatoricsGraphNs282 x y) {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    {s s' : ℤ} (hs : (p : ℤ) ∣ s - s') : x (mvpolyPolyDef_42 E₁ E₂ s) ⊞₂ y E₂ = x (mvpolyPolyDef_42 E₁ E₂ s') ⊞₂ y E₂ := by
  obtain ⟨t, ht⟩ := hs
  obtain rfl : s' = s - p * t := by linarith
  have step : ∀ u : ℤ, x (mvpolyPolyDef_42 E₁ E₂ (u + p)) ⊞₂ y E₂ = x (mvpolyPolyDef_42 E₁ E₂ u) ⊞₂ y E₂ := fun u => by
    have e : mvpolyPolyDef_42 E₁ E₂ (u + p) = fun ω => mvpolyPolyDef_42 E₁ E₂ u ω + p * E₂ ω := by
      funext ω; simp only [mvpolyPolyDef_42]; push_cast; ring
    rw [e]; exact h _ _ (convex_measure_eq_lem_7176 hE u)
  have key (t : ℤ) : x (mvpolyPolyDef_42 E₁ E₂ (s - p * t)) ⊞₂ y E₂ = x (mvpolyPolyDef_42 E₁ E₂ s) ⊞₂ y E₂ := by
    induction t using Int.induction_on with
    | zero => simp
    | succ k ih => rw [← ih]; convert (step (s - p * (k + 1))).symm using 4; ring
    | pred k ih => rw [← ih]; convert step (s - p * -k) using 4; ring
  exact (key t).symm

abbrev coreArithmeticDef_22 (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem CombinatoricsGraphNs282.core_arithmetic_eq_of_zmod_lem_110 (h : CombinatoricsGraphNs282 x y) {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (s : ℤ) : convexMeasureDef_462 x y E₁ E₂ (coreArithmeticDef_22 p s) = x (mvpolyPolyDef_42 E₁ E₂ s) ⊞₂ y E₂ := by
  have e : absZmodDef_14 (p := p) E₁ E₂ (coreArithmeticDef_22 p s) = mvpolyPolyDef_42 E₁ E₂ ((s : ZMod p).val : ℤ) := by
    funext ω; simp [absZmodDef_14, mvpolyPolyDef_42]
  simp only [convexMeasureDef_462, e, absZmodDef_26, coreArithmeticDef_22]
  exact h.combinatorics_graph_eq_of_zmod_lem_118 hE (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp)

theorem CombinatoricsGraphNs282.trans [W.IsDense] (h : CombinatoricsGraphNs282 x y) (hx : Eqv x) (hy : ConvexMeasureStruct116 y) (hz : Eqv z)
    (h' : Le y z) : CombinatoricsGraphNs282 x z := by
  intro L L' hL
  obtain ⟨D, uD, tensorLiouvilleDef_188⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n)) hL.1
  have U : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 D (mvpoly_poly_eq_lem_28 L L')) := convex_measure_iff_lem_102.2 ⟨uD, hL, tensorLiouvilleDef_188⟩
  let CoreArithmeticNs1746 (b : ZMod (p ^ n)) : towerBound → ZMod (p ^ n) := fun ω => D ω + b * L' ω
  let MatrixLinearOneNs2 (a c : ZMod (p ^ n)) : towerBound → ZMod (p ^ n) := fun ω => L ω + a * D ω + c * L' ω
  have det_eq_lem_342 (a b c) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (CoreArithmeticNs1746 b) (mvpoly_poly_eq_lem_28 (MatrixLinearOneNs2 a c) L')) :=
    U.comp (convex_measure_eq_lem_4216
      { toFun := fun q => (q.1 + b * q.2.2, q.2.1 + a * q.1 + c * q.2.2, q.2.2)
        invFun := fun q => (q.1 - b * q.2.2, q.2.1 - a * (q.1 - b * q.2.2) - c * q.2.2, q.2.2)
        left_inv := fun q => by ext <;> simp <;> ring
        right_inv := fun q => by ext <;> simp <;> ring })
  let T (a b c) := y (CoreArithmeticNs1746 b) ⊞₂ (x (MatrixLinearOneNs2 a c) ⊞₂ z L')
  have grp (a b c) : T a b c = (y (CoreArithmeticNs1746 b) ⊞₂ x (MatrixLinearOneNs2 a c)) ⊞₂ z L' ∧
      y (CoreArithmeticNs1746 b) ⊞₂ (z L' ⊞₂ x (MatrixLinearOneNs2 a c)) = (y (CoreArithmeticNs1746 b) ⊞₂ z L') ⊞₂ x (MatrixLinearOneNs2 a c) := by
    obtain ⟨u, v, i⟩ := convex_measure_iff_lem_102.1 (det_eq_lem_342 a b c)
    have fx := (hx.polynomial_rings_exists_lem v.computable_eq_lem_10).mono (Z' := mvpoly_poly_eq_lem_28 (MatrixLinearOneNs2 a c) L') fun _ _ e => congrArg Prod.fst e
    have abelianHeightsDef_16 := (hz.polynomial_rings_exists_lem v.snd).mono (Z' := mvpoly_poly_eq_lem_28 (MatrixLinearOneNs2 a c) L') fun _ _ e => congrArg Prod.snd e
    exact ⟨(convex_measure_eq_lem_3186 i (hy.coreArithmeticDef_824 _ u) (hy.eqv.polynomial_rings_exists_lem u) fx abelianHeightsDef_16).2,
      (convex_measure_eq_lem_3186 i (hy.coreArithmeticDef_824 _ u) (hy.eqv.polynomial_rings_exists_lem u) abelianHeightsDef_16 fx).2⟩
  have h_eq_hyp_6294 (a b c) : T (a + p) b (c + p * b) = T a b c := by
    obtain ⟨u, v, i⟩ := convex_measure_iff_lem_102.1 (det_eq_lem_342 a b c)
    have e : MatrixLinearOneNs2 (a + p) (c + p * b) = fun ω => MatrixLinearOneNs2 a c ω + p * CoreArithmeticNs1746 b ω := by
      funext ω; simp only [MatrixLinearOneNs2, CoreArithmeticNs1746]; ring
    have i' := (i.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.fst e).symm
    rw [(grp _ b _).1, (grp a b c).1, convex_measure_eq_lem_5090 (y _), convex_measure_eq_lem_5090 (y _), e,
      h (MatrixLinearOneNs2 a c) (CoreArithmeticNs1746 b) (convex_measure_iff_lem_102.2 ⟨v.computable_eq_lem_10, u, i'⟩)]
  have h_eq_hyp_1836 (a b c) : T a (b + 1) c = T a b c := by
    obtain ⟨u, -, i⟩ := convex_measure_iff_lem_102.1 (det_eq_lem_342 a b c)
    have e : CoreArithmeticNs1746 (b + 1) = fun ω => CoreArithmeticNs1746 b ω + L' ω := by funext ω; simp only [CoreArithmeticNs1746]; ring
    have i' := i.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e
    simp only [T]
    rw [convex_measure_eq_lem_5090 (x _), (grp a (b + 1) c).2, (grp a b c).2, e,
      h' (CoreArithmeticNs1746 b) L' (convex_measure_iff_lem_102.2 ⟨u, hL.snd, i'⟩)]
  have m1 := h_eq_hyp_6294 0 0 p
  have log_sum_prod_exists_lem := h_eq_hyp_1836 p 0 p
  have abelian_heights_eq_lem_2914 := h_eq_hyp_6294 0 1 0
  have val_fld_1812 := h_eq_hyp_1836 0 0 0
  simp only [zero_add, mul_zero, add_zero, mul_one] at m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812
  obtain ⟨u, v, i⟩ := convex_measure_iff_lem_102.1 (det_eq_lem_342 0 0 p)
  have linear_recurrence_eq_lem_96 := (hx.polynomial_rings_exists_lem (det_eq_lem_342 0 0 0).snd.computable_eq_lem_10).mono
      fun ω ω' (e : mvpoly_poly_eq_lem_28 (MatrixLinearOneNs2 0 p) L' ω = mvpoly_poly_eq_lem_28 (MatrixLinearOneNs2 0 p) L' ω') => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    simp only [MatrixLinearOneNs2] at e1 ⊢
    linear_combination e1 - (p : ZMod (p ^ n)) * e2
  have sum_le_lem_864 := (hx.polynomial_rings_exists_lem v.computable_eq_lem_10).mono (Z' := mvpoly_poly_eq_lem_28 (MatrixLinearOneNs2 0 p) L') fun _ _ e => congrArg Prod.fst e
  have abelianHeightsDef_16 := (hz.polynomial_rings_exists_lem v.snd).mono (Z' := mvpoly_poly_eq_lem_28 (MatrixLinearOneNs2 0 p) L') fun _ _ e => congrArg Prod.snd e
  have d := (convex_measure_eq_lem_3186 i (hy.coreArithmeticDef_824 _ u) (hy.eqv.polynomial_rings_exists_lem u) ((closed_abs_eq_lem_2 _).1.box _ sum_le_lem_864 _ abelianHeightsDef_16)
    ((closed_abs_eq_lem_2 _).1.box _ linear_recurrence_eq_lem_96 _ abelianHeightsDef_16)).1
  simp only [T] at m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812
  rw [← m1, ← log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, dist_self] at d
  have e1 : MatrixLinearOneNs2 0 p = fun ω => L ω + p * L' ω := by funext ω; simp [MatrixLinearOneNs2]
  have e0 : MatrixLinearOneNs2 0 0 = L := by funext ω; simp [MatrixLinearOneNs2]
  rw [← e1, ← e0]; exact dist_eq_zero.1 d.symm

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def convexMeasureDef_14 (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun i => coreArithmeticDef_22 p (c i)

theorem inj_eq_lem_146 (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => coreArithmeticDef_22 p (c i) :=
  OnePoint.coe_injective.comp hc

theorem card_zmod_eq_lem_24 (hc : Function.Injective fun i => (c i : ZMod p)) : (convexMeasureDef_14 p c).card = k := by
  classical
  rw [convexMeasureDef_14, Finset.card_image_of_injective _ (inj_eq_lem_146 hc), Finset.card_univ,
    Fintype.card_fin]

theorem zmod_eq_lem_690 (s : ℤ) : linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (coreArithmeticDef_22 p s) = ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
  change (OnePoint.map (algebraMap (ZMod p) (AlgClosureLoc6 p)) ((s : ZMod p) : OnePoint (ZMod p))) = _
  exact congrArg OnePoint.some (map_intCast _ s)

theorem combinatorics_graph_eq_of_zmod_lem_4 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (coreArithmeticDef_22 p (c i)) = z i) (s : ℤ) : IsConvexMeasureExistsPred82 p c z s = zmodDef_6 p (convexMeasureDef_14 p c) w (coreArithmeticDef_22 p s) := by
  classical
  have hN : (convexMeasureDef_14 p c).map (linear_recurrence_le_lem p) =
      Finset.univ.image fun i => ((c i : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
    rw [convexMeasureDef_14, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun i _ => zmod_eq_lem_690 (c i)
  rw [IsConvexMeasureExistsPred82, zmodDef_6, hN, zmod_eq_lem_690]
  refine convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
  have ex : ∃ j, ((c j : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = ((c i : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := ⟨i, rfl⟩
  have statement_type_bridge : coreArithmeticDef_22 p (c ex.choose) = coreArithmeticDef_22 p (c i) :=
    (linear_recurrence_le_lem p).injective (by rw [zmod_eq_lem_690, zmod_eq_lem_690, ex.choose_spec])
  have back : Function.invFun (linear_recurrence_le_lem p) ((c i : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = coreArithmeticDef_22 p (c i) := by
    rw [← zmod_eq_lem_690]; exact Function.leftInverse_invFun (linear_recurrence_le_lem p).injective _
  rw [dif_pos ex, back, h]
  exact (h _).symm.trans ((congrArg w statement_type_bridge).trans (h i))

theorem inj_zmod_lt_lem (hp : 7 ≤ p) : Function.Injective fun v => (((convexMeasureDef_106 v : ℕ) : ℤ) : ZMod p) := by
  have small : ∀ v, convexMeasureDef_106 v < p := fun v => by fin_cases v <;> simp [convexMeasureDef_106] <;> omega
  have inj : Function.Injective convexMeasureDef_106 := by decide
  intro i j hij
  simp only [Int.cast_natCast, ZMod.natCast_eq_natCast_iff'] at hij
  rw [Nat.mod_eq_of_lt (small i), Nat.mod_eq_of_lt (small j)] at hij
  exact inj hij

theorem combinatorics_graph_eq_lem_990 : convexMeasureDef_14 p (fun v => (convexMeasureDef_106 v : ℤ)) = zmodDef_28 p := by
  ext v; simp [convexMeasureDef_14, zmodDef_28, coreArithmeticDef_22, convexMeasureDef_106, Fin.exists_fin_succ, eq_comm]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200
