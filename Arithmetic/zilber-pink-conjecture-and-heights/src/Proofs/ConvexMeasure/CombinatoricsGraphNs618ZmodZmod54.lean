module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50
public import Proofs.ConvexMeasure.IndepFramesSurjective

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs572
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def zmodZmodDef_54 (n : ℕ) (t : ZMod p) (r : ZMod (p ^ n)) : ZMod (p ^ (n + 1)) :=
  (t.val : ZMod (p ^ (n + 1))) + up p n r

theorem convex_measure_lt_of_zmod_lem_20 (t : ZMod p) (r : ZMod (p ^ n)) : zmodZmodDef_58 p 0 (zmodZmodDef_54 n t r) = t := by
  unfold zmodZmodDef_54
  rw [(matrix_linear_eq_of_zmod_lem_42 n _ r).2]
  have ht : t.val < p ^ (n + 1) :=
    (ZMod.val_lt t).trans_le (Nat.le_self_pow (Nat.succ_ne_zero n) p)
  unfold zmodZmodDef_58
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]

theorem convex_measure_lt_of_zmod_lem_16 (t : ZMod p) (r : ZMod (p ^ n)) : zmodZmodDef_138 p n (zmodZmodDef_54 n t r) = r := by
  unfold zmodZmodDef_54
  rw [(matrix_linear_eq_of_zmod_lem_42 n _ r).1]
  have ht : t.val < p ^ (n + 1) :=
    (ZMod.val_lt t).trans_le (Nat.le_self_pow (Nat.succ_ne_zero n) p)
  unfold zmodZmodDef_138
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt (ZMod.val_lt t), Nat.cast_zero, zero_add]

theorem zmod_ne_zero_lem_20 (y : ZMod (p ^ (n + 1))) : (p : ZMod (p ^ (n + 1))) * y = up p n (zmodZmodDef p n y) :=
  (sum_zmod_exists_lem n y).symm

theorem zmod_ne_zero_lem_56 (β : (ZMod (p ^ (n + 1)))ˣ) : zmodZmodDef_58 p 0 (β : ZMod (p ^ (n + 1))) ≠ 0 :=
  (prime_zmod_iff_lem_2 _).1 β.isUnit

theorem artin_galois_eq_lem_9142 (y : ZMod (p ^ (n + 1))) : y.val = (zmodZmodDef p n y).val + p ^ n * (zmodZmodDef_58 p n y).val := by
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hlt : y.val / p ^ n < p := by
    rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ']
    exact ZMod.val_lt y
  unfold zmodZmodDef zmodZmodDef_58
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_add_div]

theorem convex_measure_eq_of_zmod_lem_134 {y y' : ZMod (p ^ (n + 1))} (h : zmodZmodDef p n y = zmodZmodDef p n y') (h' : zmodZmodDef_58 p n y = zmodZmodDef_58 p n y') :
    y = y' := by
  apply ZMod.val_injective
  rw [artin_galois_eq_lem_9142 y, artin_galois_eq_lem_9142 y', h, h']

variable {E₁ E₂ : towerBound → ZMod (p ^ (n + 1))}

theorem convex_measure_eq_lem_5874 (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ fun ω => zmodZmodDef_54 n (zmodZmodDef_58 p n (E₂ ω)) (zmodZmodDef p n (E₂ ω))) := by
  refine MatrixLinearNs1134.convex_measure_eq_lem_3554 hE fun ω ω' => ?_
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, convex_measure_eq_of_zmod_lem_134 ?_ ?_⟩
    · simpa [convex_measure_lt_of_zmod_lem_16] using congrArg (zmodZmodDef_138 p n) h2
    · simpa [convex_measure_lt_of_zmod_lem_20] using congrArg (zmodZmodDef_58 p 0) h2

theorem bij_zmod_eq_lem (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ (zmodZmodDef p n ∘ E₂)) (zmodZmodDef_58 p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      ((x.1, zmodZmodDef p n x.2), zmodZmodDef_58 p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 (convex_measure_eq_of_zmod_lem_134 h.1.2 h.2)
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (Equiv.ofBijective _ hb)

theorem zmod_eq_lem_844 (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω +
      (κ : ZMod (p ^ (n + 1))) * zmodZmodDef_54 n (zmodZmodDef_58 p n (E₂ ω)) (zmodZmodDef p n (E₂ ω))) (zmodZmodDef_58 p n ∘ E₂)) (zmodZmodDef p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      (((β : ZMod (p ^ (n + 1))) * x.1 + (κ : ZMod (p ^ (n + 1))) * zmodZmodDef_54 n (zmodZmodDef_58 p n x.2) (zmodZmodDef p n x.2),
        zmodZmodDef_58 p n x.2), zmodZmodDef p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      have h2 : x.2 = y.2 := convex_measure_eq_of_zmod_lem_134 h.2 h.1.2
      rw [h2, add_left_inj] at h
      exact Prod.ext ((Units.mul_right_inj β).1 h.1.1) h2
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (Equiv.ofBijective _ hb)

theorem zmod_eq_lem_854 (β κ : ZMod (p ^ (n + 1))) :
    IsConvexMeasureEqPred184 (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) (mvpoly_poly_eq_lem_28 E₁ (zmodZmodDef p n ∘ E₂)) := by
  have hk : ∀ y : ZMod (p ^ (n + 1)), (p : ZMod (p ^ (n + 1))) * κ * y = κ * up p n (zmodZmodDef p n y) := fun y => by
    rw [← zmod_ne_zero_lem_20]
    ring
  intro ω ω' h
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, Function.comp_apply] at h
  simp only [hk, h.1, h.2]

end AnalyticZeroFree.ConvexMeasureNs572
