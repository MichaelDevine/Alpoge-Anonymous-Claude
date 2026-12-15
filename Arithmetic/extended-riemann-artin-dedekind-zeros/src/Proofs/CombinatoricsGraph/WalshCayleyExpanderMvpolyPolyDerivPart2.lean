module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSum48Part2
public import Proofs.TensorLiouville.WalshCayleyExpanderTensorLiouvilleNs8Part2
import Proofs.CoreArithmetic.WalshCayleyExpanderConvexMeasureLePart2

@[expose] public section

open Finset

namespace PlacedTensorLiouville.ExpanderPlaquetteDuality.WalshCayleyExpander

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y]
  [DecidableEq Y]

def mvpolyPolyDerivDef_50 (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem combinatorics_graph_eq_lem_362 (π : Equiv.Perm V) :
    CoreArithmeticNs1646 (mvpolyPolyDerivDef_50 π Y) (log_card_sum_eq_lem_8 (fun v b => cond b (π v) v) fun _ => Y) := by
  refine CoreArithmeticNs1646.core_arithmetic_prop_lem_12 (fun v x => if π v = v → x.2 = x.1 then 1 else 0)
    (fun v x e => if e = v then x.2 else x.1) fun x => ?_
  simp only [mvpolyPolyDerivDef_50, log_card_sum_eq_lem_8, cond_false, cond_true, if_pos, Int.cast_ite, Int.cast_one,
    Int.cast_zero, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one]
  congr 1
  grind

omit [DecidableEq V] [Fintype Y] in
theorem combinatorics_graph_eq_lem_268 (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) :
    tensorPower n (mvpolyPolyDerivDef_50 π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = mvpolyPolyDerivDef_50 π W x := by
  simp only [tensorPower, mvpolyPolyDerivDef_50, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem abs_iff_lem_146 (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  classical
  have key (T : V → Prop) [DecidablePred T] : #{v | ¬ (T v ↔ T (π v))} ≤ 2 * #{v | T v} := by
    have hc : #{v | T (π v)} = #{v | T v} := card_equiv π (by simp)
    refine (card_le_card fun v core_arithmetic_eq_lem_15176 => ?_).trans ((card_union_le {v | T v} {v | T (π v)}).trans ?_)
    · simp at core_arithmetic_eq_lem_15176 ⊢; tauto
    · omega
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem combinatorics_graph_prop_of_abs_lem_30 {O : TensorLiouvilleNs156} (h : ¬ HasStrictFourCycleDiagonalCost O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (matrix_linear_eq_lem_5150 : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))})
    (π : Equiv.Perm V) :
    CoreArithmeticNs2010 O (mvpolyPolyDerivDef_50 π (Fin (2 ^ β))) (IsTensorLiouvilleEqPred2 en (Fin (2 ^ 4))) := by
  refine CoreArithmeticNs2010.core_arithmetic_prop_lem_2846 tensor_liouville_ne_zero_lem_44 tensor_liouville_ne_zero_lem_40 fun F hF => ?_
  have hc := sum_le_lem_540 h (fun v b => cond b (π v) v) en (fun _ => (β : ℝ)) (fun _ => 4)
    (fun S _ => ?_) F hF
  · have h1 := F.tensor_liouville_le_lem_2 (combinatorics_graph_eq_lem_362 (Y := Fin (2 ^ β)) π).tensor_liouville_le_lem_2 id
    have h2 := F.tensor_liouville_le_lem_2 (tensor_liouville_exists_lem_22 (en := en) (Y := Fin (2 ^ 4))).tensor_liouville_le_lem_2 id
    rw [F.log_card_sum_eq_lem_8] at h1 h2
    simp only [← sum_mul, ← mul_sum, id, cond_false, cond_true, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow] at h1 h2 hc
    nlinarith [Real.log_nonneg one_le_two]
  · simp only [sum_const, nsmul_eq_mul, cond_false, cond_true]
    norm_cast
    nlinarith [abs_iff_lem_146 π S, matrix_linear_eq_lem_5150 S]

end PlacedTensorLiouville.ExpanderPlaquetteDuality.WalshCayleyExpander
