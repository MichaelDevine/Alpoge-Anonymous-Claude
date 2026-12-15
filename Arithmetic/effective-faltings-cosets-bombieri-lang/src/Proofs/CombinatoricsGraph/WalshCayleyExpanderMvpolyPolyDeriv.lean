module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSum48
public import Proofs.TensorLiouville.WalshCayleyExpanderTensorLiouvilleNs8
import Proofs.CoreArithmetic.WalshCayleyExpanderConvexMeasureLe

@[expose] public section

open Finset

namespace PlacedTensorLiouville.ExpanderPlaquetteDuality.WalshCayleyExpander

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y]

def mvpolyPolyDerivDef_50 (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem combinatorics_graph_eq_lem_362 (π : Equiv.Perm V) :
    CoreArithmeticNs1646 (mvpolyPolyDerivDef_50 π Y) (log_card_sum_eq_lem_8 (fun v b => cond b (π v) v) fun _ => Y) := by
  refine CoreArithmeticNs1646.core_arithmetic_prop_lem_12 (fun v x => if π v = v → x.2 = x.1 then 1 else 0) (fun v x e => if e = v then x.2 else x.1)
    fun x => ?_
  push_cast
  rw [Fintype.prod_boole, log_card_sum_eq_lem_8, ite_zero_mul_ite_zero, mul_one, mvpolyPolyDerivDef_50]
  refine if_congr ?_ rfl rfl
  rw [← forall_and]
  refine forall_congr' fun v => ?_
  by_cases core_arithmetic_eq_lem_15176 : π v = v
  · simp [core_arithmetic_eq_lem_15176]
  · simp [core_arithmetic_eq_lem_15176, Ne.symm core_arithmetic_eq_lem_15176]

omit [DecidableEq V] [Fintype Y] in
theorem combinatorics_graph_eq_lem_268 (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) : tensorPower n (mvpolyPolyDerivDef_50 π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = mvpolyPolyDerivDef_50 π W x := by
  rw [tensorPower, mvpolyPolyDerivDef_50]
  simp only [mvpolyPolyDerivDef_50, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem abs_iff_lem_146 (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  have key : ∀ (S : V → Prop) [DecidablePred S], #{v | ¬ (S v ↔ S (π v))} ≤ 2 * #{v | S v} := fun S _ => by
    have h : #{v | S (π v)} = #{v | S v} := card_equiv π fun v => by simp
    rw [two_mul]
    nth_rewrite 2 [← h]
    classical
    refine (card_le_card fun v core_arithmetic_eq_lem_15176 => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union, mem_univ, true_and] at core_arithmetic_eq_lem_15176 ⊢
    tauto
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem combinatorics_graph_prop_of_abs_lem_30 {O : TensorLiouvilleNs156} (h : ¬ HasStrictFourCycleDiagonalCost O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (matrix_linear_eq_lem_5150 : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))}) (π : Equiv.Perm V) :
    CoreArithmeticNs2010 O (mvpolyPolyDerivDef_50 π (Fin (2 ^ β))) (IsTensorLiouvilleEqPred2 en (Fin (2 ^ 4))) := by
  refine CoreArithmeticNs2010.core_arithmetic_prop_lem_2846 tensor_liouville_ne_zero_lem_44 tensor_liouville_ne_zero_lem_40 fun F hF => ?_
  refine (F.tensor_liouville_le_lem_2 (combinatorics_graph_eq_lem_362 π).tensor_liouville_le_lem_2 id).trans (le_trans ?_ (F.tensor_liouville_le_lem_2 tensor_liouville_exists_lem_22.tensor_liouville_le_lem_2 id))
  have key := sum_le_lem_540 h (fun v b => cond b (π v) v) en (fun _ => β) (fun _ => 4) (fun S _ => ?_) F hF
  · have diff_on_diff_exists_lem_8 : ∀ m : ℕ, Real.log (Fintype.card (Fin (2 ^ m))) = m * Real.log 2 := fun m => by simp
    simp only [F.log_card_sum_eq_lem_8, diff_on_diff_exists_lem_8, ← mul_assoc, ← sum_mul, id]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
    simpa only [mul_comm, Nat.cast_ofNat, ← mul_sum] using key
  · have h1 := Nat.mul_le_mul_left β (abs_iff_lem_146 π S)
    have h2 := matrix_linear_eq_lem_5150 S
    simp only [sum_const, nsmul_eq_mul, cond]
    norm_cast
    nlinarith

end PlacedTensorLiouville.ExpanderPlaquetteDuality.WalshCayleyExpander
