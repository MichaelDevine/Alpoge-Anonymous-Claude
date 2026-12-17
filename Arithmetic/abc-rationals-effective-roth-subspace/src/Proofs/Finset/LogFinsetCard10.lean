module

public import Proofs.Topology.FilterFinsetSum
public import Proofs.Finset.FinsetCardSum29
import Proofs.LinearMap.LinearMapFinsetSumLe

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs389.AuxNs2204

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y]

def aux_sym_6637 (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem aux_lem_2433 (π : Equiv.Perm V) :
    AuxNs2818 (aux_sym_6637 π Y) (aux_decl_662 (fun v b => cond b (π v) v) fun _ => Y) := by
  refine AuxNs2818.aux_sym_60 (fun v x => if π v = v → x.2 = x.1 then 1 else 0) (fun v x e => if e = v then x.2 else x.1)
    fun x => ?_
  push_cast
  rw [Fintype.prod_boole, aux_decl_662, ite_zero_mul_ite_zero, mul_one, aux_sym_6637]
  refine if_congr ?_ rfl rfl
  rw [← forall_and]
  refine forall_congr' fun v => ?_
  by_cases aux_sym_6589 : π v = v
  · simp [aux_sym_6589]
  · simp [aux_sym_6589, Ne.symm aux_sym_6589]

omit [DecidableEq V] [Fintype Y] in
theorem aux_eq_lem_876 (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) : aux_sym_9569 n (aux_sym_6637 π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = aux_sym_6637 π W x := by
  rw [aux_sym_9569, aux_sym_6637]
  simp only [aux_sym_6637, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem aux_iff_lem_1381 (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  have key : ∀ (S : V → Prop) [DecidablePred S], #{v | ¬ (S v ↔ S (π v))} ≤ 2 * #{v | S v} := fun S _ => by
    have h : #{v | S (π v)} = #{v | S v} := card_equiv π fun v => by simp
    rw [two_mul]
    nth_rewrite 2 [← h]
    classical
    refine (card_le_card fun v aux_sym_6589 => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union, mem_univ, true_and] at aux_sym_6589 ⊢
    tauto
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem aux_lem_21260 {O : AuxNs5159} (h : ¬ HasStrictFourCycleDiagonalCost O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (aux_sym_4200 : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))}) (π : Equiv.Perm V) :
    AuxNs3436 O (aux_sym_6637 π (Fin (2 ^ β))) (auxDef_167 en (Fin (2 ^ 4))) := by
  refine AuxNs3436.aux_lem_24432 aux_lem_30369 aux_ne_zero_lem_978 fun F hF => ?_
  refine (F.aux_sym_81 (aux_lem_2433 π).aux_sym_81 id).trans (le_trans ?_ (F.aux_sym_81 aux_lem_5407.aux_sym_81 id))
  have key := sum_le_lem_158 h (fun v b => cond b (π v) v) en (fun _ => β) (fun _ => 4) (fun S _ => ?_) F hF
  · have aux_sym_5417 : ∀ m : ℕ, Real.log (Fintype.card (Fin (2 ^ m))) = m * Real.log 2 := fun m => by simp
    simp only [F.aux_decl_662, aux_sym_5417, ← mul_assoc, ← sum_mul, id]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
    simpa only [mul_comm, Nat.cast_ofNat, ← mul_sum] using key
  · have h1 := Nat.mul_le_mul_left β (aux_iff_lem_1381 π S)
    have h2 := aux_sym_4200 S
    simp only [sum_const, nsmul_eq_mul, cond]
    norm_cast
    nlinarith

end aux_sym_4249.AuxNs389.AuxNs2204
