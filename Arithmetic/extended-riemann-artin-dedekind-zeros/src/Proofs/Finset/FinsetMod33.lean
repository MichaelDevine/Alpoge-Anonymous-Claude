module

public import Proofs.Topology.FilterFinsetSum4
public import Proofs.Finset.FinsetCardSum74
import Proofs.LinearMap.LinearMapFinsetSumLe2

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs389.AuxNs2204

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y]
  [DecidableEq Y]

def aux_sym_6637 (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem aux_lem_2433 (π : Equiv.Perm V) :
    AuxNs2818 (aux_sym_6637 π Y) (aux_decl_662 (fun v b => cond b (π v) v) fun _ => Y) := by
  refine AuxNs2818.aux_sym_60 (fun v x => if π v = v → x.2 = x.1 then 1 else 0)
    (fun v x e => if e = v then x.2 else x.1) fun x => ?_
  simp only [aux_sym_6637, aux_decl_662, cond_false, cond_true, if_pos, Int.cast_ite, Int.cast_one,
    Int.cast_zero, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one]
  congr 1
  grind

omit [DecidableEq V] [Fintype Y] in
theorem aux_eq_lem_876 (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) :
    aux_sym_9569 n (aux_sym_6637 π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = aux_sym_6637 π W x := by
  simp only [aux_sym_9569, aux_sym_6637, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem aux_iff_lem_1381 (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  classical
  have key (T : V → Prop) [DecidablePred T] : #{v | ¬ (T v ↔ T (π v))} ≤ 2 * #{v | T v} := by
    have hc : #{v | T (π v)} = #{v | T v} := card_equiv π (by simp)
    refine (card_le_card fun v aux_sym_6589 => ?_).trans ((card_union_le {v | T v} {v | T (π v)}).trans ?_)
    · simp at aux_sym_6589 ⊢; tauto
    · omega
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem aux_lem_21260 {O : AuxNs5159} (h : ¬ HasStrictFourCycleDiagonalCost O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (aux_sym_4200 : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))})
    (π : Equiv.Perm V) :
    AuxNs3436 O (aux_sym_6637 π (Fin (2 ^ β))) (auxDef_167 en (Fin (2 ^ 4))) := by
  refine AuxNs3436.aux_lem_24432 aux_lem_30369 aux_ne_zero_lem_978 fun F hF => ?_
  have hc := sum_le_lem_158 h (fun v b => cond b (π v) v) en (fun _ => (β : ℝ)) (fun _ => 4)
    (fun S _ => ?_) F hF
  · have h1 := F.aux_sym_81 (aux_lem_2433 (Y := Fin (2 ^ β)) π).aux_sym_81 id
    have h2 := F.aux_sym_81 (aux_lem_5407 (en := en) (Y := Fin (2 ^ 4))).aux_sym_81 id
    rw [F.aux_decl_662] at h1 h2
    simp only [← sum_mul, ← mul_sum, id, cond_false, cond_true, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow] at h1 h2 hc
    nlinarith [Real.log_nonneg one_le_two]
  · simp only [sum_const, nsmul_eq_mul, cond_false, cond_true]
    norm_cast
    nlinarith [aux_iff_lem_1381 π S, aux_sym_4200 S]

end aux_sym_4249.AuxNs389.AuxNs2204
