module
public import Proofs.Matrix.MatrixSubmoduleLinearMap50

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open Fintype (card)
noncomputable section
variable {S : Type} [Fintype S] {D lo hi : ℕ}

def sumDef_100 : {B : ℕ} → (Fin B → S → S → aux_sym_7418) → (S → aux_sym_7418) → S → aux_sym_7418
  | 0, _, v => v
  | _ + 1, aux_sym_2464, v => fun s => ∑ s', aux_sym_2464 0 s s' * sumDef_100 (fun c => aux_sym_2464 c.succ) v s'

lemma sum_eq_lem_704 {B : ℕ} (aux_sym_2464 : Fin (B + 1) → S → S → aux_sym_7418) (v : S → aux_sym_7418) (s : S) :
    sumDef_100 aux_sym_2464 v s = ∑ s', aux_sym_2464 0 s s' * sumDef_100 (fun c => aux_sym_2464 c.succ) v s' := rfl

lemma sum_eq_lem_494 {B : ℕ} (u : S → aux_sym_7418) (aux_sym_2464 : Fin (B + 1) → S → S → aux_sym_7418) (v : S → aux_sym_7418) :
    ∑ s, u s * sumDef_100 aux_sym_2464 v s = ∑ s', (∑ s, u s * aux_sym_2464 0 s s') * sumDef_100 (fun c => aux_sym_2464 c.succ) v s' := by
  simp only [sum_eq_lem_704, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

lemma sum_eq_lem_457 {n : ℕ} (G : (Fin (n + 1) → S) → aux_sym_7418) :
    ∑ sg, G sg = ∑ s, ∑ sg : Fin n → S, G (Fin.cons s sg) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => S) _ _ fun _ => rfl).symm

lemma sum_prod_lem_9 {B : ℕ} (u : S → aux_sym_7418) (aux_sym_2464 : Fin B → S → S → aux_sym_7418) (v : S → aux_sym_7418) :
    ∑ sg : Fin (B + 1) → S, u (sg 0) * v (sg (.last B)) * ∏ c, aux_sym_2464 c (sg c.castSucc) (sg c.succ) =
      ∑ s, u s * sumDef_100 aux_sym_2464 v s := by
  induction B generalizing u with
  | zero => rw [sum_eq_lem_457]; simp [sumDef_100]
  | succ B ih =>
    rw [sum_eq_lem_494, ← ih, sum_eq_lem_457, sum_comm]
    refine sum_congr rfl fun sg _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    simp only [Fin.prod_univ_succ, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, Fin.castSucc_zero,
      ← Fin.succ_castSucc]
    ring

lemma aux_lem_32814 {B : ℕ} {aux_sym_2464 : Fin B → S → S → aux_sym_7418} {v : S → aux_sym_7418} (h : ∀ c s s', AuxNs6840 lo hi (aux_sym_2464 c s s'))
    (aux_sym_6589 : ∀ s, AuxNs6840 lo hi (v s)) (s : S) : AuxNs6840 lo hi (sumDef_100 aux_sym_2464 v s) := by
  induction B generalizing s with
  | zero => exact aux_sym_6589 s
  | succ B ih => exact AuxNs6840.aux_sym_39 fun s' _ => (h 0 s s').mul (ih (fun c => h c.succ) s')

lemma le_of_card_lem_18 {B g m : ℕ} {aux_sym_2464 : Fin B → S → S → aux_sym_7418} {v : S → aux_sym_7418} (hS : card S ≤ 2 ^ g)
    (h : ∀ c s s', aux_sym_2804 D (aux_sym_2464 c s s') ≤ 2 ^ m) (aux_sym_6589 : ∀ s, aux_sym_2804 D (v s) ≤ 2 ^ m) (s : S) :
    aux_sym_2804 D (sumDef_100 aux_sym_2464 v s) ≤ 2 ^ (B * (g + m) + m) := by
  induction B generalizing s with
  | zero => simpa [sumDef_100] using aux_sym_6589 s
  | succ B ih =>
    calc aux_sym_2804 D (sumDef_100 aux_sym_2464 v s)
        ≤ ∑ s', aux_sym_2804 D (aux_sym_2464 0 s s' * sumDef_100 (fun c => aux_sym_2464 c.succ) v s') := sum_le_of_finset_lem_74 _ _
      _ ≤ 2 ^ (g + (m + (B * (g + m) + m))) :=
        sum_le_of_card_lem_5 hS fun s' => aux_le_lem_2103 (h 0 s s') (ih (fun c => h c.succ) s')
      _ = 2 ^ ((B + 1) * (g + m) + m) := by congr 1; ring

end
end aux_sym_4249.AuxNs385
