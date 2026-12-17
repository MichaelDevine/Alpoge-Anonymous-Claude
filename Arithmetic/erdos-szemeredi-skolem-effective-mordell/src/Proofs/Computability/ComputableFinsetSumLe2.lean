import Proofs.General.AuxLeLemmas3
import Proofs.General.AuxLeLemmas32
import Proofs.General.AuxLemmas556
import Proofs.Finset.FinsetLe

namespace aux_sym_5167.AuxNs2305.AuxNs3864

open aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs5683 aux_sym_5167.aux_sym_6953.AuxNs110 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2305.AuxNs6858 AuxNs4304
open aux_sym_5167.AuxNs2876 (auxDef_11990 aux_le_lem_2620)

variable {m m' c b x : ℕ}

theorem aux_le_lem_8036 (h : m ≤ m') (i b : ℕ) : (ack m)^[i] b ≤ (ack m')^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ack_mono_right m ih).trans (ack_mono_left _ h)

theorem aux_lem_22480 (hm : 4 ≤ m) : aux_sym_8606 (ack m)^[5] :=
  ⟨(ack_mono_right m).iterate 5, fun b => (aux_le_lem_2620 b).trans (aux_le_lem_8036 hm 5 b)⟩

theorem aux_le_lem_10349 (hm : 4 ≤ m) (hx : x ≤ ((ack m)^[5])^[c] b) (hc : c ≤ 10 ^ 9) : x ≤ (ack (m + 1))^[5] b :=
  have h := aux_lem_22480 hm
  hx.trans ((h.aux_le_lem_5661 (h.up (hc.trans (h.aux_le_lem_152 b)) (by omega))).trans
    (aux_le_lem_2857 hm (fun _ => le_rfl) b))

theorem aux_le_lem_2231 (k : ℕ) : E.aux_sym_9577 k ≤ (ack 5)^[5] k := by
  have h := aux_lem_22480 (le_refl 4)
  have small : E.AuxNs6786.AuxNs1162 0 (k + 20) 0 k :=
    E.AuxNs6786.aux_lem_13695 (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have h₁ : E.aux_sym_9577 k ≤ ack 4 (8 + (k + 20 + 130)) :=
    le_trans (E.AuxNs6786.aux_lem_15451 (by omega) small) (aux_le_lem_10278 8 (k + 20 + 130))
  have h₂ : k + 158 ≤ ((ack 4)^[5])^[2 + 1] k := h.aux_sym_266 (h.aux_sym_582 2 k) (aux_le_lem_6237 h (by omega) le_rfl)
  have h₃ : ∀ t, ack 4 t ≤ (ack 4)^[5] t := fun t => Function.id_le_iterate_of_id_le
    (fun s => (lt_ack_right 4 s).le) 4 (ack 4 t)
  refine aux_le_lem_10349 le_rfl (c := 2 + 1 + 1) (h₁.trans ?_) (by omega)
  rw [show 8 + (k + 20 + 130) = k + 158 by omega]
  exact aux_lem_2614 h h₃ h₂

theorem aux_le_lem_3453 (t : ℕ) : auxDef_11990 t ≤ (ack 10)^[5] t := aux_le_lem_872 aux_le_lem_2620 6 t

theorem aux_le_lem_1578 (t : ℕ) : finsetSumDef_94 (finsetSumDef_90 aux_sym_4217) t ≤ (ack 14)^[5] t := by
  have h := aux_lem_22480 (show 4 ≤ 10 by omega)
  have base : ∀ b, auxDef_11990 b + ∑ j ∈ Finset.range (b + 1), finsetSumDef_90 aux_sym_4217 j ≤ (ack 11)^[5] b :=
    fun b => aux_le_lem_10349 (by omega) (h.aux_sym_266 (h.up (i := 1) (aux_le_lem_3453 b) (by omega))
      (aux_lem_504 h (n := 2 + 1) 4992 (h.aux_sym_266 (h.aux_sym_582 2 b) (aux_le_lem_6237 h (by omega) le_rfl)) fun _ hi =>
        aux_le_lem_7482 h (fun _ _ _ hx hy => h.up (aux_le_lem_512 h hx hy) (by omega)) hi)) (by omega)
  have h₁ := aux_le_lem_2857 (by omega) base
  have h₂ := aux_le_lem_2857 (by omega) h₁
  have h₃ := aux_le_lem_2857 (by omega) h₂ t
  rwa [finsetSumDef_94, Function.iterate_succ_apply' aux_sym_1727, Function.iterate_succ_apply' aux_sym_1727, Function.iterate_one]

section
variable {H S G G₁ : ℕ → ℕ} {n y z u : ℕ} (h : aux_sym_8606 H)
include h

theorem aux_le_lem_7324 (hS : auxDef_8520 H b 4 S) (hB : auxDef_8520 H b 1 E.aux_sym_9577) (hG : auxDef_8520 H b 1 G) (hG₁ : auxDef_8520 H b 1 G₁)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    auxDef_9660 S G G₁ x y z u ≤ H^[n + 6806] b := by
  unfold auxDef_9660
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hS
    | apply hB | apply hG | apply hG₁ | apply aux_le_lem_5676 h | apply aux_le_lem_3003 h
    | apply aux_le_lem_4591 h | apply aux_le_lem_10251 h | apply aux_le_lem_1336 h
    | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_7691 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) : auxDef_977 x y ≤ H^[n + 604] b := by
  unfold auxDef_977 aux_decl_928
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega)
    | apply aux_le_lem_4277 h | apply aux_le_lem_7755 h | apply aux_le_lem_2656 h | apply h.aux_sym_266 | apply h.aux_sym_351

end

theorem aux_le_lem_9979 (g n : ℕ) : auxDef_977 g n ≤ ack 6 (g + n + 5) := by
  rw [Nat.add_comm]
  exact (aux_le_lem_10349 le_rfl (aux_le_lem_7691 (aux_lem_22480 le_rfl) (n := 0) (Nat.le_add_right g n)
    (Nat.le_add_left n g)) (by omega)).trans (aux_le_lem_1409 5 5 _)

theorem aux_le_lem_7645 (g n M d : ℕ) : auxDef_1289 g n M d ≤ ack 16 (g + n + M + d + 5) := by
  have h := aux_lem_22480 (show 4 ≤ 14 by omega)
  have le : ∀ {t : ℕ}, t ≤ g + n + M + d → t ≤ ((ack 14)^[5])^[0] (g + n + M + d) := id
  rw [Nat.add_comm]
  refine (aux_le_lem_10349 (by omega) (aux_le_lem_7324 h (fun _ _ hx => ?_)
    (aux_lem_2614 h fun t => (aux_le_lem_2231 t).trans (aux_le_lem_8036 (by omega) 5 t))
    (aux_lem_2614 h fun t => (aux_le_lem_3453 t).trans (aux_le_lem_8036 (by omega) 5 t))
    (aux_lem_2614 h fun t => (aux_le_lem_2857 (m := 11) (by omega) (aux_le_lem_2857 (by omega) aux_le_lem_3453) t).trans
      (aux_le_lem_8036 (by omega) 5 t))
    (le (by omega)) (le (by omega)) (le (by omega)) (le (by omega))) (by omega)).trans (aux_le_lem_1409 15 5 _)
  exact h.aux_sym_351 (aux_le_lem_6237 h (by omega) (by omega)) (h.up (aux_lem_2614 h aux_le_lem_1578 hx) (by omega))

theorem computable_lem_351 : Computable₂ auxDef_977 :=
  computable_lem_411 computable_lem_379 (.const 4) computable_lem_583

theorem aux_lem_2904 : numberFieldMatrixFinrankDef_7 auxDef_977 fun g n M d => ack 16 (g + n + M + d + 5) := fun g n =>
  ⟨(aux_lem_28530 g n).1, fun M hM hd d τ hτ L _ _ i y hL hy =>
    ((aux_lem_28530 g n).2 M hM hd d τ hτ L i y hL hy).trans
      (add_le_add le_rfl (Nat.cast_le.2 (aux_le_lem_7645 g n M d)))⟩

end aux_sym_5167.AuxNs2305.AuxNs3864
