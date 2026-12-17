import Proofs.Computability.Computable137
import Proofs.Computability.ComputableFinsetSum12
import Proofs.Computability.LogComputableLe3
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167
section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

theorem computable_lem_294 (hN : Computable N) (ht : Computable t) : Computable fun a => aux_decl_895 (N a) (t
    a) :=
  (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 24) hN) (aux_sym_10502 hN (aux_sym_435 1))) (aux_sym_10502 ht (aux_sym_435 1))).of_eq fun _ => rfl

theorem computable_lem_800 (hN : Computable N) (ht : Computable t) : Computable fun a => aux_decl_916 (N
    a) (t a) :=
  (aux_lem_67 (computable_lem_294 hN ht) (aux_sym_435 2)).of_eq fun _ => rfl

theorem computable_lem_129 (hN : Computable N) (hq : Computable q) : Computable fun a => aux_sym_949 (N a) (q
    a) :=
  (aux_sym_10502 (AuxNs6450.log_computable_lem_4.comp (aux_sym_828 (aux_sym_828 (aux_sym_435 8) (aux_sym_10502 hq (aux_sym_435 1))) hN)) (aux_sym_435
      1)).of_eq
    fun _ => rfl

theorem computable_lem_492 (hN : Computable N) (hq : Computable q) : Computable fun a => aux_decl_749 (N
    a) (q a) :=
  have hb := computable_lem_129 hN hq
  (aux_sym_10502 (aux_sym_10502 hN (aux_sym_828 (aux_sym_10502 hb (aux_sym_435 1)) hN)) hb).of_eq fun _ => rfl

theorem computable_lem_52 (hN : Computable N) (hq : Computable q) : Computable fun a => aux_decl_901 (N
    a) (q a) :=
  (aux_sym_10502 (aux_sym_10502 (computable_lem_129 hN hq) (aux_sym_828 (aux_sym_435 2) (computable_lem_492 hN hq))) (aux_sym_435
      4)).of_eq fun _ => rfl

theorem computable_lem_311 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => aux_sym_9521 (N a) (q a) (t a) :=
  (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 16) hN) (computable_lem_52 hN hq)) (aux_sym_10502 ht (aux_sym_435 1))).of_eq fun _ => rfl

theorem computable_lem_855 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => aux_sym_10064 (N a) (q a) (t a) :=
  (computable_lem (aux_lem_67 (aux_sym_435 4) (computable_lem_7 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (computable_lem_311 hN hq ht) (aux_sym_435 3))
    (computable_lem_129 hN hq)) (aux_sym_435 1)) (aux_sym_435 2))) (aux_sym_435 1)).of_eq fun _ => rfl

theorem computable_lem_162 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => aux_sym_5748 (N a) (q a) (d a) (t a) :=
  (aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 2) hd) (aux_lem_67 hN (aux_sym_435 2)))
    (aux_sym_10502 (computable_lem_311 hN hq ht) (computable_lem_52 hN hq))) (aux_sym_435 1)).of_eq fun _ => rfl

theorem computable_lem_618 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => aux_decl_672 (N a) (q a) (d a) (t a) :=
  have hm := computable_lem_855 hN hq ht
  (aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_10502 (aux_sym_828 (aux_sym_435 4) hm) (aux_sym_435 4)) (aux_sym_10502 hm (aux_sym_435 1)))
    (aux_sym_10502 (computable_lem_800 hN ht) (aux_sym_435 1))) (aux_sym_828 (aux_sym_435 8) (computable_lem_162 hN hq hd ht))) (aux_sym_435
        5)).of_eq
    fun _ => rfl

theorem computable_lem_418 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => aux_sym_9509 (N a) (q a) (d a) (t a) :=
  (aux_sym_828 hd (aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_10502 (computable_lem_855 hN hq ht) (aux_sym_435 1)) hN)
    (aux_sym_10502 (computable_lem_311 hN hq ht) (computable_lem_52 hN hq))) (aux_sym_435 1))).of_eq fun _ => rfl

theorem computable_lem_445 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => aux_decl_663 (N a) (q a) (d a) (t a) :=
  (aux_sym_828 (aux_sym_828 hN (aux_sym_10502 (computable_lem_311 hN hq ht) (computable_lem_52 hN hq))) (computable_lem_618 hN hq
      hd ht)).of_eq
    fun _ => rfl

theorem computable_lem_651 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => aux_decl_847 (N a) (q a) (t a) :=
  (aux_sym_828 (aux_sym_828 (computable_lem_311 hN hq ht) hN) (computable_lem_800 hN ht)).of_eq fun _ => rfl

theorem computable_lem_839 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => aux_decl_701 (N a) (q a) (d a) (t a) :=
  have hm := computable_lem_855 hN hq ht
  have hD := computable_lem_445 hN hq hd ht
  (aux_sym_10502 (aux_lem_67 (aux_sym_10502 (aux_sym_10502 hD (aux_sym_828 (aux_sym_435 2) hm)) (aux_sym_435 4)) (aux_sym_10502 (aux_sym_828 (aux_sym_435 4) hm) (aux_sym_435 2)))
    (aux_sym_828 (aux_sym_10502 hm (aux_sym_435 1)) hD)).of_eq
    fun _ => rfl

theorem computable_lem_584 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) : Computable fun a => aux_decl_753 (N a) (q a) (d a) (t a) (u a) :=
  have hT := computable_lem_618 hN hq hd ht
  have hA := computable_lem_162 hN hq hd ht
  (aux_sym_828 (aux_sym_828 (aux_sym_828 hd hN) (aux_sym_10502 hu (aux_sym_435 1)))
    (aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_435 2) hT) (aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_435 2) hA) (computable_lem_418 hN hq hd
        ht))
      (aux_sym_828 (aux_sym_435 2) hA))) hT) (aux_sym_828 (aux_sym_828 (aux_sym_435 2) (computable_lem_839 hN hq hd ht))
          hN))).of_eq fun _ => rfl

theorem computable_lem_30 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => aux_decl_917 (N a) (q a) (t a) :=
  (aux_sym_828 hq (aux_lem_67 (aux_sym_10502 (computable_lem_800 hN ht) (aux_sym_435 1)) hN)).of_eq fun _ => rfl

theorem computable_lem_34 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => aux_sym_10538 (N a) (q a) (d a) (t a) :=
  have hA := computable_lem_162 hN hq hd ht
  (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_435 4) hA) (computable_lem_418 hN hq hd ht)) (aux_sym_828 (aux_sym_435 4) hA))
    (aux_sym_828 (aux_sym_828 (computable_lem_651 hN hq ht) (computable_lem_30 hN hq ht))
      (aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_435 8) hd) hN) (aux_sym_435 8)))) (aux_sym_828 (aux_sym_435 4) hN)) (aux_sym_435
          4)).of_eq fun _ => rfl

end Constants

theorem aux_lem_15157 (N q d t u j : ℕ) : aux_decl_731 N q d t u (j + 1) =
    Nat.rec (motive := fun _ => ℕ) (d * aux_decl_701 N q d t)
      (fun _ x => x + aux_decl_701 N q d t + (d - 1) * (4 * (x + aux_decl_701 N q d t) + 2 + aux_decl_753 N q d t
          u)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show aux_decl_731 N q d t u (j + 1 + 1) = aux_decl_731 N q d t u (j + 1) + aux_decl_701 N q d t +
      (d - 1) * (4 * (aux_decl_731 N q d t u (j + 1) + aux_decl_701 N q d t) + 2 + aux_decl_753 N q d t u) from rfl, ih]

section Degrees
variable {α : Type} [Primcodable α] {N q d t u j : α → ℕ}

theorem computable_lem_522 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => aux_decl_731 (N a) (q a) (d a) (t a) (u a) (j a) := by
  have hK := computable_lem_839 hN hq hd ht
  have hC := computable_lem_584 hN hq hd ht hu
  have aux_sym_5024 : Computable fun x : (α × ℕ) × ℕ × ℕ =>
      x.2.2 + aux_decl_701 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) +
        (d x.1.1 - 1) * (4 * (x.2.2 + aux_decl_701 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1)) + 2 +
          aux_decl_753 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) (u x.1.1)) :=
    have f1 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have e2 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    aux_sym_10502 (aux_sym_10502 e2 (hK.comp f1)) (aux_sym_828 (computable_lem (hd.comp f1) (aux_sym_435 1))
      (aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_435 4) (aux_sym_10502 e2 (hK.comp f1))) (aux_sym_435 2)) (hC.comp f1)))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd
    (aux_sym_828 (hd.comp Computable.fst) (hK.comp Computable.fst)) aux_sym_5024.to₂
  refine (Computable.nat_casesOn hj (aux_sym_435 0) hrec.to₂).of_eq fun a => ?_
  generalize j a = n
  cases n with
  | zero => rfl
  | succ n => exact (aux_lem_15157 (N a) (q a) (d a) (t a) (u a) n).symm

theorem computable_lem_504 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => aux_decl_1010 (N a) (q a) (d a) (t a) (u a) (j a) :=
  (aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_435 4) (aux_sym_10502 (computable_lem_522 hN hq hd ht hu (computable_lem hj (aux_sym_435 1)))
    (computable_lem_839 hN hq hd ht))) (aux_sym_435 2)) (computable_lem_584 hN hq hd ht hu)).of_eq fun _ => rfl

theorem computable_lem_837 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) : Computable fun a => aux_decl_965 (N a) (q a) (d a) (t a) (u a) :=
  (aux_lem_67 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502
      (aux_sym_10502
    (aux_sym_10502 (aux_sym_10502 hN hq) hd) ht) hu) (computable_lem_855 hN hq ht)) (computable_lem_800 hN ht))
    (computable_lem_162 hN hq hd ht)) (computable_lem_618 hN hq hd ht)) (computable_lem_418 hN hq hd ht))
    (computable_lem_651 hN hq ht)) (computable_lem_445 hN hq hd ht)) (computable_lem_839 hN hq hd ht))
    (computable_lem_584 hN hq hd ht hu)) (computable_lem_522 hN hq hd ht hu (aux_sym_10502 hd (aux_sym_435 1))))
    (computable_lem_504 hN hq hd ht hu (aux_sym_10502 hd (aux_sym_435 1)))) (computable_lem_34 hN hq hd ht))
    (computable_lem_30 hN hq ht)) (aux_sym_435 10)) (aux_sym_435 8)).of_eq fun _ => rfl

end Degrees

theorem aux_lem_28300 : computableDef_22 := by
  intro B cF hB hcF
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hk := computable_lem_837 hN hq hd ht hu
  exact (aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_10502 (hB.comp (aux_sym_828 (aux_sym_435 5) (aux_lem_67 hk (aux_sym_435 2)))) (aux_sym_435 1)) (aux_sym_10502 hcF
      (aux_sym_435 1)))
    (aux_sym_10502 hu (aux_sym_435 1))) (aux_sym_828 (aux_sym_828 (aux_sym_435 6) (aux_lem_67 hd (aux_sym_435 2))) (aux_lem_67 hN (aux_sym_435
        2)))).of_eq fun _ => rfl

end aux_sym_4781.AuxNs4098
