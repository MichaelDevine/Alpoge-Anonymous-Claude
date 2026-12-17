import Proofs.MvPolynomial.MvpolyPrimeLog8
import Proofs.Computability.Computable131
import Proofs.General.AuxLemmas1332

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191

def computableDef_111 : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => auxDef_10364 B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => auxDef_3812 (auxDef_10364 B) a.1 a.2)

theorem log_le_lem_192 (m : ℕ) : Nat.log 2 (m + 1) =
    if 2 ^ (Nat.log 2 m + 1) ≤ m + 1 then Nat.log 2 m + 1 else Nat.log 2 m := by
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : 2 ^ Nat.log 2 m ≤ m + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.pow_log_le_self 2 hm.ne').trans (Nat.le_succ m)
  split_ifs with h
  · refine Nat.log_eq_of_pow_le_of_lt_pow h ?_
    have e : m + 1 = 2 ^ (Nat.log 2 m + 1) := le_antisymm (by omega) h
    rw [e, pow_succ 2 (Nat.log 2 m + 1)]
    have : 0 < 2 ^ (Nat.log 2 m + 1) := by positivity
    omega
  · exact Nat.log_eq_of_pow_le_of_lt_pow hle (by omega)

theorem log_computable_lem_3 : Primrec (Nat.log 2) := by
  have aux_sym_5406 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hs : Primrec₂ fun (m acc : ℕ) => if 2 ^ (acc + 1) ≤ m + 1 then acc + 1 else acc :=
    Primrec.ite (Primrec.nat_le.comp
        (aux_sym_5406.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd))
        (Primrec.succ.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd) Primrec.snd
  refine Primrec.of_eq (Primrec.nat_rec₁ 0 hs) fun m => ?_
  induction m with
  | zero => simp
  | succ m ih =>
    rw [log_le_lem_192, ← ih]

theorem computable_lem_142 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem computable_lem_457 {α : Type} [Primcodable α] {n d t : α → ℕ} (hn : Computable n)
    (hd : Computable d) (ht : Computable t) : Computable fun a => auxDef_325 (n a) (d a) (t a) := by
  have he : Computable fun a => auxDef_12719 (n a) (d a) (t a) :=
    aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 32) hn) (aux_lem_67 hd (aux_sym_435 2))) (aux_sym_10502 ht (aux_sym_435 1))
  have hK : Computable fun a => auxDef_5366 (n a) (d a) (t a) :=
    aux_sym_828 (aux_sym_828 (computable_lem_142 hd (aux_sym_435 1)) (aux_sym_10502 hn (aux_sym_435 2))) (aux_sym_10502 he (aux_sym_435 1))
  have hE : Computable fun a => auxDef_13050 (2 * (n a - 1)) (auxDef_12719 (n a) (d a) (t a)) :=
    have hS := aux_sym_828 (aux_sym_435 2) (computable_lem_142 hn (aux_sym_435 1))
    aux_lem_67 (aux_sym_10502 (aux_sym_10502 he hS) (aux_sym_435 4)) (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) hS) (aux_sym_435 2))
  have hh : Computable fun a => auxDef_12712 (n a) (d a) (t a) :=
    aux_sym_10502 (aux_sym_10502 hE hK) (aux_sym_828 (aux_sym_435 4) hn)
  exact aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_435 6) hh) he) (aux_sym_828 (aux_sym_435 8) (aux_sym_10502 hd (aux_sym_435 2)))

theorem computable_lem_606 {α : Type} [Primcodable α] {B : ℕ → ℕ} (aux_sym_519 : Computable B)
    {n d t : α → ℕ} (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => auxDef_10364 B (n a) (d a) (t a) := by
  have hk := computable_lem_457 hn hd ht
  have hB : Computable fun a => B (auxDef_325 (n a) (d a) (t a)) := aux_sym_519.comp hk
  have hL : Computable fun a =>
      auxDef_4321 (B (auxDef_325 (n a) (d a) (t a))) (B (auxDef_325 (n a) (d a) (t a))) (auxDef_325 (n a) (d a)
          (t a)) :=
    aux_sym_828 (aux_sym_10502 (aux_sym_10502 hB hB) (aux_sym_435 1)) (aux_lem_67 (aux_sym_10502 hk (aux_sym_435 1)) (aux_sym_435 2))
  exact aux_sym_828 (aux_sym_10502 hL (aux_sym_435 1)) (aux_lem_67 (aux_sym_10502 hd (aux_sym_435 2)) (aux_sym_435 2))

theorem aux_lem_25112 : computableDef_111 := by
  intro B aux_sym_519
  have h1 : Computable fun a : ℕ × ℕ × ℕ => a.1 := Computable.fst
  have h2 : Computable fun a : ℕ × ℕ × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun a : ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  refine ⟨computable_lem_606 aux_sym_519 h1 h2 h3, ?_⟩
  have hd : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have ht : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have hN : Computable fun a : ℕ × ℕ => logDef_85 a.1 a.2 :=
    aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_435 12) (aux_sym_10502 (log_computable_lem_3.to_comp.comp hd) (aux_sym_435 1)))
      (aux_lem_67 (aux_sym_10502 ht (aux_sym_435 1)) (aux_sym_435 2))) (aux_sym_435 2)
  have hT : Computable fun a : ℕ × ℕ => auxDef_2416 a.2 := aux_sym_10502 (aux_sym_828 (aux_sym_435 12) ht) (aux_sym_435 11)
  exact aux_sym_828 (aux_sym_10502 hd (aux_sym_435 4)) (aux_sym_10502 (computable_lem_606 aux_sym_519 hN hd hT)
    (aux_sym_828 (aux_sym_828 (aux_sym_435 8) (aux_sym_10502 hd (aux_sym_435 2))) (aux_sym_10502 ht (aux_sym_435 1))))

end aux_sym_4781.AuxNs6450
