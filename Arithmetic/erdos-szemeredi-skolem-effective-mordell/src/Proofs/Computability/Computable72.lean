module
public import Proofs.NumberField.NumberFieldComputable3
public import Proofs.Computability.ComputableFinsetSum3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

theorem aux_lem_26627 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (d t m : ℕ) : auxDef_7697 A (m + 1) d t =
    Nat.rec (motive := fun _ => ℕ) d
      (fun k x => max (d * (k + 3 + A (k + 2) (k + 3) d t)) (x * (2 + A (k + 2) (k + 3) d t))) m := by
  induction m with
  | zero => exact (by rw [auxDef_7697] : auxDef_7697 A 1 d t = d)
  | succ m ih => rw [auxDef_7697, ih]

theorem aux_lem_9376 : computableDef_119 := by
  intro A hA
  have hm : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have aux_sym_5024 : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ =>
      max (x.1.1.2.1 * (x.2.1 + 3 + A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2)))
        (x.2.2 * (2 + A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2))) := by
    have f1 : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have k : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
    have e : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    have aux_sym_6589 : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ =>
        A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2) :=
      hA.comp ((aux_sym_10502 k (aux_sym_435 2)).pair ((aux_sym_10502 k (aux_sym_435 3)).pair ((hd.comp f1).pair (ht.comp f1))))
    exact Primrec.nat_max.to_comp.comp (aux_sym_828 (hd.comp f1) (aux_sym_10502 (aux_sym_10502 k (aux_sym_435 3)) aux_sym_6589))
      (aux_sym_828 e (aux_sym_10502 (aux_sym_435 2) aux_sym_6589))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd (hd.comp Computable.fst) aux_sym_5024.to₂
  refine (Computable.nat_casesOn hm (aux_sym_435 0) hrec.to₂).of_eq fun p => ?_
  obtain ⟨n, d, t⟩ := p
  cases n with
  | zero => exact (by rw [auxDef_7697] : auxDef_7697 (fun n R d t => A (n, R, d, t)) 0 d t = 0).symm
  | succ m => exact (aux_lem_26627 (fun n R d t => A (n, R, d, t)) d t m).symm

end aux_sym_5167.AuxNs191.AuxNs380
