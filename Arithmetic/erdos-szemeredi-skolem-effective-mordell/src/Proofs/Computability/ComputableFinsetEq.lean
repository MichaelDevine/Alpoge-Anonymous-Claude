module
public import Proofs.NumberField.NumberFieldComputable3
public import Proofs.Computability.ComputableFinsetSum3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

theorem finset_eq_lem_157 (F : ℕ → ℕ) (m : ℕ) :
    (Finset.range m).sup F = Nat.rec (motive := fun _ => ℕ) 0 (fun k x => max (F k) x) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ih]

theorem computable_lem_508 {A : ℕ × ℕ × ℕ → ℕ} (hA : Computable A) :
    Computable fun p : ℕ × ℕ => finsetDef_100 (fun n d t => A (n, d, t)) p.1 p.2 := by
  have aux_sym_5024 : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => max (A (x.2.1, x.1.2, 0)) x.2.2 :=
    Primrec.nat_max.to_comp.comp
      (hA.comp ((Computable.fst.comp Computable.snd).pair
        ((Computable.snd.comp Computable.fst).pair (aux_sym_435 0))))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (σ := ℕ) Computable.fst (aux_sym_435 0) aux_sym_5024.to₂).of_eq fun p =>
    (finset_eq_lem_157 (fun n => A (n, p.2, 0)) p.1).symm

theorem aux_lem_2698 : computableDef_45 := by
  intro A aux_sym_9065 hA aux_sym_10160
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have he : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hc : Computable fun p : ℕ × ℕ × ℕ => aux_sym_9065 p.2.2 := aux_sym_10160.comp hd
  have hM : Computable fun p : ℕ × ℕ × ℕ => finsetDef_100 (fun n d t => A (n, d, t)) p.1 p.2.2 :=
    ((computable_lem_508 hA).comp (hn.pair hd)).of_eq fun _ => rfl
  have hq : Computable fun p : ℕ × ℕ × ℕ => 2 * (p.1 ^ 2 + 2) :=
    aux_sym_828 (aux_sym_435 2) (aux_sym_10502 (aux_lem_67 hn (aux_sym_435 2)) (aux_sym_435 2))
  have hE : Computable fun p : ℕ × ℕ × ℕ =>
      2 * aux_sym_9065 p.2.2 * (2 * (p.1 ^ 2 + 2) * (p.1 + 1 + p.1 * p.2.1) + finsetDef_100 (fun n d t => A (n, d, t)) p.1 p.2.2) +
        (aux_sym_9065 p.2.2 * (2 * (p.1 ^ 2 + 2) * p.1 * p.2.1)) ^ 2 :=
    aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_435 2) hc) (aux_sym_10502 (aux_sym_828 hq (aux_sym_10502 (aux_sym_10502 hn (aux_sym_435 1)) (aux_sym_828 hn he))) hM))
      (aux_lem_67 (aux_sym_828 hc (aux_sym_828 (aux_sym_828 hq hn) he)) (aux_sym_435 2))
  exact hE.of_eq fun p => by rw [auxDef_10265]

end aux_sym_5167.AuxNs191.AuxNs380
