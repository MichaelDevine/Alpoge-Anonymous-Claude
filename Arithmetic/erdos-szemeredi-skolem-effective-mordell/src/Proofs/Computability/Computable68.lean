module
public import Proofs.NumberField.NumberFieldComputable3
public import Proofs.Computability.ComputableFinsetSum3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

section Choose
variable {α : Type} [Primcodable α]

private theorem computable_lem_683 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).choose 2 :=
  (computable_lem_7 (aux_sym_828 hf (computable_lem hf (aux_sym_435 1))) (aux_sym_435 2)).of_eq fun a => (Nat.choose_two_right (f a)).symm

end Choose

theorem aux_lem_23225 : computableDef_112 := by
  intro A hA
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have aux_sym_6589 : Computable fun p : ℕ × ℕ × ℕ => A (p.1 + 1, p.1 + 1, p.2.1, 2 * p.2.2 + 1) :=
    hA.comp ((aux_sym_10502 hn (aux_sym_435 1)).pair ((aux_sym_10502 hn (aux_sym_435 1)).pair (hd.pair (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) ht) (aux_sym_435 1)))))
  exact (aux_sym_10502 (aux_sym_10502 (aux_sym_435 1) hd) (aux_sym_828 (aux_sym_828 hn hd) (aux_sym_10502 (aux_sym_10502 (aux_sym_435 3) hd)
    (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 hn (aux_sym_435 1)) aux_sym_6589) (aux_sym_828 hd (aux_sym_10502 (aux_sym_10502 hn (aux_sym_435 2)) aux_sym_6589)))))).of_eq fun _ => rfl

theorem aux_lem_4191 : computableDef_151 := by
  intro A hA
  have hk : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have aux_sym_6589 : Computable fun p : ℕ × ℕ × ℕ => A (p.1 + 1, p.2.1, p.2.2) :=
    hA.comp ((aux_sym_10502 hk (aux_sym_435 1)).pair (hd.pair ht))
  exact (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_828 aux_sym_6589 (aux_sym_10502 hk (aux_sym_435 1))) (aux_sym_828 hk hd))
    (aux_sym_828 (aux_sym_828 (aux_sym_435 2) hk) (aux_sym_10502 hk (aux_sym_435 2)))) (aux_sym_435 1)).of_eq fun _ => rfl

theorem aux_lem_18893 : computableDef_144 := by
  intro A hA
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have aux_sym_6589 : Computable fun p : ℕ × ℕ × ℕ => A (p.1, p.2.1, (p.2.2 + 1) * (p.1.choose 2 + 1)) :=
    hA.comp (hn.pair (hd.pair (aux_sym_828 (aux_sym_10502 ht (aux_sym_435 1)) (aux_sym_10502 (computable_lem_683 hn) (aux_sym_435 1)))))
  exact (aux_sym_10502 aux_sym_6589 (aux_sym_828 (aux_sym_828 (aux_sym_435 2) hn) hn)).of_eq fun _ => rfl

theorem aux_lem_22212 : computableDef_120 := by
  intro A hA
  refine ⟨?_, ?_⟩
  · have hn : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
    have hd : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
    have aux_sym_6589 : Computable fun p : ℕ × ℕ => A (p.1, p.2, 0) := hA.comp (hn.pair (hd.pair (aux_sym_435 0)))
    exact (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 aux_sym_6589 (aux_sym_828 (aux_sym_10502 (computable_lem_683 hn) (aux_sym_435 1))
      (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) hn) (aux_sym_435 1)))) hn) (aux_sym_435 1)).of_eq fun _ => rfl
  · have aux_sym_6589 : Computable fun n : ℕ => A (n, 1, 0) := hA.comp (Computable.id.pair ((aux_sym_435 1).pair (aux_sym_435 0)))
    exact (aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) aux_sym_6589) (computable_lem_683 Computable.id)) (aux_sym_435 1)).of_eq fun _ => rfl

end aux_sym_5167.AuxNs191.AuxNs380
