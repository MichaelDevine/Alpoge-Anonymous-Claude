module
public import Proofs.Computability.ComputableFinsetCard

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

namespace AuxNs4992

private theorem computable_lem_313 {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec (fun x => f x + g x) :=
  Primrec.nat_add.comp hf hg

private theorem computable_lem_463 {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec (fun x => f x * g x) :=
  Primrec.nat_mul.comp hf hg

private theorem computable_lem_126 {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x ^ 3) :=
  (computable_lem_463 (computable_lem_463 hf hf) hf).of_eq fun x => by ring

private theorem computable_lem_506 {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x ^ 2) :=
  (computable_lem_463 hf hf).of_eq fun x => by ring

private theorem computable_lem_762 {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x + 1) :=
  computable_lem_313 hf (Primrec.const 1)

end AuxNs4992

open AuxNs4992 in
theorem aux_lem_26965 : AuxNs4992 := by
  refine ⟨?_, ?_⟩
  · have h_step_35130 : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
    have h_step_29447 : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
    exact computable_lem_313 (computable_lem_762 h_step_29447)
      (computable_lem_463 (Primrec.const 2400)
        (computable_lem_506 (computable_lem_463 (computable_lem_762 h_step_35130) (computable_lem_126 h_step_29447))))
  · have h_step_35130 : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
    have hbase : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
    have hshift : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
    exact computable_lem_313 hshift
      (computable_lem_463 (Primrec.const 2)
        (computable_lem_463 (computable_lem_463 (computable_lem_762 h_step_35130) (computable_lem_126 hshift))
          (computable_lem_506 hbase)))

end aux_sym_5167.AuxNs3164.AuxNs3439
