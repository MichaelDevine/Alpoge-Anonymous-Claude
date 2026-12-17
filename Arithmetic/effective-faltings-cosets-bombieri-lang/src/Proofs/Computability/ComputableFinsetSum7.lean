module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank22

@[expose] public section

namespace AuxNs3019

variable {α : Type} [Primcodable α]

private theorem computable_lem_529 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_lem_807 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_lem_787 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem finset_sum_lem_6 (f : ℕ → ℕ) (n : ℕ) :
    ∑ e ∈ Finset.range (n + 1), f e =
      Nat.rec (motive := fun _ => ℕ) (f 0) (fun k s => f (k + 1) + s) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, add_comm]

private theorem computable_sum_mem_lem_3 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun d => ∑ e ∈ Finset.range (d + 1), f e := by
  have step : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) => f (q.1 + 1) + q.2 :=
    computable_lem_529 (hf.comp (computable_lem_529 (Computable.fst.comp Computable.snd)
      (Computable.const 1))) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.id (Computable.const (f 0)) step).of_eq fun d =>
    (finset_sum_lem_6 f d).symm

private theorem computable_lem_616 : Computable₂ auxDef_7222 :=
  show Computable fun p : ℕ × ℕ =>
      3 ^ p.2 * (p.1 * (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1)) from
    computable_lem_807 (computable_lem_787 (Computable.const 3) Computable.snd)
      (computable_lem_807 Computable.fst
        (computable_lem_787
          (computable_lem_529
            (computable_lem_807
              (computable_lem_787 (Computable.const 2)
                (computable_lem_529 Computable.fst (Computable.const 1)))
              (computable_lem_787 (Computable.const 9)
                (computable_lem_807 Computable.fst Computable.snd)))
            (Computable.const 1))
          (computable_lem_529 Computable.fst (Computable.const 1))))

private theorem computable_lem_73 {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable (finsetSumDef_8 B) :=
  show Computable fun d => (d + 1) * (∑ e ∈ Finset.range (d + 1), B e 1 + 1) from
    computable_lem_807 (computable_lem_529 Computable.id (Computable.const 1))
      (computable_lem_529 (computable_sum_mem_lem_3 (hB.comp Computable.id (Computable.const 1)))
        (Computable.const 1))

private theorem computable_lem_112 {A : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) : Computable (finsetSumDef_11 A C) :=
  computable_sum_mem_lem_3 (computable_lem_529 (hA.comp Computable.id (Computable.const 0)) hC)

private theorem computable_lem_549 {A : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) : Computable (auxDef_9745 A C) :=
  have hM := computable_lem_112 hA hC
  show Computable fun d =>
      2 * (5 + finsetSumDef_11 A C d + finsetSumDef_11 A C d * finsetSumDef_11 A C d * d) from
    computable_lem_807 (Computable.const 2)
      (computable_lem_529 (computable_lem_529 (Computable.const 5) hM)
        (computable_lem_807 (computable_lem_807 hM hM) Computable.id))

private theorem computable_lem_244 {A : ℕ → ℕ → ℕ} {C g : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) (hg : Computable g) : Computable (auxDef_12674 A C g) :=
  have hK := computable_lem_549 hA hC
  show Computable fun d => auxDef_9745 A C d * g d + auxDef_9745 A C d + 1 from
    computable_lem_529 (computable_lem_529 (computable_lem_807 hK hg) hK) (Computable.const 1)

theorem aux_lem_26360 : computableDef_77 :=
  ⟨computable_lem_73 computable_lem_616, fun _ _ hA hC =>
    computable_lem_244 hA hC (computable_lem_73 computable_lem_616)⟩

end AuxNs3019
