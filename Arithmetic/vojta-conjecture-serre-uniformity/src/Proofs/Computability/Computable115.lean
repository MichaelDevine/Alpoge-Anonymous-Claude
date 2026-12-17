import Proofs.Computability.Computable10
import Proofs.Computability.Computable48

namespace aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_5167.AuxNs477 aux_sym_5167.AuxNs477.AuxNs306

namespace AuxNs4009

theorem computable_lem_585 : Computable fun n : ℕ => n :=
  Computable.id

theorem computable_lem_529 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n :=
  (Primrec.nat_add.to_comp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computable_lem_807 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n :=
  (Primrec.nat_mul.to_comp : Computable₂ ((· * ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computable_lem_142 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n - g n :=
  (Primrec.nat_sub.to_comp : Computable₂ ((· - ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computable_lem_823 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n / g n :=
  (Primrec.nat_div.to_comp : Computable₂ ((· / ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computable_lem_48 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_lem_787 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n :=
  computable_lem_48.to_comp.comp hf hg

theorem computable_lem_722 : Primrec Nat.factorial := by
  have aux_sym_5024 : Primrec₂ fun (k acc : ℕ) => (k + 1) * acc :=
    Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ Primrec₂.left (Primrec₂.const 1)) Primrec₂.right
  refine (Primrec.nat_rec₁ 1 aux_sym_5024).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

theorem computable_lem_576 {f : ℕ → ℕ} (hf : Computable f) : Computable fun n => (f n).factorial :=
  computable_lem_722.to_comp.comp hf

end AuxNs4009

open AuxNs4009 in
theorem aux_lem_29344 : AuxNs4009 := by
  intro B hB
  have hD := computable_lem_370 3
  have hK := computable_lem_857 3
  simp only [auxDef_23, auxDef_10060, auxDef_3758, auxDef_2130, auxDef_2581, aux_decl_644, auxDef_3824, auxDef_4097, auxDef_10147, auxDef_2895,
    auxDef_11499, auxDef_12073, auxDef_79, auxDef_4798, auxDef_9390, aux_sym_349.aux_sym_4230, auxDef_2527, auxDef_1681, E.aux_sym_3576, E.aux_decl_628, aux_sym_10514.aux_sym_5464]
  repeat' with_reducible first
    | exact Computable.const _
    | exact computable_lem_585
    | apply computable_lem_576
    | apply computable_lem_529
    | apply computable_lem_807
    | apply computable_lem_142
    | apply computable_lem_823
    | apply computable_lem_787
    | apply Computable.comp hB
    | apply Computable.comp hD
    | apply Computable.comp hK

end aux_sym_5167.aux_sym_10058.AuxNs781
