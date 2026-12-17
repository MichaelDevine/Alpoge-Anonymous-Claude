module
public import Proofs.Polynomial.PolyPrimeComputable
public import Proofs.Computability.Computable95

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

namespace AuxNs3615

variable {α : Type*} [Primcodable α]

theorem computable_lem_807 : Computable₂ fun a b : ℕ => a * b := Primrec.nat_mul.to_comp

theorem computable_lem_529 : Computable₂ fun a b : ℕ => a + b := Primrec.nat_add.to_comp

theorem computable_lem_787 : Computable₂ fun a n : ℕ => a ^ n := aux_sym_5167.aux_sym_10678.AuxNs3439.computable_lem_48.to_comp

theorem computable_lem_576 : Computable Nat.factorial := aux_sym_5167.aux_sym_10678.AuxNs3439.computable_lem_722.to_comp

theorem computable_lem_192 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) {d H j : α → ℕ}
    (hd : Computable d) (hH : Computable H) (hj : Computable j) :
    Computable fun a => auxDef_3431 T (d a) (H a) (j a) := by
  have hT' : Computable fun a => T (d a + 1) (j a) :=
    hT.comp (computable_lem_529.comp hd (Computable.const 1)) hj
  have h : Computable fun a => 3 ^ (d a * T (d a + 1) (j a) * (1 + H a)) :=
    computable_lem_787.comp (Computable.const 3)
      (computable_lem_807.comp (computable_lem_807.comp hd hT') (computable_lem_529.comp (Computable.const 1) hH))
  exact h.of_eq fun _ => rfl

theorem computable_lem_357 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable₂ (auxDef_12883 T) := by
  have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have h : Computable fun p : ℕ × ℕ =>
      auxDef_3431 T p.1 (Nat.factorial (p.1 + 1)) p.2 + 1 :=
    computable_lem_529.comp
      (computable_lem_192 hT hk
        (computable_lem_576.comp (computable_lem_529.comp hk (Computable.const 1))) Computable.snd)
      (Computable.const 1)
  exact h.of_eq fun _ => rfl

end AuxNs3615

open AuxNs3615 in
theorem aux_lem_18555 : AuxNs3615 := by
  intro T hT
  have hd : Computable fun x : ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hH : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hj : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
  have aux_sym_8159 := computable_lem_192 hT hd hH hj
  have hshift := computable_lem_357 hT
  refine ⟨aux_sym_8159, hshift, ?_, ?_⟩
  · have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
    have h : Computable fun p : ℕ × ℕ =>
        auxDef_12883 T p.1 (2 * p.2 + 1) ^ 2 * (p.1 + 1) ^ (2 * p.1) :=
      computable_lem_807.comp
        (computable_lem_787.comp
          (hshift.comp hk
            (computable_lem_529.comp (computable_lem_807.comp (Computable.const 2) Computable.snd)
              (Computable.const 1)))
          (Computable.const 2))
        (computable_lem_787.comp (computable_lem_529.comp hk (Computable.const 1))
          (computable_lem_807.comp (Computable.const 2) hk))
    exact h.of_eq fun _ => rfl
  · have h : Computable fun x : ℕ × ℕ × ℕ =>
        (x.1 + 1) * x.2.1 * auxDef_3431 T x.1 x.2.1 x.2.2 :=
      computable_lem_807.comp
        (computable_lem_807.comp (computable_lem_529.comp hd (Computable.const 1)) hH) aux_sym_8159
    exact h.of_eq fun _ => rfl

end aux_sym_5167.AuxNs3164.AuxNs3439
