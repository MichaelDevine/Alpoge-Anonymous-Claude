module
public import Proofs.Computability.CoprimeComputableFinset2

@[expose] public section

namespace AuxNs3019.AuxNs2509

private theorem computable_lem_48 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun p => by
    simp [mul_left_iterate]

private theorem computable_lem_529 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_lem_807 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_lem_95 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => max (f n) (g n) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computable_lem_787 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n :=
  computable_lem_48.to_comp.comp hf hg

private theorem computable_lem_491 : Computable auxDef_12130 :=
  computable_lem_787 (Computable.const 2)
    (computable_lem_787 (Computable.const 2) (computable_lem_529 Computable.id (Computable.const 1)))

private theorem computable_lem_236 {K C : ℕ → ℕ} (hK : Computable K)
    (hC : Computable C) : Computable (auxDef_8017 K C) := by
  have hs : Computable fun n : ℕ => 80 * n + 79 :=
    computable_lem_529 (computable_lem_807 (Computable.const 80) Computable.id) (Computable.const 79)
  exact computable_lem_807 (computable_lem_807 (computable_lem_807 (computable_lem_807
    (Computable.const (36 * auxDef_6670)) (computable_lem_491.comp hs)) (hC.comp hs))
    (computable_lem_95 (Computable.const 1) (hK.comp hs))) (Computable.const (auxDef_12659 K))

private theorem computable_lem_54 {K C : ℕ → ℕ} (hK : Computable K) (hC : Computable C) :
    Computable (auxDef_11723 K C) :=
  computable_lem_807 (computable_lem_236 hK hC)
    (computable_lem_529 (Computable.const (1 + auxDef_6670 * auxDef_12659 K))
      (computable_lem_807 (Computable.const 36) (computable_lem_529 Computable.id (Computable.const 1))))

private theorem computable_lem_349 {C : ℕ → ℕ} (hC : Computable C) :
    Computable (auxDef_11053 C) :=
  computable_lem_529 (computable_lem_529 (computable_lem_807 (Computable.const 104)
    (computable_lem_787 (computable_lem_491.comp (computable_lem_529
      (computable_lem_807 (Computable.const 3) Computable.id) (Computable.const 2)))
      (Computable.const 3))) (Computable.const 9)) hC

theorem aux_lem_7392 : computableDef_93 := by
  intro K C hK hC
  have hS := computable_lem_54 hK hC
  have hN := computable_lem_349 hS
  exact ⟨hS, hN, computable_lem_807 (Computable.const 5) (computable_lem_529 hS hN),
    computable_lem_529 (Computable.const 1044) hS⟩

end AuxNs3019.AuxNs2509
