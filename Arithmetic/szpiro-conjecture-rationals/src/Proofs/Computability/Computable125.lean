module

public import Proofs.Computability.Computable122

@[expose] public section

namespace AuxNs3019

variable {α : Type} [Primcodable α]

private theorem computable_lem_229 : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_lem_529 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_lem_807 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_lem_787 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  computable_lem_229.to_comp.comp hf hg

private theorem computable_lem_95 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computable_lem_692 (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  computable_lem_529 (computable_lem_807 (Computable.const a) Computable.id) (Computable.const b)

private theorem computable_lem_655 : Computable fun n : ℕ => n + 1 :=
  computable_lem_529 Computable.id (Computable.const 1)

private theorem computable_lem_105 {C : ℕ → ℕ} (hC : Computable C) (a b : ℕ) :
    Computable fun n : ℕ => C (a * n + b) :=
  hC.comp (computable_lem_692 a b)

private theorem computable_lem_181 : Computable auxDef_2057 :=
  show Computable fun n : ℕ => (2 * (n + 1)) ^ 2 ^ (n + 1) from
    computable_lem_787 (computable_lem_807 (Computable.const 2) computable_lem_655)
      (computable_lem_787 (Computable.const 2) computable_lem_655)

private theorem computable_lem_259 {C : ℕ → ℕ} (hC : Computable C) :
    Computable (auxDef_8515 C) :=
  show Computable fun n : ℕ => C (2 * n + 1) ^ 2 from
    computable_lem_787 (computable_lem_105 hC 2 1) (Computable.const 2)

private theorem computable_lem_331 {S C : ℕ → ℕ} (hS : Computable S)
    (hC : Computable C) : Computable (auxDef_11182 S C) :=
  show Computable fun n : ℕ => 64 * S (4 * n + 3) * C (4 * n + 3) from
    computable_lem_807 (computable_lem_807 (Computable.const 64) (computable_lem_105 hS 4 3))
      (computable_lem_105 hC 4 3)

private theorem computable_lem_278 : Computable auxDef_11450 :=
  computable_lem_331 (computable_lem_259 computable_lem_181)
    computable_lem_181

private theorem computable_lem_16 (c : ℕ) {P : ℕ → ℕ} (hP : Computable P) :
    Computable (auxDef_12320 c P) :=
  show Computable fun n : ℕ => 2560 * c ^ 2 * (n + 1) ^ 2 * P (2 * n + 1) from
    computable_lem_807 (computable_lem_807 (Computable.const _)
      (computable_lem_787 computable_lem_655 (Computable.const 2)))
      (computable_lem_105 hP 2 1)

private theorem computable_lem_114 : Computable auxDef_5445 :=
  computable_lem_16 auxDef_9683 computable_lem_278

private theorem computable_lem_330 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (auxDef_10742 K) :=
  show Computable fun m : ℕ => 6 ^ 12 * 36 ^ 7 * max (K (36 * m + 40)) 1 ^ 7 from
    computable_lem_807 (Computable.const _)
      (computable_lem_787 (computable_lem_95 (computable_lem_105 hK 36 40) (Computable.const 1))
        (Computable.const 7))

private theorem computable_lem_82 (c : ℕ) {P S : ℕ → ℕ} (hP : Computable P)
    (hS : Computable S) : Computable (auxDef_5729 c P S) :=
  show Computable fun n : ℕ => 80 * c ^ 2 * (72 * (n + 1) ^ 2) * P (3 * n + 2) * (S n + 1) from
    computable_lem_807 (computable_lem_807 (computable_lem_807 (Computable.const _)
      (computable_lem_807 (Computable.const 72)
        (computable_lem_787 computable_lem_655 (Computable.const 2))))
      (computable_lem_105 hP 3 2)) (computable_lem_529 hS (Computable.const 1))

theorem aux_lem_2586 : computableDef_104 :=
  ⟨computable_lem_181, computable_lem_278, computable_lem_114,
    fun _ hK => computable_lem_82 auxDef_9683 computable_lem_278
      (computable_lem_330 hK)⟩

end AuxNs3019
