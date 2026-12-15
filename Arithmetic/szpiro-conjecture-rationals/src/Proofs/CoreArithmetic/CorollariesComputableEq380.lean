module

public import Proofs.CoreArithmetic.CorollariesCoreArithmetic1194

@[expose] public section

namespace Corollaries

variable {α : Type} [Primcodable α]

private theorem computable_eq_lem_380 : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_eq_lem_818 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_eq_lem_1218 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_eq_lem_1184 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  computable_eq_lem_380.to_comp.comp hf hg

private theorem computable_eq_lem_188 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem core_arithmetic_eq_of_computable_lem_94 (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  computable_eq_lem_818 (computable_eq_lem_1218 (Computable.const a) Computable.id) (Computable.const b)

private theorem computable_eq_lem_1020 : Computable fun n : ℕ => n + 1 :=
  computable_eq_lem_818 Computable.id (Computable.const 1)

private theorem core_arithmetic_eq_of_computable_lem_8 {C : ℕ → ℕ} (hC : Computable C) (a b : ℕ) :
    Computable fun n : ℕ => C (a * n + b) :=
  hC.comp (core_arithmetic_eq_of_computable_lem_94 a b)

private theorem computable_eq_lem_314 : Computable coreArithmeticDef_444 :=
  show Computable fun n : ℕ => (2 * (n + 1)) ^ 2 ^ (n + 1) from
    computable_eq_lem_1184 (computable_eq_lem_1218 (Computable.const 2) computable_eq_lem_1020)
      (computable_eq_lem_1184 (Computable.const 2) computable_eq_lem_1020)

private theorem computable_prop_lem_58 {C : ℕ → ℕ} (hC : Computable C) :
    Computable (abelianHeightsDef_536 C) :=
  show Computable fun n : ℕ => C (2 * n + 1) ^ 2 from
    computable_eq_lem_1184 (core_arithmetic_eq_of_computable_lem_8 hC 2 1) (Computable.const 2)

private theorem computable_prop_lem_80 {S C : ℕ → ℕ} (hS : Computable S)
    (hC : Computable C) : Computable (abelianHeightsDef_680 S C) :=
  show Computable fun n : ℕ => 64 * S (4 * n + 3) * C (4 * n + 3) from
    computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 64) (core_arithmetic_eq_of_computable_lem_8 hS 4 3))
      (core_arithmetic_eq_of_computable_lem_8 hC 4 3)

private theorem computable_eq_lem_454 : Computable abelianHeightsDef_696 :=
  computable_prop_lem_80 (computable_prop_lem_58 computable_eq_lem_314)
    computable_eq_lem_314

private theorem computable_prop_lem_2 (c : ℕ) {P : ℕ → ℕ} (hP : Computable P) :
    Computable (abelianHeightsDef_738 c P) :=
  show Computable fun n : ℕ => 2560 * c ^ 2 * (n + 1) ^ 2 * P (2 * n + 1) from
    computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const _)
      (computable_eq_lem_1184 computable_eq_lem_1020 (Computable.const 2)))
      (core_arithmetic_eq_of_computable_lem_8 hP 2 1)

private theorem computable_eq_lem_216 : Computable abelianHeightsDef_356 :=
  computable_prop_lem_2 abelianHeightsDef_590 computable_eq_lem_454

private theorem computable_prop_lem_78 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (abelianHeightsDef_658 K) :=
  show Computable fun m : ℕ => 6 ^ 12 * 36 ^ 7 * max (K (36 * m + 40)) 1 ^ 7 from
    computable_eq_lem_1218 (Computable.const _)
      (computable_eq_lem_1184 (computable_eq_lem_188 (core_arithmetic_eq_of_computable_lem_8 hK 36 40) (Computable.const 1))
        (Computable.const 7))

private theorem computable_prop_lem_22 (c : ℕ) {P S : ℕ → ℕ} (hP : Computable P)
    (hS : Computable S) : Computable (coreArithmeticDef_1194 c P S) :=
  show Computable fun n : ℕ => 80 * c ^ 2 * (72 * (n + 1) ^ 2) * P (3 * n + 2) * (S n + 1) from
    computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const _)
      (computable_eq_lem_1218 (Computable.const 72)
        (computable_eq_lem_1184 computable_eq_lem_1020 (Computable.const 2))))
      (core_arithmetic_eq_of_computable_lem_8 hP 3 2)) (computable_eq_lem_818 hS (Computable.const 1))

theorem core_arithmetic_eq_lem_1872 : IsComputableEqPred88 :=
  ⟨computable_eq_lem_314, computable_eq_lem_454, computable_eq_lem_216,
    fun _ hK => computable_prop_lem_22 abelianHeightsDef_590 computable_eq_lem_454
      (computable_prop_lem_78 hK)⟩

end Corollaries
