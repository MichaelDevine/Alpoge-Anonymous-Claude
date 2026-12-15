module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticEqPart3

@[expose] public section

namespace Corollaries

private theorem linear_recurrence_eq_lem_46 : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem core_arithmetic_eq_lem_13214 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg

private theorem core_arithmetic_eq_lem_6452 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg

private theorem core_arithmetic_eq_lem_20588 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  linear_recurrence_eq_lem_46.comp hf hg

private theorem core_arithmetic_eq_lem_13876 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => max (f a) (g a) :=
  Primrec.nat_max.comp hf hg

private theorem core_arithmetic_eq_lem_20404 : Primrec abelianHeightsDef_782 := by
  show Primrec fun K => 7 * K + 160
  exact core_arithmetic_eq_lem_13214 (core_arithmetic_eq_lem_6452 (Primrec.const _) Primrec.id) (Primrec.const _)

private theorem core_arithmetic_eq_lem_7924 : Primrec abelianHeightsDef_768 := by
  show Primrec fun K => 2 * abelianHeightsDef_140 * abelianHeightsDef_782 K
  exact core_arithmetic_eq_lem_6452 (Primrec.const _) core_arithmetic_eq_lem_20404

private theorem core_arithmetic_eq_lem_8814 : Primrec abelianHeightsDef_88 := by
  show Primrec fun H => 7 * 9 ^ H
  exact core_arithmetic_eq_lem_6452 (Primrec.const _) (core_arithmetic_eq_lem_20588 (Primrec.const _) Primrec.id)

private theorem core_arithmetic_eq_lem_5172 : Primrec abelianHeightsDef_80 := by
  show Primrec fun K => (abelianHeightsDef_88 (1 + abelianHeightsDef_22 * abelianHeightsDef_768 K) + 1) ^ 2 *
    (abelianHeightsDef_768 K + 1)
  exact core_arithmetic_eq_lem_6452
    (core_arithmetic_eq_lem_20588 (core_arithmetic_eq_lem_13214 (core_arithmetic_eq_lem_8814.comp (core_arithmetic_eq_lem_13214 (Primrec.const _)
      (core_arithmetic_eq_lem_6452 (Primrec.const _) core_arithmetic_eq_lem_7924))) (Primrec.const _))
      (Primrec.const _))
    (core_arithmetic_eq_lem_13214 core_arithmetic_eq_lem_7924 (Primrec.const _))

private theorem core_arithmetic_eq_lem_25746 : Primrec abelianHeightsDef_488 := by
  show Primrec fun K => max abelianHeightsDef_642 (abelianHeightsDef_80 K)
  exact core_arithmetic_eq_lem_13876 (Primrec.const _) core_arithmetic_eq_lem_5172

private theorem core_arithmetic_eq_lem_3604 : Primrec abelianHeightsDef_614 := by
  show Primrec fun K => 20 * 4 ^ (abelianHeightsDef_612 - 1) * abelianHeightsDef_782 K
  exact core_arithmetic_eq_lem_6452 (Primrec.const _) core_arithmetic_eq_lem_20404

private theorem core_arithmetic_eq_lem_24710 : Primrec abelianHeightsDef_462 := by
  unfold abelianHeightsDef_462
  exact core_arithmetic_eq_lem_13876 (Primrec.const _)
    (core_arithmetic_eq_lem_8814.comp (core_arithmetic_eq_lem_6452 (Primrec.const _) core_arithmetic_eq_lem_3604))

private theorem core_arithmetic_eq_lem_14110 : Primrec abelianHeightsDef_252 := by
  show Primrec fun K => 2 * ((abelianHeightsDef_462 K + 1) * (abelianHeightsDef_462 K + 1) *
    (2 * 4 ^ abelianHeightsDef_462 K)) + 1
  have h₁ : Primrec fun K => abelianHeightsDef_462 K + 1 :=
    core_arithmetic_eq_lem_13214 core_arithmetic_eq_lem_24710 (Primrec.const _)
  exact core_arithmetic_eq_lem_13214 (core_arithmetic_eq_lem_6452 (Primrec.const _) (core_arithmetic_eq_lem_6452 (core_arithmetic_eq_lem_6452 h₁ h₁)
    (core_arithmetic_eq_lem_6452 (Primrec.const _) (core_arithmetic_eq_lem_20588 (Primrec.const _)
      core_arithmetic_eq_lem_24710)))) (Primrec.const _)

private theorem core_arithmetic_eq_lem_21256 : Primrec₂ abelianHeightsDef_842 := by
  show Primrec fun p : ℕ × ℕ => max (4 * (p.2 + abelianHeightsDef_22) * abelianHeightsDef_488 p.1 + 1)
    (abelianHeightsDef_252 p.1 ^ 2)
  exact core_arithmetic_eq_lem_13876
    (core_arithmetic_eq_lem_13214 (core_arithmetic_eq_lem_6452 (core_arithmetic_eq_lem_6452 (Primrec.const _)
      (core_arithmetic_eq_lem_13214 Primrec.snd (Primrec.const _))) (core_arithmetic_eq_lem_25746.comp Primrec.fst))
      (Primrec.const _))
    (core_arithmetic_eq_lem_20588 (core_arithmetic_eq_lem_14110.comp Primrec.fst) (Primrec.const _))

theorem core_arithmetic_eq_lem_14984 : IsComputableEqPred132 :=
  ⟨core_arithmetic_eq_lem_25746.to_comp, core_arithmetic_eq_lem_24710.to_comp,
    core_arithmetic_eq_lem_14110.to_comp, core_arithmetic_eq_lem_21256.to_comp⟩

end Corollaries
