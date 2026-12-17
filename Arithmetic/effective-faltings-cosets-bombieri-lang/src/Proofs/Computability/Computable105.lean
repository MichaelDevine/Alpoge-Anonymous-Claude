module
public import Proofs.Weierstrass.WeierstrassFinrankLog

@[expose] public section

namespace AuxNs3019

private theorem computable_lem_48 : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_lem_441 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg

private theorem computable_lem_215 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg

private theorem computable_lem_711 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  computable_lem_48.comp hf hg

private theorem computable_lem_459 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => max (f a) (g a) :=
  Primrec.nat_max.comp hf hg

private theorem computable_lem_703 : Primrec aux_sym_10097 := by
  show Primrec fun K => 7 * K + 160
  exact computable_lem_441 (computable_lem_215 (Primrec.const _) Primrec.id) (Primrec.const _)

private theorem computable_lem_255 : Primrec auxDef_12786 := by
  show Primrec fun K => 2 * auxDef_1983 * aux_sym_10097 K
  exact computable_lem_215 (Primrec.const _) computable_lem_703

private theorem computable_lem_282 : Primrec auxDef_1353 := by
  show Primrec fun H => 7 * 9 ^ H
  exact computable_lem_215 (Primrec.const _) (computable_lem_711 (Primrec.const _) Primrec.id)

private theorem computable_lem_175 : Primrec auxDef_1334 := by
  show Primrec fun K => (auxDef_1353 (1 + auxDef_349 * auxDef_12786 K) + 1) ^ 2 *
    (auxDef_12786 K + 1)
  exact computable_lem_215
    (computable_lem_711 (computable_lem_441 (computable_lem_282.comp (computable_lem_441 (Primrec.const _)
      (computable_lem_215 (Primrec.const _) computable_lem_255))) (Primrec.const _))
      (Primrec.const _))
    (computable_lem_441 computable_lem_255 (Primrec.const _))

private theorem computable_lem_876 : Primrec auxDef_7795 := by
  show Primrec fun K => max auxDef_10609 (auxDef_1334 K)
  exact computable_lem_459 (Primrec.const _) computable_lem_175

private theorem computable_lem_121 : Primrec aux_sym_7948 := by
  show Primrec fun K => 20 * 4 ^ (auxDef_10102 - 1) * aux_sym_10097 K
  exact computable_lem_215 (Primrec.const _) computable_lem_703

private theorem computable_lem_833 : Primrec auxDef_7240 := by
  unfold auxDef_7240
  exact computable_lem_459 (Primrec.const _)
    (computable_lem_282.comp (computable_lem_215 (Primrec.const _) computable_lem_121))

private theorem computable_lem_471 : Primrec auxDef_3712 := by
  show Primrec fun K => 2 * ((auxDef_7240 K + 1) * (auxDef_7240 K + 1) *
    (2 * 4 ^ auxDef_7240 K)) + 1
  have h₁ : Primrec fun K => auxDef_7240 K + 1 :=
    computable_lem_441 computable_lem_833 (Primrec.const _)
  exact computable_lem_441 (computable_lem_215 (Primrec.const _) (computable_lem_215 (computable_lem_215 h₁ h₁)
    (computable_lem_215 (Primrec.const _) (computable_lem_711 (Primrec.const _)
      computable_lem_833)))) (Primrec.const _)

private theorem computable_lem_736 : Primrec₂ auxDef_13892 := by
  show Primrec fun p : ℕ × ℕ => max (4 * (p.2 + auxDef_349) * auxDef_7795 p.1 + 1)
    (auxDef_3712 p.1 ^ 2)
  exact computable_lem_459
    (computable_lem_441 (computable_lem_215 (computable_lem_215 (Primrec.const _)
      (computable_lem_441 Primrec.snd (Primrec.const _))) (computable_lem_876.comp Primrec.fst))
      (Primrec.const _))
    (computable_lem_711 (computable_lem_471.comp Primrec.fst) (Primrec.const _))

theorem aux_lem_19378 : computableDef_169 :=
  ⟨computable_lem_876.to_comp, computable_lem_833.to_comp,
    computable_lem_471.to_comp, computable_lem_736.to_comp⟩

end AuxNs3019
