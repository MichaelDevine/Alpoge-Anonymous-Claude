module
public import Proofs.AbelianHeights.CorollariesCoprimeSeparableCoeff
public import Proofs.CoreArithmetic.CorollariesLinearRecurrenceEq

@[expose] public section

namespace Corollaries

variable {α : Type} [Primcodable α]

private theorem computable_eq_lem_818 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_eq_lem_1218 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_eq_lem_640 : Computable fun p : ℕ × ℕ => abelianHeightsDef_488 p.1 :=
  core_arithmetic_eq_lem_14984.1.comp Computable.fst

private theorem computable_eq_lem_452 : Computable₂ abelianHeightsDef_788 :=
  show Computable fun p : ℕ × ℕ => (p.2 + abelianHeightsDef_22) * abelianHeightsDef_488 p.1 from
    computable_eq_lem_1218 (computable_eq_lem_818 Computable.snd (Computable.const _)) computable_eq_lem_640

private theorem computable_eq_lem_1320 : Computable₂ abelianHeightsDef_524 :=
  show Computable fun p : ℕ × ℕ => (7 * p.2 + abelianHeightsDef_22) * abelianHeightsDef_488 p.1 from
    computable_eq_lem_1218
      (computable_eq_lem_818 (computable_eq_lem_1218 (Computable.const 7) Computable.snd) (Computable.const _))
      computable_eq_lem_640

private theorem computable_eq_lem_220 : Computable₂ abelianHeightsDef_630 :=
  show Computable fun p : ℕ × ℕ => 2 * (8 * abelianHeightsDef_488 p.1 * (2 * p.2 + 20) + 1) + 1 from
    computable_eq_lem_818 (computable_eq_lem_1218 (Computable.const 2)
      (computable_eq_lem_818 (computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 8)
        computable_eq_lem_640)
        (computable_eq_lem_818 (computable_eq_lem_1218 (Computable.const 2) Computable.snd)
          (Computable.const 20))) (Computable.const 1))) (Computable.const 1)

theorem core_arithmetic_eq_lem_24564 : IsComputableEqPred46 :=
  ⟨computable_eq_lem_452, computable_eq_lem_1320,
    computable_eq_lem_220⟩

end Corollaries
