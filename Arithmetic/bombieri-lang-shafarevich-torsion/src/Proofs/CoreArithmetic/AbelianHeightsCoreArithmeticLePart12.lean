import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart7
import Proofs.CoreArithmetic.CoreArithmeticNs2522TowerConstants

namespace Arithmetic2.AbelianHeights

open CoreArithmeticNs2522

private theorem core_arithmetic_le_lem_3484 : TowerConstants id 0 fun g : ℕ => g :=
  .ArtinGaloisStruct12 .id fun _ => le_rfl

private theorem core_arithmetic_le_lem_604 {c : ℕ} (hc : c ≤ 99) : TowerConstants id 1 fun g : ℕ => g + c :=
  core_arithmetic_le_lem_3484.add (.const hc)

private theorem core_arithmetic_eq_lem_6812 {c : ℕ} (hc : c ≤ 99) : TowerConstants id 1 fun g : ℕ => c ^ g :=
  (TowerConstants.const hc).pow core_arithmetic_le_lem_3484

private theorem core_arithmetic_eq_lem_7766 : TowerConstants id 3 coreArithmeticDef_1530 :=
  show TowerConstants id 3 fun g => 2 ^ (g + 4) * (g + 2).factorial from
    ((TowerConstants.const (c := 2) (by decide)).pow (core_arithmetic_le_lem_604 (by decide))).mul
      (core_arithmetic_le_lem_604 (by decide)).factorial_2

private theorem core_arithmetic_eq_lem_10268 : TowerConstants id 4 fun g => wittSubspaceDef_174 g 2 :=
  show TowerConstants id 4 fun g => (g + 1) * ((g + 1) * 2 ^ 2) ^ g from
    ((core_arithmetic_le_lem_604 (by decide)).mono (by decide)).mul
      (((core_arithmetic_le_lem_604 (by decide)).mul (.const (c := 2 ^ 2) (by decide))).pow
        (core_arithmetic_le_lem_3484.mono (by decide)))

private theorem core_arithmetic_eq_lem_25570 : TowerConstants id 9 fun g => computableDef_38 g 2 := by
  have e := core_arithmetic_eq_lem_10268
  have p : TowerConstants id 5 fun g => (g + 2) ^ wittSubspaceDef_174 g 2 :=
    ((core_arithmetic_le_lem_604 (by decide)).mono (by decide)).pow e
  have q : TowerConstants id 2 fun g : ℕ => 2 ^ g * 2 ^ g :=
    (core_arithmetic_eq_lem_6812 (by decide)).mul (core_arithmetic_eq_lem_6812 (by decide))
  change TowerConstants id 9 fun g => 2 ^ g * 2 ^ g * ((g + 2) ^ wittSubspaceDef_174 g 2 *
    ((g + 2) ^ wittSubspaceDef_174 g 2 + wittSubspaceDef_174 g 2)) + wittSubspaceDef_174 g 2
  exact ((q.mono (by decide)).mul ((p.mono (by decide)).mul (p.add (e.mono (by decide))))).add
    (e.mono (by decide))

private theorem core_arithmetic_eq_lem_23920 : TowerConstants id 12 polynomialRingsDef_776 :=
  show TowerConstants id 12 fun g => 2 * ((4 ^ g + 1) * computableDef_38 g 2).factorial from
    (TowerConstants.const (by decide)).mul
      (((((core_arithmetic_eq_lem_6812 (by decide)).add (.const (c := 1) (by decide))).mono (by decide)).mul
        core_arithmetic_eq_lem_25570).factorial_2)

private theorem core_arithmetic_eq_lem_3064 : TowerConstants id 13 polynomialRingsDef_48 :=
  show TowerConstants id 13 fun g => coreArithmeticDef_1530 g * polynomialRingsDef_776 g from
    (core_arithmetic_eq_lem_7766.mono (by decide)).mul core_arithmetic_eq_lem_23920

theorem core_arithmetic_eq_lem_15916 : IsCoreArithmeticLePred396 := fun g =>
  (core_arithmetic_eq_lem_3064.core_arithmetic_le_lem_4914 (by decide) g).trans (ack_mono_left _ (by decide))

end Arithmetic2.AbelianHeights
