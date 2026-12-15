import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic1674
import Proofs.CoreArithmetic.CoreArithmeticNs2522TowerConstants

namespace CoreArithmeticNs2522

open CombinatoricsGraphNs334

variable {α : Type} [Primcodable α] {s x y : α → ℕ} {i : ℕ}

private theorem TowerConstants.core_arithmetic_le_lem_104 (hx : TowerConstants s i x) : (TowerConstants s (i + 4) fun a => coreArithmeticDef_1674 (x a)) ∧
    (TowerConstants s (i + 8) fun a => abelianHeightsDef_650 (x a)) ∧ TowerConstants s (i + 14) fun a => abelianHeightsDef_400 (x a) := by
  unfold coreArithmeticDef_1674 coreArithmeticDef_1530 abelianHeightsDef_400 abelianHeightsDef_52 abelianHeightsDef_650
  refine ⟨?_, ?_, ?_⟩ <;>
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | with_reducible first | apply TowerConstants.add | apply TowerConstants.mul | apply TowerConstants.pow | apply TowerConstants.factorial_2

private theorem TowerConstants.core_arithmetic_eq_lem_14880 (hx : TowerConstants s i x) (hy : TowerConstants s i y) :
    TowerConstants s (i + 20) fun a => core_arithmetic_eq_lem_14880 (x a) (y a) := by
  unfold CoreArithmeticNs2522.core_arithmetic_eq_lem_14880 IsCombinatoricsGraphNeZeroPred8
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact hy.mono (by omega)
    | with_reducible first | apply TowerConstants.add | apply TowerConstants.mul | apply TowerConstants.pow | apply TowerConstants.factorial_2

private theorem TowerConstants.core_arithmetic_eq_lem_4970 (hx : TowerConstants s i x) (hy : TowerConstants s i y) :
    TowerConstants s (i + 25) fun a => core_arithmetic_eq_lem_4970 (x a) (y a) := by
  unfold CoreArithmeticNs2522.core_arithmetic_eq_lem_4970 coreArithmeticDef_1312
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact (hx.core_arithmetic_eq_lem_14880 hy).mono (by omega)
    | with_reducible first | apply TowerConstants.add | apply TowerConstants.mul | apply TowerConstants.pow

theorem core_arithmetic_eq_lem_4794 : TowerConstants id 4 coreArithmeticDef_1674 := (TowerConstants.ArtinGaloisStruct12 .id fun _ => le_rfl).core_arithmetic_le_lem_104.1

theorem core_arithmetic_eq_lem_12024 : TowerConstants (fun p : ℕ × ℕ => p.1 + p.2) 42 fun p => coreArithmeticDef_2858 p.1 p.2 := by
  have hx : TowerConstants (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.1 := .ArtinGaloisStruct12 .fst fun _ => le_self_add
  have hy : TowerConstants (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.2 := .ArtinGaloisStruct12 .snd fun _ => le_add_self
  obtain ⟨-, degree, size⟩ := (hx.core_arithmetic_eq_lem_4970 hy).core_arithmetic_le_lem_104
  unfold coreArithmeticDef_2858 coreArithmeticDef_142
  generalize core_arithmetic_eq_lem_4970 = B, abelianHeightsDef_650 = u, abelianHeightsDef_400 = v at degree size ⊢
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact hy.mono (by omega)
    | exact degree.mono (by omega)
    | exact size.mono (by omega)
    | with_reducible first | apply TowerConstants.add | apply TowerConstants.mul | apply TowerConstants.pow | apply TowerConstants.factorial_2

end CoreArithmeticNs2522
