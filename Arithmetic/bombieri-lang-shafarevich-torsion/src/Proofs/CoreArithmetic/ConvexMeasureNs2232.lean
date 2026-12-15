import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.Closed2CoreArithmetic3988

namespace CoreArithmeticNs2522.AbelianHeightsNs4.ConvexMeasureNs2232

open Finset CoreArithmeticNs2522.Closed2

variable {H : ℕ → ℕ} {E C : ℕ → ℕ → ℕ} {s x y z u v i j k l m : ℕ} [CoreArithmeticNs172 H s x i] [CoreArithmeticNs172 H s y j]
  [CoreArithmeticNs172 H s z k] [CoreArithmeticNs172 H s u l] [CoreArithmeticNs172 H s v m] [CoreArithmeticNs908 H E] [CoreArithmeticNs64 H C]

instance h_step_hyp_56376 : CoreArithmeticNs172 H s 64 2 := .core_arithmetic_le_lem_2432 (by decide)

instance h_step_hyp_35928 : CoreArithmeticNs172 H s 128 2 := .core_arithmetic_le_lem_2432 (by decide)

instance h_step_hyp_51424 : CoreArithmeticNs172 H s 1000 2 := .core_arithmetic_le_lem_2432 (by decide)

instance : CoreArithmeticNs172 H s (abelianHeightsDef_752 x y z) (max i (max j k) + 30) := .lift₃ x y z fun _ => by
  unfold abelianHeightsDef_752
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (abelianHeightsDef_560 E C x y z) (max i (max j k) + 150) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold abelianHeightsDef_560 wittSubspaceDef_880
  have : CoreArithmeticNs172 H t (coreArithmeticDef_2872 x y z) _ := inferInstance
  have (q) (k : Below H t q) := CoreArithmeticNs172.value_2 (H := H) (s := t) (x := k.val) (y := wittSubspaceDef_612 x y (coreArithmeticDef_2872 x y z))
    (C := fun k => WittSubspaceNs1178.bound (E k))
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (sumDef_592 E C x y) (max i j + 300) := .lift₂ x y fun _ => by
  unfold sumDef_592
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (sumDef_154 E C x y) (max i j + 300) := .lift₂ x y fun t => by
  unfold sumDef_154
  exact .core_arithmetic_le_lem_78 (.core_arithmetic_prop_lem_8 (b := fun _ => .core_arithmetic_prop_lem_8 (b := fun _ => by
    extract_lets N D
    have : CoreArithmeticNs172 H t N _ := inferInstance
    have : CoreArithmeticNs172 H t D _ := inferInstance
    infer_instance))) (by decide)

end CoreArithmeticNs2522.AbelianHeightsNs4.ConvexMeasureNs2232
