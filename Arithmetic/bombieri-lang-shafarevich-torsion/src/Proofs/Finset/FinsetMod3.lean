import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.General.AuxLemmas458

namespace AuxNs4304.AuxNs98.AuxNs6858

open Finset AuxNs4304.aux_sym_223

variable {H : ℕ → ℕ} {E C : ℕ → ℕ → ℕ} {s x y z u v i j k l m : ℕ} [AuxNs345 H s x i] [AuxNs345 H s y j]
  [AuxNs345 H s z k] [AuxNs345 H s u l] [AuxNs345 H s v m] [AuxNs1675 H E] [AuxNs117 H C]

instance h_step_49889 : AuxNs345 H s 64 2 := .aux_lem_11810 (by decide)

instance h_step_31697 : AuxNs345 H s 128 2 := .aux_lem_11810 (by decide)

instance h_step_45551 : AuxNs345 H s 1000 2 := .aux_lem_11810 (by decide)

instance : AuxNs345 H s (auxDef_12550 x y z) (max i (max j k) + 30) := .lift₃ x y z fun _ => by
  unfold auxDef_12550
  exact .aux_sym_224 inferInstance (by decide)

instance : AuxNs345 H s (listSumDef_7 E C x y z) (max i (max j k) + 150) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold listSumDef_7 auxDef_11806
  have : AuxNs345 H t (auxDef_13897 x y z) _ := inferInstance
  have (q) (k : AuxNs1162 H t q) := AuxNs345.aux_sym_42 (H := H) (s := t) (x := k.val) (y := auxDef_8071 x y (auxDef_13897 x y z))
    (C := fun k => AuxNs6749.bound (E k))
  exact .aux_sym_224 inferInstance (by decide)

instance : AuxNs345 H s (sumDef_220 E C x y) (max i j + 300) := .lift₂ x y fun _ => by
  unfold sumDef_220
  exact .aux_sym_224 inferInstance (by decide)

instance : AuxNs345 H s (sumDef_54 E C x y) (max i j + 300) := .lift₂ x y fun t => by
  unfold sumDef_54
  exact .aux_sym_224 (.aux_sym_39 (b := fun _ => .aux_sym_39 (b := fun _ => by
    extract_lets N D
    have : AuxNs345 H t N _ := inferInstance
    have : AuxNs345 H t D _ := inferInstance
    infer_instance))) (by decide)

end AuxNs4304.AuxNs98.AuxNs6858
