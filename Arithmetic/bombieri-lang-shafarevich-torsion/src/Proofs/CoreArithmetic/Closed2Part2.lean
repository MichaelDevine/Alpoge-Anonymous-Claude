import Proofs.CoreArithmetic.Closed2CoreArithmeticLe

namespace CoreArithmeticNs2522.Closed2

open ArtinGaloisNs2628 CombinatoricsGraphNs334 MatrixLinearNs2430 CoreArithmeticNs2488

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [CoreArithmeticNs172 H s x i] [CoreArithmeticNs172 H s y j]
  [CoreArithmeticNs172 H s z k] [CoreArithmeticNs172 H s u l] [CoreArithmeticNs172 H s v m] [CoreArithmeticNs172 H s w n] [CoreArithmeticNs908 H fun _ => e] [CoreArithmeticNs908 H E] [CoreArithmeticNs64 H C]

instance : CoreArithmeticNs172 H s (IsFinrankNeZeroPred x) (i + 8) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold IsFinrankNeZeroPred
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (towerConst x) (i + 7) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold towerConst
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (computableDef_24 x) (i + 16) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold computableDef_24
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (core_arithmetic_eq_lem_288 x y z) (max i (max j k) + 5) := .lift₃ x y z fun _ => by
  unfold core_arithmetic_eq_lem_288
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (card_eq_lem_300 x y z) (max i (max j k) + 8) := .lift₃ x y z fun _ => by
  unfold card_eq_lem_300
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (size x y z) (max i (max j k) + 13) := .lift₃ x y z fun _ => by
  unfold size
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (wittSubspaceDef_174 x y) (max i j + 6) := .lift₂ x y fun _ => by
  unfold wittSubspaceDef_174
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (computableDef_38 x y) (max i j + 11) := .lift₂ x y fun _ => by
  unfold computableDef_38
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_1530 x) (i + 5) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold coreArithmeticDef_1530
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_1710 e x) (i + 30) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold coreArithmeticDef_1710
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (abelianHeightsDef_650 x) (i + 9) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold abelianHeightsDef_650
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (abelianHeightsDef_52 x) (i + 11) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold abelianHeightsDef_52
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (abelianHeightsDef_400 x) (i + 15) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold abelianHeightsDef_400
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (abelianHeightsDef_44 x) (i + 17) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold abelianHeightsDef_44
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_998 x y) (max i j + 6) := .lift₂ x y fun _ => by
  unfold coreArithmeticDef_998
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_640 x) (i + 4) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold coreArithmeticDef_640
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_1726 x) (i + 6) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold coreArithmeticDef_1726
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_2902 x) (i + 7) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold coreArithmeticDef_2902
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_1096 x y z) (max i (max j k) + 8) := .lift₃ x y z fun _ => by
  unfold coreArithmeticDef_1096
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_714 x y z) (max i (max j k) + 13) := .lift₃ x y z fun _ => by
  unfold coreArithmeticDef_714
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (sumDef_642 e C x y z) (max i (max j k) + 39) := .lift₃ x y z fun _ => by
  unfold sumDef_642
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (degree_2 e x y z) (max i (max j k) + 16) := .lift₃ x y z fun _ => by
  unfold degree_2
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_1824 e x) (i + 34) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold coreArithmeticDef_1824
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_2866 e C x y) (max i j + 73) := .lift₂ x y fun _ => by
  unfold coreArithmeticDef_2866
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_2552 e C x y) (max i j + 93) := .lift₂ x y fun _ => by
  unfold coreArithmeticDef_2552
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_1784 e C (x, y, z)) (max i (max j k) + 133) := .lift₃ x y z fun _ => by
  unfold coreArithmeticDef_1784
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_2448 x) (i + 6) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold coreArithmeticDef_2448
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_1506 x) (i + 10) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold coreArithmeticDef_1506
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_2762 x y z) (max i (max j k) + 9) := .lift₃ x y z fun _ => by
  unfold coreArithmeticDef_2762
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_2918 e x y) (max i j + 10) := .lift₂ x y fun _ => by
  unfold coreArithmeticDef_2918
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_2118 x) (i + 9) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold coreArithmeticDef_2118
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (artinGaloisDef_1532 e x y z) (max i (max j k) + 23) := .lift₃ x y z fun _ => by
  unfold artinGaloisDef_1532
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (artinGaloisDef_554 x y z u) (max i (max j (max k l)) + 13) := .core_arithmetic_prop_lem_256 x y z u fun _ => by
  unfold artinGaloisDef_554
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (sumDef_604 e x) (i + 58) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold sumDef_604
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_418 x) (i + 6) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold coreArithmeticDef_418
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (artinGaloisDef_1114 x y z u v) (max i (max j (max k (max l m))) + 16) := .core_arithmetic_prop_lem_824 x y z u v fun _ => by
  unfold artinGaloisDef_1114
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_1312 x y z u) (max i (max j (max k l)) + 6) := .core_arithmetic_prop_lem_256 x y z u fun _ => by
  unfold coreArithmeticDef_1312
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (IsCombinatoricsGraphNeZeroPred8 x) (i + 11) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold IsCombinatoricsGraphNeZeroPred8
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (core_arithmetic_eq_lem_14880 x y) (max i j + 20) := .lift₂ x y fun _ => by
  unfold core_arithmetic_eq_lem_14880
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_538 x y) (max i j + 43) := .lift₂ x y fun _ => by
  unfold coreArithmeticDef_538
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (sumDef_68 e C x) (i + 78) := .core_arithmetic_eq_lem_3856 x fun t => by
  unfold sumDef_68
  exact .core_arithmetic_le_lem_78 (.core_arithmetic_prop_lem_8 (b := fun _ => .core_arithmetic_prop_lem_8 (b := fun _ => by
    extract_lets N d n
    have : CoreArithmeticNs172 H t d _ := inferInstance
    have : CoreArithmeticNs172 H t n _ := inferInstance
    infer_instance))) (by decide)

end CoreArithmeticNs2522.Closed2
