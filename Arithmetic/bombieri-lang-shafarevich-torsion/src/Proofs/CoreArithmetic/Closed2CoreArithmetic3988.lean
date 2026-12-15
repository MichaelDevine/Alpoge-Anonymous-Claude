import Proofs.CoreArithmetic.Closed2

namespace CoreArithmeticNs2522.Closed2

open ArtinGaloisNs2628 CombinatoricsGraphNs334 MatrixLinearNs2430 CoreArithmeticNs2488

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [CoreArithmeticNs172 H s x i] [CoreArithmeticNs172 H s y j]
  [CoreArithmeticNs172 H s z k] [CoreArithmeticNs172 H s u l] [CoreArithmeticNs172 H s v m] [CoreArithmeticNs172 H s w n] [CoreArithmeticNs908 H fun _ => e] [CoreArithmeticNs908 H E] [CoreArithmeticNs64 H C]

instance : CoreArithmeticNs172 H s (IsMvpolyPolyNeZeroPred x y z) (max i (max j k) + 6) := .lift₃ x y z fun _ => by
  unfold IsMvpolyPolyNeZeroPred
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_1804 x y z u) (max i (max j (max k l)) + 26) := .core_arithmetic_prop_lem_256 x y z u fun _ => by
  unfold coreArithmeticDef_1804
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (IsLogHeightNeZeroPred x y) (max i j + 19) := .lift₂ x y fun _ => by
  unfold IsLogHeightNeZeroPred
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_1352 x) (i + 12) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold coreArithmeticDef_1352
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_2872 x y z) (max i (max j k) + 22) := .lift₃ x y z fun _ => by
  unfold coreArithmeticDef_2872
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (wittSubspaceDef_612 x y z) (max i (max j k) + 20) := .lift₃ x y z fun _ => by
  unfold wittSubspaceDef_612
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_1068 E C x y z) (max i (max j k) + 57) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold coreArithmeticDef_1068 wittSubspaceDef_880
  have : CoreArithmeticNs172 H t (coreArithmeticDef_2872 x y z) _ := inferInstance
  have (q) (k : Below H t q) := CoreArithmeticNs172.value_2 (H := H) (s := t) (x := k.val) (y := wittSubspaceDef_612 x y (coreArithmeticDef_2872 x y z))
    (C := fun k => WittSubspaceNs1178.bound (E k))
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_522 E C x y z) (max i (max j k) + 83) := .lift₃ x y z fun _ => by
  unfold coreArithmeticDef_522
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (polynomialRingsDef_1084 x y z u) (max i (max j (max k l)) + 10) := .core_arithmetic_prop_lem_256 x y z u fun _ => by
  unfold polynomialRingsDef_1084
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (artinGaloisDef_1374 x y z u v w) (max i (max j (max k (max l (max m n)))) + 15) :=
    .core_arithmetic_prop_lem_1682 x y z u v w fun _ => by
  unfold artinGaloisDef_1374
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (artinGaloisDef_784 e C x y z u v) (max i (max j (max k (max l m))) + 57) :=
    .core_arithmetic_prop_lem_824 x y z u v fun t => by
  intro _ _ _ _ _
  unfold artinGaloisDef_784
  extract_lets n'
  have : CoreArithmeticNs172 H t n' _ := inferInstance
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (polynomialRingsDef_270 x y z u) (max i (max j (max k l)) + 19) := .core_arithmetic_prop_lem_256 x y z u fun t => by
  intro _ _ _ _
  unfold polynomialRingsDef_270
  extract_lets B'
  have : CoreArithmeticNs172 H t B' _ := inferInstance
  rw [core_arithmetic_mem_lem_52]
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (artinGaloisDef_1436 e C x y z u) (max i (max j (max k l)) + 128) := .core_arithmetic_prop_lem_256 x y z u fun t => by
  intro _ _ _ _
  unfold artinGaloisDef_1436
  extract_lets d' c'
  have : CoreArithmeticNs172 H t d' _ := inferInstance
  have : CoreArithmeticNs172 H t c' _ := inferInstance
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

theorem core_arithmetic_prop_lem_3988 : CoreArithmeticNs172 H s (sum_exists_lem_172 e C x (y, z)).1 (max i (max j k) + 10 * 10) ∧
    CoreArithmeticNs172 H s (sum_exists_lem_172 e C x (y, z)).2 (max i (max j k) + 10 * 10) := by
  unfold sum_exists_lem_172
  exact ⟨.lift₃ x y z fun _ => .core_arithmetic_le_lem_78 inferInstance (by decide), .lift₃ x y z fun _ => .core_arithmetic_le_lem_78 inferInstance (by decide)⟩

theorem core_arithmetic_le_lem_3160 (g : CoreArithmeticNs3170 H) (a d : ℕ) : torsionBound e C a d ≤ jump H (a + d) := by
  have ⟨_, _⟩ : CoreArithmeticNs172 H (a + d) a 0 ∧ CoreArithmeticNs172 H (a + d) d 0 := ⟨.ArtinGaloisStruct12 le_self_add, .ArtinGaloisStruct12 le_add_self⟩
  unfold torsionBound
  extract_lets G
  have o : CoreArithmeticNs172 H (a + d) G 10 := .core_arithmetic_le_lem_78 inferInstance (by decide)
  have one : CoreArithmeticNs172 H (a + d) 1 10 := .core_arithmetic_le_lem_78 inferInstance (by decide)
  refine (CoreArithmeticNs172.iterate (P := fun j (p : ℕ × ℕ) => CoreArithmeticNs172 H (a + d) p.1 j ∧ CoreArithmeticNs172 H (a + d) p.2 j) (10 * 10) ⟨one, one⟩
    (fun j p l ⟨_, _⟩ => ?_) (G + 1)).2.core_arithmetic_le_lem_3312 g inferInstance (by decide)
  have := o.core_arithmetic_le_lem_78 l
  simpa only [max_self] using core_arithmetic_prop_lem_3988 (H := H) (e := e) (C := C) (s := a + d) (x := G) (y := p.1) (z := p.2)

end CoreArithmeticNs2522.Closed2
