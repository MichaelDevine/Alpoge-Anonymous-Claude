import Proofs.CoreArithmetic.Closed2Part2

namespace CoreArithmeticNs2522.Closed2

open ArtinGaloisNs2628 CombinatoricsGraphNs334 MatrixLinearNs2430 CoreArithmeticNs2488

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [CoreArithmeticNs172 H s x i] [CoreArithmeticNs172 H s y j]
  [CoreArithmeticNs172 H s z k] [CoreArithmeticNs172 H s u l] [CoreArithmeticNs172 H s v m] [CoreArithmeticNs172 H s w n] [CoreArithmeticNs908 H fun _ => e] [CoreArithmeticNs908 H E] [CoreArithmeticNs64 H C]

instance : CoreArithmeticNs172 H s (polynomialRingsDef_776 x) (i + 16) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold polynomialRingsDef_776
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.abelianHeightsDef_622 x) (i + 8) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold CoreArithmeticNs120.abelianHeightsDef_622
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.polynomialRingsDef_148 x) (i + 13) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold CoreArithmeticNs120.polynomialRingsDef_148
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.abelianHeightsDef_100 x) (i + 6) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold CoreArithmeticNs120.abelianHeightsDef_100
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (matrixLinearDef_1620 x) (i + 6) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold matrixLinearDef_1620
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (lin_indep_eq_lem_20 x) (i + 7) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold lin_indep_eq_lem_20
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (matrixLinearDef_866 x) (i + 9) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold matrixLinearDef_866
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (computableDef_26 x) (i + 14) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold computableDef_26
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.abelianHeightsDef_538 x) (i + 21) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold CoreArithmeticNs120.abelianHeightsDef_538
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.abelianHeightsDef_268 x y z) (max i (max j k) + 42) := .lift₃ x y z fun _ => by
  unfold CoreArithmeticNs120.abelianHeightsDef_268
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (IsFinrankExistsPred2 x y z) (max i (max j k) + 10) := .lift₃ x y z fun _ => by
  unfold IsFinrankExistsPred2
  rw [core_arithmetic_mem_lem_52]
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.sumDef_202 x y z) (max i (max j k) + 66) := .lift₃ x y z fun _ => by
  unfold CoreArithmeticNs120.sumDef_202
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (IsMatrixLinearLePred74 x) (i + 17) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold IsMatrixLinearLePred74
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.abelianHeightsDef_196 x) (i + 13) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold CoreArithmeticNs120.abelianHeightsDef_196
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.abelianHeightsDef_176 x) (i + 33) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold CoreArithmeticNs120.abelianHeightsDef_176
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.abelianHeightsDef_264 x) (i + 39) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold CoreArithmeticNs120.abelianHeightsDef_264
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (IsMatrixLinearLePred68 x) (i + 17) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold IsMatrixLinearLePred68
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.abelianHeightsDef_206 x) (i + 21) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold CoreArithmeticNs120.abelianHeightsDef_206
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.abelianHeightsDef_578 x y) (max i j + 65) := .lift₂ x y fun _ => by
  unfold CoreArithmeticNs120.abelianHeightsDef_578
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.abelianHeightsDef_184 x) (i + 9) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold CoreArithmeticNs120.abelianHeightsDef_184
  rw [core_arithmetic_mem_lem_52]
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs2522.abelianHeightsDef_184 x) (i + 9) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold CoreArithmeticNs2522.abelianHeightsDef_184
  rw [core_arithmetic_mem_lem_52]
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (artinGaloisDef_1252 x) (i + 5) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold artinGaloisDef_1252
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (IsFinrankCardExistsPred4 x) (i + 14) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold IsFinrankCardExistsPred4
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.abelianHeightsDef_542 x) (i + 25) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold CoreArithmeticNs120.abelianHeightsDef_542
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.abelianHeightsDef_6 x y z) (max i (max j k) + 132) := .lift₃ x y z fun _ => by
  unfold CoreArithmeticNs120.abelianHeightsDef_6
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_1242 x) (i + 8) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold coreArithmeticDef_1242
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (IsDiscrFinrankMatrixExistsPred8 x y) (max i j + 18) := .lift₂ x y fun _ => by
  unfold IsDiscrFinrankMatrixExistsPred8
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (coreArithmeticDef_1256 x) (i + 9) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold coreArithmeticDef_1256
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.abelianHeightsDef_378 x y z) (max i (max j k) + 49) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold CoreArithmeticNs120.abelianHeightsDef_378
  extract_lets Y'
  have : CoreArithmeticNs172 H t Y' _ := inferInstance
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (core_arithmetic_eq_lem_12580 e x) (i + 35) := .core_arithmetic_eq_lem_3856 x fun _ => by
  unfold core_arithmetic_eq_lem_12580
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (artinGaloisDef_182 e C x) (i + 93) := .core_arithmetic_eq_lem_3856 x fun t => by
  intro _
  unfold artinGaloisDef_182 artinGaloisDef_1416
  extract_lets D'
  have : CoreArithmeticNs172 H t D' _ := inferInstance
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs1384.artinGaloisDef_944 e C x y) (max i j + 275) := .lift₂ x y fun _ => by
  unfold CoreArithmeticNs1384.artinGaloisDef_944
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (abelianHeightsDef_662 x y) (max i j + 4) := .lift₂ x y fun _ => by
  unfold abelianHeightsDef_662
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (IsAbelianHeightsNeZeroPred42 x y z u) (max i (max j (max k l)) + 21) := .core_arithmetic_prop_lem_256 x y z u fun _ => by
  unfold IsAbelianHeightsNeZeroPred42
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.abelianHeightsDef_336 x y z u) (max i (max j (max k l)) + 53) := .core_arithmetic_prop_lem_256 x y z u fun t => by
  intro _ _ _ _
  unfold CoreArithmeticNs120.abelianHeightsDef_336
  extract_lets D' B'
  have : CoreArithmeticNs172 H t D' _ := inferInstance
  have : CoreArithmeticNs172 H t B' _ := inferInstance
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (abelianHeightsDef_582 x y) (max i j + 11) := .lift₂ x y fun _ => by
  unfold abelianHeightsDef_582
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.abelianHeightsDef_748 x y z) (max i (max j k) + 151) := .lift₃ x y z fun _ => by
  unfold CoreArithmeticNs120.abelianHeightsDef_748
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

instance : CoreArithmeticNs172 H s (CoreArithmeticNs120.abelianHeightsDef_838 x y z) (max i (max j k) + 161) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold CoreArithmeticNs120.abelianHeightsDef_838
  extract_lets k' B' D' H'
  have : CoreArithmeticNs172 H t k' _ := inferInstance
  have : CoreArithmeticNs172 H t B' _ := inferInstance
  have : CoreArithmeticNs172 H t D' _ := inferInstance
  have : CoreArithmeticNs172 H t H' _ := inferInstance
  exact .core_arithmetic_le_lem_78 inferInstance (by decide)

end CoreArithmeticNs2522.Closed2
