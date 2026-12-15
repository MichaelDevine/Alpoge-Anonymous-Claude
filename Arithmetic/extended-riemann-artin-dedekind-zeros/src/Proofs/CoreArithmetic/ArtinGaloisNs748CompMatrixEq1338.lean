module
public import Proofs.ConvexMeasure.CoreArithmeticNs3456ConvexMeasureEq
public import Proofs.CoreArithmetic.FieldToF
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1594Part2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem matrix_eq_lem_1338 {ι : Type} (f : κ → ι) : IsCoreArithmeticExistsPred526 O f = toCoreArithmeticNs16 (IsCoreArithmeticExistsPred526 ℤ f) := by
  ext k i
  simp [IsCoreArithmeticExistsPred526, toCoreArithmeticNs16, Matrix.map_apply, apply_ite]

theorem matrix_le_lem_112 (U : B.val_fld_5954.toCoreArithmeticNs170.Sub Unit) : B.iso κ (U.pow κ) = (B.iso Unit U).pow κ := by
  rw [CoreArithmeticNs170.Sub.submodule_le_lem_2, CoreArithmeticNs170.Sub.submodule_le_lem_2, map_finset_inf]
  refine Finset.inf_congr rfl fun i _ => ?_
  rw [Function.comp_apply, matrix_eq_lem_1338, B.matrix_fld_22]

section ArtinGaloisNs748

variable {Λ : B.T.Sub Unit} (h : CoreArithmeticValuesNs B.T Λ)

theorem core_arithmetic_le_of_matrix_lem_14 {Λ : B.T.Sub Unit} (t : Matrix κ' κ O) : B.iso κ' (((B.iso κ).symm (Λ.pow κ)).map t) ≤ Λ.pow κ' := by
  obtain ⟨U, rfl⟩ := (B.iso Unit).surjective Λ
  rw [← matrix_le_lem_112 B (κ := κ), ← matrix_le_lem_112 B (κ := κ'), OrderIso.symm_apply_apply, OrderIso.le_iff_le]
  exact CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 t U

theorem core_arithmetic_eq_of_mono_lem : Monotone fun S : M.Sub κ => IsConvexMeasureLePred106 h (B.IsPolynomialRingsExistsPred102 S) := fun S S' hle =>
  convex_measure_le_lem_434 h (B.prop_fld_224 S).1.1 (B.prop_fld_224 S').1.1 (B.IsPolynomialRingsExistsPred102.monotone hle)

def coreArithmeticDef_1382 : M.Sub κ →o B.T.Sub κ := ⟨fun S => IsConvexMeasureLePred106 h (B.IsPolynomialRingsExistsPred102 S), core_arithmetic_eq_of_mono_lem B h⟩

theorem core_arithmetic_eq_lem_13174 (S : M.Sub κ) :
    (B.T.core_arithmetic_prop_lem_1400 Λ h).ConvexMeasureNs26 (coreArithmeticDef_1382 B h S) ∧ (B.T.core_arithmetic_prop_lem_1400 Λ h).artinGaloisDef_56 (coreArithmeticDef_1382 B h S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  obtain ⟨h1, h2⟩ := convex_measure_prop_lem_1636 h (B.prop_fld_224 S).1
  exact ⟨h1, h2.trans (B.prop_fld_224 S).2⟩

theorem core_arithmetic_eq_lem_7360 (S : M.Sub κ) (S' : M.Sub κ') :
    coreArithmeticDef_1382 B h (S.convex_measure_eq_lem_4092 S' : M.Sub (κ ⊕ κ')) = (coreArithmeticDef_1382 B h S).convex_measure_eq_lem_4092 (coreArithmeticDef_1382 B h S') := by
  show IsConvexMeasureLePred106 h (B.IsPolynomialRingsExistsPred102 (S.convex_measure_eq_lem_4092 S')) = (IsConvexMeasureLePred106 h (B.IsPolynomialRingsExistsPred102 S)).convex_measure_eq_lem_4092 (IsConvexMeasureLePred106 h (B.IsPolynomialRingsExistsPred102 S'))
  rw [B.prop_fld_1888]
  exact convex_measure_eq_lem_7498 h (B.prop_fld_224 S).1 (B.prop_fld_224 S').1

theorem core_arithmetic_eq_of_matrix_lem_68 (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ') :
    coreArithmeticDef_1382 B h (S ⊓ S'.tensorLiouvilleDef_10 (toF t)) = coreArithmeticDef_1382 B h S ⊓ B.iso κ (((B.iso κ').symm (coreArithmeticDef_1382 B h S')).tensorLiouvilleDef_10 t) := by
  show IsConvexMeasureLePred106 h (B.IsPolynomialRingsExistsPred102 (S ⊓ S'.tensorLiouvilleDef_10 (toF t))) =
    IsConvexMeasureLePred106 h (B.IsPolynomialRingsExistsPred102 S) ⊓ B.iso κ (((B.iso κ').symm (IsConvexMeasureLePred106 h (B.IsPolynomialRingsExistsPred102 S'))).tensorLiouvilleDef_10 t)
  have hC := (B.prop_fld_224 S).1.1
  have hC' := (B.prop_fld_224 S').1.1
  have matrix_det_le_of_cont_lem : Λ.pow κ ≤ B.iso κ (((B.iso κ').symm (Λ.pow κ')).tensorLiouvilleDef_10 t) := by
    rw [← OrderIso.symm_apply_le, ← CoreArithmeticNs170.Sub.matrix_iff_lem_18, OrderIso.le_symm_apply]
    exact core_arithmetic_le_of_matrix_lem_14 B t
  simp only [IsConvexMeasureLePred106]
  rw [B.core_arithmetic_eq_of_matrix_prime_lem_12, B.prop_fld_140 _ t _ hC _ hC']
  simp only [InfHomClass.map_inf, CoreArithmeticNs170.Sub.matrix_eq_lem_32]
  apply le_antisymm
  · exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf (inf_le_left.trans matrix_det_le_of_cont_lem) (inf_le_right.trans inf_le_right))
  · exact le_inf (inf_le_left.trans inf_le_left)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))

theorem core_arithmetic_le_of_matrix_lem_58 (t : Matrix κ' κ O) (S : M.Sub κ) :
    B.iso κ' (((B.iso κ).symm (coreArithmeticDef_1382 B h S)).map t) ≤ coreArithmeticDef_1382 B h (S.map (toF t)) := by
  show B.iso κ' (((B.iso κ).symm (IsConvexMeasureLePred106 h (B.IsPolynomialRingsExistsPred102 S))).map t) ≤ IsConvexMeasureLePred106 h (B.IsPolynomialRingsExistsPred102 (S.map (toF t)))
  have hC := (B.prop_fld_224 S).1.1
  refine le_inf ?_ ?_
  · refine le_trans ((B.iso κ').monotone (CoreArithmeticNs170.Sub.matrix_le_lem_6 t ((B.iso κ).symm.monotone inf_le_left))) ?_
    exact core_arithmetic_le_of_matrix_lem_14 B t
  · refine le_trans ((B.iso κ').monotone (CoreArithmeticNs170.Sub.matrix_le_lem_6 t ((B.iso κ).symm.monotone inf_le_right))) ?_
    rw [← B.matrix_linear_mem_of_submodule_lem_156 _ t _ hC]
    exact (B.T.submodule_abs_le_lem_32 _ (B.prop_fld_2064 t _ hC) (B.prop_fld_224 _).1.1).mpr (B.convex_measure_eq_of_matrix_lem_88 t S)

end ArtinGaloisNs748

def _root_.AnalyticZeroFree.Field.TensorLiouvilleNs6.core_arithmetic_prop_lem_1400 (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) (Λ : B.T.Sub Unit) (h : CoreArithmeticValuesNs B.T Λ) :
    TensorLiouvilleNs6 𝔽 O M P 𝔓 :=
  { B with
    T := B.T.core_arithmetic_prop_lem_1400 Λ h
    prop_fld_2112 := fun t => core_arithmetic_le_of_matrix_lem_14 B t
    IsPolynomialRingsExistsPred102 := coreArithmeticDef_1382 B h
    prop_fld_224 := core_arithmetic_eq_lem_13174 B h
    prop_fld_1888 := core_arithmetic_eq_lem_7360 B h
    core_arithmetic_eq_of_matrix_prime_lem_12 := core_arithmetic_eq_of_matrix_lem_68 B h
    convex_measure_eq_of_matrix_lem_88 := core_arithmetic_le_of_matrix_lem_58 B h }

section Comp

variable (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)

theorem core_arithmetic_eq_of_mono_lem_6 : Monotone fun S : M.Sub κ => B.IsPolynomialRingsExistsPred102 (φ.app κ S) := fun _ _ hle =>
  B.IsPolynomialRingsExistsPred102.monotone (OrderHomClass.mono (φ.app κ) hle)

def coreArithmeticDef_126 : M.Sub κ →o B.T.Sub κ := ⟨fun S => B.IsPolynomialRingsExistsPred102 (φ.app κ S), core_arithmetic_eq_of_mono_lem_6 B φ⟩

include hφ in
theorem core_arithmetic_eq_lem_20424 (S : M.Sub κ) : B.T.ConvexMeasureNs26 (coreArithmeticDef_126 B φ S) ∧ B.T.artinGaloisDef_56 (coreArithmeticDef_126 B φ S) = ConvexMeasureNs826.matrixLinearDef_900 S :=
  ⟨(B.prop_fld_224 _).1, (B.prop_fld_224 _).2.trans (hφ κ S)⟩

theorem core_arithmetic_eq_lem_6432 (S : M.Sub κ) (S' : M.Sub κ') :
    coreArithmeticDef_126 B φ (S.convex_measure_eq_lem_4092 S' : M.Sub (κ ⊕ κ')) = (coreArithmeticDef_126 B φ S).convex_measure_eq_lem_4092 (coreArithmeticDef_126 B φ S') := by
  show B.IsPolynomialRingsExistsPred102 (φ.app _ (S.convex_measure_eq_lem_4092 S')) = (B.IsPolynomialRingsExistsPred102 (φ.app κ S)).convex_measure_eq_lem_4092 (B.IsPolynomialRingsExistsPred102 (φ.app κ' S'))
  rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1308]
  exact B.prop_fld_1888 _ _

theorem core_arithmetic_eq_of_matrix_lem_728 (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ') :
    coreArithmeticDef_126 B φ (S ⊓ S'.tensorLiouvilleDef_10 (toF t)) = coreArithmeticDef_126 B φ S ⊓ B.iso κ (((B.iso κ').symm (coreArithmeticDef_126 B φ S')).tensorLiouvilleDef_10 t) := by
  show B.IsPolynomialRingsExistsPred102 (φ.app κ (S ⊓ S'.tensorLiouvilleDef_10 (toF t))) =
    B.IsPolynomialRingsExistsPred102 (φ.app κ S) ⊓ B.iso κ (((B.iso κ').symm (B.IsPolynomialRingsExistsPred102 (φ.app κ' S'))).tensorLiouvilleDef_10 t)
  rw [InfHomClass.map_inf, φ.matrix_fld_26]
  exact B.core_arithmetic_eq_of_matrix_prime_lem_12 t _ _

theorem core_arithmetic_le_of_matrix_lem_94 (t : Matrix κ' κ O) (S : M.Sub κ) :
    B.iso κ' (((B.iso κ).symm (coreArithmeticDef_126 B φ S)).map t) ≤ coreArithmeticDef_126 B φ (S.map (toF t)) := by
  show B.iso κ' (((B.iso κ).symm (B.IsPolynomialRingsExistsPred102 (φ.app κ S))).map t) ≤ B.IsPolynomialRingsExistsPred102 (φ.app κ' (S.map (toF t)))
  rw [φ.core_arithmetic_eq_lem_4674]
  exact B.convex_measure_eq_of_matrix_lem_88 t _

end Comp

def _root_.AnalyticZeroFree.Field.TensorLiouvilleNs6.comp (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) :
    TensorLiouvilleNs6 𝔽 O M P 𝔓 :=
  { B with
    IsPolynomialRingsExistsPred102 := coreArithmeticDef_126 B φ
    prop_fld_224 := core_arithmetic_eq_lem_20424 B φ hφ
    prop_fld_1888 := core_arithmetic_eq_lem_6432 B φ
    core_arithmetic_eq_of_matrix_prime_lem_12 := core_arithmetic_eq_of_matrix_lem_728 B φ
    convex_measure_eq_of_matrix_lem_88 := core_arithmetic_le_of_matrix_lem_94 B φ }

variable (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)

theorem core_arithmetic_eq_lem_12040 (y : M.F) (hy : (Set.range y.step).Finite) :
    (B.comp φ hφ).norm_iff_lem.val_fld_6074 y = B.norm_iff_lem.val_fld_6074 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (fun A => hφ Unit A) y) := by
  have hs : (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (fun A => hφ Unit A) y).step = φ.app Unit ∘ y.step :=
    funext fun a => ConvexMeasureNs826.convex_measure_eq_lem_6416 _ _ y a
  have hy' : (Set.range (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (fun A => hφ Unit A) y).step).Finite := by
    rw [hs, Set.range_comp]
    exact hy.image _
  have h1 := (B.comp φ hφ).norm_iff_lem.prop_fld_572 y hy
  have h2 := B.norm_iff_lem.prop_fld_572 _ hy'
  simp only [hs, Function.comp_apply] at h2
  exact Chain2.ext (Subtype.ext (h1.unique h2))

theorem core_arithmetic_eq_lem_6648 (y : M.F) :
    (B.comp φ hφ).norm_iff_lem.val_fld_6074 y = B.norm_iff_lem.val_fld_6074 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (fun A => hφ Unit A) y) := by
  have := Continuous.ext_on FilteredRingGrading.abs_eq_lem_1412 (B.comp φ hφ).norm_iff_lem.cont_fld
    (B.norm_iff_lem.cont_fld.comp (MatrixLinearNs370.convex_measure_eq_lem_5174 φ (fun A => hφ Unit A)).continuous)
    (fun y hy => core_arithmetic_eq_lem_12040 B φ hφ y hy)
  exact congrFun this y

theorem core_arithmetic_eq_lem_15890 (y : M.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (fun A => hφ Unit A) y.matrix_linear_eq_lem_3254 = (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (fun A => hφ Unit A) y).matrix_linear_eq_lem_3254 := by
  apply FilteredRingGrading.convex_measure_le_lem_124 dense_univ
  intro a _
  simp [FilteredRingGrading.matrix_linear_eq_lem_3254, MatrixLinearNs370.convex_measure_iff_lem_26]

theorem core_arithmetic_eq_lem_514 (y : M.F) : (B.comp φ hφ).norm_iff_lem.nu_2 y = B.norm_iff_lem.nu_2 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (fun A => hφ Unit A) y) := by
  show (B.comp φ hφ).norm_iff_lem.val_fld_6074 y.matrix_linear_eq_lem_3254 = B.norm_iff_lem.val_fld_6074 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (fun A => hφ Unit A) y).matrix_linear_eq_lem_3254
  rw [core_arithmetic_eq_lem_6648, core_arithmetic_eq_lem_15890]

theorem core_arithmetic_eq_lem_18602 (y : M.F) (n : B.T.toConvexMeasureNs1682.X) :
    (B.comp φ hφ).norm_iff_lem.b y n = B.norm_iff_lem.b (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (fun A => hφ Unit A) y) n := by
  simp only [Place.b, core_arithmetic_eq_lem_514, ConvexMeasureNs826.convex_measure_eq_zero_lem_1064]
  rfl

end ArtinDedekindLSeries.ArtinGaloisNs748
