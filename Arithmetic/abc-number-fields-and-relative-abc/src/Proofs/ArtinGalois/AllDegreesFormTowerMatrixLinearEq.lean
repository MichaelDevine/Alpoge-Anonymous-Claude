import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearNs112
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs226
import Proofs.ArtinGalois.PlacedTensorLiouvilleBaseChange
import Proofs.ArtinGalois.CoreArithmeticBlocksNs2CoeffEqZero

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville

section Tower
variable {K K' W : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup W] [Module K' W]
  [Module K W]
  [IsScalarTower K K' W] {ι κ : Type}

theorem matrix_linear_eq_of_matrix_lem_798 [Fintype ι] (t : Matrix κ ι K) (x : ι → W) :
    arithmeticAction W (t.map (algebraMap K K')) x = arithmeticAction W t x := by
  funext k
  simp only [matrix_sum_iff_lem_12, Matrix.map_apply, algebraMap_smul]

theorem matrix_linear_eq_of_submodule_matrix_lem_8 [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (ι → W)) :
    (B.map (arithmeticAction W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).map (arithmeticAction W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, matrix_linear_eq_of_matrix_lem_798]

theorem matrix_linear_eq_of_submodule_matrix_lem_14 [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (κ → W)) :
    (B.comap (arithmeticAction W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).comap (arithmeticAction W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, matrix_linear_eq_of_matrix_lem_798]

theorem matrix_linear_eq_of_submodule_lem_26 (f : κ → ι) (B : Submodule K' (κ → W)) :
    (B.comap (LinearMap.funLeft K' W f)).restrictScalars K =
      (B.restrictScalars K).comap (LinearMap.funLeft K W f) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap]
  exact Iff.rfl
end Tower

theorem matrix_linear_eq_of_matrix_lem_1302 {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}
    (t : Matrix κ ι ℤ) :
    (matrixMatrixDef_262 K t).map (algebraMap K K') = matrixMatrixDef_262 K' t := by
  ext k i
  simp

section Restrict
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] (M : ConvexMeasureNs826.{0} K')

@[reducible] def matrixLinearDef_1396 : Module K M.W := Module.compHom M.W (algebraMap K K')

attribute [local instance 10] matrixLinearDef_1396

theorem submodule_eq_lem_292 : IsScalarTower K K' M.W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] submodule_eq_lem_292

def IsSubmoduleAbsExistsPred68 (ι : Type) : Set (Submodule K (ι → M.W)) := {A | ∃ B ∈ M.D ι, B.restrictScalars K = A}

theorem matrix_linear_prop_lem_2300 : SubmoduleStruct54 K M.W (IsSubmoduleAbsExistsPred68 K M) where
  bot_mem ι _ := ⟨⊥, M.bot_mem ι, by simp⟩
  inf_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊓ B, M.inf_mem hA hB, Submodule.restrictScalars_inf K A B⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊔ B, M.sup_mem hA hB, Submodule.restrictScalars_sup K A B⟩
  map_mem t := by
    rintro A ⟨B, hB, rfl⟩
    exact ⟨_, M.map_mem (t.map (algebraMap K K')) hB, matrix_linear_eq_of_submodule_matrix_lem_8 t B⟩
  polynomial_rings_mem_lem_380 t := by
    rintro B ⟨C, hC, rfl⟩
    exact ⟨_, M.polynomial_rings_mem_lem_380 (t.map (algebraMap K K')) hC, matrix_linear_eq_of_submodule_matrix_lem_14 t C⟩

def IsSubmoduleExistsPred98 : CoreArithmeticNs170.{0} K := CoreArithmeticNs170.convexMeasureDef_16 M.W (IsSubmoduleAbsExistsPred68 K M) (matrix_linear_prop_lem_2300 K M)

theorem matrix_linear_exists_of_submodule_lem_44 {ι : Type} {A : Submodule K (ι → M.W)} (h : A ∈ (IsSubmoduleExistsPred98 K M).D ι) :
    ∃ B ∈ M.D ι, B.restrictScalars K = A := h

def matrixLinearDef_660 (ι : Type) [Fintype ι] : M.Sub ι ≃o (IsSubmoduleExistsPred98 K M).Sub ι where
  toFun B := ⟨B.1.restrictScalars K, B.1, B.2, rfl⟩
  invFun A := ⟨(matrix_linear_exists_of_submodule_lem_44 K M A.2).choose, (matrix_linear_exists_of_submodule_lem_44 K M A.2).choose_spec.1⟩
  left_inv B := Subtype.ext <| Submodule.restrictScalars_injective K _ _
    (show ∃ C ∈ M.D ι, C.restrictScalars K =
        B.1.restrictScalars K from ⟨B.1, B.2, rfl⟩).choose_spec.2
  right_inv A := Subtype.ext (matrix_linear_exists_of_submodule_lem_44 K M A.2).choose_spec.2
  map_rel_iff' := Iff.rfl

variable {K M} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_eq_of_matrix_lem_538 (t : Matrix κ ι K) (B : M.Sub ι) :
    matrixLinearDef_660 K M κ (B.map (t.map (algebraMap K K'))) = (matrixLinearDef_660 K M ι B).map t :=
  Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem_8 t B.1)

theorem matrix_linear_eq_of_matrix_lem_782 (t : Matrix κ ι K) (B : M.Sub κ) :
    matrixLinearDef_660 K M ι (B.tensorLiouvilleDef_10 (t.map (algebraMap K K'))) = (matrixLinearDef_660 K M κ B).tensorLiouvilleDef_10 t :=
  Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem_14 t B.1)

theorem matrix_linear_eq_of_matrix_lem_692 (t : Matrix κ ι K) (A : (IsSubmoduleExistsPred98 K M).Sub ι) :
    (matrixLinearDef_660 K M κ).symm (A.map t) =
        ((matrixLinearDef_660 K M ι).symm A).map (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, matrix_linear_eq_of_matrix_lem_538, OrderIso.apply_symm_apply]

theorem matrix_linear_eq_of_matrix_lem_966 (t : Matrix κ ι K) (A : (IsSubmoduleExistsPred98 K M).Sub κ) :
    (matrixLinearDef_660 K M ι).symm (A.tensorLiouvilleDef_10 t) =
        ((matrixLinearDef_660 K M κ).symm A).tensorLiouvilleDef_10 (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, matrix_linear_eq_of_matrix_lem_782, OrderIso.apply_symm_apply]

theorem matrix_linear_eq_lem_992 (B : M.Sub ι) (C : M.Sub κ) :
    matrixLinearDef_660 K M (ι ⊕ κ) (B.convex_measure_eq_lem_4092 C) = (matrixLinearDef_660 K M ι B).convex_measure_eq_lem_4092 (matrixLinearDef_660 K M κ C) :=
  Subtype.ext <| by
    show (PlacedTensorLiouville.convex_measure_eq_lem_4092 B.1 C.1).restrictScalars K =
        PlacedTensorLiouville.convex_measure_eq_lem_4092 (B.1.restrictScalars K) (C.1.restrictScalars K)
    simp only [PlacedTensorLiouville.convex_measure_eq_lem_4092, Submodule.restrictScalars_inf, matrix_linear_eq_of_submodule_lem_26]

theorem matrix_linear_eq_lem_7496 {J : Type} [Fintype J] (B : J → M.Sub ι) :
    matrixLinearDef_660 K M (ι × J) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 B) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => matrixLinearDef_660 K M ι (B j) :=
  Subtype.ext <| by
    show (⨅ j, (B j).1.comap (LinearMap.funLeft K' M.W fun i => (i, j))).restrictScalars K =
      ⨅ j, ((B j).1.restrictScalars K).comap (LinearMap.funLeft K M.W fun i => (i, j))
    simp only [Submodule.restrictScalars_iInf, matrix_linear_eq_of_submodule_lem_26]

variable (K M) in
abbrev matrixLinearDef_992 {ι : Type} [Fintype ι] (A B : (IsSubmoduleExistsPred98 K M).Sub ι) : ℝ≥0∞ :=
  M.rel ((matrixLinearDef_660 K M ι).symm A) ((matrixLinearDef_660 K M ι).symm B)

variable (K M) in
theorem matrix_linear_prop_lem_1034 : ConvexMeasureStruct74 (IsSubmoduleExistsPred98 K M) (matrixLinearDef_992 K M) where
  convex_measure_eq_zero_lem_766 h := M.convex_measure_eq_zero_lem_766 ((matrixLinearDef_660 K M _).symm.monotone h)
  prop_fld_2318 A B := by simp only [matrixLinearDef_992, map_inf, M.prop_fld_2318]
  rel_add h h' := M.rel_add ((matrixLinearDef_660 K M _).symm.monotone h)
      ((matrixLinearDef_660 K M _).symm.monotone h')
  rel_map t A B := by
    simp only [matrixLinearDef_992, map_sup, matrix_linear_eq_of_matrix_lem_692, matrix_linear_eq_of_matrix_lem_966]
    exact M.rel_map _ _ _

variable (K M) in
theorem matrix_linear_prop_lem_582 : ConvexMeasureStruct120 (CoreArithmeticNs3730.convexMeasureDef_16 (IsSubmoduleExistsPred98 K M) (matrixLinearDef_992 K M)
    (matrix_linear_prop_lem_1034 K M)) where
  strict h := (matrixLinearDef_660 K M _).symm.le_iff_le.1 (M.strict h)
  complete :=
    ⟨fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.up (fun n => (matrixLinearDef_660 K M _).symm (A n))
        ((matrixLinearDef_660 K M _).symm.monotone.comp hA) h
      exact ⟨matrixLinearDef_660 K M _ B, fun n => by simpa [matrixLinearDef_992] using le n, by
          simpa [matrixLinearDef_992] using lim⟩,
    fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.down (fun n => (matrixLinearDef_660 K M _).symm (A n))
        ((matrixLinearDef_660 K M _).symm.monotone.comp_antitone hA) h
      exact ⟨matrixLinearDef_660 K M _ B, fun n => by simpa [matrixLinearDef_992] using le n, by
          simpa [matrixLinearDef_992] using lim⟩⟩
  fin := by simpa [matrixLinearDef_992] using M.fin

variable (K M) in
def matrixLinearDef_388 : ConvexMeasureNs826.{0} K :=
  ConvexMeasureNs826.convexMeasureDef_16 (CoreArithmeticNs3730.convexMeasureDef_16 (IsSubmoduleExistsPred98 K M) (matrixLinearDef_992 K M) (matrix_linear_prop_lem_1034 K M))
      (matrix_linear_prop_lem_582 K M)

variable (K M) in
def matrixDef_338 (ι : Type) [Fintype ι] : M.Sub ι ≃o (matrixLinearDef_388 K M).Sub ι := matrixLinearDef_660 K M ι

theorem matrix_linear_eq_of_matrix_lem_1382 (t : Matrix κ ι K) (B : M.Sub ι) :
    matrixDef_338 K M κ (B.map (t.map (algebraMap K K'))) = (matrixDef_338 K M ι B).map t :=
  matrix_linear_eq_of_matrix_lem_538 t B

theorem matrix_linear_eq_of_matrix_lem_242 (t : Matrix κ ι K) (B : M.Sub κ) :
    matrixDef_338 K M ι (B.tensorLiouvilleDef_10 (t.map (algebraMap K K'))) = (matrixDef_338 K M κ B).tensorLiouvilleDef_10 t :=
  matrix_linear_eq_of_matrix_lem_782 t B

theorem matrix_linear_eq_of_matrix_lem_612 (t : Matrix κ ι K) (A : (matrixLinearDef_388 K M).Sub ι) :
    (matrixDef_338 K M κ).symm (A.map t) =
        ((matrixDef_338 K M ι).symm A).map (t.map (algebraMap K K')) :=
  matrix_linear_eq_of_matrix_lem_692 t A

theorem matrix_linear_eq_of_matrix_lem_970 (t : Matrix κ ι K) (A : (matrixLinearDef_388 K M).Sub κ) :
    (matrixDef_338 K M ι).symm (A.tensorLiouvilleDef_10 t) =
        ((matrixDef_338 K M κ).symm A).tensorLiouvilleDef_10 (t.map (algebraMap K K')) :=
  matrix_linear_eq_of_matrix_lem_966 t A

theorem matrix_linear_eq_lem_2052 (B : M.Sub ι) (C : M.Sub κ) :
    matrixDef_338 K M (ι ⊕ κ) (B.convex_measure_eq_lem_4092 C) = (matrixDef_338 K M ι B).convex_measure_eq_lem_4092 (matrixDef_338 K M κ C) :=
  matrix_linear_eq_lem_992 B C

theorem matrix_linear_eq_lem_11790 {J : Type} [Fintype J] (B : J → M.Sub ι) :
    matrixDef_338 K M (ι × J) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 B) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => matrixDef_338 K M ι (B j) :=
  matrix_linear_eq_lem_7496 B

theorem matrix_linear_prop_lem_768 (A : (matrixLinearDef_388 K M).Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := matrixLinearDef_388 K M) A = ConvexMeasureNs826.matrixLinearDef_900 ((matrixDef_338 K M ι).symm A) := by
  show (M.rel ((matrixLinearDef_660 K M ι).symm A) ((matrixLinearDef_660 K M ι).symm ⊥)).toReal = _
  rw [map_bot]
  rfl

theorem matrix_eq_lem_706 (B : M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (M := matrixLinearDef_388 K M) (matrixDef_338 K M ι B) =
    ConvexMeasureNs826.matrixLinearDef_900 B := by
  rw [matrix_linear_prop_lem_768, OrderIso.symm_apply_apply]

theorem matrix_linear_eq_of_matrix_lem_1084 {ρ : Type} [Fintype ρ] (v : Matrix ρ κ K) (U : κ → M.Sub Unit) :
    (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) (matrixDef_338 K M Unit (U i)) : (matrixLinearDef_388 K M).Sub ρ) =
      matrixDef_338 K M ρ (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v.map (algebraMap K K') r i) (U i)) := by
  rw [ConvexMeasureNs826.matrix_eq_lem_654 (M := matrixLinearDef_388 K M) v fun i => matrixDef_338 K M Unit (U i),
    ConvexMeasureNs826.matrix_eq_lem_654 (M := M) (v.map (algebraMap K K')) U, ← matrix_linear_eq_lem_11790, ← matrix_linear_eq_of_matrix_lem_1382]
  rfl

def matrixLinearDef_796 {G : Type} [Group G] (a : ConvexMeasureNs826.ConvexMeasureNs1594 G M) : ConvexMeasureNs826.ConvexMeasureNs1594 G (matrixLinearDef_388 K M) where
  hom g :=
    { app ι _ :=
        { toFun A := matrixDef_338 K M ι ((a.hom g).app ι ((matrixDef_338 K M ι).symm A))
          map_sup' A B := by simp only [map_sup]
          map_inf' A B := by simp only [map_inf]
          map_top' := by simp only [map_top]
          map_bot' := by simp only [map_bot] }
      core_arithmetic_eq_lem_4674 t A := by
        show matrixDef_338 K M _ ((a.hom g).app _ ((matrixDef_338 K M _).symm (A.map t))) =
          (matrixDef_338 K M _ ((a.hom g).app _ ((matrixDef_338 K M _).symm A))).map t
        rw [matrix_linear_eq_of_matrix_lem_612, (a.hom g).core_arithmetic_eq_lem_4674, matrix_linear_eq_of_matrix_lem_1382]
      matrix_fld_26 t A := by
        show matrixDef_338 K M _ ((a.hom g).app _ ((matrixDef_338 K M _).symm (A.tensorLiouvilleDef_10 t))) =
          (matrixDef_338 K M _ ((a.hom g).app _ ((matrixDef_338 K M _).symm A))).tensorLiouvilleDef_10 t
        rw [matrix_linear_eq_of_matrix_lem_970, (a.hom g).matrix_fld_26, matrix_linear_eq_of_matrix_lem_242] }
  one ι _ A := by
    show matrixDef_338 K M ι ((a.hom 1).app ι ((matrixDef_338 K M ι).symm A)) = A
    rw [a.one, OrderIso.apply_symm_apply]
  mul g h ι _ A := by
    show matrixDef_338 K M ι ((a.hom (g * h)).app ι ((matrixDef_338 K M ι).symm A)) =
      matrixDef_338 K M ι ((a.hom g).app ι ((matrixDef_338 K M ι).symm
        (matrixDef_338 K M ι ((a.hom h).app ι ((matrixDef_338 K M ι).symm A)))))
    rw [a.mul, OrderIso.symm_apply_apply]
  matrixLinearDef_900 g ι _ A := by
    show ConvexMeasureNs826.matrixLinearDef_900 (M := matrixLinearDef_388 K M)
        (matrixDef_338 K M ι ((a.hom g).app ι ((matrixDef_338 K M ι).symm A))) = _
    rw [matrix_eq_lem_706, a.matrixLinearDef_900, matrix_linear_prop_lem_768]

end Restrict

section Reduction
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] {A : ConvexMeasureNs210 ℚ} {T : Closed2}
  {b : ConvexMeasureNs1244 A.M T}

theorem matrix_linear_prop_lem_258 (r : MatrixLinearNs112 A b K') :
    r.res.ConvexMeasureNs68 (matrixLinearDef_388 K r.res.M)
        ⟨matrixDef_338 K r.res.M Unit, (matrixDef_338 K r.res.M Unit).monotone⟩
      (matrixLinearDef_796 (⟨r.res.act, r.res.prop_fld_1460⟩ : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) r.res.M)) where
  matrixLinearDef_900 := matrix_eq_lem_706
  top := (matrixDef_338 K r.res.M Unit).map_top
  act g S := by
    show matrixDef_338 K _ Unit ((r.res.act.hom g).app Unit
        ((matrixDef_338 K _ Unit).symm (matrixDef_338 K _ Unit S))) = _
    rw [OrderIso.symm_apply_apply]
    rfl
  pair _ _ _ _ a a' := by
    show ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_338 K _ Unit _ ⊓ matrixDef_338 K _ Unit _) = ConvexMeasureNs826.matrixLinearDef_900 _
    rw [← map_inf, matrix_eq_lem_706]
  power c _ _ _ _ v x a hx := by
    show ConvexMeasureNs826.matrixLinearDef_900 (M := matrixLinearDef_388 K r.res.M)
        (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => v k i) (matrixDef_338 K _ Unit _)) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := matrixLinearDef_388 K r.res.M)
          (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => v k i) (matrixDef_338 K _ Unit _))
    rw [matrix_linear_eq_of_matrix_lem_1084, matrix_linear_eq_of_matrix_lem_1084, matrix_eq_lem_706, matrix_eq_lem_706]
    exact r.res.power c (v.map (algebraMap K K')) x a hx

def matrixLinearDef_1594 (r : MatrixLinearNs112 A b K') : MatrixLinearNs112 A b K where
  res := (matrix_linear_prop_lem_258 K r).convexMeasureDef_26
  red {ι} _ := ⟨fun S => matrixDef_338 K r.res.M ι (r.red S), fun _ _ h =>
      (matrixDef_338 K r.res.M ι).monotone (r.red.monotone h)⟩
  convex_measure_eq_lem_6836 S := (matrix_eq_lem_706 _).trans (r.convex_measure_eq_lem_6836 S)
  artin_galois_mem_lem_548 x a hx := congrArg (matrixDef_338 K r.res.M Unit) (r.artin_galois_mem_lem_548 x a hx)
  convex_measure_eq_zero_lem_36 g ι _ S := by
    show matrixDef_338 K _ ι (r.red _) = matrixDef_338 K _ ι ((r.res.act.hom g).app ι
      ((matrixDef_338 K _ ι).symm (matrixDef_338 K _ ι (r.red S))))
    rw [OrderIso.symm_apply_apply, r.convex_measure_eq_zero_lem_36]
  matrix_linear_eq_of_finrank_lem_2 S S' := by
    show matrixDef_338 K _ _ (r.red (S.convex_measure_eq_lem_4092 S')) =
        (matrixDef_338 K _ _ (r.red S)).convex_measure_eq_lem_4092 (matrixDef_338 K _ _ (r.red S'))
    rw [r.matrix_linear_eq_of_finrank_lem_2, matrix_linear_eq_lem_2052]
  convex_measure_le_of_matrix_lem_34 t S := by
    obtain ⟨le, rel⟩ := r.convex_measure_le_of_matrix_lem_34 t S
    have e : (matrixDef_338 K r.res.M _ (r.red S)).map (matrixMatrixDef_262 K t) =
        matrixDef_338 K r.res.M _ ((r.red S).map (matrixMatrixDef_262 K' t)) := by
      rw [← matrix_linear_eq_of_matrix_lem_1382, matrix_linear_eq_of_matrix_lem_1302]
    refine ⟨?_, ?_⟩
    · show (matrixDef_338 K r.res.M _ (r.red S)).map (matrixMatrixDef_262 K t) ≤
          matrixDef_338 K r.res.M _ (r.red _)
      rw [e]
      exact (matrixDef_338 K r.res.M _).monotone le
    · show (matrixLinearDef_388 K r.res.M).rel (matrixDef_338 K r.res.M _ (r.red _))
        ((matrixDef_338 K r.res.M _ (r.red S)).map (matrixMatrixDef_262 K t)) ≤ _
      rw [e]
      show r.res.M.rel ((matrixDef_338 K r.res.M _).symm (matrixDef_338 K r.res.M _ _))
        ((matrixDef_338 K r.res.M _).symm (matrixDef_338 K r.res.M _ _)) ≤ _
      rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
      exact rel

end Reduction

def primeDef_140 (A : MatrixLinearNs110) (P : Nat.Primes) : MatrixLinearNs112 A.toConvexMeasureNs210 (A.primePrimeDef_18 P) (PrimeZmodPrimeStruct P) where
  res := A.res P
  red := A.red P
  convex_measure_eq_lem_6836 := A.convex_measure_eq_lem_6836 P
  artin_galois_mem_lem_548 := A.artin_galois_mem_lem_548 P
  convex_measure_eq_zero_lem_36 := A.convex_measure_eq_zero_lem_36 P
  matrix_linear_eq_of_finrank_lem_2 := A.matrix_linear_eq_of_finrank_lem_2 P
  convex_measure_le_of_matrix_lem_34 := A.convex_measure_le_of_matrix_lem_34 P

end Arithmetic2.AllDegreesForm

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville

theorem matrix_eq_lem_708 {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n]
    [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def artinGaloisDef_28 {M : ConvexMeasureNs826.{0} K} {N : ConvexMeasureNs826.{0} K'} (B : ConvexMeasureNs826.BaseChange M N) (ι : Type)
    [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem artin_galois_eq_lem_514 {M : ConvexMeasureNs826.{0} K} {N : ConvexMeasureNs826.{0} K'} (B : ConvexMeasureNs826.BaseChange M N) {ι : Type}
    [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [ConvexMeasureNs826.convex_measure_eq_lem_6992, ConvexMeasureNs2062.rel, ConvexMeasureNs826.convex_measure_eq_lem_1920, ← InfHomClass.map_inf, B.prop_fld_1656]

variable [Algebra.IsAlgebraic K K']

theorem convex_measure_prop_lem_1574 (A : ConvexMeasureNs210 K) {N : ConvexMeasureNs826.{0} K'} (B : ConvexMeasureNs826.BaseChange A.M N)
    {b : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.ConvexMeasureNs68 N (artinGaloisDef_28 B Unit) b where
  matrixLinearDef_900 := B.prop_fld_1656 Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.prop_fld_1656 Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem artin_galois_prop_of_matrix_lem_30 [Fintype K] {M : ConvexMeasureNs826.{0} K} {N : ConvexMeasureNs826.{0} K'}
    (B : ConvexMeasureNs826.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) =
        ConvexMeasureNs826.matrixLinearDef_900 (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := CoreArithmeticBlocksNs2.coeff_eq_zero_of_mvpoly_poly_lem_50 t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (CoreArithmeticBlocksNs2.card_lt_lem b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [matrix_eq_lem_708]

theorem matrix_prop_lem_4 [Fintype K] {A : ConvexMeasureNs210 ℚ} {T : Closed2} {b : ConvexMeasureNs1244 A.M T}
    (r : MatrixLinearNs112 A b K) :
    ∃ r' : MatrixLinearNs112 A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K')
        (S : A.M.Sub ι),
      ConvexMeasureNs826.matrixLinearDef_900 (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        ConvexMeasureNs826.matrixLinearDef_900 (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.artin_galois_nonempty_lem_12 (K' := K')
  obtain ⟨a, ha⟩ := B.convex_measure_eq_lem_5202 ⟨r.res.act, r.res.prop_fld_1460⟩
  refine ⟨{ res := (convex_measure_prop_lem_1574 r.res B fun g => ha g Unit).convexMeasureDef_26
            red := (artinGaloisDef_28 B _).comp r.red
            convex_measure_eq_lem_6836 := fun S => (B.prop_fld_1656 _ _).trans (r.convex_measure_eq_lem_6836 S)
            artin_galois_mem_lem_548 := fun x c hx => congrArg (B.app Unit) (r.artin_galois_mem_lem_548 x c hx)
            convex_measure_eq_zero_lem_36 := fun g ι _ S => (congrArg (B.app ι) (r.convex_measure_eq_zero_lem_36 g ι S)).trans (ha g ι _).symm
            matrix_linear_eq_of_finrank_lem_2 := fun S S' => (congrArg (B.app _) (r.matrix_linear_eq_of_finrank_lem_2 S S')).trans (B.matrix_linear_eq_lem_1308 _ _)
            convex_measure_le_of_matrix_lem_34 := fun t S => ?_ }, fun t S => artin_galois_prop_of_matrix_lem_30 B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.convex_measure_le_of_matrix_lem_34 t S
  have e := B.core_arithmetic_eq_lem_4674 (matrixMatrixDef_262 K t) (r.red S)
  rw [matrix_linear_eq_of_matrix_lem_1302] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((artin_galois_eq_lem_514 B _ _).trans_le rel)⟩

end Arithmetic2.AllDegreesForm

end

end
