import Proofs.WittSubspace.AllDegreesFormLinIndepEqPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart2

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville Module

namespace MatrixLinearNs574
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : ConvexMeasureNs826.{0} ℚ)

def MatrixLinearStruct274 (_b : Basis n ℚ 𝔽) (M : ConvexMeasureNs826.{0} ℚ) : Type := n → M.W

instance : AddCommGroup (MatrixLinearStruct274 b M) := inferInstanceAs (AddCommGroup (n → M.W))
instance : Module ℚ (MatrixLinearStruct274 b M) := inferInstanceAs (Module ℚ (n → M.W))

def matrixLinearDef_980 : 𝔽 →+* Module.End ℚ (MatrixLinearStruct274 b M) where
  toFun a := arithmeticAction M.W (Algebra.leftMulMatrix b a)
  map_one' := by rw [map_one, polynomial_rings_mem_lem_82]; rfl
  map_mul' a c := by rw [map_mul, polynomial_rings_eq_lem_878]; rfl
  map_zero' := by rw [map_zero, matrix_eq_zero_lem_194]; rfl
  map_add' a c := by rw [map_add, matrix_eq_lem_1630]; rfl

instance : Module 𝔽 (MatrixLinearStruct274 b M) := Module.compHom _ (matrixLinearDef_980 b M)

instance : IsScalarTower ℚ 𝔽 (MatrixLinearStruct274 b M) :=
  ⟨fun q a w => by
    change (arithmeticAction M.W (Algebra.leftMulMatrix b (q • a))) w =
        q • (arithmeticAction M.W (Algebra.leftMulMatrix b a)) w
    rw [map_smul, matrix_eq_zero_lem_30]
    rfl⟩

variable {ι κ : Type}

def matrixMatrixDef_8 (y : ι → MatrixLinearStruct274 b M) : ι × n → M.W := fun p => y p.1 p.2

def matrixLinearDef_498 (x : ι × n → M.W) : ι → MatrixLinearStruct274 b M := fun i k => x (i, k)

def matrixLinearDef_658 (ι : Type) : (ι × n → M.W) →ₗ[ℚ] (ι → MatrixLinearStruct274 b M) where
  toFun := matrixLinearDef_498 b M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def IsSubmoduleSubmoduleIffPred2 (A : Submodule 𝔽 (ι → MatrixLinearStruct274 b M)) : Submodule ℚ (ι × n → M.W) :=
  (A.restrictScalars ℚ).comap (matrixLinearDef_658 b M ι)

theorem matrix_linear_iff_of_submodule_lem_8 {A : Submodule 𝔽 (ι → MatrixLinearStruct274 b M)} {x : ι × n → M.W} :
    x ∈ IsSubmoduleSubmoduleIffPred2 b M A ↔ matrixLinearDef_498 b M x ∈ A := Iff.rfl

theorem matrix_linear_eq_of_matrix_lem_700 [Fintype ι] (t : Matrix κ ι 𝔽) (y : ι → MatrixLinearStruct274 b M) :
    matrixMatrixDef_8 b M (arithmeticAction (MatrixLinearStruct274 b M) t y) = arithmeticAction M.W (lin_indep_eq_lem b t) (matrixMatrixDef_8 b M y) := by
  funext p
  calc matrixMatrixDef_8 b M (arithmeticAction (MatrixLinearStruct274 b M) t y) p
      = Pi.evalAddMonoidHom (fun _ : n => M.W) p.2 (∑ i, t p.1 i • y i : MatrixLinearStruct274 b M) := rfl
    _ = ∑ i, ∑ l, lin_indep_eq_lem b t p (i, l) • matrixMatrixDef_8 b M y (i, l) :=
      (map_sum (Pi.evalAddMonoidHom (fun _ : n => M.W) p.2)
          (fun i => (t p.1 i • y i : MatrixLinearStruct274 b M))
        Finset.univ).trans rfl
    _ = arithmeticAction M.W (lin_indep_eq_lem b t) (matrixMatrixDef_8 b M y) p :=
      (Fintype.sum_prod_type fun q : ι × n => lin_indep_eq_lem b t p q • matrixMatrixDef_8 b M y q).symm.trans rfl

theorem submodule_iff_lem_88 {A B : Submodule 𝔽 (ι → MatrixLinearStruct274 b M)} : IsSubmoduleSubmoduleIffPred2 b M A ≤ IsSubmoduleSubmoduleIffPred2 b M B ↔
    A ≤ B :=
  ⟨fun h y hy => @h (matrixMatrixDef_8 b M y) hy, fun h _ hx => h hx⟩

theorem submodule_eq_lem_308 : IsSubmoduleSubmoduleIffPred2 b M (⊥ : Submodule 𝔽 (ι → MatrixLinearStruct274 b M)) = ⊥ := by
  ext x
  rw [matrix_linear_iff_of_submodule_lem_8, Submodule.mem_bot, Submodule.mem_bot]
  refine ⟨fun h => funext fun p => congrFun (congrFun h p.1) p.2, ?_⟩
  rintro rfl
  rfl

theorem submodule_eq_lem_328 : IsSubmoduleSubmoduleIffPred2 b M (⊤ : Submodule 𝔽 (ι → MatrixLinearStruct274 b M)) = ⊤ :=
  eq_top_iff.2 fun _ _ => Submodule.mem_top

theorem matrix_linear_eq_of_submodule_lem_58 (A B : Submodule 𝔽 (ι → MatrixLinearStruct274 b M)) :
    IsSubmoduleSubmoduleIffPred2 b M (A ⊓ B) = IsSubmoduleSubmoduleIffPred2 b M A ⊓ IsSubmoduleSubmoduleIffPred2 b M B := by
  ext x
  exact Iff.rfl

theorem matrix_linear_eq_of_submodule_lem_102 (A B : Submodule 𝔽 (ι → MatrixLinearStruct274 b M)) :
    IsSubmoduleSubmoduleIffPred2 b M (A ⊔ B) = IsSubmoduleSubmoduleIffPred2 b M A ⊔ IsSubmoduleSubmoduleIffPred2 b M B := by
  ext x
  rw [matrix_linear_iff_of_submodule_lem_8, Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, e⟩
    exact ⟨matrixMatrixDef_8 b M y, hy, matrixMatrixDef_8 b M z, hz, congrArg (matrixMatrixDef_8 b M) e⟩
  · rintro ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩
    exact ⟨matrixLinearDef_498 b M u, hu, matrixLinearDef_498 b M v, core_arithmetic_eq_lem_15176, rfl⟩

theorem matrix_linear_eq_of_submodule_matrix_lem_32 [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽)
    (A : Submodule 𝔽 (ι → MatrixLinearStruct274 b M)) :
    IsSubmoduleSubmoduleIffPred2 b M (A.map (arithmeticAction (MatrixLinearStruct274 b M) t)) =
        (IsSubmoduleSubmoduleIffPred2 b M A).map (arithmeticAction M.W (lin_indep_eq_lem b t)) := by
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨matrixMatrixDef_8 b M y, hy, ?_⟩
    rw [← matrix_linear_eq_of_matrix_lem_700, e]
    rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨matrixLinearDef_498 b M z, hz, congrArg (matrixLinearDef_498 b M) (matrix_linear_eq_of_matrix_lem_700 b M t (matrixLinearDef_498 b M z))⟩

theorem matrix_linear_eq_of_submodule_matrix_lem_28 [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽)
    (B : Submodule 𝔽 (κ → MatrixLinearStruct274 b M)) :
    IsSubmoduleSubmoduleIffPred2 b M (B.comap (arithmeticAction (MatrixLinearStruct274 b M) t)) =
        (IsSubmoduleSubmoduleIffPred2 b M B).comap (arithmeticAction M.W (lin_indep_eq_lem b t)) := by
  ext x
  have e := congrArg (matrixLinearDef_498 b M) (matrix_linear_eq_of_matrix_lem_700 b M t (matrixLinearDef_498 b M x))
  exact iff_of_eq (congrArg (· ∈ B) e)

def submoduleSubmoduleMatrixDef_2 [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (arithmeticAction M.W (lin_indep_eq_lem b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
    Submodule 𝔽 (ι → MatrixLinearStruct274 b M) where
  carrier := {y | matrixMatrixDef_8 b M y ∈ S}
  add_mem' hy hz := S.add_mem hy hz
  zero_mem' := S.zero_mem
  smul_mem' a y hy := by
    have h := hS a ⟨_, hy, rfl⟩
    rw [← matrix_linear_eq_of_matrix_lem_700, convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248] at h
    exact h

theorem matrix_linear_eq_of_submodule_matrix_lem_12 [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (arithmeticAction M.W (lin_indep_eq_lem b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
        IsSubmoduleSubmoduleIffPred2 b M (submoduleSubmoduleMatrixDef_2 b M S hS) = S := by
  ext x
  exact Iff.rfl

theorem matrix_linear_eq_lem_9056 : SubmoduleStruct54 𝔽 (MatrixLinearStruct274 b M) fun ι => {A | IsSubmoduleSubmoduleIffPred2 b M A ∈ M.D (ι × n)} where
  bot_mem ι _ := by
    change IsSubmoduleSubmoduleIffPred2 b M ⊥ ∈ M.D (ι × n)
    rw [submodule_eq_lem_308]
    exact M.bot_mem _
  inf_mem hA hB := by
    change IsSubmoduleSubmoduleIffPred2 b M _ ∈ M.D _
    rw [matrix_linear_eq_of_submodule_lem_58]
    exact M.inf_mem hA hB
  sup_mem hA hB := by
    change IsSubmoduleSubmoduleIffPred2 b M _ ∈ M.D _
    rw [matrix_linear_eq_of_submodule_lem_102]
    exact M.sup_mem hA hB
  map_mem t _ hA := by
    change IsSubmoduleSubmoduleIffPred2 b M _ ∈ M.D _
    rw [matrix_linear_eq_of_submodule_matrix_lem_32]
    exact M.map_mem _ hA
  polynomial_rings_mem_lem_380 t _ hB := by
    change IsSubmoduleSubmoduleIffPred2 b M _ ∈ M.D _
    rw [matrix_linear_eq_of_submodule_matrix_lem_28]
    exact M.polynomial_rings_mem_lem_380 _ hB

def absDef_112 : CoreArithmeticNs170.{0} 𝔽 := CoreArithmeticNs170.convexMeasureDef_16 (MatrixLinearStruct274 b M) (fun ι => {A | IsSubmoduleSubmoduleIffPred2 b M A ∈ M.D (ι × n)})
    (matrix_linear_eq_lem_9056 b M)

def IsMatrixLinearIffPred62 (A : (absDef_112 b M).Sub ι) : M.Sub (ι × n) := ⟨IsSubmoduleSubmoduleIffPred2 b M A.1, A.2⟩

variable [Fintype ι] [Fintype κ]

theorem mono_iff_lem_14 {A B : (absDef_112 b M).Sub ι} : IsMatrixLinearIffPred62 b M A ≤ IsMatrixLinearIffPred62 b M B ↔
    A ≤ B :=
  submodule_iff_lem_88 b M

theorem mono_eq_lem_80 : Monotone (IsMatrixLinearIffPred62 b M (ι := ι)) :=
  fun _ _ h => (mono_iff_lem_14 b M).2 h

theorem matrix_linear_eq_lem_8400 (A B : (absDef_112 b M).Sub ι) :
    IsMatrixLinearIffPred62 b M (A ⊔ B) = IsMatrixLinearIffPred62 b M A ⊔ IsMatrixLinearIffPred62 b M B :=
        Subtype.ext (matrix_linear_eq_of_submodule_lem_102 b M A.1 B.1)

theorem matrix_linear_eq_lem_9386 (A B : (absDef_112 b M).Sub ι) :
    IsMatrixLinearIffPred62 b M (A ⊓ B) = IsMatrixLinearIffPred62 b M A ⊓ IsMatrixLinearIffPred62 b M B :=
        Subtype.ext (matrix_linear_eq_of_submodule_lem_58 b M A.1 B.1)

theorem matrix_linear_eq_lem_4106 : IsMatrixLinearIffPred62 b M (⊥ : (absDef_112 b M).Sub ι) = ⊥ :=
  Subtype.ext (submodule_eq_lem_308 b M)

theorem matrix_eq_lem_976 : IsMatrixLinearIffPred62 b M (⊤ : (absDef_112 b M).Sub ι) = ⊤ :=
  Subtype.ext (submodule_eq_lem_328 b M)

theorem matrix_linear_eq_of_matrix_lem_790 (t : Matrix κ ι 𝔽) (A : (absDef_112 b M).Sub ι) :
    IsMatrixLinearIffPred62 b M (A.map t) = (IsMatrixLinearIffPred62 b M A).map (lin_indep_eq_lem b t) :=
        Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem_32 b M t A.1)

theorem matrix_linear_eq_of_matrix_lem_896 (t : Matrix κ ι 𝔽) (B : (absDef_112 b M).Sub κ) :
    IsMatrixLinearIffPred62 b M (B.tensorLiouvilleDef_10 t) = (IsMatrixLinearIffPred62 b M B).tensorLiouvilleDef_10 (lin_indep_eq_lem b t) :=
        Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem_28 b M t B.1)

theorem matrix_le_of_submodule_lem_2 [DecidableEq ι] (A : Submodule 𝔽 (ι → MatrixLinearStruct274 b M)) (a : 𝔽) :
    (IsSubmoduleSubmoduleIffPred2 b M A).map (arithmeticAction M.W (lin_indep_eq_lem b (a • (1 : Matrix ι ι 𝔽)))) ≤ IsSubmoduleSubmoduleIffPred2 b M A := by
  rw [← matrix_linear_eq_of_submodule_matrix_lem_32]
  refine (submodule_iff_lem_88 b M).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]
  exact A.smul_mem a hy

theorem matrix_le_lem_208 [DecidableEq ι] (A : (absDef_112 b M).Sub ι) (a : 𝔽) :
    (IsMatrixLinearIffPred62 b M A).map (lin_indep_eq_lem b (a • (1 : Matrix ι ι 𝔽))) ≤ IsMatrixLinearIffPred62 b M A :=
  matrix_le_of_submodule_lem_2 b M A.1 a

theorem matrix_linear_exists_of_matrix_lem_34 [DecidableEq ι] (S : M.Sub (ι × n))
    (hS : ∀ a : 𝔽, S.map (lin_indep_eq_lem b (a • (1 : Matrix ι ι 𝔽))) ≤ S) : ∃ S', IsMatrixLinearIffPred62 b M S' = S :=
  ⟨⟨submoduleSubmoduleMatrixDef_2 b M S.1 hS, Eq.mpr (congrArg (· ∈ M.D (ι × n)) (matrix_linear_eq_of_submodule_matrix_lem_12 b M S.1 hS)) S.2⟩,
    Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem_12 b M S.1 hS)⟩

theorem matrix_linear_le_of_matrix_tendsto_lem {r : Matrix ι ι ℚ} {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ k, (A k).map r ≤ A k)
    (hB : Tendsto (fun k => M.rel (A k) B + M.rel B (A k)) atTop (𝓝 0)) : B.map r ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun k => (M.convex_measure_le_lem_2974 _ (A k) B).trans ?_))
  rw [add_comm, ← M.toCoreArithmeticNs3730.matrix_linear_eq_lem_12718 (B.map r), M.rel_map]
  exact add_le_add le_rfl (M.toCoreArithmeticNs3730.convex_measure_le_lem_3936 B fun x hx => hA k ⟨x, hx, rfl⟩)

theorem matrix_linear_exists_of_tendsto_lem {A : ℕ → (absDef_112 b M).Sub ι} {B : M.Sub (ι × n)}
    (hB : Tendsto (fun k => M.rel (IsMatrixLinearIffPred62 b M (A k)) B + M.rel B (IsMatrixLinearIffPred62 b M (A k))) atTop
        (𝓝 0)) :
    ∃ B', IsMatrixLinearIffPred62 b M B' = B := by
  classical
  exact matrix_linear_exists_of_matrix_lem_34 b M B fun a =>
      matrix_linear_le_of_matrix_tendsto_lem M (fun k => matrix_le_lem_208 b M (A k) a) hB
variable (n) in
omit [DecidableEq n] in
theorem card_ne_zero_lem_22 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

include b in
omit [DecidableEq n] in
theorem card_ne_lem_20 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ ∞ := by
  have := b.index_nonempty
  exact ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero)

variable (n) in
omit [DecidableEq n] in
theorem matrix_linear_ne_of_card_lem {f : ℕ → ℝ≥0∞} (h : (⨆ k, (Fintype.card n : ℝ≥0∞)⁻¹ * f k) ≠ ∞) :
    (⨆ k, f k) ≠ ∞ := by
  rw [← ENNReal.mul_iSup] at h
  exact fun e => h (by rw [e, ENNReal.mul_top (card_ne_zero_lem_22 n)])

def cardDef_20 (A B : (absDef_112 b M).Sub ι) : ℝ≥0∞ :=
  (Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (IsMatrixLinearIffPred62 b M A) (IsMatrixLinearIffPred62 b M B)

omit [Fintype ι] [Fintype κ] in
theorem core_arithmetic_eq_lem_2044 : ConvexMeasureStruct74 (absDef_112 b M) fun A B => cardDef_20 b M A B where
  convex_measure_eq_zero_lem_766 h := by rw [cardDef_20, M.convex_measure_eq_zero_lem_766 ((mono_iff_lem_14 b M).2 h), mul_zero]
  prop_fld_2318 A B := by rw [cardDef_20, cardDef_20, matrix_linear_eq_lem_9386, M.prop_fld_2318]
  rel_add h h' := by
    rw [cardDef_20, cardDef_20, cardDef_20,
        M.rel_add ((mono_iff_lem_14 b M).2 h) ((mono_iff_lem_14 b M).2 h'),
      mul_add]
  rel_map t A B := by rw [cardDef_20, cardDef_20, matrix_linear_eq_lem_8400, matrix_linear_eq_of_matrix_lem_790, matrix_linear_eq_of_matrix_lem_896,
                        M.rel_map]

def matrixLinearDef_330 : CoreArithmeticNs3730.{0} 𝔽 := CoreArithmeticNs3730.convexMeasureDef_16 (absDef_112 b M) (fun A B => cardDef_20 b M A B)
    (core_arithmetic_eq_lem_2044 b M)

omit [Fintype ι] [Fintype κ] in
theorem matrix_linear_prop_lem_1108 : ConvexMeasureStruct120 (matrixLinearDef_330 b M) where
  strict h := (mono_iff_lem_14 b M).1 (M.strict
      ((mul_eq_zero.1 h).resolve_left (card_ne_zero_lem_22 n)))
  complete :=
    { up := fun A mono fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.up (fun k => IsMatrixLinearIffPred62 b M (A k))
            ((mono_eq_lem_80 b M).comp mono)
          (matrix_linear_ne_of_card_lem n (f := fun k => M.rel (IsMatrixLinearIffPred62 b M (A k)) (IsMatrixLinearIffPred62 b M (A 0))) fin)
        obtain ⟨B', rfl⟩ := matrix_linear_exists_of_tendsto_lem b M (A := A) (B := B)
            (by simpa only [hB0, zero_add] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (card_ne_lem_20 b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩
      down := fun A anti fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.down (fun k => IsMatrixLinearIffPred62 b M (A k))
          ((mono_eq_lem_80 b M).comp_antitone anti)
          (matrix_linear_ne_of_card_lem n (f := fun k => M.rel (IsMatrixLinearIffPred62 b M (A 0)) (IsMatrixLinearIffPred62 b M (A k))) fin)
        obtain ⟨B', rfl⟩ := matrix_linear_exists_of_tendsto_lem b M (A := A) (B := B)
            (by simpa only [hB0, add_zero] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (card_ne_lem_20 b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩ }
  fin := ENNReal.mul_ne_top (card_ne_lem_20 b) (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _)

def cardDef_60 : ConvexMeasureNs826.{0} 𝔽 := ConvexMeasureNs826.convexMeasureDef_16 (matrixLinearDef_330 b M) (matrix_linear_prop_lem_1108 b M)

omit [Fintype κ] in
theorem card_eq_lem_370 (S : (cardDef_60 b M).Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (IsMatrixLinearIffPred62 b M S) = Fintype.card n * ConvexMeasureNs826.matrixLinearDef_900 S := by
  have := b.index_nonempty
  change _ = _ * ((Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (IsMatrixLinearIffPred62 b M S) (IsMatrixLinearIffPred62 b M ⊥)).toReal
  rw [matrix_linear_eq_lem_4106, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  rfl

def matrixLinearDef_518 : MatrixLinearStableNs b M (cardDef_60 b M) where
  e _ _ :=
    { toFun := IsMatrixLinearIffPred62 b M
      map_sup' := matrix_linear_eq_lem_8400 b M
      map_inf' := matrix_linear_eq_lem_9386 b M
      map_top' := matrix_eq_lem_976 b M
      map_bot' := matrix_linear_eq_lem_4106 b M }
  matrixLinearDef_900 S := card_eq_lem_370 b M S
  map t S := matrix_linear_eq_of_matrix_lem_790 b M t S
  comap t S := matrix_linear_eq_of_matrix_lem_896 b M t S
  combinatorics_graph_eq_lem_462 S hS := matrix_linear_exists_of_matrix_lem_34 b M S hS

end MatrixLinearNs574

open MatrixLinearNs574 in
theorem matrix_linear_eq_lem_13700 : FinrankStruct94 :=
  fun _ _ _ _ _ _ b M => ⟨cardDef_60 b M, ⟨matrixLinearDef_518 b M⟩⟩

end Arithmetic2.AllDegreesForm
