module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleGenConvexMeasureGenPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3
import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
omit [Algebra R S] in
private theorem matrix_linear_eq_of_matrix_lem_798 {W : Type u} [AddCommGroup W] [Module R W] [Algebra R S]
    [Module S W] [IsScalarTower R S W] {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction W (t.map (algebraMap R S)) x = arithmeticAction W t x := by
  ext k; simp [matrix_sum_iff_lem_12, algebraMap_smul]

section Over
variable (M : ConvexMeasureNs826.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.toCoreArithmeticNs170.MatrixLinearNs2004 (DistribSMul.toLinearMap R M.W s))

private def matrixDef_604 (s : S) : M.toCoreArithmeticNs170.matrixLinearDef_1282 := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem matrix_linear_eq_of_matrix_lem_1054 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (x : ι → M.W) : CoreArithmeticNs170.matrixSumMatrixDef_36 (t.map (matrixDef_604 M h)) x = arithmeticAction M.W t x := by
  ext k; simp [CoreArithmeticNs170.matrix_sum_iff_lem_4, matrix_sum_iff_lem_12, matrixDef_604]
private theorem matrix_linear_eq_of_submodule_matrix_lem {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (A : Submodule S (ι → M.W)) : (A.map (arithmeticAction M.W t)).restrictScalars R =
      (A.restrictScalars R).map (CoreArithmeticNs170.matrixSumMatrixDef_36 (t.map (matrixDef_604 M h))) := by
  ext y; simp [Submodule.mem_map, matrix_linear_eq_of_matrix_lem_1054]
private theorem matrix_linear_eq_of_submodule_matrix_lem_34 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (B : Submodule S (κ → M.W)) : (B.comap (arithmeticAction M.W t)).restrictScalars R =
      (B.restrictScalars R).comap (CoreArithmeticNs170.matrixSumMatrixDef_36 (t.map (matrixDef_604 M h))) := by
  ext y; simp [matrix_linear_eq_of_matrix_lem_1054]
include h in
theorem abs_mem_lem_164 : SubmoduleStruct54 S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := by simpa using M.bot_mem ι
  inf_mem hA hB := by
    simpa [Submodule.restrictScalars_inf] using M.inf_mem hA hB
  sup_mem hA hB := by
    simpa [Submodule.restrictScalars_sup] using M.sup_mem hA hB
  map_mem t A hA := show _ ∈ M.D _ from (matrix_linear_eq_of_submodule_matrix_lem M h t A).symm ▸ CoreArithmeticNs170.matrix_linear_mem_of_matrix_lem_14 _ ⟨_, hA⟩
  polynomial_rings_mem_lem_380 t B hB :=
    show _ ∈ M.D _ from (matrix_linear_eq_of_submodule_matrix_lem_34 M h t B).symm ▸ CoreArithmeticNs170.matrix_linear_mem_of_matrix_lem_12 _ ⟨_, hB⟩

def absDef_518 : CoreArithmeticNs170.{u} S := CoreArithmeticNs170.convexMeasureDef_16 M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (abs_mem_lem_164 M h)
def submoduleDef_108 {ι : Type} (A : (absDef_518 M h).Sub ι) : M.Sub ι :=
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
private theorem matrix_linear_eq_lem_9990 {ι : Type} [Fintype ι] (A B : (absDef_518 M h).Sub ι) :
    submoduleDef_108 M h (A ⊔ B) = submoduleDef_108 M h A ⊔ submoduleDef_108 M h B :=
  Subtype.ext (Submodule.restrictScalars_sup R (show Submodule S (ι → M.W) from A.1)
    (show Submodule S (ι → M.W) from B.1))
private theorem matrix_linear_eq_of_matrix_lem_800 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (A : (absDef_518 M h).Sub ι) :
    submoduleDef_108 M h (A.map t) = (submoduleDef_108 M h A).matrixMatrixDef_174 (t.map (matrixDef_604 M h)) :=
  Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem M h t A.1)
private theorem matrix_linear_eq_of_matrix_lem_1170 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (B : (absDef_518 M h).Sub κ) :
    submoduleDef_108 M h (B.tensorLiouvilleDef_10 t) = (submoduleDef_108 M h B).matrixDef_742 (t.map (matrixDef_604 M h)) :=
  Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem_34 M h t B.1)

theorem matrix_linear_eq_lem_8026 : ConvexMeasureStruct74 (absDef_518 M h) fun A B => M.rel (submoduleDef_108 M h A) (submoduleDef_108 M h B) where
  convex_measure_eq_zero_lem_766 hAB := M.convex_measure_eq_zero_lem_766 hAB
  prop_fld_2318 A B := M.prop_fld_2318 (submoduleDef_108 M h A) (submoduleDef_108 M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    rw [matrix_linear_eq_lem_9990, matrix_linear_eq_of_matrix_lem_800, matrix_linear_eq_of_matrix_lem_1170]
    exact CoreArithmeticNs3730.convex_measure_eq_of_matrix_lem_96 M.toCoreArithmeticNs3730 _ _ _

private def IsSubmoduleTendstoLePred {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) :
    (absDef_518 M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem core_arithmetic_prop_of_tendsto_lem_16 {ι : Type} [Fintype ι] {A : ℕ → (absDef_518 M h).Sub ι}
    {B : M.Sub ι}
    (hB : Tendsto (fun n => M.rel (submoduleDef_108 M h (A n)) B + M.rel B (submoduleDef_108 M h (A n))) atTop
      (𝓝 0)) : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1 := by
  intro s x hx
  let f := matrixDef_604 M h s
  refine (show B.matrixLinearDef_58 f ≤ B from M.strict (nonpos_iff_eq_zero.1
    (ge_of_tendsto' hB fun n => ?_))) (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.2 ⟨x, hx, rfl⟩)
  have hA : (submoduleDef_108 M h (A n)).matrixLinearDef_58 f ≤ submoduleDef_108 M h (A n) := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.1 hy
    exact (A n).1.smul_mem s hz
  have h1 : M.rel (B.matrixLinearDef_58 f) ((submoduleDef_108 M h (A n)).matrixLinearDef_58 f) ≤ M.rel B (submoduleDef_108 M h (A n)) := by
    rw [← CoreArithmeticNs3730.matrix_linear_eq_lem_12718 M.toCoreArithmeticNs3730, CoreArithmeticNs3730.convex_measure_eq_lem_7618 M.toCoreArithmeticNs3730]
    exact CoreArithmeticNs3730.convex_measure_le_lem_3936 M.toCoreArithmeticNs3730 _ ((CoreArithmeticNs170.Sub.submodule_eq_lem_330 f).le_u_l _)
  exact (CoreArithmeticNs3730.convex_measure_le_lem_2974 M.toCoreArithmeticNs3730 _ ((submoduleDef_108 M h (A n)).matrixLinearDef_58 f) _).trans
    ((add_le_add h1 (CoreArithmeticNs3730.convex_measure_le_lem_2076 M.toCoreArithmeticNs3730 hA _)).trans_eq (add_comm _ _))

theorem matrix_linear_eq_lem_14058 :
    ConvexMeasureStruct120 (CoreArithmeticNs3730.convexMeasureDef_16 (absDef_518 M h) (fun A B => M.rel (submoduleDef_108 M h A) (submoduleDef_108 M h B))
      (matrix_linear_eq_lem_8026 M h)) where
  strict hAB := M.strict hAB
  complete :=
    { up := fun A hA hfin =>
        let ⟨B, hB0, hBt⟩ := M.complete.up (fun n => submoduleDef_108 M h (A n))
          hA hfin
        ⟨IsSubmoduleTendstoLePred M h B (core_arithmetic_prop_of_tendsto_lem_16 M h (A := A) (by simpa [hB0] using hBt)),
          hB0, hBt⟩
      down := fun A hA hfin =>
        let ⟨B, hB0, hBt⟩ := M.complete.down (fun n => submoduleDef_108 M h (A n))
          hA hfin
        ⟨IsSubmoduleTendstoLePred M h B (core_arithmetic_prop_of_tendsto_lem_16 M h (A := A) (by simpa [hB0] using hBt)),
          hB0, hBt⟩ }
  fin := M.fin

def matrixLinearDef_1508 : ConvexMeasureNs826.{u} S := ConvexMeasureNs826.convexMeasureDef_16 (CoreArithmeticNs3730.convexMeasureDef_16 (absDef_518 M h)
  (fun A B => M.rel (submoduleDef_108 M h A) (submoduleDef_108 M h B)) (matrix_linear_eq_lem_8026 M h)) (matrix_linear_eq_lem_14058 M h)
end Over

structure ArtinGaloisNs748 (M : ConvexMeasureNs826.{u} R) (N : ConvexMeasureNs826.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  prop_fld_1656 : ∀ ι [Fintype ι] A, matrixLinearDef_900 (app ι A) = matrixLinearDef_900 A
  core_arithmetic_eq_lem_4674 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  matrix_fld_26 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.tensorLiouvilleDef_10 t) = (app κ B).tensorLiouvilleDef_10 (t.map (algebraMap R S))
private theorem matrix_eq_lem_1744 {W : Type u} [AddCommGroup W] [Module R W] (q : R) (x : Unit → W) :
    arithmeticAction W (Matrix.of fun _ _ : Unit => q) x = q • x := by
  ext; simp [matrix_sum_iff_lem_12]

section Fractions
variable (M : ConvexMeasureNs826.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R}
  (hq : IsUnit (algebraMap R S q)) (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem matrix_linear_iff_lem_536 {V : Type u} [AddCommGroup V] [Module R V] [Module S V]
    [IsScalarTower R S V] {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q y, ← algebraMap_smul S r x, ← e, mul_comm, mul_smul]
  exact (hq.smul_left_cancel).symm
private theorem matrix_mem_lem_176 : M.toCoreArithmeticNs170.MatrixLinearNs2004 (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨(⊥ : Submodule R (Unit → M.W)).comap
    (arithmeticAction M.W (Matrix.of fun _ (i : Unit ⊕ Unit) => Sum.elim (fun _ => -r) (fun _ => q) i)),
    M.polynomial_rings_mem_lem_380 _ (M.bot_mem Unit), fun x => ?_⟩
  rw [DistribSMul.toLinearMap_apply, matrix_linear_iff_lem_536 hq e, Submodule.mem_comap,
    Submodule.mem_bot, funext_iff]
  simp [matrix_sum_iff_lem_12, neg_add_eq_zero]
  exact eq_comm
private theorem matrix_linear_mem_lem_1636 {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) :
    s • x ∈ A.1 := by
  classical
  have hinj : ∀ w : M.W, q • w = 0 → w = 0 := fun w hw =>
    hq.smul_left_cancel.1 (by rw [algebraMap_smul, hw, smul_zero])
  have hk : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (q • 1 : Matrix ι ι R) ⊥ = ⊥ :=
    eq_bot_iff.2 fun y (hy : arithmeticAction M.W (q • 1 : Matrix ι ι R) y = 0) => by
      rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248] at hy; exact funext fun i => hinj _ (congrFun hy i)
  have hle : A.map (q • 1 : Matrix ι ι R) ≤ A := by
    rintro _ ⟨z, hz, rfl⟩
    rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]
    exact A.1.smul_mem q hz
  have hr : r • x ∈ (A.map (q • 1 : Matrix ι ι R)).1 :=
    by rw [core_arithmetic_le_lem_3452 hle (core_arithmetic_prop_of_matrix_lem_88 hk A).ge]; exact A.1.smul_mem r hx
  obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 hr
  rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248] at hzx
  exact ((funext fun i => (matrix_linear_iff_lem_536 hq e).2 (congrFun hzx i)) : z = s • x) ▸ hz
end Fractions
private theorem matrix_linear_nonempty_lem_14 (M : ConvexMeasureNs826.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : ConvexMeasureNs826.{u} S, Nonempty (ArtinGaloisNs748 M N) := by
  have hd : ∀ s : S, M.toCoreArithmeticNs170.MatrixLinearNs2004 (DistribSMul.toLinearMap R M.W s) := fun s =>
    let ⟨_, _, hq, e⟩ := hf s; matrix_mem_lem_176 M hq e
  have hs : ∀ {ι : Type} [Fintype ι] (A : M.Sub ι), ∀ s : S, ∀ x ∈ A.1, s • x ∈ A.1 :=
    fun A s _ hx => let ⟨_, _, hq, e⟩ := hf s; matrix_linear_mem_lem_1636 M hq e A hx
  let e : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o (matrixLinearDef_1508 M hd).Sub ι := fun ι _ =>
      { toFun := fun A => IsSubmoduleTendstoLePred M hd A (hs A)
        invFun := submoduleDef_108 M hd
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  refine ⟨matrixLinearDef_1508 M hd, ⟨⟨e, fun _ _ _ => rfl,
    fun t A => Subtype.ext (Submodule.ext fun (y : _ → M.W) => ?_),
    fun t B => Subtype.ext (Submodule.ext fun (y : _ → M.W) => ?_)⟩⟩⟩
  · show y ∈ A.1.map (arithmeticAction M.W t) ↔ ∃ z ∈ A.1, arithmeticAction M.W (t.map (algebraMap R S)) z = y
    simp only [Submodule.mem_map, matrix_linear_eq_of_matrix_lem_798]
  · show arithmeticAction M.W t y ∈ B.1 ↔ arithmeticAction M.W (t.map (algebraMap R S)) y ∈ B.1
    rw [matrix_linear_eq_of_matrix_lem_798]
private theorem bij_prop_of_matrix_lem {M : ConvexMeasureNs826.{u} R} {q : R}
    (h : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    Function.Bijective (algebraMap R (Module.End R M.W) q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a (ha : q • a = 0) => ?_, fun w => ?_⟩
  · have hx : (fun _ => a : Unit → M.W) ∈
        (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit)).1 :=
      (Submodule.mem_bot R).2 ((matrix_eq_lem_1744 q _).trans (funext fun _ => ha))
    rw [h] at hx
    exact congrFun ((Submodule.mem_bot R).1 hx) ()
  have hw : (fun _ => w : Unit → M.W) ∈
      ((⊤ : M.Sub Unit).map (Matrix.of fun _ _ : Unit => q)).1 := by
    rw [core_arithmetic_le_lem_3452 le_top (core_arithmetic_prop_of_matrix_lem_88 h _).ge]; exact Submodule.mem_top
  obtain ⟨y, -, hy⟩ := Submodule.mem_map.1 hw
  exact ⟨y (), by simpa [matrix_eq_lem_1744] using congrFun hy ()⟩

private theorem matrix_linear_nonempty_of_matrix_lem_2 (M : ConvexMeasureNs826.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : ConvexMeasureNs826.{u} S, Nonempty (ArtinGaloisNs748 M N) := by
  let C := Subring.center (Module.End R M.W)
  let g : R →+* C := (algebraMap R (Module.End R M.W)).codRestrict C
    fun r => Subring.mem_center_iff.2 fun f => (Algebra.commutes r f).symm
  have hu : ∀ q : P, IsUnit (g q) := fun q => by
    have hb : IsUnit (algebraMap R (Module.End R M.W) q) :=
      (Module.End.isUnit_iff _).2 (bij_prop_of_matrix_lem (h q q.2))
    exact IsUnit.of_mul_eq_one (a := g q) ⟨↑hb.unit⁻¹,
      Set.units_inv_mem_center (a := hb.unit) (by rw [hb.unit_spec]; exact (g q).2)⟩
      (Subtype.ext hb.mul_val_inv)
  let φ : S →+* Module.End R M.W := C.subtype.comp (IsLocalization.lift (M := P) (S := S) hu)
  let _ : Module S M.W := Module.compHom M.W φ
  have _ : IsScalarTower R S M.W := ⟨fun r s w => by
    show φ (r • s) w = r • φ s w
    simp [φ, g, Algebra.smul_def]⟩
  refine matrix_linear_nonempty_lem_14 M fun s => ?_
  obtain ⟨⟨r, q⟩, rfl⟩ := IsLocalization.mk'_surjective P s
  exact ⟨r, q, IsLocalization.map_units S q, IsLocalization.mk'_spec S r q⟩

private theorem matrix_linear_nonempty_of_matrix_surj_lem (M : ConvexMeasureNs826.{u} R) (q : R)
    (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : CoreArithmeticNs170.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : ConvexMeasureNs826.{u} S, Nonempty (ArtinGaloisNs748 M N) := by
  have polynomial_rings_eq_lem_1442 : ∀ w : M.W, q • w = 0 := fun w => by
    have hw : (fun _ => q • w) ∈ (CoreArithmeticNs170.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit)).1 :=
      ⟨fun _ => w, trivial, matrix_eq_lem_1744 q _⟩
    rw [h] at hw
    exact congrFun ((Submodule.mem_bot R).1 hw) ()
  let g : R →+* Module.End R M.W := algebraMap R _
  have det_exists_lem_30 : RingHom.ker (algebraMap R S) ≤ RingHom.ker g := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r (RingHom.mem_ker.1 hr)
    refine RingHom.mem_ker.2 (LinearMap.ext fun w => ?_)
    simp [g, polynomial_rings_eq_lem_1442]
  let φ := (algebraMap R S).liftOfSurjective hs ⟨g, det_exists_lem_30⟩
  let _ : Module S M.W := Module.compHom M.W φ
  have _ : IsScalarTower R S M.W := ⟨fun r s w => by
    show φ (r • s) w = r • φ s w
    simp [φ, g, Algebra.smul_def, RingHom.liftOfSurjective, RingHom.liftOfRightInverse_comp_apply]⟩
  refine matrix_linear_nonempty_lem_14 M fun s => ?_
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨r, 1, by simp, by simp⟩

theorem matrix_linear_nonempty_of_matrix_lem (M : ConvexMeasureNs826.{u} ℤ)
    (h : ∀ n : ℤ, n ≠ 0 → CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.of fun _ _ : Unit => n) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : ConvexMeasureNs826.{u} ℚ, Nonempty (ArtinGaloisNs748 M N) :=
  matrix_linear_nonempty_of_matrix_lem_2 M (nonZeroDivisors ℤ) fun q hq => h q (nonZeroDivisors.ne_zero hq)

theorem zmod_nonempty_of_matrix_lem (M : ConvexMeasureNs826.{u} ℤ) (n : ℕ)
    (h : CoreArithmeticNs170.Sub.map (Matrix.of fun _ _ : Unit => (n : ℤ)) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : ConvexMeasureNs826.{u} (ZMod n), Nonempty (ArtinGaloisNs748 M N) :=
  matrix_linear_nonempty_of_matrix_surj_lem M (n : ℤ)
    (ZMod.ringHom_surjective _)
    (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 (by simpa using hr)) h
end ConvexMeasureNs826

end PlacedTensorLiouville
