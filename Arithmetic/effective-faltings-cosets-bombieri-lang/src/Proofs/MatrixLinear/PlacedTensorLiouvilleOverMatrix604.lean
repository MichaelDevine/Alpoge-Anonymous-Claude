module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleGenConvexMeasureGen
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
section Over
variable (M : ConvexMeasureNs826.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.toCoreArithmeticNs170.MatrixLinearNs2004 (DistribSMul.toLinearMap R M.W s))
private def matrixDef_604 (s : S) : M.toCoreArithmeticNs170.matrixLinearDef_1282 := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem matrix_linear_eq_of_matrix_lem_1054 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (x : ι → M.W) :
    CoreArithmeticNs170.matrixSumMatrixDef_36 (t.map (matrixDef_604 M h)) x = arithmeticAction M.W t x := funext fun k => CoreArithmeticNs170.matrix_sum_iff_lem_4 _ x k
private theorem matrix_linear_eq_of_submodule_matrix_lem {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (A : Submodule S (ι → M.W)) :
    (A.map (arithmeticAction M.W t)).restrictScalars R = (A.restrictScalars R).map (CoreArithmeticNs170.matrixSumMatrixDef_36 (t.map (matrixDef_604 M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_map, matrix_linear_eq_of_matrix_lem_1054]
omit [SMulCommClass S R M.W] in
private theorem matrix_linear_eq_of_submodule_lem_136 {ι : Type} (A B : Submodule S (ι → M.W)) :
    (A ⊔ B).restrictScalars R = A.restrictScalars R ⊔ B.restrictScalars R := Submodule.restrictScalars_sup R A B
private theorem matrix_linear_eq_of_submodule_matrix_lem_34 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (B : Submodule S (κ → M.W)) :
    (B.comap (arithmeticAction M.W t)).restrictScalars R = (B.restrictScalars R).comap (CoreArithmeticNs170.matrixSumMatrixDef_36 (t.map (matrixDef_604 M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, matrix_linear_eq_of_matrix_lem_1054]
include h in
theorem abs_mem_lem_164 : SubmoduleStruct54 S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := M.bot_mem ι
  inf_mem hA hB := M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, Submodule.restrictScalars_sup]
    exact M.sup_mem hA hB
  map_mem t A hA := by
    rw [Set.mem_ofPred_eq, matrix_linear_eq_of_submodule_matrix_lem M h]
    exact CoreArithmeticNs170.matrix_linear_mem_of_matrix_lem_14 _ ⟨_, hA⟩
  polynomial_rings_mem_lem_380 t B hB := by
    rw [Set.mem_ofPred_eq, matrix_linear_eq_of_submodule_matrix_lem_34 M h]
    exact CoreArithmeticNs170.matrix_linear_mem_of_matrix_lem_12 _ ⟨_, hB⟩
def absDef_518 : CoreArithmeticNs170.{u} S := CoreArithmeticNs170.convexMeasureDef_16 M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (abs_mem_lem_164 M h)
def submoduleDef_108 {ι : Type} (A : (absDef_518 M h).Sub ι) : M.Sub ι := 
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
theorem matrix_linear_eq_lem_8026 : ConvexMeasureStruct74 (absDef_518 M h) fun A B => M.rel (submoduleDef_108 M h A) (submoduleDef_108 M h B) where
  convex_measure_eq_zero_lem_766 hAB := M.convex_measure_eq_zero_lem_766 hAB
  prop_fld_2318 A B := M.prop_fld_2318 (submoduleDef_108 M h A) (submoduleDef_108 M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    have e : submoduleDef_108 M h (A.map t ⊔ B) = (submoduleDef_108 M h A).matrixMatrixDef_174 (t.map (matrixDef_604 M h)) ⊔ submoduleDef_108 M h B :=
      Subtype.ext ((matrix_linear_eq_of_submodule_lem_136 (S := S) M _ _).trans (congrArg (· ⊔ (submoduleDef_108 M h B).1) (matrix_linear_eq_of_submodule_matrix_lem M h t A.1)))
    have e' : submoduleDef_108 M h (B.tensorLiouvilleDef_10 t) = (submoduleDef_108 M h B).matrixDef_742 (t.map (matrixDef_604 M h)) :=
      Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem_34 M h t B.1)
    rw [e, e', M.toCoreArithmeticNs3730.convex_measure_eq_of_matrix_lem_96]
private def IsSubmoduleTendstoLePred {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) : (absDef_518 M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem matrix_linear_le_of_tendsto_lem {ι : Type} [Fintype ι] (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ n, (A n).matrixLinearDef_58 f ≤ A n) (hB : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) :
    B.matrixLinearDef_58 f ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun n => (M.convex_measure_le_lem_2974 _ (A n) B).trans ?_))
  rw [add_comm, ← M.toCoreArithmeticNs3730.matrix_linear_eq_lem_12718 (B.matrixLinearDef_58 f), M.toCoreArithmeticNs3730.convex_measure_eq_lem_7618]
  exact add_le_add le_rfl (M.toCoreArithmeticNs3730.convex_measure_le_lem_3936 B ((CoreArithmeticNs170.Sub.submodule_eq_lem_330 f).le_u (hA n)))
theorem matrix_linear_eq_lem_14058 :
    ConvexMeasureStruct120 (CoreArithmeticNs3730.convexMeasureDef_16 (absDef_518 M h) (fun A B => M.rel (submoduleDef_108 M h A) (submoduleDef_108 M h B)) (matrix_linear_eq_lem_8026 M h)) where
  strict e := M.strict e
  complete := CoreArithmeticNs3730.core_arithmetic_prop_of_tendsto_lem_18 fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.tendsto_eq_lem_416 (fun n => submoduleDef_108 M h (A n)) hA
    refine ⟨IsSubmoduleTendstoLePred M h B fun s x hx => matrix_linear_le_of_tendsto_lem M (matrixDef_604 M h s) (fun n => ?_) hB ⟨x, hx, rfl⟩, hB⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (A n).1.smul_mem s hy
  fin := M.fin
def matrixLinearDef_1508 : ConvexMeasureNs826.{u} S := ConvexMeasureNs826.convexMeasureDef_16 (CoreArithmeticNs3730.convexMeasureDef_16 (absDef_518 M h) (fun A B => M.rel (submoduleDef_108 M h A) (submoduleDef_108 M h B))
  (matrix_linear_eq_lem_8026 M h)) (matrix_linear_eq_lem_14058 M h)
end Over

structure ArtinGaloisNs748 (M : ConvexMeasureNs826.{u} R) (N : ConvexMeasureNs826.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  prop_fld_1656 : ∀ ι [Fintype ι] A, matrixLinearDef_900 (app ι A) = matrixLinearDef_900 A
  core_arithmetic_eq_lem_4674 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  matrix_fld_26 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.tensorLiouvilleDef_10 t) = (app κ B).tensorLiouvilleDef_10 (t.map (algebraMap R S))
section Fractions
variable (M : ConvexMeasureNs826.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R} (hq : IsUnit (algebraMap R S q))
  (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem matrix_linear_iff_lem_536 {V : Type u} [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q, ← algebraMap_smul S r, ← e, mul_comm, mul_smul, hq.smul_left_cancel]
private theorem matrix_mem_lem_176 : M.toCoreArithmeticNs170.MatrixLinearNs2004 (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨_, (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.of fun _ : Unit => Sum.elim (fun _ : Unit => -r) fun _ : Unit => q)
    (⊥ : M.Sub Unit)).2, fun x => ?_⟩
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.submodule_iff_lem_2, DistribSMul.toLinearMap_apply, matrix_linear_iff_lem_536 hq e]
  simp [funext_iff, matrix_sum_iff_lem_12, neg_add_eq_zero, @eq_comm _ (r • _)]
private theorem matrix_linear_mem_lem_1636 {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) : s • x ∈ A.1 := by
  classical
  have ker : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (q • (1 : Matrix ι ι R)) ⊥ = ⊥ := bot_unique fun y hy => by
    have := CoreArithmeticNs170.Sub.submodule_iff_lem_2.1 (CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 hy)
    rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248, ← algebraMap_smul S q, ← smul_zero (algebraMap R S q), hq.smul_left_cancel] at this
    exact CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 this
  have combinatorics_graph_eq_lem_462 : A.map (q • (1 : Matrix ι ι R)) = A :=
    core_arithmetic_le_lem_3452 ((CoreArithmeticNs170.Sub.core_arithmetic_le_lem_4274 q 1 A).trans (CoreArithmeticNs170.Sub.matrix_eq_lem A).le) (core_arithmetic_prop_of_matrix_lem_88 ker A).ge
  obtain ⟨a, ha, matrix_linear_eq_lem_13958⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 (combinatorics_graph_eq_lem_462.ge (A.1.smul_mem r hx))
  rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248, ← matrix_linear_iff_lem_536 hq e] at matrix_linear_eq_lem_13958
  exact matrix_linear_eq_lem_13958 ▸ ha
end Fractions
private theorem matrix_linear_nonempty_lem_14 (M : ConvexMeasureNs826.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : ConvexMeasureNs826.{u} S, Nonempty (ArtinGaloisNs748 M N) := by
  choose r q hq e using hf
  have h : ∀ s : S, M.toCoreArithmeticNs170.MatrixLinearNs2004 (DistribSMul.toLinearMap R M.W s) := fun s => matrix_mem_lem_176 M (hq s) (e s)
  have h_step_hyp_7864 : ∀ {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → M.W),
      arithmeticAction M.W (t.map (algebraMap R S)) x = arithmeticAction M.W t x := fun t x => funext fun k => by simp [matrix_sum_iff_lem_12]
  refine ⟨matrixLinearDef_1508 M h, ⟨⟨fun ι _ =>
    { toFun A := IsSubmoduleTendstoLePred M h A fun s _ => matrix_linear_mem_lem_1636 M (hq s) (e s) A
      invFun := submoduleDef_108 M h
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }, fun _ _ _ => rfl,
    fun t A => CoreArithmeticNs170.Sub.ext fun y => ?_, fun t A => CoreArithmeticNs170.Sub.ext fun x => ?_⟩⟩⟩
  · exact exists_congr fun x => and_congr_right' (by rw [← h_step_hyp_7864 t x]; rfl)
  · exact iff_of_eq (congrArg (· ∈ A.1) (h_step_hyp_7864 t x).symm)
private theorem matrix_linear_nonempty_of_matrix_lem_2 (M : ConvexMeasureNs826.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : ConvexMeasureNs826.{u} S, Nonempty (ArtinGaloisNs748 M N) := by
  have core_arithmetic_eq_lem_24658 : ∀ (q : R) (x : Unit → M.W), arithmeticAction M.W (Matrix.of fun _ _ : Unit => q) x = fun _ => q • x () :=
    fun q x => funext fun _ => by simp [matrix_sum_iff_lem_12]
  have unit : ∀ q : P, IsUnit (algebraMap R (Module.End R M.W) q) := fun q => by
    refine (Module.End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun w => ?_⟩
    · refine congrFun (CoreArithmeticNs170.Sub.submodule_iff_lem_2.1 ((h q q.2).le (CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.2 (CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 ?_) :
        (fun _ : Unit => w) ∈ _))) ()
      rw [core_arithmetic_eq_lem_24658]
      exact funext fun _ => hw
    · have combinatorics_graph_eq_lem_462 := core_arithmetic_le_lem_3452 le_top (core_arithmetic_prop_of_matrix_lem_88 (h q q.2) ⊤).ge
      obtain ⟨x, -, ex⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 (combinatorics_graph_eq_lem_462.ge (CoreArithmeticNs170.Sub.submodule_iff_lem_4 fun _ => w))
      rw [core_arithmetic_eq_lem_24658] at ex
      exact ⟨x (), congrFun ex ()⟩
  have : IsLocalizedModule P (LinearMap.id : M.W →ₗ[R] M.W) :=
    ⟨unit, fun y => ⟨(y, 1), one_smul _ y⟩, fun e => ⟨1, congrArg _ e⟩⟩
  let _ : Module S M.W := IsLocalizedModule.module P LinearMap.id
  have : IsScalarTower R S M.W := IsLocalizedModule.isScalarTower_module P LinearMap.id
  refine matrix_linear_nonempty_lem_14 M fun s => ?_
  obtain ⟨x, e⟩ := IsLocalization.surj P s
  exact ⟨x.1, x.2, IsLocalization.map_units S x.2, e⟩
private theorem matrix_linear_nonempty_of_matrix_surj_lem (M : ConvexMeasureNs826.{u} R) (q : R) (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : CoreArithmeticNs170.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : ConvexMeasureNs826.{u} S, Nonempty (ArtinGaloisNs748 M N) := by
  have kill : ∀ w : M.W, q • w = 0 := fun w => by
    simpa [matrix_sum_iff_lem_12] using congrFun (CoreArithmeticNs170.Sub.submodule_iff_lem_2.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()
  have ker : RingHom.ker (algebraMap R S) ≤ RingHom.ker (algebraMap R (Module.End R M.W)) := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r hr
    exact LinearMap.ext fun w => (mul_smul q c w).trans (kill _)
  let ψ : S →+* Module.End R M.W := (algebraMap R S).liftOfSurjective hs ⟨_, ker⟩
  have hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R _ r := (algebraMap R S).liftOfSurjective_comp_apply hs ⟨_, ker⟩
  let _ : Module S M.W := Module.compHom M.W ψ
  have : IsScalarTower R S M.W := ⟨fun r s w => by
    change ψ (r • s) w = r • ψ s w
    rw [Algebra.smul_def, map_mul, hψ]
    rfl⟩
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
  matrix_linear_nonempty_of_matrix_surj_lem M n (ZMod.ringHom_surjective _) (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 hr) h
end ConvexMeasureNs826

end PlacedTensorLiouville
