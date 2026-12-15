module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleGenConvexMeasureGen
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs12
import Proofs.ArtinGalois.CoreArithmeticBlocksNs2CoeffEqZero
import Proofs.CoreArithmetic.CoreArithmeticBlocksNs2LatticeTendstoLe62

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

structure ConvexMeasureNs826.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : ConvexMeasureNs826.{u} K) (N : ConvexMeasureNs826.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  prop_fld_1656 : ∀ ι [Fintype ι] A, ConvexMeasureNs826.matrixLinearDef_900 (app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A
  core_arithmetic_eq_lem_4674 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  matrix_fld_26 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.tensorLiouvilleDef_10 t) = (app κ B).tensorLiouvilleDef_10 (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * ConvexMeasureNs826.matrixLinearDef_900 (M := N) ((app ι A).map (t.map F.val)) = ConvexMeasureNs826.matrixLinearDef_900 (M := M)
      ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
    ConvexMeasureNs2062.convexMeasureDef_34 B ((app κ A).map t) < ε
theorem ConvexMeasureNs826.artin_galois_nonempty_lem_12 {K K' : Type} [Field K] [Field K'] [Algebra K K'] [Algebra.IsAlgebraic K K']
    (M : ConvexMeasureNs826.{u} K) : ∃ N : ConvexMeasureNs826.{u} K', Nonempty (ConvexMeasureNs826.BaseChange M N) := by
  obtain ⟨N, φ, dense, rel⟩ := (CoreArithmeticBlocksNs2.artinGaloisDef_190 K' M).convex_measure_exists_lem_338
  have fin : N.rel (⊤ : N.toCoreArithmeticNs170.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.matrix_linear_eq_lem_13016, ← φ.matrix_linear_eq_lem_9968, rel]
    exact CoreArithmeticBlocksNs2.core_arithmetic_ne_of_matrix_lem _ _
  obtain ⟨N, rfl⟩ : ∃ N' : ConvexMeasureNs826.{u} K', N'.toCoreArithmeticNs3872 = N := ⟨⟨N, fin⟩, rfl⟩
  have prop_fld_1122 : ∀ ι [Fintype ι] S, matrixLinearDef_900 (M := N) (φ.app ι S) = ((CoreArithmeticBlocksNs2.artinGaloisDef_190 K' M).rel S ⊥).toReal :=
    fun ι _ S => by rw [← rel, φ.matrix_linear_eq_lem_9968]; rfl
  refine ⟨N, ⟨
    { app ι _ := (φ.app ι).comp (CoreArithmeticBlocksNs2.artinGaloisDef_1052 K' M ι)
      prop_fld_1656 ι _ A := (prop_fld_1122 ι _).trans (CoreArithmeticBlocksNs2.artin_galois_eq_lem_8164 A)
      core_arithmetic_eq_lem_4674 t A := (congrArg _ (CoreArithmeticBlocksNs2.artin_galois_eq_of_matrix_lem_100 t A)).trans (φ.core_arithmetic_eq_lem_4674 _ _)
      matrix_fld_26 t A := (congrArg _ (CoreArithmeticBlocksNs2.artin_galois_eq_of_matrix_lem_50 t A)).trans (φ.matrix_fld_26 _ _)
      reg F _ _ _ b _ _ _ _ t A := ?_
      dense ι _ B ε hε := ?_ }⟩⟩
  · rw [BoundedLatticeHom.comp_apply, ← φ.core_arithmetic_eq_lem_4674, prop_fld_1122]
    exact CoreArithmeticBlocksNs2.card_eq_of_matrix_lem_18 b t A
  · obtain ⟨S, hS⟩ := dense ι B (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := CoreArithmeticBlocksNs2.MatrixStruct8 S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.core_arithmetic_eq_lem_4674, ConvexMeasureNs2062.convex_measure_le_lem_906, ← core_arithmetic_eq_lem_10086, ← core_arithmetic_eq_lem_10086,
      ← ENNReal.toReal_add (core_arithmetic_ne_of_matrix_lem _ _) (core_arithmetic_ne_of_matrix_lem _ _), add_comm]
    exact ENNReal.toReal_lt_of_lt_ofReal hS

namespace ConvexMeasureNs826.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : ConvexMeasureNs826.{u} K} {N N' : ConvexMeasureNs826.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem matrix_linear_eq_lem_1308 (A : M.Sub ι) (C : M.Sub κ) : B.app _ (A.convex_measure_eq_lem_4092 C) = (B.app ι A).convex_measure_eq_lem_4092 (B.app κ C) := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, InfHomClass.map_inf, B.matrix_fld_26, B.matrix_fld_26, submodule_iff_lem_204, submodule_iff_lem_204]
theorem matrix_linear_eq_lem_9818 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => B.app ι (A j) := by
  simp only [CoreArithmeticNs170.Sub.submodule_eq_lem_2, map_finset_inf, Function.comp_def, B.matrix_fld_26, submodule_iff_lem_204]
variable [Algebra.IsAlgebraic K K']
private theorem artin_galois_prop_of_matrix_lem_12 (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι) (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      matrixLinearDef_900 (M := M) ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin n => A).map (CoreArithmeticBlocksNs2.matrixMatrixDef_180 b s)) =
        matrixLinearDef_900 (M := M') ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin n => A').map (CoreArithmeticBlocksNs2.matrixMatrixDef_180 b s))) :
    matrixLinearDef_900 (M := N) ((B.app ι A).map t) = matrixLinearDef_900 (M := N') ((B'.app ι A').map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := CoreArithmeticBlocksNs2.coeff_eq_zero_of_mvpoly_poly_lem_50 t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (CoreArithmeticBlocksNs2.card_lt_lem b).ne' ?_
  rw [B.reg F b, B'.reg F b]
  exact h F _ b s
theorem artin_galois_prop_of_matrix_lem_2 (B' : BaseChange M' N') {T : Type} (U : T → M.Sub Unit) (U' : T → M'.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      matrixLinearDef_900 (M := M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => t r i) (U (a i))) =
      matrixLinearDef_900 (M := M') (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    matrixLinearDef_900 (M := N) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => t r i) (B.app Unit (U (a i)))) =
      matrixLinearDef_900 (M := N') (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  rw [matrix_eq_lem_654, matrix_eq_lem_654, ← B.matrix_linear_eq_lem_9818, ← B'.matrix_linear_eq_lem_9818]
  refine B.artin_galois_prop_of_matrix_lem_12 B' _ _ _ fun F n b s => ?_
  have e : s = Matrix.of fun k (p : Unit × κ) => Matrix.of (fun k i => s k ((), i)) k p.2 := rfl
  rw [e, CoreArithmeticBlocksNs2.matrix_eq_lem_2972, CoreArithmeticBlocksNs2.matrix_eq_lem_2972]
  exact h _ fun p : κ × Fin n => a p.1
theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      matrixLinearDef_900 (M := M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => t r i) (U (a i))) =
      matrixLinearDef_900 (M := M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    matrixLinearDef_900 (M := N) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => t r i) (B.app Unit (U (a i)))) =
      matrixLinearDef_900 (M := N) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => t r i) (B.app Unit (U' (a i)))) := B.artin_galois_prop_of_matrix_lem_2 B U U' h t a
theorem artin_galois_eq_lem_3414 (B' : BaseChange M' N') (ψ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170) (hψ : ConvexMeasureNs748 ψ) :
    ∃! χ : N.toCoreArithmeticNs170.Hom N'.toCoreArithmeticNs170, ConvexMeasureNs748 χ ∧ ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ T T' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      T = (B.app κ A).map t ∧ T' = (B'.app κ (ψ.app κ A)).map t
  have dense : ∀ ι [Fintype ι] (S : N.Sub ι), S ∈ ConvexMeasureNs2062.core_arithmetic_eq_lem_154 {T | ∃ T', P ι T T'} := fun ι _ S ε hε =>
    let ⟨κ, _, A, t, h⟩ := B.dense ι S ε hε
    ⟨_, ⟨_, κ, _, A, t, rfl, rfl⟩, h⟩
  have matrix_linear_eq_lem_11716 : ∀ {ι} [Fintype ι] {T T'}, P ι T T' → matrixLinearDef_900 T' = matrixLinearDef_900 T := by
    rintro ι _ _ _ ⟨κ, _, A, t, rfl, rfl⟩
    refine B'.artin_galois_prop_of_matrix_lem_12 B _ _ t fun F n b s => ?_
    rw [← ψ.matrix_linear_eq_lem_9818, ← ψ.core_arithmetic_eq_lem_4674, hψ]
  have top : ∀ ι [Fintype ι], P ι ⊤ ⊤ := fun ι _ => ⟨ι, inferInstance, ⊤, 1, by simp, by simp⟩
  have sup : ∀ {ι} [Fintype ι] {S S' T T'}, P ι S S' → P ι T T' → P ι (S ⊔ T) (S' ⊔ T') := by
    rintro ι _ _ _ _ _ ⟨κ, _, A, t, rfl, rfl⟩ ⟨κ', _, A', t', rfl, rfl⟩
    refine ⟨κ ⊕ κ', inferInstance, A.convex_measure_eq_lem_4092 A', Matrix.fromCols t t', ?_, ?_⟩
    · rw [B.matrix_linear_eq_lem_1308, CoreArithmeticNs170.Sub.matrix_eq_lem_624]
    · rw [ψ.matrix_linear_eq_lem_1308, B'.matrix_linear_eq_lem_1308, CoreArithmeticNs170.Sub.matrix_eq_lem_624]
  have map : ∀ {ι ι'} [Fintype ι] [Fintype ι'] (s : Matrix ι' ι K') {T T'}, P ι T T' → P ι' (T.map s) (T'.map s) := by
    rintro ι ι' _ _ s _ _ ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, CoreArithmeticNs170.Sub.matrix_eq_lem_46 .., CoreArithmeticNs170.Sub.matrix_eq_lem_46 ..⟩
  obtain ⟨χ, hχ, ext⟩ := CoreArithmeticBlocksNs2.core_arithmetic_prop_of_matrix_abs_lem_2 matrix_linear_eq_lem_11716 top sup map dense
  refine ⟨χ, ⟨hχ, fun ι _ A => ext ι _ _ ⟨ι, _, A, 1, (CoreArithmeticNs170.Sub.matrix_eq_lem _).symm, (CoreArithmeticNs170.Sub.matrix_eq_lem _).symm⟩⟩, ?_⟩
  rintro χ' ⟨hχ', e⟩
  refine CoreArithmeticNs170.Hom.ext fun ι _ => ConvexMeasureNs2062.core_arithmetic_eq_lem_12112 (L := N.Sub ι) (L' := N'.Sub ι) (dense ι)
    (fun S T => (hχ'.convexMeasureDef_34 S T).le) (fun S T => (hχ.convexMeasureDef_34 S T).le) ?_
  rintro _ ⟨_, κ, _, A, t, rfl, rfl⟩
  rw [ext ι _ _ ⟨κ, _, A, t, rfl, rfl⟩, χ'.core_arithmetic_eq_lem_4674, e]
theorem convex_measure_eq_lem_5202 {G : Type} [Group G] (a : ConvexMeasureNs1594 G M) :
    ∃ b : ConvexMeasureNs1594 G N, ∀ g ι [Fintype ι] A, (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  choose χ hχ uniq using fun g => B.artin_galois_eq_lem_3414 B (a.hom g) (a.convex_measure_eq_lem_6806 g)
  refine ⟨⟨⟨χ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => (hχ g).1⟩, fun g => (hχ g).2⟩
  · rw [← uniq 1 (CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _) ⟨ConvexMeasureNs748.polynomial_rings_eq_lem_6 N, fun ι _ A => by rw [a.one]; rfl⟩]; rfl
  · rw [← uniq (g * h) ((χ g).comp (χ h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_36, (hχ h).2, (hχ g).2, a.mul]⟩]; rfl
end ConvexMeasureNs826.BaseChange

end PlacedTensorLiouville
