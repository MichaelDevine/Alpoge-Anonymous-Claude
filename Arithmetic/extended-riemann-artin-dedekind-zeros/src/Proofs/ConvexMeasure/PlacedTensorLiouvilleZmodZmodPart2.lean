module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearNs112
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs2216Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs226Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

namespace ConvexMeasureNs1244
variable {M : ConvexMeasureNs826.{0} ℚ} {T : Closed2} (b : ConvexMeasureNs1244 M T) {K : Type} [Field K] (r : T.CoreArithmeticNs2216 K)
  {ι κ : Type} [Fintype ι] [Fintype κ]

private def zmodZmodDef : M.Sub ι →o r.M.Sub ι := r.ρ.comp b.IsPolynomialRingsExistsPred102

private theorem convex_measure_mem_lem_12 (S : M.Sub ι) : b.IsPolynomialRingsExistsPred102 S ∈ T.C ι := (b.pure S).1.1
private theorem convex_measure_le_lem_2962 (S : M.Sub ι) : b.IsPolynomialRingsExistsPred102 S ≤ T.o.pow ι := (b.pure S).1.2.1
private theorem convex_measure_eq_lem_4418 (S : M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (b.zmodZmodDef r S) = ConvexMeasureNs826.matrixLinearDef_900 S :=
  (r.prop_fld_1532 _ (b.convex_measure_mem_lem_12 S) (b.convex_measure_le_lem_2962 S)).trans (b.pure S).2

private theorem matrix_linear_eq_of_finrank_lem_2 (S : M.Sub ι) (S' : M.Sub κ) :
    b.zmodZmodDef r (S.convex_measure_eq_lem_4092 S' : M.Sub (ι ⊕ κ)) = (b.zmodZmodDef r S).convex_measure_eq_lem_4092 (b.zmodZmodDef r S') := by
  show r.ρ (b.IsPolynomialRingsExistsPred102 _) = (r.ρ (b.IsPolynomialRingsExistsPred102 S)).convex_measure_eq_lem_4092 (r.ρ (b.IsPolynomialRingsExistsPred102 S'))
  rw [b.convex_measure_eq_lem_4092, r.prop_fld_1758 _ (b.convex_measure_mem_lem_12 S) (b.convex_measure_le_lem_2962 S) _ (b.convex_measure_mem_lem_12 S') (b.convex_measure_le_lem_2962 S')]

private theorem convex_measure_le_of_matrix_lem_34 (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (b.zmodZmodDef r S).map (matrixMatrixDef_262 K t) ≤ b.zmodZmodDef r (S.map (matrixMatrixDef_262 ℚ t)) ∧
    r.M.rel (b.zmodZmodDef r (S.map (matrixMatrixDef_262 ℚ t))) ((b.zmodZmodDef r S).map (matrixMatrixDef_262 K t)) ≤
      T.rel (b.IsPolynomialRingsExistsPred102 (S.map (matrixMatrixDef_262 ℚ t))) ((b.IsPolynomialRingsExistsPred102 S).map t) := by
  show (r.ρ (b.IsPolynomialRingsExistsPred102 S)).map _ ≤ r.ρ (b.IsPolynomialRingsExistsPred102 _) ∧ r.M.rel (r.ρ (b.IsPolynomialRingsExistsPred102 _)) ((r.ρ (b.IsPolynomialRingsExistsPred102 S)).map _) ≤ _
  rw [← r.matrix_le_fld_2 t _ (b.convex_measure_mem_lem_12 S) (b.convex_measure_le_lem_2962 S)]
  refine ⟨r.ρ.monotone (b.map t S), ?_⟩
  rw [r.convex_measure_eq_lem_5110 (b.convex_measure_mem_lem_12 _) (b.convex_measure_le_lem_2962 _) (T.matrix_mem_fld_2 t _ (b.convex_measure_mem_lem_12 S)) ((b.map t S).trans (b.convex_measure_le_lem_2962 _))]
  exact CoreArithmeticNs3730.convex_measure_le_lem_3936 _ _ le_sup_left

private theorem convex_measure_eq_lem_5686 {S S' : M.Sub ι} (h : b.IsPolynomialRingsExistsPred102 (S ⊔ S') = b.IsPolynomialRingsExistsPred102 S ⊔ b.IsPolynomialRingsExistsPred102 S') :
    ConvexMeasureNs826.matrixLinearDef_900 (b.zmodZmodDef r S ⊓ b.zmodZmodDef r S') = ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ S') := by
  have e : b.zmodZmodDef r S ⊔ b.zmodZmodDef r S' = b.zmodZmodDef r (S ⊔ S') := by
    show r.ρ _ ⊔ r.ρ _ = r.ρ (b.IsPolynomialRingsExistsPred102 _)
    rw [h, r.prop_fld_458 _ (b.convex_measure_mem_lem_12 S) (b.convex_measure_le_lem_2962 S) _ (b.convex_measure_mem_lem_12 S') (b.convex_measure_le_lem_2962 S')]
  have h1 := ConvexMeasureNs826.convex_measure_eq_lem_6674 (b.zmodZmodDef r S) (b.zmodZmodDef r S')
  have h2 := ConvexMeasureNs826.convex_measure_eq_lem_6674 S S'
  rw [e, b.convex_measure_eq_lem_4418 r, b.convex_measure_eq_lem_4418 r, b.convex_measure_eq_lem_4418 r] at h1
  linarith

private theorem convex_measure_prop_of_matrix_lem_16 (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := r.M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun j => matrixMatrixDef_262 K v j i) (b.zmodZmodDef r (U i))) =
      T.artinGaloisDef_56 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => b.IsPolynomialRingsExistsPred102 (U i)) := by
  have hV : ∀ i, b.IsPolynomialRingsExistsPred102 (U i) ∈ T.C Unit ∧ b.IsPolynomialRingsExistsPred102 (U i) ≤ T.o.pow Unit := fun i => ⟨b.convex_measure_mem_lem_12 _, b.convex_measure_le_lem_2962 _⟩
  have hs : CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v (fun i => b.IsPolynomialRingsExistsPred102 (U i)) ≤ T.o.pow ι :=
    Finset.sup_le fun i _ => (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.convex_measure_le_lem_2962 _)
  rw [← r.prop_fld_1532 _ (T.convex_measure_mem_of_matrix_lem_4 v fun i => (hV i).1) hs, r.convex_measure_eq_of_matrix_lem_112 v hV, CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem,
    Finset.sup_univ_eq_iSup]
  rfl

end ConvexMeasureNs1244

namespace Full.Local2
variable {Z : Full} {P : ℕ} [hP : Fact P.Prime] (D : Z.Local2 P) (r : D.R.T.CoreArithmeticNs2216 (ZMod P))

private theorem matrix_linear_prop_lem_30 {a : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.primePrimeDef_18.zmodZmodDef r S) = D.primePrimeDef_18.zmodZmodDef r ((Z.convexMeasureDef_504.act.hom g).app Unit S)) :
    Z.convexMeasureDef_504.ConvexMeasureNs68 r.M (D.primePrimeDef_18.zmodZmodDef r) a where
  matrixLinearDef_900 := D.primePrimeDef_18.convex_measure_eq_lem_4418 r
  top := by
    show r.ρ (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (⊤ : Z.M.Sub Unit)) = ⊤
    rw [D.primePrimeDef_18.core_arithmetic_eq_lem_14748 Z.convexMeasureDef_504.mass, r.convex_measure_eq_lem_3778]
  act := ha
  pair x x' hx hx' c c' := by
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920]
    exact D.primePrimeDef_18.convex_measure_eq_lem_5686 r (D.convex_measure_eq_lem_7610 Fact.out hx hx' c c')
  power cp ρ' κ' _ _ v x a' h := by
    obtain ⟨w, rfl⟩ : ∃ w : Matrix _ _ ℤ, matrixMatrixDef_262 (ZMod P) w = v :=
      ⟨Matrix.of fun i j => (v i j).cast, by ext i j; simp [matrixMatrixDef_262]⟩
    have e1 : ∀ i, D.primePrimeDef_18.IsPolynomialRingsExistsPred102 ((Z.F (cp.pow (x i))).step (a' i)) = D.R.convex_measure_eq_lem_4730 _ _ :=
      fun i => D.prop_fld_1960 _ _ (cp.convex_measure_eq_lem_7032 (h i)).1
    have e2 : ∀ i, D.primePrimeDef_18.IsPolynomialRingsExistsPred102 ((Z.F (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i)))).step (a' i)) = D.R.convex_measure_eq_lem_4730 _ _ :=
      fun i => D.prop_fld_1960 _ _ (cp.convex_measure_eq_lem_7032 (h i)).2
    have linear_recurrence_eq_lem_486 := D.primePrimeDef_18.convex_measure_prop_of_matrix_lem_16 r w fun i => (Z.F (cp.pow (x i))).step (a' i)
    have linear_recurrence_eq_lem_500 := D.primePrimeDef_18.convex_measure_prop_of_matrix_lem_16 r w fun i => (Z.F (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i)))).step (a' i)
    simp only [e1, e2] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    exact linear_recurrence_eq_lem_486.trans ((D.convex_measure_eq_of_matrix_lem_36 Fact.out cp w x a' h).trans linear_recurrence_eq_lem_500.symm)

theorem zmod_eq_lem_794 : Nonempty (MatrixLinearNs112 Z.convexMeasureDef_504 D.primePrimeDef_18 (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.zmod_nonempty_of_prime_lem P (D.witt_subspace_eq_zero_of_prime_lem_2 Fact.out)
  obtain ⟨a, hlg, ha⟩ := r.convex_measure_eq_lem_5202 ZMod.intCast_surjective D.act
  have hact : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.primePrimeDef_18.zmodZmodDef r S) = D.primePrimeDef_18.zmodZmodDef r ((Z.convexMeasureDef_504.act.hom g).app ι S) :=
    fun g ι _ S => (ha g ι _ (D.primePrimeDef_18.convex_measure_mem_lem_12 S) (D.primePrimeDef_18.convex_measure_le_lem_2962 S)).trans
      (congrArg r.ρ (D.convex_measure_prop_lem_1384 Fact.out g S))
  have hc := D.matrix_linear_prop_lem_30 r (a := ⟨a, hlg⟩) (hact · Unit)
  exact ⟨⟨hc.convexMeasureDef_26, D.primePrimeDef_18.zmodZmodDef r, D.primePrimeDef_18.convex_measure_eq_lem_4418 r, fun _ _ _ => rfl, fun g ι _ S => (hact g ι S).symm,
    D.primePrimeDef_18.matrix_linear_eq_of_finrank_lem_2 r, D.primePrimeDef_18.convex_measure_le_of_matrix_lem_34 r⟩⟩
end Full.Local2

end PlacedTensorLiouville
