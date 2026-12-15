module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearNs112
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs2216
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs226
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart2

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
    b.zmodZmodDef r (S.convex_measure_eq_lem_4092 S' : M.Sub (ι ⊕ κ)) = (b.zmodZmodDef r S).convex_measure_eq_lem_4092 (b.zmodZmodDef r S') :=
  (congrArg r.ρ (b.convex_measure_eq_lem_4092 S S')).trans (r.prop_fld_1758 _ (b.convex_measure_mem_lem_12 S) (b.convex_measure_le_lem_2962 S) _ (b.convex_measure_mem_lem_12 S') (b.convex_measure_le_lem_2962 S'))

private theorem convex_measure_le_of_matrix_lem_34 (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (b.zmodZmodDef r S).map (matrixMatrixDef_262 K t) ≤ b.zmodZmodDef r (S.map (matrixMatrixDef_262 ℚ t)) ∧
    r.M.rel (b.zmodZmodDef r (S.map (matrixMatrixDef_262 ℚ t))) ((b.zmodZmodDef r S).map (matrixMatrixDef_262 K t)) ≤
      T.rel (b.IsPolynomialRingsExistsPred102 (S.map (matrixMatrixDef_262 ℚ t))) ((b.IsPolynomialRingsExistsPred102 S).map t) := by
  have e : (b.zmodZmodDef r S).map (matrixMatrixDef_262 K t) = r.ρ ((b.IsPolynomialRingsExistsPred102 S).map t) := (r.matrix_le_fld_2 t _ (b.convex_measure_mem_lem_12 S) (b.convex_measure_le_lem_2962 S)).symm
  rw [e]
  refine ⟨r.ρ.mono (b.map t S), ?_⟩
  exact (r.convex_measure_eq_lem_5110 (b.convex_measure_mem_lem_12 _) (b.convex_measure_le_lem_2962 _) (T.matrix_mem_fld_2 t _ (b.convex_measure_mem_lem_12 S)) ((b.map t S).trans (b.convex_measure_le_lem_2962 _))).trans_le
    (T.convex_measure_le_lem_3936 _ le_sup_left)

private theorem convex_measure_eq_lem_5686 {S S' : M.Sub ι} (h : b.IsPolynomialRingsExistsPred102 (S ⊔ S') = b.IsPolynomialRingsExistsPred102 S ⊔ b.IsPolynomialRingsExistsPred102 S') :
    ConvexMeasureNs826.matrixLinearDef_900 (b.zmodZmodDef r S ⊓ b.zmodZmodDef r S') = ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ S') := by
  have sup : b.zmodZmodDef r (S ⊔ S') = b.zmodZmodDef r S ⊔ b.zmodZmodDef r S' :=
    (congrArg r.ρ h).trans (r.prop_fld_458 _ (b.convex_measure_mem_lem_12 S) (b.convex_measure_le_lem_2962 S) _ (b.convex_measure_mem_lem_12 S') (b.convex_measure_le_lem_2962 S'))
  have mod := ConvexMeasureNs826.convex_measure_eq_lem_6674 (b.zmodZmodDef r S) (b.zmodZmodDef r S')
  rw [← sup, b.convex_measure_eq_lem_4418, b.convex_measure_eq_lem_4418, b.convex_measure_eq_lem_4418] at mod
  linarith [ConvexMeasureNs826.convex_measure_eq_lem_6674 S S']

private theorem convex_measure_prop_of_matrix_lem_16 (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := r.M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun j => matrixMatrixDef_262 K v j i) (b.zmodZmodDef r (U i))) =
      T.artinGaloisDef_56 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => b.IsPolynomialRingsExistsPred102 (U i)) := by
  have mem := Closed2.convex_measure_mem_of_matrix_lem_4 v fun i => b.convex_measure_mem_lem_12 (U i)
  have le : (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => b.IsPolynomialRingsExistsPred102 (U i)) ≤ T.o.pow ι := Finset.sup_le fun i _ =>
    (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.convex_measure_le_lem_2962 _)
  rw [← r.prop_fld_1532 _ mem le, r.convex_measure_eq_of_matrix_lem_112 v fun i => ⟨b.convex_measure_mem_lem_12 _, b.convex_measure_le_lem_2962 _⟩, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_80]
  rfl
end ConvexMeasureNs1244

namespace Full.Local2
variable {Z : Full} {P : ℕ} [hP : Fact P.Prime] (D : Z.Local2 P) (r : D.R.T.CoreArithmeticNs2216 (ZMod P))

private theorem matrix_linear_prop_lem_30 {a : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.primePrimeDef_18.zmodZmodDef r S) = D.primePrimeDef_18.zmodZmodDef r ((Z.convexMeasureDef_504.act.hom g).app Unit S)) :
    Z.convexMeasureDef_504.ConvexMeasureNs68 r.M (D.primePrimeDef_18.zmodZmodDef r) a where
  matrixLinearDef_900 := D.primePrimeDef_18.convex_measure_eq_lem_4418 r
  top := (congrArg r.ρ (D.primePrimeDef_18.core_arithmetic_eq_lem_14748 Z.rep.mass)).trans r.convex_measure_eq_lem_3778
  act := ha
  pair _ _ hx hx' β β' := D.primePrimeDef_18.convex_measure_eq_lem_5686 r (D.convex_measure_eq_lem_7610 hP.out hx hx' β β')
  power c _ _ _ _ v x β hx := by
    obtain ⟨w, rfl⟩ : ∃ w, matrixMatrixDef_262 (ZMod P) w = v :=
      ⟨fun j i => (ZMod.intCast_surjective (v j i)).choose,
        Matrix.ext fun j i => (ZMod.intCast_surjective (v j i)).choose_spec⟩
    refine (D.primePrimeDef_18.convex_measure_prop_of_matrix_lem_16 r w _).trans (Eq.trans ?_ (D.primePrimeDef_18.convex_measure_prop_of_matrix_lem_16 r w _).symm)
    have pow := fun i => D.prop_fld_1960 _ (β i) (c.convex_measure_eq_lem_7032 (hx i)).1
    have sum := fun i => D.prop_fld_1960 _ (β i) (c.convex_measure_eq_lem_7032 (hx i)).2
    exact (congrArg (fun V => D.R.T.artinGaloisDef_56 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem w V)) (funext pow)).trans
      ((D.convex_measure_eq_of_matrix_lem_36 hP.out c w x β hx).trans (congrArg (fun V => D.R.T.artinGaloisDef_56 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem w V)) (funext sum)).symm)

theorem zmod_eq_lem_794 : Nonempty (MatrixLinearNs112 Z.convexMeasureDef_504 D.primePrimeDef_18 (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.zmod_nonempty_of_prime_lem P (D.witt_subspace_eq_zero_of_prime_lem_2 hP.out)
  obtain ⟨a, h_step_hyp_24108, h_step_hyp_42522⟩ := r.convex_measure_eq_lem_5202 ZMod.intCast_surjective D.act
  have act : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.primePrimeDef_18.zmodZmodDef r S) = D.primePrimeDef_18.zmodZmodDef r ((Z.convexMeasureDef_504.act.hom g).app ι S) := fun g ι _ S =>
    (h_step_hyp_42522 g ι _ (D.primePrimeDef_18.convex_measure_mem_lem_12 S) (D.primePrimeDef_18.convex_measure_le_lem_2962 S)).trans (congrArg r.ρ (D.convex_measure_prop_lem_1384 hP.out g S))
  exact ⟨{ res := (D.matrix_linear_prop_lem_30 r (a := ⟨a, h_step_hyp_24108⟩) fun g => act g Unit).convexMeasureDef_26
           red := D.primePrimeDef_18.zmodZmodDef r
           convex_measure_eq_lem_6836 := D.primePrimeDef_18.convex_measure_eq_lem_4418 r
           artin_galois_mem_lem_548 _ _ _ := rfl
           convex_measure_eq_zero_lem_36 g ι _ S := (act g ι S).symm
           matrix_linear_eq_of_finrank_lem_2 := D.primePrimeDef_18.matrix_linear_eq_of_finrank_lem_2 r
           convex_measure_le_of_matrix_lem_34 := D.primePrimeDef_18.convex_measure_le_of_matrix_lem_34 r }⟩
end Full.Local2

end PlacedTensorLiouville
