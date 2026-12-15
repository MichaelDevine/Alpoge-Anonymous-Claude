module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436.ArtinGaloisNs1634.ArtinGaloisNs1458
open PlacedTensorLiouville

namespace ArtinGaloisNs3052

def artinGaloisDef_650 (κ D J : Type) : (κ × D) × J ≃ (κ × J) × D where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

section h_step_hyp_25920
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L)

theorem artin_galois_lt_lem_282 {κ ι : Type} (f : κ → ι) : matrixDef_8 b (IsCoreArithmeticExistsPred526 L f) = IsCoreArithmeticExistsPred526 ℚ (Prod.map f id) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hi : i = f k <;> by_cases hc : c = a <;>
    simp [matrixDef_8, IsCoreArithmeticExistsPred526, hi, hc]

theorem galois_card_lt_lem (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : matrixDef_274 R e = IsCoreArithmeticExistsPred526 R e.symm := by
  ext k i
  unfold matrixDef_274 IsCoreArithmeticExistsPred526
  by_cases hk : e i = k
  · rw [if_pos hk, if_pos (by rw [← hk, Equiv.symm_apply_apply])]
  · rw [if_neg hk, if_neg (fun h' => hk (by rw [h', Equiv.apply_symm_apply]))]

end h_step_hyp_25920

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem artin_galois_eq_of_matrix_lem_42 {ι κ J : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (s : Finset J)
    (X : J → h.A.M.Sub κ) : (s.inf X).tensorLiouvilleDef_10 t = s.inf fun j => (X j).tensorLiouvilleDef_10 t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.inf_insert, Finset.inf_insert, CoreArithmeticNs170.Sub.matrix_eq_lem_32, ih]

theorem artin_galois_eq_lem_2932 {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ) :
    h.e (κ × J) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A) = MatrixLinearNs110.combinatoricsGraphDef_24 (artinGaloisDef_650 κ h.D J) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => h.e κ (A j)) := by
  have primeSpectrumIdealPrimeDef : IsCoreArithmeticExistsPred526 ℚ ⇑(artinGaloisDef_650 κ h.D J).symm * IsCoreArithmeticExistsPred526 ℚ ⇑(artinGaloisDef_650 κ h.D J) = 1 := by
    rw [matrix_eq_lem_2946, show (⇑(artinGaloisDef_650 κ h.D J) ∘ ⇑(artinGaloisDef_650 κ h.D J).symm) = id from
      funext (artinGaloisDef_650 κ h.D J).apply_symm_apply, matrix_eq_lem_1206]
  have hst : IsCoreArithmeticExistsPred526 ℚ ⇑(artinGaloisDef_650 κ h.D J) * IsCoreArithmeticExistsPred526 ℚ ⇑(artinGaloisDef_650 κ h.D J).symm = 1 := by
    rw [matrix_eq_lem_2946, show (⇑(artinGaloisDef_650 κ h.D J).symm ∘ ⇑(artinGaloisDef_650 κ h.D J)) = id from
      funext (artinGaloisDef_650 κ h.D J).symm_apply_apply, matrix_eq_lem_1206]
  show _ = CoreArithmeticNs170.Sub.map (matrixDef_274 ℚ (artinGaloisDef_650 κ h.D J)) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => h.e κ (A j))
  rw [CoreArithmeticNs170.Sub.submodule_eq_lem_2 A, map_finset_inf, galois_card_lt_lem, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 primeSpectrumIdealPrimeDef hst,
    CoreArithmeticNs170.Sub.submodule_eq_lem_2 (fun j => h.e κ (A j)), artin_galois_eq_of_matrix_lem_42]
  refine Finset.inf_congr rfl fun j _ => ?_
  show h.e (κ × J) ((A j).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 L fun i => (i, j))) = _
  rw [h.matrix_fld_14, artin_galois_lt_lem_282, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, matrix_eq_lem_2946]
  rfl

end ArtinGaloisNs3052

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem convex_measure_prop_lem_1702 {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.ConvexMeasureNs104 (A j)) : h.W.ConvexMeasureNs104 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A) :=
  CoreArithmeticNs170.ConvexMeasureNs104.coreArithmeticDef_34 hA

theorem sum_eq_lem_1914 {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.ConvexMeasureNs104 (A j)) : h.sumDef_304 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A) = ∑ j, h.sumDef_304 (A j) := by
  have hw : ∀ j, h.A.ConvexMeasureNs104 (h.e κ (A j)) := fun j => h.finrank_prop_lem_20 (A j) (hA j)
  unfold Ext.sumDef_304
  rw [ArtinGaloisNs3052.artin_galois_eq_lem_2932 h.toExt A, h.deg.reindex _ _ (CoreArithmeticNs170.ConvexMeasureNs104.coreArithmeticDef_34 hw), h.deg.sum_eq_lem_538 hw, Finset.sum_div]

end AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436.ArtinGaloisNs1634.ArtinGaloisNs1458
