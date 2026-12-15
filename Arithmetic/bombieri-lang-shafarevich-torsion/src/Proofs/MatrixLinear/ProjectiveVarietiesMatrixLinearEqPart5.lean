import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8
import Proofs.MatrixLinear.MatrixLinearNs2506ArtinGalois8

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial SmoothHypersurfaces

theorem matrix_linear_eq_lem_8702 : SmoothHypersurfaces.IsMvpolyPolyEqPred100 → IsIdealIffPred12 → IsDerivSumIffPred → IsIdealCoeffSumExistsPred → IsIdealMatrixIffPred → IsIdealExistsPred30 → IsMatrixLinearEqPred2030 → IsSubmoduleEqPred2 := by
  intro artin_galois_le_lem_2234 polynomialRingsDef_692 gb fb mv polynomial_rings_eq_of_matrix_lem_166 matrix_linear_le_lem_2338 N n d a b K J _ _ G ⟨lin_indep_exists_lem, artin_galois_le_of_submodule_sum_lem, lin, top⟩
  refine ⟨fun L _ φ => ?_, fun G' g e => ?_⟩
  · let _ := φ.toAlgebra
    obtain ⟨e1, -, -, matrix_linear_eq_lem_662⟩ := (gb N K J G).2.2.2 L φ
    have e2 : IsAbsExistsPred10 (gen (complexAnalyticDef_134 φ G)) = (IsAbsExistsPred10 (gen G)).map (map (algebraMap K L)) := (congrArg IsAbsExistsPred10 e1).trans (fb N K L (gen G)).2.1
    have linear_recurrence_eq_lem_228 := (fb N K L (IsAbsExistsPred10 (gen G))).2.2
    refine ⟨matrix_linear_eq_lem_662 n d a b lin_indep_exists_lem, ?_, ?_, ?_⟩
    · rw [e1]
      exact ((polynomialRingsDef_692 N K (gen G)).2.2.2.2.2.2 L φ).2.2.2.1 artin_galois_le_of_submodule_sum_lem
    · rw [e2]
      exact MatrixLinearNs2506.mvpolyPolyDef_42 linear_recurrence_eq_lem_228 lin
    · rw [e2]
      exact MatrixLinearNs2506.coreArithmeticDef_62 linear_recurrence_eq_lem_228 top
  · obtain ⟨-, -, -, val_fld_1812, val_fld_5106, -, -, val_fld_5732, -⟩ := mv N K (gen G) g
    obtain ⟨-, log_sum_prod_exists_lem, -, -, -, -, -, -, val_fld_3294⟩ := mv N K (IsAbsExistsPred10 (gen G)) g
    have e1 : gen G' = move g (gen G) := by
      rw [← val_fld_5106 J G]
      exact (Submodule.span_span_of_tower K (CombinatoricsGraphNs8 N K) _).symm.trans
        ((congrArg (fun S : Submodule K (CombinatoricsGraphNs8 N K) => Submodule.span (CombinatoricsGraphNs8 N K) (S : Set (CombinatoricsGraphNs8 N K))) e).trans (Submodule.span_span_of_tower K (CombinatoricsGraphNs8 N K) _))
    have h : ∀ j, (G' j).IsHomogeneous d := fun j => by
      have l : Submodule.span K (Set.range fun j => subst g.val (G j)) ≤ homogeneousSubmodule (Fin N) K d :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (artin_galois_le_lem_2234 N K (G j)).2.2.1 g.val d (lin_indep_exists_lem.1 j))
      exact l (e.le (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨e₀, γ, c⟩ := lin_indep_exists_lem.2.2
    obtain ⟨e', γ', c', -⟩ := (polynomial_rings_eq_of_matrix_lem_166 N n a b K (gen G) g).1 e₀ γ c
    refine ⟨⟨h, (matrix_linear_le_lem_2338 N _ K J J G G' g e1).2 lin_indep_exists_lem.2.1, e', γ', ?_⟩, ?_, ?_, ?_⟩
    · rw [e1]
      exact c'
    · rw [e1]
      exact val_fld_5732 artin_galois_le_of_submodule_sum_lem
    · rw [e1, val_fld_1812]
      exact val_fld_3294 (polynomialRingsDef_692 N K (gen G)).2.1 lin
    · rw [e1, val_fld_1812, e]
      intro f m q
      have e2 : subst g.val (subst (g⁻¹).val f) = f := by rw [(artin_galois_le_lem_2234 N K f).2.1, Units.inv_mul, (artin_galois_le_lem_2234 N K f).1]
      have r := top _ ((log_sum_prod_exists_lem _).1 (e2.symm ▸ m)) ((artin_galois_le_lem_2234 N K f).2.2.1 (g⁻¹).val d q)
      have s := Submodule.mem_map_of_mem (f := (aeval (fun i => ∑ j, C (g.val i j) * X j) : CombinatoricsGraphNs8 N K →ₐ[K] CombinatoricsGraphNs8 N K).toLinearMap) r
      rw [Submodule.map_span, ← Set.range_comp] at s
      rw [← e2]
      exact s

end ProjectiveVarieties
