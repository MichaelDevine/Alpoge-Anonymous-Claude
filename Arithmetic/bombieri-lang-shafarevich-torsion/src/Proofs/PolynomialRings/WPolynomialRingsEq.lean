import Proofs.MatrixLinear.WCoreArithmeticNs134
import Proofs.PolynomialRings.WittSubspaceWeightNs10MatrixLinearLe
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearEq
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties.W
open MvPolynomial SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm ProjectiveVarieties.E Set

theorem polynomial_rings_eq_lem_2308 : CoreArithmeticNs14 → IsComputableEqPred14 → IsIdealExistsPred16 → IsIdealLinIndepSubmoduleExistsPred := by
  intro _ _ matrixLinearDef_216 N n k _ _ I w matrix_linear_le_lem_2338 hI li
  obtain ⟨P, pr, hP, l1⟩ := matrix_linear_le_lem_2338.integral k (RingHom.id k)
  rw [show (map (RingHom.id k) : CombinatoricsGraphNs8 N k →+* CombinatoricsGraphNs8 N k) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at hP
  have le : n + 1 ≤ N := by simpa using li.fintype_card_le_finrank
  obtain ⟨J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064⟩ := MatrixLinearNs1676.convex_measure_prop_of_measurable_lem I w hI fun P h f z m =>
    (WittSubspaceWeightNs10.comp h one_pos m f).symm.trans (by rw [z, map_zero])
  obtain ⟨l, hl, nz⟩ := matrixLinearDef_216 N (n + 1) k J core_arithmetic_eq_lem_9840 fun l hl => prop_fld_1064 l (MatrixLinearNs1676.cone_2 (P := P) (o := ⟨0, n.succ_pos.trans_le le⟩)
    (fun f m => (hP f).2 fun _ => ⟨0, I.mul_mem_left _ m⟩) (fun f m => (hP f).1 m)
    (fun m => X_ne_zero _ (l1 _ m (isHomogeneous_X _ _)))
    (fun L _ φ x a b => (matrix_linear_le_lem_2338.smooth L φ x a b).imp fun _ h _ q => h.2.ge q) l (hl 0))
  obtain ⟨g, κ, inj, H⟩ := MatrixLinearNs1676.matrixDef_10 li l hl fun x m z => nz k (RingHom.id k) x ⟨z, prop_fld_68 x m⟩
  refine ⟨g, κ, inj, fun K _ φ x q => ?_, fun v m z => by_contra fun v0 => ?_⟩
  · by_contra! z
    obtain ⟨i, hi⟩ := nz K φ _ ⟨mt (H K φ x).1 q.1, fun f m => by
      refine Eq.trans ?_ (q.2 _ (Ideal.subset_span ⟨f, mvpolyPolyDef_950 m, rfl⟩))
      refine Eq.trans ?_ (eval₂Hom_bind₁ φ x _ f).symm
      exact congrArg (eval₂ φ · f) (funext fun i => by simp [Matrix.mulVec, dotProduct])⟩
    exact hi ((H K φ x).2 z i)
  · obtain ⟨i, hi⟩ := nz k (RingHom.id k) _ ⟨mt (H k (RingHom.id k) v).1 v0, prop_fld_68 _ m⟩
    exact hi ((H k _ v).2 z i)

end ProjectiveVarieties.W
