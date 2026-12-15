import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.MatrixLinear.MatrixLinearNs670LogCardSum

open MvPolynomial Matrix IsLocalRing

namespace ProjectiveVarieties

open MatrixLinearNs670 in
theorem polynomial_rings_eq_lem_5328 : CoreArithmeticNs14 → IsPolynomialRingsIffPred42 := by
  intro o N n a b e d A O J _ _ _ _ φ G γ l x hG can x1 z
  have ev : ∀ f : CombinatoricsGraphNs8 N A, residue O (eval₂ φ x f) = eval₂ ((residue O).comp φ) (residue O ∘ x) f := eval₂_comp_left _ φ x
  have un : ∀ f : CombinatoricsGraphNs8 N A, eval₂ ((residue O).comp φ) (residue O ∘ x) f ≠ 0 → IsUnit (eval₂ φ x f) := fun f h =>
    (residue_ne_zero_iff_isUnit _).1 ((ev f).trans_ne h)
  have core_arithmetic_le_lem_1694 : (residue O ∘ x) l = 1 := (congrArg (residue O) x1).trans (map_one _)
  have g := (o.gen N A J G).1 _ ((residue O).comp φ) (residue O ∘ x)
  have on := g.1.2 ⟨fun h => one_ne_zero (core_arithmetic_le_lem_1694.symm.trans (congrFun h l)), fun j => by rw [← ev, z, map_zero]⟩
  obtain ⟨w, c, li, sp, c0, val⟩ := can.2 _ _ _ on.1 on.2
  obtain ⟨S, hS⟩ := det_ne_zero_of_lin_indep_lem li (sp.symm.subset (matrix_linear_mem_lem_428 o.gen hG on)) (core_arithmetic_le_lem_1694.trans_ne one_ne_zero)
  obtain ⟨ι, κ, h, r⟩ := polynomial_rings_eq_lem_4394 hS (fun j i => eval₂ ((residue O).comp φ) (residue O ∘ x) (pderiv i (G j))) fun y h =>
    sp.symm.subset (((g.2 on).1 y).2 h)
  refine ⟨S, ι, κ, un _ ((val l _).trans_ne ?_), un _ ((RingHom.map_det (eval₂Hom ((residue O).comp φ) (residue O ∘ x)) _).trans_ne h),
    fun i => (r i).trans ?_⟩
  · rw [core_arithmetic_le_lem_1694, one_pow, mul_one]
    exact mul_ne_zero c0 (Finset.prod_ne_zero_iff.2 fun _ _ => hS)
  · rw [Fin.range_cons, Set.mem_insert_iff, not_or]

end ProjectiveVarieties
