import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.ArtinGalois.BLinIndepExists
import Proofs.CombinatoricsGraph.MatrixLinearNs268NormIntegralEq

set_option autoImplicit false
open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.B ProjectiveVarieties.B.ArtinGaloisNs812

namespace ProjectiveVarieties.D

theorem MatrixLinearNs68.up {N D : ℕ} {K J : Type} [Field K] [Fintype J] {O : ValuationSubring K} {I : Ideal (CombinatoricsGraphNs8 N K)} {G : J → CombinatoricsGraphNs8 N O}
    (h : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous D) : IsSubmoduleIdealIffPred D I (complexAnalyticDef_134 O.subtype G) := fun f => by
  have a := fun j => (h _).1 (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨fun m => (Submodule.span_le (p := I.restrictScalars K ⊓ homogeneousSubmodule (Fin N) K D)).2
    (Set.range_subset_iff.2 fun j => ⟨(a j).1, (a j).2.map _⟩) m, fun m => ?_⟩
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O) f.coeffs
  obtain ⟨f₀, e⟩ := ProjectiveVarieties.E.MatrixLinearNs268.lift O.subtype (p := C (b.1 : K) * f) fun α => by
    rw [coeff_C_mul]
    by_cases z : f.coeff α = 0
    · exact ⟨0, by rw [z, mul_zero, map_zero]⟩
    · exact hb _ (coeff_mem_coeffs α z)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 ((h f₀).2 ⟨by rw [e]; exact I.mul_mem_left _ m.1,
    .of_map O.subtype_injective (by rw [e]; exact m.2.C_mul _)⟩)
  rw [← Submodule.smul_mem_iff _ (show (b.1 : K) ≠ 0 from fun z => nonZeroDivisors.ne_zero b.2 (Subtype.ext z)), smul_eq_C_mul, ← e, ← hc, map_sum]
  refine sum_mem fun j _ => ?_
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem matrix_linear_eq_lem_3788 : CoreArithmeticStruct100 → IsIdealSubmoduleCardIffPred → IsSubmoduleIffPred30 → IsIdealExistsPred52 := by
  intro o mvpoly_poly_ideal_mem_lem_34 ⟨CoreArithmeticNs2824, _, matrix_linear_exists_lem_470⟩ N n d
  have k := o.toCoreArithmeticNs14.toCoreArithmeticStruct302.toCoreArithmeticStruct364
  obtain ⟨core_arithmetic_lt_lem_528, matrix_linear_exists_lem_470⟩ := matrix_linear_exists_lem_470 (N + d)
  generalize CoreArithmeticNs2824 (N + d) = D at core_arithmetic_lt_lem_528 matrix_linear_exists_lem_470
  refine ⟨D, (mvpolyPolyMatrixDef_40 N D).card, fun K _ _ T I ⟨matrix_linear_le_lem_2338, cut, gt, red⟩ => ?_⟩
  have m₀ : IsModel n d 0 0 I := ⟨cut, matrix_linear_le_lem_2338.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (matrix_linear_le_lem_2338.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  have m₁ := ((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K I).1 d 0 0 m₀).2.2 D (le_add_self.trans core_arithmetic_lt_lem_528)
  refine ⟨fun g G h => ?_, fun O t => ?_⟩
  · obtain ⟨e, -, f, pr⟩ := prime_eq_lem_14 k o.schemes_curves_ne_zero_lem_170 ((k.val_fld_2112 N n 0 0 K I g).2 D m₁) (G := G) (fun j => (h _).1 (Submodule.subset_span ⟨j, rfl⟩))
      fun f p => artin_galois_le_of_submodule_sum_lem ((h f).2 p)
    obtain ⟨R, _, _, x, polynomial_rings_eq_lem_4404, mvpolyPolyIdealDef_142, ge⟩ := o.val_fld_1260 N n D K _ _ f (pr _)
    exact ⟨e, f, R, _, _, x, polynomial_rings_eq_lem_4404, mvpolyPolyIdealDef_142, ge, gt R _ (artin_galois_prop_of_ideal_lem_22 k e polynomial_rings_eq_lem_4404)⟩
  · obtain ⟨g, h⟩ := red O t
    obtain ⟨G, e⟩ := (mvpoly_poly_ideal_mem_lem_34 N D K O (move g I)).1
    exact ⟨g, _, MatrixLinearNs68.up e, G, rfl, (matrix_linear_exists_lem_470 N n d 0 0 K O _ le_rfl ((k.val_fld_2112 N n 0 0 K I g).2 d m₀) h _ G e).1⟩

end ProjectiveVarieties.D
