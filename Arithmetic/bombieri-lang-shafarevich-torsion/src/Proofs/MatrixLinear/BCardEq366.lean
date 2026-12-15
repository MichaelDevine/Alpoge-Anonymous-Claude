import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.MatrixLinear.ComplexAnalyticNs70CoreArithmeticEq
import Proofs.WittSubspace.ArtinGaloisNs2688CoreArithmeticNs3798
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module SmoothHypersurfaces ProjectiveVarieties.E.ArtinGaloisNs2688
namespace ProjectiveVarieties.B
open ComplexAnalyticNs70 in
theorem card_eq_lem_366 : PolynomialRingsStruct298 → IsIdealDiscrFinrankIffPred := by
  refine fun _ N d r => ⟨Fintype.card (CoreArithmeticNs2062 N d) * r + 1, fun K _ _ hr I => ?_⟩
  obtain ⟨m, l, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := complex_analytic_eq_lem_98 (I.toAddSubgroup.comap (mvpoly_poly_coeff_ne_zero_lem (Subtype.val : CoreArithmeticNs2062 N d → _) (algebraMap (𝓞 K) K)))
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_eq_zero_lem_982 (c := Fintype.card (CoreArithmeticNs2062 N d) * r + 1) b (by rw [Fintype.card_fin, ← hr]; exact l.trans le_self_add)
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  refine ⟨1, fun i => mvpoly_poly_coeff_ne_zero_lem Subtype.val (algebraMap (𝓞 K) K) (y i), one_pos, (Nat.cast_le.2 le_add_self).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ D1)),
    fun O _ => ?_⟩
  obtain ⟨ψ, h, k⟩ := core_arithmetic_eq_lem_236 O
  have e : ∀ v : CoreArithmeticNs2062 N d → 𝓞 K, map O.subtype (mvpoly_poly_coeff_ne_zero_lem Subtype.val ψ v) = mvpoly_poly_coeff_ne_zero_lem Subtype.val (algebraMap (𝓞 K) K) v := fun v =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun β _ => (map_monomial _ _ _).trans (congrArg _ (h _)))
  refine ⟨fun i => mvpoly_poly_coeff_ne_zero_lem Subtype.val ψ (y i), funext fun i => e _, fun f => ⟨fun q => ?_, fun q => ?_⟩⟩
  · induction q using Submodule.span_induction with
    | mem f q =>
      obtain ⟨i, rfl⟩ := q
      refine ⟨?_, coeff_sum_mem_lem_80 fun β => ψ (y i β)⟩
      rw [e]
      obtain z | ⟨j, z⟩ := y2 i
      · rw [z, map_zero]
        exact I.zero_mem
      · exact z ▸ mvpoly_poly_eq_lem_1986 j
    | zero => exact ⟨map_zero (map O.subtype : CombinatoricsGraphNs8 N O →+* _) ▸ I.zero_mem, isHomogeneous_zero _ _ _⟩
    | add f g _ _ p q => exact ⟨map_add (map O.subtype) f g ▸ I.add_mem p.1 q.1, p.2.add q.2⟩
    | smul a f _ p =>
      rw [smul_eq_C_mul, map_mul]
      exact ⟨I.mul_mem_left _ p.1, p.2.C_mul a⟩
  choose s x u p using fun β : CoreArithmeticNs2062 N d => k (f.coeff β.1)
  choose t ht using fun β : CoreArithmeticNs2062 N d => Finset.dvd_prod_of_mem s (Finset.mem_univ β)
  have g : ψ (∏ β, s β) • f = mvpoly_poly_coeff_ne_zero_lem Subtype.val ψ fun β => t β * x β := by
    rw [abs_sum_ne_zero_lem q.2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [smul_monomial, ht β, map_mul, map_mul, ← p, smul_eq_mul, mul_comm (ψ (s β)), mul_assoc]
  obtain ⟨a, ha⟩ := polynomial_rings_eq_lem_4406 (fun β => t β * x β) (by
    rw [AddSubgroup.mem_comap, ← e, ← g, smul_eq_C_mul, map_mul]
    exact I.mul_mem_left _ q.1)
  refine (Submodule.smul_mem_iff_of_isUnit _ (r := ψ (∏ β, s β)) (by rw [map_prod]; exact IsUnit.prod_univ_iff.2 u)).1 ?_
  rw [g, ha, map_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨j, z⟩ := core_arithmetic_le_lem_1694 i
  rw [map_zsmul, ← z]
  exact zsmul_mem (Submodule.subset_span (Set.mem_range_self j)) _
end ProjectiveVarieties.B
