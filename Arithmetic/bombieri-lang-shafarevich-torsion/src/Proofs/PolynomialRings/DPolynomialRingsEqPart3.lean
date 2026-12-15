import Proofs.CoreArithmetic.DCoreArithmeticStruct84
import Proofs.WittSubspace.PolynomialRingsNs120Conj
import Proofs.PolynomialRings.PolynomialRingsNs1608PolynomialRingsExists
set_option autoImplicit false

open Arithmetic2 ProjectiveVarieties.B MvPolynomial
namespace ProjectiveVarieties.D
open PolynomialRingsNs1608
theorem polynomial_rings_eq_lem_6184 : CoreArithmeticNs14 → WittSubspaceNs904.MvpolyPolyDerivStruct40 → WittSubspaceNs904.IsMvpolyPolyLogHeightNeZeroPred → LogHeightDiscrFinrankStruct2 := by
  intro _ core_arithmetic_eq_lem_16174 combinatoricsGraphDef_88 K _ _ fg
  obtain ⟨q, t, θ, P, W, Q, h, j, tb, top, matrix_linear_mem_lem_2048, val_fld_2604, wittSubspaceDef_942, mQ, logSumDef_26, h0, polynomialRingsDef_188, ja, ex⟩ := sum_eq_of_mvpoly_poly_lem K fg
  choose co hc using ex
  refine ⟨P.natDegree.factorial, q, t, tb, fun κ _ C => ?_⟩
  obtain ⟨e, he⟩ := core_arithmetic_lt_lem_330 SmoothHypersurfaces.witt_subspace_eq_lem_2488 P.natDegree mQ C
  refine ((combinatoricsGraphDef_88 q (κ × Fin P.natDegree) h e h0).image fun c i => ∑ k, j (c (i, k)) * θ ^ k.1).subset fun σ hσ => ⟨fun z => co (σ z.1) z.2, fun a b t₀ matrixLinearDef_184 n z => ?_, funext fun i => (hc (σ i)).symm⟩
  rw [map_mul, mul_ne_zero_iff] at n
  have s := sum_exists_lem_6 polynomialRingsDef_188 _ n.1
  refine he t₀ _ s (matrix_linear_mem_lem_2048.natDegree_map _) ((Polynomial.map_dvd _ logSumDef_26).trans (dvd_of_eq ?_)) (fun k => eval _ (a (z.1, k)) / eval _ b) (fun M _ _ η l r => ?_) z.2
  · rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (Q.map ·) (ringHom_ext (fun _ => by simp) fun _ => by simp)
  obtain ⟨π, pl, m, rfl, ht⟩ := core_arithmetic_eq_lem_16174 K M q t θ P _ η tb.1 top matrix_linear_mem_lem_2048 val_fld_2604 wittSubspaceDef_942 r (s.aeval_derivative_ne_zero r)
  have ev : ∀ u : π.A, π.val u = π.φ u := fun u => dif_pos u.2
  have w := fun i => val (a := fun k => a (i, k)) (c := fun k => j (co (σ i) k)) ev pl ht m n.2 (fun k => by rw [← ja, ← ja, ← map_mul]; exact congrArg j (matrixLinearDef_184 (i, k))) (hc (σ i))
  have := hσ M { π.A with algebraMap_mem' := linear_recurrence_le_lem ev pl } π.val l ⟨π.φ, ev⟩ (fun _ g _ => pl g) (fun i => (ht i).1) (fun i => (w i).1) z.1
  simpa only [fun i => (w i).2, fun i => (ht i).2, Rat.cast_intCast] using this
end ProjectiveVarieties.D
