import Proofs.MatrixLinear.MatrixLinearNs718
import Proofs.PolynomialRings.MIdealEq354
import Proofs.PolynomialRings.ArtinGaloisNs3042PolynomialRingsNs40
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2160.MatrixLinearNs718
open MvPolynomial Filter IsLocalRing ArtinGaloisNs3042 PolynomialRingsNs M
theorem M.matrix_linear_not_lem : MvpolyPolyPrimeStruct46 := polynomial_rings_prop_of_mvpoly_poly_lem_348 fun σ _ P i => by
  have := Fintype.ofFinite σ
  refine (irred_ne_zero_of_mvpoly_poly_lem i).imp fun n h => ⟨h.1, fun p q l V v => (congrArg Irreducible ?_).mp (h.2 p q l V v)⟩
  rw [mvpolyPolyIdealDef_78, support_map_of_injective _ (Int.castRingHom ArtinGaloisStruct462).injective_int]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_monomial, coeff_map]
  exact congrArg _ ((dif_pos (intCast_mem V _)).trans (map_intCast (residue V) _))
theorem M.polynomial_rings_eq_lem_3886 (K : Type) [Field K] [r : PolynomialRingsNs1660 K] : MvpolyPolyStruct36 K := polynomial_rings_eq_lem_500 r.fg r.reg
theorem M.matrix_linear_eq_zero_lem_258 {K : Type} [Field K] (O : ValuationSubring K) (a : O) : matrixLinearDef_666 O a = residue O a := dif_pos a.2
theorem M.IsPolynomialRingsExistsPred10 {P : ℕ → Prop} (h : ∀ᶠ p in atTop, p.Prime → P p) : ∀ᶠ p in CombinatoricsGraphNs812, P p := eventually_inf_principal.2 h
theorem computable_eq_lem_4 : ArtinGaloisStruct8 := by
  refine ⟨@W, IsPolynomialRingsExistsPred10 (.of_forall fun p q => (subsetLogPrice polynomial_rings_mem_lem_342 q).lt), fun K _ _ a => IsPolynomialRingsExistsPred10 ((convex_measure_mem_lem_12 (prime_eq_lem_198 (polynomial_rings_eq_lem_3886 K)).2 a).mono fun p h q => h _ (subsetLogPrice (polynomial_rings_eq_lem_3886 K) q)),
    fun K K' _ _ _ _ α => IsPolynomialRingsExistsPred10 (prime_eventually_lem_4 (polynomial_rings_eq_lem_3886 K) matrix_linear_not_lem (polynomial_rings_eq_lem_3886 K') α), fun K K' ι _ _ _ _ _ _ g hg => IsPolynomialRingsExistsPred10 ?_, fun K ι _ _ _ z hz => IsPolynomialRingsExistsPred10 ?_⟩
  · obtain ⟨f, b⟩ := prime_eq_lem_198 (polynomial_rings_eq_lem_3886 K')
    have := Fintype.ofFinite ι
    filter_upwards [propIndicator (polynomial_rings_eq_lem_3886 K') matrix_linear_not_lem b (polynomial_rings_eq_lem_3886 K) hg, eventually_all.2 fun i => convex_measure_mem_lem_12 b (g i)] with p h m q o
    lift g to ι → W K' p using fun i => m i _ (subsetLogPrice (polynomial_rings_eq_lem_3886 K') q)
    exact Fintype.linearIndependent_iff.2 fun c e => polynomial_rings_eq_zero_of_val_sum_lem o.mvpoly_poly_le_lem_86.1 (β := o.β) (fun a k => ((congrArg o.β (matrix_linear_eq_zero_lem_258 _ a)).symm.trans
      (o.mvpoly_poly_le_lem_86.2 a)).trans (matrix_linear_eq_zero_lem_258 _ ⟨_, k⟩)) (h _ (subsetLogPrice (polynomial_rings_eq_lem_3886 K') q)) c ((Finset.sum_congr rfl fun i _ =>
        congrArg (o.β (c i) * ·) (matrix_linear_eq_zero_lem_258 _ (g i)).symm).trans e)
  · obtain ⟨f, b⟩ := prime_eq_lem_198 (polynomial_rings_eq_lem_3886 K)
    filter_upwards [matrix_linear_mem_lem_1406 b (AlgebraicIndependent.restrictScalars (R := ℤ) Int.cast_injective hz)] with p h q o
    replace h := h _ (subsetLogPrice (polynomial_rings_eq_lem_3886 K) q)
    lift z to ι → W K p using h.mem
    rw [show (matrixLinearDef_666 (W K p) ∘ fun i => (z i : K)) = _ from funext fun i => matrix_linear_eq_zero_lem_258 _ (z i)]
    exact @PolynomialRingsNs1066.tensor_liouville_le_lem_2 _ _ _ _ _ _ h _ (subsetLogPrice polynomial_rings_mem_lem_342 q).matrix_linear_eventually_lem_106 o.β.toAlgebra
end MatrixLinearNs2160.MatrixLinearNs718
