import Proofs.PolynomialRings.PolynomialRingsNs568MvpolyPolyEq
set_option autoImplicit false

namespace PolynomialRingsNs1172.C.PolynomialRingsNs568
open MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

theorem mvpoly_poly_coeff_ne_zero_lem : PolynomialRingsStruct220 where
  mono h := fun ⟨R, b, e⟩ => ⟨R, mvpoly_poly_eq_lem_512 h b, e⟩
  var t := ⟨X (.inl t), mvpoly_poly_eq_lem_1942 _, fun _ _ _ => by rw [aeval_X]; rfl⟩
  par j := ⟨X (.inr j), mvpoly_poly_eq_lem_1942 _, fun _ _ _ => by rw [aeval_X]; rfl⟩
  one := ⟨1, mvpoly_poly_eq_lem_876, fun _ _ _ => (map_one _).symm⟩
  sub := fun ⟨R, b, e⟩ ⟨R', b', e'⟩ => ⟨R - R', polynomial_rings_eq_lem_5084 b b', fun Ω _ c => by rw [map_sub, ← e, ← e']⟩
  mul := fun ⟨R, b, e⟩ ⟨R', b', e'⟩ => ⟨R * R', polynomial_rings_eq_lem_4014 b b', fun Ω _ c => by rw [map_mul, ← e, ← e']⟩
  pow k := fun ⟨R, b, e⟩ => ⟨R ^ k, polynomial_rings_eq_lem_4458 b k, fun Ω _ c => by rw [map_pow, ← e]⟩
  sum h := by
    choose R b e using h
    exact ⟨∑ i, R i, (sum_prod_prop_of_mvpoly_poly_lem_4 b).1, fun Ω _ c => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => e i Ω c⟩
  det h := by
    choose R b e using h
    exact ⟨(Matrix.of R).det, det_prop_of_mvpoly_poly_lem_2 b, fun Ω _ c => by
      rw [AlgHom.map_det]; exact congrArg Matrix.det (Matrix.ext fun i j => e i j Ω c)⟩
  bind := fun {γ τ τ' g g' p q} ⟨R, b, e⟩ h => by
    choose Q d f using h
    refine ⟨aeval (Sum.elim Q fun j => X (.inr j)) R, mvpoly_poly_eq_lem_512 (le_of_eq (by ring)) (mvpoly_poly_sum_eq_lem_10 (g' := g' + 1) b ?_), fun Ω _ c => ?_⟩
    · rintro (t | j)
      exacts [mvpoly_poly_eq_lem_512 (Nat.le_succ _) (d t), mvpoly_poly_eq_lem_512 (Nat.le_add_left _ _) (mvpoly_poly_eq_lem_1942 _)]
    · simp only [e, f]
      exact mvpoly_poly_eq_lem_2296 c Q R
  matrixLinearDef_1116 := fun {γ N e} j => by
    refine ⟨∑ μ, X (.inr (j μ)) * if ∑ i, (μ i : ℕ) = e then ∏ i, X (.inl i) ^ (μ i : ℕ) else 0,
      mvpoly_poly_eq_lem_512 ?_ (sum_prod_prop_of_mvpoly_poly_lem_4 (g := 1 + (N + 1) * e) fun μ => polynomial_rings_eq_lem_4014 (mvpoly_poly_eq_lem_1942 _) ?_).1, fun Ω _ c => ?_⟩
    · have a : 1 + (N + 1) * e ≤ (e + 1) ^ (N + 1) := by
        have := one_add_mul_le_pow (a := (e : ℤ)) (by omega) (N + 1)
        rw [add_comm e]; exact_mod_cast this
      have b : (e + 1) ^ (N + 1) ≤ (e + 2) ^ (N + 1) := Nat.pow_le_pow_left (Nat.le_succ _) _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ (e + 2), mul_add]
      omega
    · split_ifs
      · have := (sum_prod_prop_of_mvpoly_poly_lem_4 (g := e) fun i : Fin (N + 1) => mvpoly_poly_eq_lem_512 (by have := (μ i).2; omega)
          (polynomial_rings_eq_lem_4458 (mvpoly_poly_eq_lem_1942 (Sum.inl i : Fin (N + 1) ⊕ γ)) (μ i))).2
        rwa [Fintype.card_fin] at this
      · exact mvpoly_poly_eq_lem_1076
    · rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_mul, aeval_X, smul_eq_C_mul, ArtinGaloisNs2890.mvpolyPolySumDef_62]
      split_ifs
      · simp only [map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
      · rw [map_zero, mul_zero, mul_zero]

end PolynomialRingsNs1172.C.PolynomialRingsNs568
