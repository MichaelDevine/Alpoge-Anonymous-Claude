import Proofs.PolynomialRings.PolynomialRingsNs768PolynomialRingsEq
import Proofs.CoreArithmetic.QCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.PolynomialRingsNs1790.PolynomialRingsNs1764
open MvPolynomial MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220 PureShimura.H.PolynomialRingsNs296
open MatrixLinearNs2372.CurveReduction hiding PolynomialRingsNs1260
open CoreArithmeticNs1418 (E)
open PureShimuraBounds.PolynomialRingsNs768 (CoreArithmeticNs3798 abelian_heights_eq_lem_14 mvpoly_poly_card_le_lem_42 coeff_tot_deg_eq_of_mvpoly_poly_lem_12)

theorem abelian_heights_le_lem_14 {B N M n : ℕ} (hB : CoreArithmeticNs1418.ContainsSpecialLinear B) (h1 : N ≤ B) (h2 : M ≤ B) (h3 : n ≤ B) : ∃ W combinatoricsGraphDef_634 polynomial_rings_prop_lem_1164, CoreArithmeticNs1418.ContainsSpecialLinear W ∧ B + 9 ≤ W ∧
    E 1 B + N * M + 1 ≤ W ∧ n ^ n ≤ W ∧ W ≤ combinatoricsGraphDef_634 ∧ E 1 W = combinatoricsGraphDef_634 ∧ combinatoricsGraphDef_634 ≤ E 9 B ∧ E 5 (E 1 B) = polynomial_rings_prop_lem_1164 ∧ polynomial_rings_prop_lem_1164 ≤ E 9 B := by
  have l := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 B
  have a1 := h1.trans l
  have a2 := h2.trans l
  have a3 := h3.trans l
  refine ⟨E 1 (E 1 B), _, _, (hB.E 1).E 1, abelian_heights_eq_lem_14 (hB.E 1), abelian_heights_eq_lem_14 (hB.E 1), abelian_heights_eq_lem_14 (hB.E 1), CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 _, rfl, ?_, rfl, ?_⟩
  · rw [CoreArithmeticNs1418.abs_le_lem_1444, CoreArithmeticNs1418.abs_le_lem_1444]; exact CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by decide) B
  · rw [CoreArithmeticNs1418.abs_le_lem_1444]; exact CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by decide) B
theorem rel {σ L : Type} [Field L] {T : σ → L} {a : L} {N B : ℕ} (hB : CoreArithmeticNs1418.ContainsSpecialLinear B) (MatrixLinearNs996 : 0 < N) (hN : N ≤ B) (h : CoreArithmeticNs3798 T (N * a) B) :
    ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ PolynomialRingsNs8 P (E 1 B) ∧ aeval (fun o : Option σ => o.elim a T) P = 0 := by
  obtain ⟨p, u, z⟩ := h
  have ev : ∀ {F : Type} [Field F] (v : F) (w : σ → F), mvpolyPolyDef_146 (fun o : Option σ => o.elim v w)
      (p.eval₂ (rename some : _ →ₐ[ℤ] _).toRingHom (C (N : ℤ) * X none)) = p.eval₂ (mvpolyPolyDef_146 w) (N * v) := fun v w => by
    rw [Polynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun f => aeval_rename _ _ f
    · simp [mvpolyPolyDef_146]
  refine ⟨_, fun e => (u.1.map (mvpolyPolyDef_146 fun _ : σ => (0 : ℂ))).ne_zero (Polynomial.zero_of_eval_zero _ fun x => ?_), ?_, (ev a T).trans z⟩
  · rw [Polynomial.eval_map, ← mul_div_cancel₀ x (Nat.cast_ne_zero.2 MatrixLinearNs996.ne' : (N : ℂ) ≠ 0), ← ev, e, map_zero]
  · rw [Polynomial.eval₂_eq_sum_range]
    refine polynomial_rings_eq_lem_1320 (mvpoly_poly_card_le_lem_42 (X := B) (Y := B + B * (B + 1)) (fun i m => polynomial_rings_eq_lem_1320 (polynomial_rings_eq_lem_1784 (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 some (u.2.2 i))
      (mvpoly_poly_eq_lem_1596 (polynomial_rings_eq_lem_1784 (mvpoly_poly_eq_lem_1600 (hN.trans Nat.lt_two_pow_self.le)) (mvpoly_poly_eq_lem_2430 none)) i)) ?_) ?_) (abelian_heights_eq_lem_14 hB)
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.lt_succ_iff.1 (Finset.mem_range.1 m)).trans u.2.1)) _
    · rw [Finset.card_range]
      exact u.2.1.trans_lt Nat.lt_two_pow_self
theorem core_arithmetic_prop_lem_2 {K σ : Type} [Field K] [CharZero K] {N B : ℕ} (hB : CoreArithmeticNs1418.ContainsSpecialLinear B) (j : K →+* ℂ) (Ψ : Finset K) {t : σ → K}
    (ht : AlgebraicIndependent ℚ t) (m : ∀ r, t r ∈ Ψ) (c : Ψ.card ≤ B) (MatrixLinearNs996 : 0 < N) (hN : N ≤ B) (h : ∀ ψ ∈ Ψ, CoreArithmeticNs3798 t (N * ψ) B) :
    ∃ 𝓔 : Finset (MvPolynomial Ψ ℤ), (∀ f ∈ 𝓔, PolynomialRingsNs8 f (E 5 (E 1 B)) ∧ aeval Subtype.val f = 0) ∧
      ∀ (F : Type) [Field F] [CharZero F] (_ : F →+* ℂ) (x : Ψ → F), (∀ f ∈ 𝓔, aeval x f = 0) →
        ∀ f : MvPolynomial Ψ ℤ, aeval Subtype.val f = 0 → aeval x f = 0 := by
  obtain ⟨𝓔, a, b⟩ := CoreArithmeticNs1418.Q.core_arithmetic_eq_lem_19558 Ψ σ (fun ψ => j ψ) (fun r => ⟨t r, m r⟩) (E 1 B) (hB.E 1)
    ((Fintype.card_coe Ψ).trans_le (c.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 B))) (ht.map' (f := j.toRatAlgHom) j.injective) fun ψ => by
      obtain ⟨P, p, q, r⟩ := rel hB MatrixLinearNs996 hN (h ψ ψ.2)
      refine ⟨P, p, q, Eq.trans ?_ ((matrix_linear_eq_lem_3166 j _ P).symm.trans (by rw [r, map_zero]))⟩
      exact congrArg (aeval · P) (funext fun o => by cases o <;> rfl)
  refine ⟨𝓔, fun f m => ⟨(a f m).1, (map_eq_zero j).1 ((matrix_linear_eq_lem_3166 j _ f).trans (a f m).2)⟩, fun F _ _ J x u f v =>
    (map_eq_zero J).1 ((matrix_linear_eq_lem_3166 J _ f).trans (b _ (fun g m => ?_) f ?_))⟩
  · rw [← matrix_linear_eq_lem_3166, u g m, map_zero]
  · rw [← matrix_linear_eq_lem_3166 j Subtype.val, v, map_zero]

end PureShimura.H.PolynomialRingsNs1790.PolynomialRingsNs1764
