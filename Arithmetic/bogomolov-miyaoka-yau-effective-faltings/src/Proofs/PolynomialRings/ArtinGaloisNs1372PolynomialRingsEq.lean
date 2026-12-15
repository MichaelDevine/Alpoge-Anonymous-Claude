module
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs1372
open MvPolynomial PolynomialRingsNs1216

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem polynomial_rings_prop_of_mvpoly_poly_lem_448 (S : MatrixLinearNs708) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.CoreArithmeticNs62 K}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h_step_hyp_44974 : P.ConvexMeasureNs74 ξ) (h_step_hyp_59752 : ξ o = 1) {s : S.G.CoreArithmeticNs62 S.E}
    (τ : K →ₐ[S.E] K) (hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s)
    {a b : MvPolynomial (Fin (S.r + 1)) S.E} (hab : τ (aeval ξ a / aeval ξ b) = aeval ξ a / aeval ξ b)
    {p : S.G.CoreArithmeticNs62 S.E} {x y : Fin (S.r + 1) → S.E} (hp : p.ConvexMeasureNs74 x)
    (hrel : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → eval x q = 0) (hy : (p + s).ConvexMeasureNs74 y)
    (hyo : y o = 1) (hbx : eval x b ≠ 0) (hby : eval y b ≠ 0) :
    eval x a / eval x b = eval y a / eval y b := by
  classical
  have h_eq_hyp_9744 : aeval ξ b ≠ 0 := fun h => hbx (hrel b h)
  have hxo : x o = 1 := by
    have h := hrel (X o - 1) (by simp [h_step_hyp_59752])
    simpa [sub_eq_zero] using h
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨φ, hφ⟩ := MatrixLinearNs2620.mvpoly_poly_eq_lem_324 (E := S.E) ξ x fun q hq => hrel q hq
  obtain ⟨J, matrix_eq_zero_lem_168, hc⟩ := S.convex_measure_eq_of_measurable_lem_46 A.val Subtype.val_injective φ
  let h_mem_hyp_3112 : Fin (S.r + 1) → A := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have h_eq_hyp_5538 : (fun l => φ (h_mem_hyp_3112 l)) = x := funext hφ
  have hPp : (P, p) ∈ J := (matrix_eq_zero_lem_168 P p).2 ⟨h_mem_hyp_3112, h_step_hyp_44974, by rw [h_eq_hyp_5538]; exact hp⟩
  have hconst : S.const S.E s = s :=
    (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 s)).ext (by simpa using CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 s)
  have hs : (P + S.const K s, p + s) ∈ J := by
    have h := J.add_mem hPp (hc s)
    rwa [Prod.mk_add_mk, hconst] at h
  obtain ⟨z, matrix_linear_eq_lem_13028, hz2⟩ := (matrix_eq_zero_lem_168 _ _).1 hs
  have h_eq_hyp_5860 : (P + S.const K s).ConvexMeasureNs74 fun l => τ (ξ l) := by
    rw [← hτ]; exact S.G.polynomial_rings_eq_lem_3870 S.homogeneous (τ.restrictScalars S.k) h_step_hyp_44974
  obtain ⟨u, hu, hzu⟩ := h_eq_hyp_5860.artin_galois_ne_zero_lem_280 matrix_linear_eq_lem_13028
  obtain ⟨v, core_arithmetic_eq_lem_15176, witt_subspace_prop_lem_538⟩ := hy.artin_galois_ne_zero_lem_280 hz2
  have h_step_hyp_2296 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval (fun l => τ (ξ l)) q = τ (aeval ξ q) :=
    fun q => (comp_aeval_apply ξ τ q).symm
  have h_eq_hyp_8288 : aeval (fun l => τ (ξ l)) b ≠ 0 := by
    rw [h_step_hyp_2296]; exact (map_ne_zero τ).2 h_eq_hyp_9744
  have hK : aeval ξ a * aeval (fun l => τ (ξ l)) b = aeval (fun l => τ (ξ l)) a * aeval ξ b := by
    rw [map_div₀, ← h_step_hyp_2296, ← h_step_hyp_2296, div_eq_div_iff h_eq_hyp_8288 h_eq_hyp_9744] at hab
    rw [hab]
  obtain ⟨a', h_step_hyp_1544, ha'⟩ := mvpoly_poly_eq_lem_2184 a o (max a.totalDegree b.totalDegree) (le_max_left _ _)
  obtain ⟨b', h_step_hyp_8600, hb'⟩ := mvpoly_poly_eq_lem_2184 b o (max a.totalDegree b.totalDegree) (le_max_right _ _)
  have h_ne_hyp_172 : τ (ξ o) = 1 := by rw [h_step_hyp_59752, map_one]
  have hA : aeval h_mem_hyp_3112 a' * aeval z b' - aeval z a' * aeval h_mem_hyp_3112 b' = 0 := by
    apply Subtype.val_injective
    have e1 : ∀ w : Fin (S.r + 1) → A, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
        ((aeval w q : A) : K) = aeval (fun l => A.val (w l)) q := fun w q => comp_aeval_apply w A.val q
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, ZeroMemClass.coe_zero, e1]
    have h_mem_hyp_3902 : (fun l => A.val (h_mem_hyp_3112 l)) = ξ := rfl
    rw [h_mem_hyp_3902, hzu, polynomial_rings_eq_of_mvpoly_poly_lem_662 h_step_hyp_8600, polynomial_rings_eq_of_mvpoly_poly_lem_662 h_step_hyp_1544,
      ha' K ξ h_step_hyp_59752, hb' K ξ h_step_hyp_59752, ha' K _ h_ne_hyp_172, hb' K _ h_ne_hyp_172]
    linear_combination u ^ max a.totalDegree b.totalDegree * hK
  have hE := congrArg φ hA
  have e2 : ∀ w : Fin (S.r + 1) → A, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
      φ (aeval w q) = aeval (fun l => φ (w l)) q := fun w q => comp_aeval_apply w φ q
  rw [map_sub, map_mul, map_mul, map_zero, e2, e2, e2, e2, h_eq_hyp_5538, witt_subspace_prop_lem_538, polynomial_rings_eq_of_mvpoly_poly_lem_662 h_step_hyp_8600,
    polynomial_rings_eq_of_mvpoly_poly_lem_662 h_step_hyp_1544, ha' S.E x hxo, hb' S.E x hxo, ha' S.E y hyo, hb' S.E y hyo] at hE
  have h_card_hyp_180 : v ^ max a.totalDegree b.totalDegree ≠ 0 := pow_ne_zero _ core_arithmetic_eq_lem_15176
  rw [div_eq_div_iff hbx hby]
  apply mul_left_cancel₀ h_card_hyp_180
  change v ^ _ * (aeval x a * aeval y b) = v ^ _ * (aeval y a * aeval x b)
  linear_combination hE

end Corollaries.LogCotangent.ArtinGaloisNs1372
