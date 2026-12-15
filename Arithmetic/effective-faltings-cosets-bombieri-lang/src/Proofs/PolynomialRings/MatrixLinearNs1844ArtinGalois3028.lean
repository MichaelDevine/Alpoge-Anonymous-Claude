module
public import Proofs.PolynomialRings.MatrixLinearNs1844PolynomialRingsPoly

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1844
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := hx
  exact ⟨H, h_ne_zero_hyp_280, ArtinGaloisNs1558.witt_subspace_prop_of_mvpoly_poly_lem_190 h h_step_hyp_60686, h_step_hyp_45232⟩

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using ArtinGaloisNs1558.mvpoly_poly_tot_deg_le_lem_60 (σ := σ) (g := g) 1 (by simpa using Nat.one_le_two_pow)

private theorem inj_prop_lem_200 {ν K : Type} [Field K] [CharZero K] {v : ν → K} (core_arithmetic_eq_lem_15176 : AlgebraicIndependent ℚ v) :
    Function.Injective (aeval v : MvPolynomial ν ℤ →ₐ[ℤ] K) := by
  intro p q hpq
  refine map_injective (algebraMap ℤ ℚ) (fun a b h => by simpa using h)
    (algebraicIndependent_iff_injective_aeval.1 core_arithmetic_eq_lem_15176 ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  exact hpq

theorem polynomial_rings_prop_lem_1180 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) {K τ ν : Type} [Field K] [CharZero K] [Finite τ]
    (y : τ → K) (hy : AlgebraicIndependent ℚ y) (v : ν → K) (core_arithmetic_eq_lem_15176 : AlgebraicIndependent ℚ v) {g m : ℕ}
    (hgm : g ≤ m) (hvs : ∀ t, AlgOfSize m y (v t)) (x : K)
    (hx : AlgOfSize g v x) : AlgOfSize (G^[4] m) y x := by
  classical
  have := Fintype.ofFinite τ
  have h_step_hyp_56674 : PolynomialRingsNs10.WittSubspaceNs60 G := hT.1.2.1
  let E : ArtinGaloisNs758 := { K := K, τ := τ, y := y, indep := hy }
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := hx
  let φ : MvPolynomial ν ℤ →+* K := ((aeval v : MvPolynomial ν ℤ →ₐ[ℤ] K) : MvPolynomial ν ℤ →+* K)
  let Q := optionEquivLeft ℤ ν H
  have hQb : PolynomialRingsNs1488 g Q := ArtinGaloisNs1558.combinatorics_graph_prop_of_mvpoly_poly_lem_118 h_step_hyp_60686
  let R : Polynomial K := Q.map φ
  have h_step_hyp_14068 : R ≠ 0 := by
    intro h
    refine h_ne_zero_hyp_280 ((optionEquivLeft ℤ ν).injective ?_)
    rw [map_zero]
    exact Polynomial.map_injective φ (inj_prop_lem_200 core_arithmetic_eq_lem_15176) (h.trans (Polynomial.map_zero φ).symm)
  have IsPolyCoeffNatDegLePred6 : R.natDegree ≤ G m := Polynomial.natDegree_map_le.trans (hQb.1.trans (hgm.trans (hG.core_arithmetic_le_lem_36 m).le))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : R.eval x = 0 := by
    rw [Polynomial.eval_map, ArtinGaloisNs1558.polynomial_rings_eq_of_mvpoly_poly_lem_666]
    exact h_step_hyp_45232
  have h_step_hyp_40776 : ∀ i, AlgOfSize (G m) E.y (R.coeff i) := by
    intro i
    rw [Polynomial.coeff_map]
    refine (h_step_hyp_56674 E m ν).1 v (φ (Q.coeff i)) hvs
      ⟨Q.coeff i, 1, ArtinGaloisNs1558.witt_subspace_prop_of_mvpoly_poly_lem_190 hgm (hQb.2 i), mvpoly_poly_eq_lem_34 m, ?_, ?_⟩
    · simp
    · simp [φ]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := polynomial_rings_prop_of_poly_coeff_lem_8 hT E (G m) R x h_step_hyp_14068 IsPolyCoeffNatDegLePred6 h_step_hyp_40776 matrix_linear_eq_of_mvpoly_poly_lem_12
  refine artin_galois_prop_lem_3028 ?_ witt_subspace_prop_of_mvpoly_poly_lem_138
  have h1 : 2 * G m + 2 ≤ G^[2] m := by
    have h := hG.core_arithmetic_le_lem_5132 (i := 1) (b := m) (x := G^[1] m + 2) (y := 2) le_rfl (by omega)
    rw [Function.iterate_one] at h
    nlinarith
  exact (hG.abelian_heights_le_lem_2 h1).trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)

end Corollaries.LogCotangent.MatrixLinearNs1844
