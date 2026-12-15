import Proofs.CoreArithmetic.IntegralPointsNatDegLt
import Proofs.MatrixLinear.DCharpolyMatrixLinearEq

noncomputable section
namespace Arithmetic2.IntegralPoints
open Polynomial
open Arithmetic2.D hiding CoreArithmeticNs448 CoreArithmeticNs3798 linear_recurrence_eq_lem_486 PolynomialRingsNs1498 DerivPrimeStruct DerivPrimeStruct2 TensorLiouvilleNs20 PrimeStruct2 PrimeStruct8 PrimeStruct28 card_eq_of_disjoint_lem

theorem card_eq_of_disjoint_lem : TensorLiouvilleNs20 := by
  intro K _ _ p _ _ a N G b c Δ hA _
  classical
  obtain ⟨u, v, hR⟩ := hA.R
  have hprime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.complex_analytic_eq_zero_of_mvpoly_poly_lem_12
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hprime
  let mvpoly_poly_card_le_lem_30 := (AdjoinRoot.powerBasis' hA.monic).basis
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis mvpoly_poly_card_le_lem_30
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis mvpoly_poly_card_le_lem_30
  set x : AdjoinRoot G := AdjoinRoot.mk G (derivative G ^ p) with h_step_hyp_6264
  set y : AdjoinRoot G := AdjoinRoot.mk G (matrix_det_sum_eq_lem G ^ p) with h_step_hyp_12596
  set w : AdjoinRoot G := AdjoinRoot.mk G ((u * derivative G + v * matrix_det_sum_eq_lem G) ^ p) with h_step_hyp_24272
  set Φ := Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * matrix_det_sum_eq_lem G)) with h_step_hyp_9482
  have hw : w = AdjoinRoot.mk G (u ^ p) * x + AdjoinRoot.mk G (v ^ p) * y := by
    rw [h_step_hyp_24272, h_step_hyp_6264, h_step_hyp_12596, add_pow_char, mul_pow, mul_pow, map_add, map_mul, map_mul]
  have h_le_hyp_10234 : Δ ≠ 0 := by
    intro h
    have := hA.nat_deg_lt_lem_12
    rw [h, natDegree_zero] at this
    omega
  have h_step_hyp_7622 : Φ ≠ 0 := by
    intro h
    have := hR Δ dvd_rfl (by rw [h]; exact dvd_zero _)
    omega
  have hnx : Algebra.norm K[X] x = Δ ^ p := by rw [h_step_hyp_6264, map_pow, map_pow, ← hA.norm]
  have h_step_hyp_41738 : Algebra.norm K[X] w = Φ ^ p := by rw [h_step_hyp_24272, map_pow, map_pow]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at hnx
    exact pow_ne_zero _ h_le_hyp_10234 hnx.symm
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at h_step_hyp_41738
    exact pow_ne_zero _ h_step_hyp_7622 h_step_hyp_41738.symm
  obtain ⟨hfx, h_sum_hyp_358⟩ := ideal_finite_lem (K := K) mvpoly_poly_card_le_lem_30 hx0
  obtain ⟨hfw, h_mem_hyp_3452⟩ := ideal_finite_lem (K := K) mvpoly_poly_card_le_lem_30 hw0
  set J := Ideal.span {x, w} with h_log_height_sum_hyp_2
  have hxJ : Ideal.span {x} ≤ J := Ideal.span_mono (by simp)
  have h_ideal_hyp_148 : Ideal.span {w} ≤ J := Ideal.span_mono (by simp)
  have : Module.Finite K (AdjoinRoot G ⧸ J) := matrix_linear_finite_of_ideal_lem_2 hxJ
  have h_dvd_hyp_14 : (mvpoly_poly_prod_exists_lem_6 K (AdjoinRoot G ⧸ J)).charpoly ∣ Δ ^ p :=
    (matrix_linear_dvd_of_ideal_lem_2 hxJ).trans (hnx ▸ h_sum_hyp_358.dvd)
  have h_dvd_hyp_190 : (mvpoly_poly_prod_exists_lem_6 K (AdjoinRoot G ⧸ J)).charpoly ∣ Φ ^ p :=
    (matrix_linear_dvd_of_ideal_lem_2 h_ideal_hyp_148).trans (h_step_hyp_41738 ▸ h_mem_hyp_3452.dvd)
  set γ := gcd Δ Φ with h_step_hyp_14522
  have h_le_hyp_8336 : γ ≠ 0 := fun h => h_le_hyp_10234 ((gcd_eq_zero_iff Δ Φ).mp h).1
  have hcop : IsCoprime (Δ / γ) (Φ / γ) := isCoprime_div_gcd_div_gcd h_step_hyp_7622
  obtain ⟨α, β, hαβ⟩ := hcop.pow (m := p) (n := p)
  have h_step_hyp_5512 : Δ = γ * (Δ / γ) := (EuclideanDomain.mul_div_cancel' h_le_hyp_8336 (gcd_dvd_left Δ Φ)).symm
  have h_step_hyp_17968 : Φ = γ * (Φ / γ) := (EuclideanDomain.mul_div_cancel' h_le_hyp_8336 (gcd_dvd_right Δ Φ)).symm
  have h_eq_hyp_322 : γ ^ p = α * Δ ^ p + β * Φ ^ p := by
    set D := Δ / γ
    set F := Φ / γ
    rw [h_step_hyp_5512, h_step_hyp_17968]
    linear_combination (-(γ ^ p)) * hαβ
  have h_dvd_hyp_54 : (mvpoly_poly_prod_exists_lem_6 K (AdjoinRoot G ⧸ J)).charpoly ∣ γ ^ p :=
    h_eq_hyp_322 ▸ dvd_add (dvd_mul_of_dvd_right h_dvd_hyp_14 α) (dvd_mul_of_dvd_right h_dvd_hyp_190 β)
  have hM : Module.finrank K (AdjoinRoot G ⧸ J) ≤ p * γ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (mvpoly_poly_prod_exists_lem_6 K _), ← natDegree_pow]
    exact natDegree_le_of_dvd h_dvd_hyp_54 (pow_ne_zero _ h_le_hyp_8336)
  have h_nat_deg_lt_hyp_14 : γ.natDegree + N < Δ.natDegree := by
    exact hR γ (gcd_dvd_left Δ Φ) (gcd_dvd_right Δ Φ)
  have hQ : Module.finrank K (AdjoinRoot G ⧸ Ideal.span {x}) = p * Δ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (mvpoly_poly_prod_exists_lem_6 K _), ← natDegree_pow, ← hnx]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated h_sum_hyp_358)
  set L := LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x}) y) with h_log_abs_hyp_20
  let schemesCurvesDef_408 : AdjoinRoot G →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (LinearMap.range L).mkQ ∘ₗ (Ideal.Quotient.mkₐ K (Ideal.span {x})).toLinearMap
  have det_exists_lem_30 : J.restrictScalars K ≤ LinearMap.ker schemesCurvesDef_408 := by
    intro z hz
    obtain ⟨α', β', rfl⟩ := Ideal.mem_span_pair.mp hz
    rw [LinearMap.mem_ker]
    have hx : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    show Submodule.mkQ _ (Ideal.Quotient.mk (Ideal.span {x}) (α' * x + β' * w)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨Ideal.Quotient.mk _ (β' * AdjoinRoot.mk G (v ^ p)), ?_⟩
    rw [LinearMap.mulLeft_apply, hw]
    simp only [map_add, map_mul, hx]
    ring
  let φ : (AdjoinRoot G ⧸ J) →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (J.restrictScalars K).liftQ schemesCurvesDef_408 det_exists_lem_30 ∘ₗ (Submodule.Quotient.restrictScalarsEquiv K J).symm.toLinearMap
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have h_finrank_eq_hyp_14 := LinearMap.finrank_le_finrank_of_surjective hφ
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
  rw [hQ] at hsum
  have h1 : p * (γ.natDegree + (N + 1)) ≤ p * Δ.natDegree := Nat.mul_le_mul_left p (by omega)
  rw [mul_add] at h1
  show p * (N + 1) ≤ Module.finrank K (LinearMap.range L)
  omega

end Arithmetic2.IntegralPoints
