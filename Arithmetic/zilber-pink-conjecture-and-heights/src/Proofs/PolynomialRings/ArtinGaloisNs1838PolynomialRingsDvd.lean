import Proofs.PolynomialRings.ArtinGaloisNs1838PolynomialRingsMem
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.PolynomialRings.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A PolynomialRingsNs280
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem SchemesCurvesNs6)
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {M L L' : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} {κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
  {y : IsPolynomialRingsEqPred490 D.n ℝ} {γ : matrixLinearDef_768 D.n}
theorem polynomial_rings_dvd_lem_46 (tensor_liouville_eq_lem : SumStruct6) : IsSumExistsPred98 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( core_arithmetic_eq_of_prime_lem_110 fun D 𝒞 p _ e _ h3 M c a m A _ j pa κ k => by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨fun b _ x x' g i f i' f' P o o' r r' => sub_eq_zero.1 (witt_subspace_eq_zero_lem_8 pa fun n => ?_), ?_⟩
  · have := P n (X (.inl (f r)) * X (.inr (.inl (f' r'))) - X (.inl (f r')) * X (.inr (.inl (f' r)))) fun α y ξ val_fld_48 Γ _ t => by
      obtain ⟨γ, g, rfl⟩ := norm_le_lem_1102 h3 l k t
      obtain ⟨-, -, E, E', u, u', -⟩ := t
      simp [val, polynomial_rings_eq_lem_7116 g o o' u (core_arithmetic_eq_lem_4192 γ y ▸ u') r r']
    simpa [val] using this
  obtain ⟨n, u, u', h, s⟩ := separable_mem_lem_6 tensor_liouville_eq_lem h3 c m
  refine ⟨n, u, u', h, fun x x' g P v _ => ?_⟩
  have key : ∀ G, (∀ ξ, IsNormLePred52 (3 * M) κ 1 → val e a a e.ι ξ ξ 1 G = 0) → val e a a j x x' g G = 0 := fun G w => witt_subspace_eq_zero_lem_8 pa fun i => by
    have q : ∀ (B : Type) [CommRing B] (j : e.W →+* B) x x' g, val e a a j x x' g
        ((∑ l, X (.inl (u l)) * X (.inr (.inl (u' l)))) ^ i * G) = (∑ l, x (u l) * x' (u' l)) ^ i * val e a a j x x' g G :=
      fun B _ j x x' g => by simp [val, MvPolynomial.eval₂_sum]
    refine (v.pow i).dvd_mul_left.1 (q A j x x' g ▸ P i _ fun α y ξ val_fld_48 Γ _ t => ?_)
    obtain ⟨γ, g, rfl⟩ := norm_le_lem_1102 h3 l k t
    obtain ⟨-, t, E, E', o, o', z⟩ := t
    rw [q]
    obtain d | ⟨g', rfl, d⟩ := s γ g ξ val_fld_48 y E E' o (core_arithmetic_eq_lem_4192 γ y ▸ o')
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    obtain rfl : Γ = 1 := Matrix.map_injective e.w.V.subtype_injective (matrix_linear_mem_lem_1272 o (by
      beta_reduce
      rw [← z, d, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, mul_zero, pow_zero, one_smul]))
    rw [w ξ (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 t) (matrix_eq_of_prime_lem_30 g' combinatorics_graph_prop_lem_2)), mul_zero]
    exact dvd_zero _
  refine ⟨RingHom.ext fun r => sub_eq_zero.1 ?_, Matrix.ext fun i i' => sub_eq_zero.1 ?_, by_contra fun z => ?_⟩
  · have := key (X (.inl r) - X (.inr (.inl r))) fun _ _ => by simp [val]
    rwa [val, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at this
  · have := key (X (.inr (.inr (i, i'))) - if i = i' then 1 else 0) fun _ _ => by by_cases z : i = i' <;> simp [val, one_apply, z]
    by_cases z : i = i' <;> simpa [val, one_apply, z] using this
  · simpa [val] using key 1 fun _ w => (z w).elim)
end PureShimura.ArtinGaloisNs1838
