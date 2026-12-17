import Proofs.Polynomial.PolyPrimeLt
import Proofs.Polynomial.PolyMatrixFinrankEq

noncomputable section
namespace aux_sym_5167.AuxNs4750
open Polynomial
open aux_sym_5167.D hiding AuxNs838 aux_sym_10453 aux_sym_5336 aux_sym_6867 polyPrimeDef_8 polyPrimeDef_11 AuxNs506 polyPrimeDef polyPrimeEvalDef_2 polyPrimeDef_2 aux_lem_31553

theorem aux_lem_31553 : AuxNs506 := by
  intro K _ _ p _ _ a N G b c Δ hA _
  classical
  obtain ⟨u, v, hR⟩ := hA.R
  have hprime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.aux_sym_4779
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hprime
  let aux_sym_5053 := (AdjoinRoot.powerBasis' hA.monic).basis
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis aux_sym_5053
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis aux_sym_5053
  set x : AdjoinRoot G := AdjoinRoot.mk G (derivative G ^ p) with h_step_5469
  set y : AdjoinRoot G := AdjoinRoot.mk G (aux_decl_179 G ^ p) with h_step_11123
  set w : AdjoinRoot G := AdjoinRoot.mk G ((u * derivative G + v * aux_decl_179 G) ^ p) with h_step_21501
  set Φ := Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * aux_decl_179 G)) with h_step_8332
  have hw : w = AdjoinRoot.mk G (u ^ p) * x + AdjoinRoot.mk G (v ^ p) * y := by
    rw [h_step_21501, h_step_5469, h_step_11123, add_pow_char, mul_pow, mul_pow, map_add, map_mul, map_mul]
  have h_step_36501 : Δ ≠ 0 := by
    intro h
    have := hA.poly_lt_lem_8
    rw [h, natDegree_zero] at this
    omega
  have h_step_6692 : Φ ≠ 0 := by
    intro h
    have := hR Δ dvd_rfl (by rw [h]; exact dvd_zero _)
    omega
  have hnx : Algebra.norm K[X] x = Δ ^ p := by rw [h_step_5469, map_pow, map_pow, ← hA.norm]
  have h_step_36821 : Algebra.norm K[X] w = Φ ^ p := by rw [h_step_21501, map_pow, map_pow]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at hnx
    exact pow_ne_zero _ h_step_36501 hnx.symm
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at h_step_36821
    exact pow_ne_zero _ h_step_6692 h_step_36821.symm
  obtain ⟨hfx, h_step_54562⟩ := poly_ideal_exists_lem (K := K) aux_sym_5053 hx0
  obtain ⟨hfw, h_step_44775⟩ := poly_ideal_exists_lem (K := K) aux_sym_5053 hw0
  set J := Ideal.span {x, w} with h_step_5234
  have hxJ : Ideal.span {x} ≤ J := Ideal.span_mono (by simp)
  have h_step_54908 : Ideal.span {w} ≤ J := Ideal.span_mono (by simp)
  have : Module.Finite K (AdjoinRoot G ⧸ J) := of_ideal_lem_61 hxJ
  have h_step_4399 : (aux_sym_7516 K (AdjoinRoot G ⧸ J)).charpoly ∣ Δ ^ p :=
    (of_poly_ideal_lem_4 hxJ).trans (hnx ▸ h_step_54562.dvd)
  have h_step_41552 : (aux_sym_7516 K (AdjoinRoot G ⧸ J)).charpoly ∣ Φ ^ p :=
    (of_poly_ideal_lem_4 h_step_54908).trans (h_step_36821 ▸ h_step_44775.dvd)
  set γ := gcd Δ Φ with h_step_12806
  have h_step_29846 : γ ≠ 0 := fun h => h_step_36501 ((gcd_eq_zero_iff Δ Φ).mp h).1
  have hcop : IsCoprime (Δ / γ) (Φ / γ) := isCoprime_div_gcd_div_gcd h_step_6692
  obtain ⟨α, β, hαβ⟩ := hcop.pow (m := p) (n := p)
  have h_step_4843 : Δ = γ * (Δ / γ) := (EuclideanDomain.mul_div_cancel' h_step_29846 (gcd_dvd_left Δ Φ)).symm
  have h_step_15869 : Φ = γ * (Φ / γ) := (EuclideanDomain.mul_div_cancel' h_step_29846 (gcd_dvd_right Δ Φ)).symm
  have h_step_2030 : γ ^ p = α * Δ ^ p + β * Φ ^ p := by
    set D := Δ / γ
    set F := Φ / γ
    rw [h_step_4843, h_step_15869]
    linear_combination (-(γ ^ p)) * hαβ
  have h_step_12752 : (aux_sym_7516 K (AdjoinRoot G ⧸ J)).charpoly ∣ γ ^ p :=
    h_step_2030 ▸ dvd_add (dvd_mul_of_dvd_right h_step_4399 α) (dvd_mul_of_dvd_right h_step_41552 β)
  have hM : Module.finrank K (AdjoinRoot G ⧸ J) ≤ p * γ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (aux_sym_7516 K _), ← natDegree_pow]
    exact natDegree_le_of_dvd h_step_12752 (pow_ne_zero _ h_step_29846)
  have h_step_24574 : γ.natDegree + N < Δ.natDegree := by
    exact hR γ (gcd_dvd_left Δ Φ) (gcd_dvd_right Δ Φ)
  have hQ : Module.finrank K (AdjoinRoot G ⧸ Ideal.span {x}) = p * Δ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (aux_sym_7516 K _), ← natDegree_pow, ← hnx]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated h_step_54562)
  set L := LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x}) y) with h_step_47527
  let aux_sym_5027 : AdjoinRoot G →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (LinearMap.range L).mkQ ∘ₗ (Ideal.Quotient.mkₐ K (Ideal.span {x})).toLinearMap
  have aux_sym_5181 : J.restrictScalars K ≤ LinearMap.ker aux_sym_5027 := by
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
    (J.restrictScalars K).liftQ aux_sym_5027 aux_sym_5181 ∘ₗ (Submodule.Quotient.restrictScalarsEquiv K J).symm.toLinearMap
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have h_step_18561 := LinearMap.finrank_le_finrank_of_surjective hφ
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
  rw [hQ] at hsum
  have h1 : p * (γ.natDegree + (N + 1)) ≤ p * Δ.natDegree := Nat.mul_le_mul_left p (by omega)
  rw [mul_add] at h1
  show p * (N + 1) ≤ Module.finrank K (LinearMap.range L)
  omega

end aux_sym_5167.AuxNs4750
