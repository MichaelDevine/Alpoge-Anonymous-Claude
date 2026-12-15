import Mathlib
import Proofs.ArtinGalois.MRingMatrix336

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.M.ArtinGaloisFieldNs4

open Polynomial

noncomputable section

section Field

variable {ackermannBound K : Type} [Field ackermannBound] [Field K] [Algebra ackermannBound K]

theorem artin_galois_prop_lem_104 [CharZero ackermannBound] (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l : K) (hdl : mvpoly_poly_det_exists_lem_2 l ≠ 0) :
    Transcendental ackermannBound l := by
  intro halg
  have hint : IsIntegral ackermannBound l := halg.isIntegral
  have hsep : (minpoly ackermannBound l).Separable := (minpoly.irreducible hint).separable
  have h1 := mvpoly_poly_det_exists_lem_2.map_aeval (minpoly ackermannBound l) l
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
  exact hdl ((mul_eq_zero.mp h1.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval ackermannBound l)))

open IntermediateField.algebraAdjoinAdjoin in
theorem artin_galois_prop_lem_652 (s l : K)
    (hfin : Module.Finite (IntermediateField.adjoin ackermannBound {s}) K) (hl : Transcendental ackermannBound l)
    (r : K) : IsAlgebraic (Algebra.adjoin ackermannBound {l}) r := by
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin ackermannBound {s}) K := by
    have : Algebra.IsAlgebraic (IntermediateField.adjoin ackermannBound {s}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin ackermannBound {s}) (IntermediateField.adjoin ackermannBound {s}) K
  have h2 : Algebra.trdeg ackermannBound K ≤ 1 := by
    have := Algebra.IsAlgebraic.trdeg_le_cardinalMk ackermannBound ({s} : Set K)
    simpa using this
  have h3 : ¬ AlgebraicIndependent ackermannBound (fun o : Option Unit => o.elim r (fun _ => l)) := by
    intro hx
    have h4 := hx.cardinalMk_le_trdeg
    have h5 : Cardinal.mk (Option Unit) = 2 := by simp
    rw [h5] at h4
    have := h4.trans h2
    norm_num at this
  rw [AlgebraicIndependent.option_iff] at h3
  have h4 : AlgebraicIndependent ackermannBound (fun _ : Unit => l) := algebraicIndependent_unique_type_iff.mpr hl
  have h5 : ¬ Transcendental (Algebra.adjoin ackermannBound (Set.range fun _ : Unit => l)) r :=
    fun h => h3 ⟨h4, h⟩
  rw [Set.range_const] at h5
  exact not_not.mp h5


def ev (l r : K) (G : (ackermannBound[X])[X]) : K := G.eval₂ (aeval l : ackermannBound[X] →ₐ[ackermannBound] K).toRingHom r

def derivCoeffNatDegDef (G : (ackermannBound[X])[X]) : (ackermannBound[X])[X] :=
  ∑ i ∈ Finset.range (G.natDegree + 1), monomial i (derivative (G.coeff i))

omit [Field K] [Algebra ackermannBound K] in
theorem deriv_coeff_nat_deg_eq_lem_12 (G : (ackermannBound[X])[X]) (i : ℕ) : (derivCoeffNatDegDef G).coeff i = derivative (G.coeff i) := by
  simp only [derivCoeffNatDegDef, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

theorem matrix_linear_eq_lem_2896 (l r : K) (c : ackermannBound[X]) : ev l r (C c) = aeval l c := by simp [ev]

theorem ideal_eq_lem_354 (l r : K) : ev l r (X : (ackermannBound[X])[X]) = r := by simp [ev]

theorem matrix_linear_eq_lem_3936 (l r : K) (G H : (ackermannBound[X])[X]) : ev l r (G + H) = ev l r G + ev l r H := by
  simp [ev]

theorem matrix_linear_prop_lem_644 (l r : K) (G H : (ackermannBound[X])[X]) : ev l r (G * H) = ev l r G * ev l r H := by
  simp [ev, eval₂_mul]

theorem core_arithmetic_eq_lem_15990 (l r : K) (G H : (ackermannBound[X])[X]) : ev l r (G - H) = ev l r G - ev l r H := by
  simp [ev, eval₂_sub]

theorem artin_galois_eq_lem_9654 (l r : K) : ev l r ((X : (ackermannBound[X])[X]) ^ 2) = r ^ 2 := by simp [ev]

theorem mvpoly_poly_supp_mem_lem_108 (l r : K) (n : ℕ) (c : ackermannBound[X]) : ev l r (monomial n c) = aeval l c * r ^ n := by
  simp [ev]

theorem deriv_eq_lem_486 (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l r : K) (G : (ackermannBound[X])[X]) :
    mvpoly_poly_det_exists_lem_2 (ev l r G) = ev l r (derivCoeffNatDegDef G) * mvpoly_poly_det_exists_lem_2 l + ev l r (derivative G) * mvpoly_poly_det_exists_lem_2 r := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    have : derivCoeffNatDegDef (p + q) = derivCoeffNatDegDef p + derivCoeffNatDegDef q := by ext i; simp [deriv_coeff_nat_deg_eq_lem_12]
    rw [matrix_linear_eq_lem_3936, map_add, hp, hq, this, derivative_add, matrix_linear_eq_lem_3936, matrix_linear_eq_lem_3936]; ring
  | monomial n c =>
    have : derivCoeffNatDegDef (monomial n c) = monomial n (derivative c) := by
      ext i; simp only [deriv_coeff_nat_deg_eq_lem_12, coeff_monomial]; split_ifs <;> simp
    rw [this, derivative_monomial, mvpoly_poly_supp_mem_lem_108, mvpoly_poly_supp_mem_lem_108, mvpoly_poly_supp_mem_lem_108, Derivation.leibniz,
      Derivation.leibniz_pow, mvpoly_poly_det_exists_lem_2.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

def derivDef_14 (G : (ackermannBound[X])[X]) : (ackermannBound[X])[X] :=
  C (2 * X * (X - 1)) * derivCoeffNatDegDef G - (C (X ^ 2 - X) + X ^ 2) * derivative G

theorem artin_galois_eq_zero_lem_198 [CharZero ackermannBound] (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l r : K) (hdl : mvpoly_poly_det_exists_lem_2 l ≠ 0)
    (h_ne_zero_hyp_1614 : 2 * l * (l - 1) * mvpoly_poly_det_exists_lem_2 r + mvpoly_poly_det_exists_lem_2 l * (l ^ 2 - l + r ^ 2) = 0) (G : (ackermannBound[X])[X])
    (hG : ev l r G = 0) : ev l r (derivDef_14 G) = 0 := by
  have hE := deriv_eq_lem_486 mvpoly_poly_det_exists_lem_2 l r G
  rw [hG, map_zero] at hE
  have h1 : ev l r (derivDef_14 G) = 2 * l * (l - 1) * ev l r (derivCoeffNatDegDef G)
      - (l ^ 2 - l + r ^ 2) * ev l r (derivative G) := by
    rw [derivDef_14, core_arithmetic_eq_lem_15990, matrix_linear_prop_lem_644, matrix_linear_prop_lem_644, matrix_linear_eq_lem_3936, matrix_linear_eq_lem_2896, matrix_linear_eq_lem_2896, artin_galois_eq_lem_9654]
    simp only [map_mul, map_sub, map_pow, aeval_X, map_ofNat, map_one]
  have h2 : mvpoly_poly_det_exists_lem_2 l * ev l r (derivDef_14 G) = 0 := by
    rw [h1]; linear_combination (-(2 * l * (l - 1))) * hE - ev l r (derivative G) * h_ne_zero_hyp_1614
  exact (mul_eq_zero.mp h2).resolve_left hdl

theorem mvpoly_poly_tot_deg_ne_zero_lem_24 (l r : K) (hl : Transcendental ackermannBound l) (hr : IsAlgebraic (Algebra.adjoin ackermannBound {l}) r) :
    ∃ G : (ackermannBound[X])[X], G ≠ 0 ∧ ev l r G = 0 := by
  have hinj : Function.Injective (aeval l : ackermannBound[X] →ₐ[ackermannBound] K) := transcendental_iff_injective.mp hl
  let e := AlgEquiv.ofInjective (aeval l : ackermannBound[X] →ₐ[ackermannBound] K) hinj
  have heq : Algebra.adjoin ackermannBound {l} = (aeval l : ackermannBound[X] →ₐ[ackermannBound] K).range :=
    Algebra.adjoin_singleton_eq_range_aeval ackermannBound l
  let ψ : Algebra.adjoin ackermannBound {l} →+* ackermannBound[X] :=
    (e.symm.toRingHom).comp (Subalgebra.equivOfEq _ _ heq).toRingHom
  have key : ∀ c, aeval l (ψ c) = (c : K) := by
    intro c
    have h := congrArg Subtype.val (e.apply_symm_apply (Subalgebra.equivOfEq _ _ heq c))
    simp only [e, AlgEquiv.ofInjective_apply] at h
    simpa [ψ] using h
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have := congrArg (aeval l) hxy
    rw [key, key] at this
    exact Subtype.ext this
  obtain ⟨p, hp0, hp⟩ := hr
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff hψ).mpr hp0, ?_⟩
  rw [ev, eval₂_map]
  have : ((aeval l : ackermannBound[X] →ₐ[ackermannBound] K).toRingHom).comp ψ = algebraMap (Algebra.adjoin ackermannBound {l}) K := by
    ext c; simp [key]
  rw [this, ← aeval_def, hp]

end Field

section Poly

variable {ackermannBound : Type} [Field ackermannBound]

theorem matrix_linear_dvd_of_ideal_prime_lem (G : (ackermannBound[X])[X]) (hprim : ∀ c : ackermannBound[X], C c ∣ G → IsUnit c) (g : ackermannBound[X]) :
    g ≠ 0 → ∀ h : ackermannBound[X], C g ∣ C h * G → g ∣ h := by
  refine UniqueFactorizationMonoid.induction_on_prime g ?_ ?_ ?_
  · intro h0; exact absurd rfl h0
  · intro x hx _ h _; exact hx.dvd
  · intro a p ha hp ih _ h hd
    have h_dvd_hyp_36 : C p ∣ C h * G := dvd_trans ⟨C a, by rw [C_mul]⟩ hd
    have h_lt_hyp_808 : Prime (C p) := Polynomial.prime_C_iff.mpr hp
    rcases h_lt_hyp_808.dvd_or_dvd h_dvd_hyp_36 with h1 | h1
    · obtain ⟨h₁, rfl⟩ : p ∣ h := by simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h1 0
      have : C a ∣ C h₁ * G := by
        rw [C_mul, C_mul, mul_assoc] at hd
        exact (mul_dvd_mul_iff_left (by simpa using hp.ne_zero)).mp hd
      exact mul_dvd_mul_left p (ih ha h₁ this)
    · exact absurd (hprim p h1) hp.not_isUnit

theorem deriv_eq_lem_832 (e : ℕ) :
    derivative ((X + C (1 : ackermannBound)) ^ e) * (X + C 1) = C (e : ackermannBound) * (X + C 1) ^ e := by
  cases e with
  | zero => simp
  | succ e => rw [derivative_X_add_C_pow]; simp [pow_succ]; ring

theorem artin_galois_not_of_deriv_lem (A : ackermannBound[X]) (hA : A ≠ 0) (c₁ c₂ : ackermannBound)
    (h : (X + C 1) ^ 2 * derivative A = (C c₁ + C c₂ * X) * A) (hc : c₁ - c₂ ≠ 0) : False := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hA (-1)
  have hX : (X - C (-1) : ackermannBound[X]) = X + C 1 := by simp [sub_eq_add_neg]
  rw [hX] at hq hnd
  set e := rootMultiplicity (-1) A
  have polynomial_rings_eq_lem_774 : q.eval (-1) ≠ 0 := by
    intro h0; apply hnd
    have := (dvd_iff_isRoot (p := q) (a := -1)).mpr h0
    simpa [sub_eq_add_neg] using this
  have coeff_ne_zero_of_val_lem : ((X + C 1 : ackermannBound[X]) ^ e) ≠ 0 := pow_ne_zero _ (X_add_C_ne_zero 1)
  have key : (X + C 1) ^ e * ((X + C 1) * (C (e : ackermannBound) * q + (X + C 1) * derivative q)) =
      (X + C 1) ^ e * ((C c₁ + C c₂ * X) * q) := by
    have h2 : (X + C 1) ^ 2 * derivative A =
        (X + C 1) ^ e * ((X + C 1) * (C (e : ackermannBound) * q + (X + C 1) * derivative q)) := by
      rw [hq, derivative_mul]
      linear_combination (X + C 1) * q * deriv_eq_lem_832 (ackermannBound := ackermannBound) e
    rw [← h2, h, hq]; ring
  have linear_recurrence_eq_lem_500 := congrArg (eval (-1)) (mul_left_cancel₀ coeff_ne_zero_of_val_lem key)
  simp at linear_recurrence_eq_lem_500
  rcases linear_recurrence_eq_lem_500 with linear_recurrence_eq_lem_500 | linear_recurrence_eq_lem_500
  · exact hc (by linear_combination linear_recurrence_eq_lem_500)
  · exact polynomial_rings_eq_lem_774 linear_recurrence_eq_lem_500

end Poly

end

end AbelianHeightsNs446.M.ArtinGaloisFieldNs4
