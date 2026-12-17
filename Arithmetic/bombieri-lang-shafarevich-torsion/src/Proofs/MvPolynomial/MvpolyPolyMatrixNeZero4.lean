import Mathlib
import Proofs.Convex.ConvexMvpolyPoly5
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace aux_sym_9078.aux_sym_5475

open Polynomial

section numberFieldPlaceFinrankDef_59

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

private lemma aux_lem_5597 (p : K[X]) :
    ∃ b : A, b ≠ 0 ∧ ∃ q : A[X], q.map (algebraMap A K) = C (algebraMap A K b) * p := by
  obtain ⟨b, hb, hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) p
  refine ⟨b, nonZeroDivisors.ne_zero hb, IsLocalization.integerNormalization (nonZeroDivisors A) p, ?_⟩
  rw [hq, ← smul_eq_C_mul, algebraMap_smul]

omit [IsDomain A] in
private lemma poly_alg_hom_injective_lem :
    Function.Injective (Polynomial.map (algebraMap A K)) :=
  Polynomial.map_injective _ (IsFractionRing.injective A K)

private lemma ne_zero_of_poly_alg_hom_lem {P Q : A[X]}
    (h : P.map (algebraMap A K) ∣ Q.map (algebraMap A K)) : ∃ e : A, e ≠ 0 ∧ P ∣ C e * Q := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨e, he, s₀, hs₀⟩ := aux_lem_5597 (A := A) s
  refine ⟨e, he, s₀, poly_alg_hom_injective_lem (K := K) ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_mul, hs, hs₀, map_C]
  ring

variable [CharZero K]

private lemma poly_lt_lem_3 {p : K[X]} (hp : p ≠ 0) :
    ∃ r : K[X], r.Separable ∧ ∃ n, 0 < n ∧ p ∣ r ^ n := by
  classical
  obtain ⟨n, hn⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hp
  exact ⟨UniqueFactorizationMonoid.radical p,
    PerfectField.separable_iff_squarefree.mpr UniqueFactorizationMonoid.squarefree_radical, n + 1,
    n.succ_pos, hn.trans (pow_dvd_pow _ n.le_succ)⟩

variable (K) in
include K in
private lemma poly_ne_zero_lem_19 {P : A[X]} (hP : P ≠ 0) :
    ∃ (Q : A[X]) (c : A) (n : ℕ) (u v : A[X]),
      c ≠ 0 ∧ 0 < n ∧ P ∣ Q ^ n ∧ u * Q + v * derivative Q = C c := by
  set f := algebraMap A K
  have hPK : P.map f ≠ 0 := fun h0 =>
    hP (poly_alg_hom_injective_lem (K := K) (by rw [h0, Polynomial.map_zero]))
  obtain ⟨r, hr, n, hn, hdvd⟩ := poly_lt_lem_3 hPK
  obtain ⟨b, hb, r₀, hr₀⟩ := aux_lem_5597 (A := A) r
  have hinj := IsFractionRing.injective A K
  have hfb : f b ≠ 0 := (map_ne_zero_iff f hinj).mpr hb
  have h_step_14117 : P.map f ∣ (r₀ ^ n).map f := by
    rw [Polynomial.map_pow, hr₀, mul_pow]
    exact dvd_mul_of_dvd_right hdvd _
  obtain ⟨e, he, hPe⟩ := ne_zero_of_poly_alg_hom_lem h_step_14117
  have hfe : f e ≠ 0 := (map_ne_zero_iff f hinj).mpr he
  have hQ : (C e * r₀).map f = C (f e * f b) * r := by
    rw [Polynomial.map_mul, hr₀, map_C, C_mul]
    ring
  have hsep : ((C e * r₀).map f).Separable := by
    rw [hQ]
    exact Separable.unit_mul (isUnit_C.mpr (mul_ne_zero hfe hfb).isUnit) hr
  have h_step_22423 : P ∣ (C e * r₀) ^ n := by
    refine hPe.trans ?_
    rw [mul_pow]
    exact mul_dvd_mul_right (dvd_pow_self _ hn.ne') _
  generalize C e * r₀ = Q at hsep h_step_22423
  obtain ⟨a, a', hK⟩ := hsep
  obtain ⟨c₁, hc₁, a₀, ha₀⟩ := aux_lem_5597 (A := A) a
  obtain ⟨c₂, hc₂, h_step_29319, ha₀'⟩ := aux_lem_5597 (A := A) a'
  refine ⟨Q, c₁ * c₂, n, C c₂ * a₀, C c₁ * h_step_29319, mul_ne_zero hc₁ hc₂, hn, h_step_22423,
    poly_alg_hom_injective_lem (K := K) ?_⟩
  have h1 : (C c₂ * a₀ * Q + C c₁ * h_step_29319 * derivative Q).map f =
      C (f c₁ * f c₂) * (a * Q.map f + a' * derivative (Q.map f)) := by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, ← Polynomial.derivative_map, ha₀, ha₀', map_C, map_C, C_mul]
    ring
  rw [h1, hK, mul_one, map_C, map_mul f c₁ c₂]

end numberFieldPlaceFinrankDef_59

theorem aux_lem_14438 : mvpolyPolyComplexDef_3 := by
  classical
  intro d ι _ P hP
  choose Q c n u v hc hn hdvd huv using fun j =>
    poly_ne_zero_lem_19 (FractionRing (MvPolynomial d ℂ)) (hP j)
  have hQ : ∀ j, Q j ≠ 0 := fun j h0 => by
    have h := huv j
    rw [h0, derivative_zero, mul_zero, mul_zero, add_zero] at h
    exact hc j (C_eq_zero.mp h.symm)
  have aux_sym_8036 : ∏ j, c j * (Q j).leadingCoeff ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (hc j) (leadingCoeff_ne_zero.mpr (hQ j))
  have h_step_37899 : ∀ j, c j * (Q j).leadingCoeff ∣ ∏ j, c j * (Q j).leadingCoeff :=
    fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  refine ⟨⟨Q, _, aux_sym_8036, fun j => (dvd_mul_left _ _).trans (h_step_37899 j), fun j => ?_⟩,
    fun j => ⟨n j, hn j, hdvd j⟩⟩
  obtain ⟨t, ht⟩ := (dvd_mul_right (c j) _).trans (h_step_37899 j)
  exact ⟨C t * u j, C t * v j, by rw [ht, C_mul, ← huv j]; ring⟩

end aux_sym_9078.aux_sym_5475
