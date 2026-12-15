module
public import Proofs.PolynomialRings.CurveReductionPolynomialRingsLePart2

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {σ : WittSubspaceNs8} {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {G : σ.Γ → R[X][Y]}
  {N : σ.CoreArithmeticStepNs2 → R[X][Y]} {c : σ.Γ} {X₀ Y₀ u v : S}

namespace WittSubspaceNs8

private theorem core_arithmetic_eq_zero_lem_826 {A B : R[X][Y]} (h0 : aevalAeval X₀ Y₀ A = 0) (h : A ∣ B) :
    aevalAeval X₀ Y₀ B = 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [map_mul, h0, zero_mul]

private theorem core_arithmetic_eq_lem_11968 {A B B' : R[X][Y]} (h0 : aevalAeval X₀ Y₀ A = 0) (h : A ∣ B - B') :
    aevalAeval X₀ Y₀ B = aevalAeval X₀ Y₀ B' :=
  sub_eq_zero.mp (by rw [← map_sub]; exact core_arithmetic_eq_zero_lem_826 h0 h)

theorem core_arithmetic_eq_lem_14840 (hu : u * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 1)))
    (core_arithmetic_eq_lem_15176 : v * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 2))) {d : ℕ} {q : R[X][Y]}
    (hq : ArtinGaloisNs2758 d q) :
    aevalAeval X₀ Y₀ (σ.coreArithmeticDef_1896 N c d q) = aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ d * aevalAeval u v q := by
  rw [coreArithmeticDef_1896, core_arithmetic_eq_lem_7376, ← hu, ← core_arithmetic_eq_lem_15176, hq.core_arithmetic_eq_lem_3334]

theorem core_arithmetic_eq_lem_21092 (h0 : aevalAeval X₀ Y₀ (G σ.polynomial_rings_eq_lem_6236) = 0)
    (hu : u * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 1)))
    (core_arithmetic_eq_lem_15176 : v * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 2)))
    (hd : IsUnit (aevalAeval X₀ Y₀ (N (σ.s c 0)))) (hp : IsUnit (aevalAeval X₀ Y₀ (σ.derivDef_90 G N c))) :
    ∃ κ : S, κ * (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.coreArithmeticDef_362 + 2) *
          aevalAeval X₀ Y₀ (σ.derivDef_90 G N c) ^ σ.coreArithmeticDef_362) =
        aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ σ.coreArithmeticDef_362 ^ 2 * (aevalAeval X₀ Y₀ (σ.coreArithmeticDef_2314 G N c) *
          aevalAeval X₀ Y₀ (derivative (G σ.polynomial_rings_eq_lem_6236)) ^ (σ.coreArithmeticDef_362 - 1)) ∧
      ∀ (k : ℕ) (q q' : R[X][Y]), ArtinGaloisNs2758 (k * σ.coreArithmeticDef_362 ^ 2) q' → σ.PolynomialRingsNs66 G N c k q q' →
        aevalAeval X₀ Y₀ q = aevalAeval u v q' * κ ^ k := by
  have hD : IsUnit (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.coreArithmeticDef_362 + 2) *
      aevalAeval X₀ Y₀ (σ.derivDef_90 G N c) ^ σ.coreArithmeticDef_362) := (hd.pow _).mul (hp.pow _)
  refine ⟨aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ σ.coreArithmeticDef_362 ^ 2 * (aevalAeval X₀ Y₀ (σ.coreArithmeticDef_2314 G N c) *
      aevalAeval X₀ Y₀ (derivative (G σ.polynomial_rings_eq_lem_6236)) ^ (σ.coreArithmeticDef_362 - 1)) * Ring.inverse
      (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.coreArithmeticDef_362 + 2) * aevalAeval X₀ Y₀ (σ.derivDef_90 G N c) ^ σ.coreArithmeticDef_362),
    by rw [mul_assoc, Ring.inverse_mul_cancel _ hD, mul_one], fun k q q' hq' hT => ?_⟩
  have h := core_arithmetic_eq_lem_11968 h0 hT
  simp only [map_mul, map_pow] at h
  rw [core_arithmetic_eq_lem_14840 hu core_arithmetic_eq_lem_15176 hq'] at h
  refine (hD.pow k).mul_right_cancel ?_
  rw [h, mul_assoc (aevalAeval u v q'), ← mul_pow, mul_assoc _ (Ring.inverse _), Ring.inverse_mul_cancel _ hD,
    mul_one]
  ring

theorem Core.deriv_eq_zero_lem_76 {x : σ.AbsVariant6 → R} (h : Core x) (h0 : aevalAeval X₀ Y₀ (mvpolyPolyDef_326 x) = 0)
    (hu : u * aevalAeval X₀ Y₀ (coreArithmeticDef_2572 x (σ.s c 0)) = aevalAeval X₀ Y₀ (coreArithmeticDef_2572 x (σ.s c 1)))
    (core_arithmetic_eq_lem_15176 : v * aevalAeval X₀ Y₀ (coreArithmeticDef_2572 x (σ.s c 0)) = aevalAeval X₀ Y₀ (coreArithmeticDef_2572 x (σ.s c 2)))
    (hd : IsUnit (aevalAeval X₀ Y₀ (coreArithmeticDef_2572 x (σ.s c 0))))
    (hp : IsUnit (aevalAeval X₀ Y₀ (σ.derivDef_90 (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c))) :
    aevalAeval u v (mvpolyPolyDef_636 x c) = 0 ∧ IsUnit (aevalAeval u v (derivative (mvpolyPolyDef_636 x c))) ∧
      aevalAeval u v (coreArithmeticDef_472 x c (σ.s c 0)) * aevalAeval u v (coreArithmeticDef_290 x c) =
        aevalAeval u v (derivative (mvpolyPolyDef_636 x c)) ^ (4 * σ.coreArithmeticDef_362 + 1) ∧
      ∃ κ : S, IsUnit κ ∧ ∀ s, aevalAeval X₀ Y₀ (coreArithmeticDef_2572 x s) = aevalAeval u v (coreArithmeticDef_472 x c s) * κ ^ σ.wt s := by
  have hq := (polynomial_rings_eq_lem_4630 x c).mvpoly_poly_deriv_mem_lem
  have heq : aevalAeval u v (mvpolyPolyDef_636 x c) = 0 := by
    have h1 := core_arithmetic_eq_zero_lem_826 h0 (h.eqn c)
    rw [core_arithmetic_eq_lem_14840 hu core_arithmetic_eq_lem_15176 (polynomial_rings_eq_lem_4630 x c)] at h1
    exact (hd.pow _).mul_left_cancel (h1.trans (mul_zero _).symm)
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [derivDef_90, core_arithmetic_eq_lem_14840 hu core_arithmetic_eq_lem_15176 hq] at hp
    exact isUnit_of_mul_isUnit_right hp
  · have h1 := core_arithmetic_eq_lem_11968 (X₀ := u) (Y₀ := v) heq (h.unit c)
    simpa only [map_mul, map_pow] using h1
  · obtain ⟨κ, -, hκ⟩ := core_arithmetic_eq_lem_21092 (G := mvpolyPolyDef_636 x) (N := coreArithmeticDef_2572 x) h0 hu core_arithmetic_eq_lem_15176 hd hp
    have ht := fun s => hκ (σ.wt s) (coreArithmeticDef_2572 x s) (coreArithmeticDef_472 x c s) (polynomial_rings_prop_lem_674 x c s) (h.transition c s)
    refine ⟨κ, ?_, ht⟩
    have h1 := ht (σ.s c 0)
    rw [h1, σ.prop_fld_1860 c 0] at hd
    exact (isUnit_pow_iff (by norm_num)).mp (isUnit_of_mul_isUnit_right hd)

end WittSubspaceNs8

end Arithmetic2.CurveReduction
