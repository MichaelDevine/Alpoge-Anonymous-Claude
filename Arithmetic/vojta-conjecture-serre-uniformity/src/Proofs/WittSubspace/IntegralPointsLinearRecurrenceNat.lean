import Proofs.WittSubspace.IntegralPointsCoreArithmeticLe

noncomputable section
namespace Arithmetic2.IntegralPoints
open Polynomial
open D (CoreArithmeticNs626 mvpolyPolyDef_518 ConvexMeasureNs1494 linearRecurrenceDef_156 matrix_det_sum_eq_lem)

namespace WittSubspaceNs1008

section
variable {K : Type} [Field K]

theorem linear_recurrence_prop_of_nat_deg_lem (a : ℕ) (h : K[X]) : ConvexMeasureNs1494 a (h.natDegree : ℤ) (C h : K[X][X]) := by
  intro i hi
  rcases i with _ | i
  · simp
  · simp at hi

theorem abs_eq_lem_1294 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : ConvexMeasureNs1494 a n u) (k : ℕ) : ConvexMeasureNs1494 a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using linear_recurrence_prop_of_nat_deg_lem a (1 : K[X])
  | succ k ih =>
    rw [pow_succ]
    have := (D.core_arithmetic_eq_lem_22398 K a).1 _ _ _ _ ih hu
    push_cast
    convert this using 1
    ring

theorem witt_subspace_prop_lem_58 (a N p n : ℕ) (v : Fin 3) :
    (lead (K := K) p n v).IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) (p * (wittSubspaceDef_888 a N v + 1)) := by
  unfold lead
  have hX : ∀ (u : Fin 3 × Fin 2) (k : ℕ), ((MvPolynomial.X u : CoreArithmeticNs626 K) ^ k).IsWeightedHomogeneous
      (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) (k * core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p u) := fun u k => (MvPolynomial.isWeightedHomogeneous_X K _ u).pow k
  have wt : ∀ {φ : CoreArithmeticNs626 K} {m m' : ℕ}, m = m' → φ.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) m →
      φ.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) m' := fun h hφ => h ▸ hφ
  rw [← map_natCast (MvPolynomial.C : K →+* CoreArithmeticNs626 K) n, ← pow_one (MvPolynomial.X (v, 1) : CoreArithmeticNs626 K),
    ← pow_one (MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) : CoreArithmeticNs626 K)]
  exact (wt (by simp [core_arithmetic_eq_of_matrix_lem_476, wittSubspaceDef_888]; ring) ((hX (2, 0) p).mul (hX (v, 1) 1))).sub
    (wt (by simp [core_arithmetic_eq_of_matrix_lem_476, wittSubspaceDef_888]; ring) (((MvPolynomial.isWeightedHomogeneous_C _ _).mul (hX (v, 0) p)).mul (hX (2, 1) 1)))

theorem witt_subspace_prop_of_nat_deg_lem_2 {a N : ℕ} {n : ℤ} {G u h : K[X][X]} (hG : G.Monic) (hd : G.natDegree = N) (hw : ConvexMeasureNs1494 a (a * N) G)
    (hu : ConvexMeasureNs1494 a n u) (hh : u = G * h) : ConvexMeasureNs1494 a (n - a * N) h := by
  have := ((D.core_arithmetic_eq_lem_22398 K a).2.2.2.2.2.1 N n G u hG hd hw hu).2
  rwa [hh, Polynomial.mul_divByMonic_cancel_left _ hG] at this

end

end WittSubspaceNs1008

open WittSubspaceNs1008 in
set_option maxHeartbeats 1000000 in
theorem witt_subspace_eq_lem_3134 : WittSubspaceNs1008 := by
  intro p _ K _ _ a N G b Δ C0 hA hC hp q qs core_arithmetic_eq_lem_856 ρ R R' h_step_hyp_57186 hq hqs hqt hρ h1 h2 h3
  obtain ⟨hR, hR'⟩ := h_step_hyp_57186
  have polynomial_rings_lt_lem_106 := hA.a1
  have hmonic := hA.monic
  have IsPolyCoeffNatDegLePred6 := hA.deg
  have hwG := hA.wittMvpolyDef_14
  have hwc := hA.cont_eq_lem_72
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by have := hA.N2; omega⟩
  set δ := Δ.natDegree with hδ
  set k := linear_recurrence_eq_lem_486 p (n + 2) with hk
  set o := artinGaloisDef_26 p (n + 2) with ho
  have h_step_hyp_14018 : D.PolynomialRingsNs1498 p a (n + 2) = p * (a * (n + 2) + 2) := rfl
  have h_le_hyp_2874 : PolynomialRingsNs1498 p a (n + 2) = p * (a * (n + 2) * (n + 1) + a + 2) := by simp [PolynomialRingsNs1498]
  have hom' : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * o := by
    have h5 := Nat.div_add_mod (p + 2 * (n + 2) - 1) (2 * (n + 2))
    have core_arithmetic_eq_lem_23628 := Nat.mod_lt (p + 2 * (n + 2) - 1) (show 2 * (n + 2) > 0 by omega)
    have h7 : o = p + (p + 2 * (n + 2) - 1) / (2 * (n + 2)) := rfl
    have h_dvd_hyp_98 : p + 2 * (n + 2) - 1 = p + 2 * n + 3 := by omega
    rw [h7]
    rw [h_dvd_hyp_98] at h5 core_arithmetic_eq_lem_23628 ⊢
    generalize (p + 2 * n + 3) / (2 * (n + 2)) = q0 at h5 ⊢
    generalize (p + 2 * n + 3) % (2 * (n + 2)) = abelianHeightsDef_526 at h5 core_arithmetic_eq_lem_23628
    nlinarith
  have hap : a * (n + 2) ≤ p := by nlinarith
  set h_step_hyp_44196 := PolynomialRingsNs1498 p a (n + 2) with h_step_hyp_50070
  set E := 2 * (n + 2) * (a * (n + 2)) with hE
  set M := 2 * (n + 2) * (p * δ) + 2 * (n + 2) * h_step_hyp_44196 with hM
  have val_fld_530 : p * (2 * (n + 2) * a + 1) ≤ 2 * (n + 2) * h_step_hyp_44196 := by rw [h_le_hyp_2874]; ring_nf; omega
  have h_step_hyp_41186 : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * h_step_hyp_44196 := by rw [h_le_hyp_2874]; ring_nf; omega
  have hh := Nat.mul_le_mul_right (a * (n + 2) * (n + 2)) hp1
  have h_step_hyp_58462 : E + p * (2 * (n + 2) * a + 1) ≤ M := by rw [hM, hE, h_le_hyp_2874]; ring_nf at hh ⊢; omega
  have h_step_hyp_9148 : E + p * (2 * (n + 2) + 1) ≤ M := by rw [hM, hE, h_le_hyp_2874]; ring_nf at hh ⊢; omega
  have h_le_hyp_12696 : p + p * E ≤ M := by rw [hM, hE, h_le_hyp_2874]; ring_nf; omega
  have matrix_linear_eq_lem_6128 : 2 * (n + 2) * a ≤ E := by rw [hE]; nlinarith
  have artin_galois_eq_lem_9000 : 2 * (n + 2) ≤ E := by rw [hE]; nlinarith
  have hpz : (1 : ℤ) ≤ p := by exact_mod_cast hp1
  have h_eventually_hyp_194 : (1 : ℤ) ≤ a := by exact_mod_cast polynomial_rings_lt_lem_106
  have hnz : (0 : ℤ) ≤ n := by positivity
  have h_ne_zero_hyp_66 : (0 : ℤ) ≤ δ := by positivity
  have h_step_hyp_56120 : (0 : ℤ) ≤ k := by positivity
  have h_step_hyp_49348 : (p : ℤ) * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * o := by exact_mod_cast hom'
  have h_le_hyp_5300 : (a : ℤ) * (n + 2) ≤ p := by exact_mod_cast hap
  have h_eq_hyp_276 : ((D.PolynomialRingsNs1498 p a (n + 2) : ℕ) : ℤ) = p * (a * (n + 2) + 2) := by rw [h_step_hyp_14018]; push_cast; ring
  have h_eq_hyp_1026 : ((h_step_hyp_44196 : ℕ) : ℤ) = p * (a * (n + 2) * (n + 1) + a + 2) := by rw [h_le_hyp_2874]; push_cast; ring
  have hpa : (0 : ℤ) ≤ p * a * n := by positivity
  have h_le_hyp_12342 : (0 : ℤ) ≤ p * δ := by positivity
  have m1 : (0 : ℤ) ≤ p * a * (n + 2) * n := by positivity
  have log_sum_prod_exists_lem : (0 : ℤ) ≤ p * a := by positivity
  have val_fld_1812 : (0 : ℤ) ≤ p * a * (n + 2) * (n + 1) := by positivity
  have h_le_hyp_2180 : (0 : ℤ) ≤ o := by positivity
  obtain ⟨hmul, matrix_linear_le_lem_250, hmono, hdt, diff_deriv_eq_lem_12, -, -, -⟩ := D.core_arithmetic_eq_lem_22398 K a
  have h_mvpoly_poly_hyp_142 : ConvexMeasureNs1494 a ((p * δ : ℕ) : ℤ) (C (Δ ^ p)) := by
    have := linear_recurrence_prop_of_nat_deg_lem a (Δ ^ p)
    rwa [natDegree_pow] at this
  have hg : ConvexMeasureNs1494 a (a * (n + 2 : ℕ) - a) (derivative G) := diff_deriv_eq_lem_12 _ _ hwG
  have hgt : ConvexMeasureNs1494 a (a * (n + 2 : ℕ) - 1) (matrix_det_sum_eq_lem G) := hdt _ _ hwG
  obtain ⟨k1', schemes_curves_mem_lem_272⟩ := h1
  obtain ⟨matrix_linear_eq_lem_1882, core_arithmetic_eq_lem_1694⟩ := h2
  obtain ⟨h_step_hyp_49152, prop_fld_1940⟩ := h3
  have abelianHeightsDef_260 : ConvexMeasureNs1494 a (((p * δ : ℕ) : ℤ) + h_step_hyp_44196 - a * (n + 2 : ℕ)) k1' := by
    refine witt_subspace_prop_of_nat_deg_lem_2 hmonic IsPolyCoeffNatDegLePred6 hwG (matrix_linear_le_lem_250 _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ h_mvpoly_poly_hyp_142 hq))
      (matrix_linear_le_lem_250 _ _ _ (hmono _ _ _ ?_ hR) (hmono _ _ _ ?_ (hmul _ _ _ _ hwc hρ))).1).2 schemes_curves_mem_lem_272
    · rw [h_eq_hyp_276, h_eq_hyp_1026]; push_cast; linarith
    · rw [h_eq_hyp_1026]; push_cast; linarith
    · rw [h_eq_hyp_1026]; push_cast; linarith
  have complexAnalyticDef_38 : ConvexMeasureNs1494 a (((p * δ : ℕ) : ℤ) + h_step_hyp_44196 - (a + 1) * p - a * (n + 2 : ℕ)) matrix_linear_eq_lem_1882 := by
    refine witt_subspace_prop_of_nat_deg_lem_2 hmonic IsPolyCoeffNatDegLePred6 hwG (matrix_linear_le_lem_250 _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ h_mvpoly_poly_hyp_142 hqs))
      (hmono _ _ _ ?_ (hmul _ _ _ _ (abs_eq_lem_1294 hg p) hρ))).2 core_arithmetic_eq_lem_1694
    · rw [h_eq_hyp_276, h_eq_hyp_1026]; push_cast; linarith
    · rw [h_eq_hyp_1026]; push_cast; linarith
  have complexAnalyticDef_128 : ConvexMeasureNs1494 a (((p * δ : ℕ) : ℤ) + h_step_hyp_44196 - 2 * p - a * (n + 2 : ℕ)) h_step_hyp_49152 := by
    refine witt_subspace_prop_of_nat_deg_lem_2 hmonic IsPolyCoeffNatDegLePred6 hwG (matrix_linear_le_lem_250 _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ h_mvpoly_poly_hyp_142 hqt))
      (matrix_linear_le_lem_250 _ _ _ (hmono _ _ _ ?_ hR') (hmono _ _ _ ?_ (hmul _ _ _ _ (abs_eq_lem_1294 hgt p) hρ))).1).2 prop_fld_1940
    · rw [h_eq_hyp_276, h_eq_hyp_1026]; push_cast; linarith
    · rw [h_eq_hyp_1026]; push_cast; linarith
    · rw [h_eq_hyp_1026]; push_cast; linarith
  have h_step_hyp_62224 : D.PolynomialRingsNs1498 p a (n + 2) ≤ h_step_hyp_44196 := by rw [h_step_hyp_14018, h_le_hyp_2874]; ring_nf; omega
  have h_le_hyp_370 : (2 : ℤ) * (n + 2) * (D.PolynomialRingsNs1498 p a (n + 2) : ℕ) ≤ 2 * (n + 2) * (h_step_hyp_44196 : ℕ) := by
    have := Nat.mul_le_mul_left (2 * (n + 2)) h_step_hyp_62224
    exact_mod_cast this
  have hnp : (0 : ℤ) ≤ n * p := by positivity
  set ι := algebraMap (CoreArithmeticNs626 K) (ArtinGaloisClosureNs K) with hι
  set W := ι (MvPolynomial.X (2, 0)) with h_eq_hyp_5796
  have hW : W ≠ 0 := mvpoly_poly_weighted_homog_ne_zero_lem_4 (2, 0)
  set τ := ι (MvPolynomial.X (0, 0)) / W ^ (2 * (n + 2)) with hτ
  set σ := ι (MvPolynomial.X (1, 0)) / W ^ (2 * (n + 2) * a) with hσ
  obtain ⟨χ, h_step_hyp_9744⟩ : ∃ χ : K[X][X] →+* ArtinGaloisClosureNs K, χ = (Polynomial.evalRingHom τ).comp
      ((Polynomial.evalRingHom (Polynomial.C σ)).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom (ι.comp MvPolynomial.C)))) := ⟨_, rfl⟩
  have hχ : ∀ {e : ℕ} {m : ℤ} {u : K[X][X]}, ConvexMeasureNs1494 a m u → 2 * ((n + 2 : ℕ) : ℤ) * m ≤ e →
      ι (hom a (n + 2) e u) = W ^ e * χ u := fun hu he => by
    rw [h_step_hyp_9744]
    exact mvpoly_poly_eq_lem_1862 ι hu he hW
  have r1 : χ (C Δ) ^ p * χ q - (χ R + χ (mvpolyPolyMvpolyDef_344 C0) * χ ρ) = χ G * χ k1' := by
    have := congrArg χ schemes_curves_mem_lem_272
    simp only [map_sub, map_add, map_mul, map_pow] at this
    exact this
  have r2 : χ (C Δ) ^ p * χ qs - χ (derivative G) ^ p * χ ρ = χ G * χ matrix_linear_eq_lem_1882 := by
    have := congrArg χ core_arithmetic_eq_lem_1694
    simp only [map_sub, map_mul, map_pow] at this
    exact this
  have matrix_linear_le_lem_238 : χ (C Δ) ^ p * χ core_arithmetic_eq_lem_856 - (χ R' + χ (matrix_det_sum_eq_lem G) ^ p * χ ρ) = χ G * χ h_step_hyp_49152 := by
    have := congrArg χ prop_fld_1940
    simp only [map_sub, map_add, map_mul, map_pow] at this
    exact this
  have h_prod_ne_zero_hyp_6 : ι (mvpolyPolyDef_518 K (mvpolyPolyDef_1266 a (n + 2) G)) = W ^ E * χ G := by
    rw [mvpoly_poly_eq_lem_702]
    exact hχ hwG (le_of_eq (by push_cast [hE]; ring))
  set L1 := lead (K := K) p (2 * (n + 2) * a) 1 with h_step_hyp_61464
  set h_eq_hyp_7516 := lead (K := K) p (2 * (n + 2)) 0 with h_step_hyp_33660
  set S1 := ι L1 / W ^ (p * (2 * (n + 2) * a + 1)) with hS1
  set T1 := ι h_eq_hyp_7516 / W ^ (p * (2 * (n + 2) + 1)) with val_fld_5822
  set PolynomialRingsNs1990 := ι (CoreArithmeticNs1616 p a (n + 2) G C0) / W ^ (p * E) with hV1
  set v1 := ι (MvPolynomial.X (2, 1)) / W ^ p with hv1
  have h_step_hyp_16338 : ι L1 = W ^ (p * (2 * (n + 2) * a + 1)) * S1 := by rw [hS1]; field_simp
  have h_step_hyp_58346 : ι h_eq_hyp_7516 = W ^ (p * (2 * (n + 2) + 1)) * T1 := by rw [val_fld_5822]; field_simp
  have h_step_hyp_21082 : ι (CoreArithmeticNs1616 p a (n + 2) G C0) = W ^ (p * E) * PolynomialRingsNs1990 := by rw [hV1]; field_simp
  have matrix_linear_prop_of_mvpoly_poly_lem_276 : ι (MvPolynomial.X (2, 1)) = W ^ p * v1 := by rw [hv1]; field_simp
  have h_step_hyp_57612 : MvPolynomial.X (2, 0) ^ p * CoreArithmeticNs1616 p a (n + 2) G C0 - (E : CoreArithmeticNs626 K) * MvPolynomial.X (2, 1) *
      mvpolyPolyDef_518 K (mvpolyPolyDef_1266 a (n + 2) G) ^ p = MvPolynomial.X (2, 0) ^ p * mvpolyPolyDef_518 K C0 +
        mvpolyPolyDef_518 K (MvPolynomial.pderiv 1 (mvpolyPolyDef_1266 a (n + 2) G)) ^ p * L1 +
        mvpolyPolyDef_518 K (MvPolynomial.pderiv 0 (mvpolyPolyDef_1266 a (n + 2) G)) ^ p * h_eq_hyp_7516 :=
    mvpoly_poly_deriv_eq_lem_132 C0 (weighted_homog_prop_lem_10 (by exact_mod_cast hwG))
  have val_fld_5594 : mvpolyPolyDef_518 K C0 = hom a (n + 2) (p * E) (mvpolyPolyMvpolyDef_344 C0) :=
    witt_subspace_eq_of_mvpoly_poly_lem_388 hC.hom hwc (le_of_eq (by push_cast [hE]; ring))
  rw [val_fld_5594, mvpoly_poly_deriv_eq_lem_108, mvpoly_poly_deriv_eq_lem_112] at h_step_hyp_57612
  have h_eq_hyp_8768 := congrArg ι h_step_hyp_57612
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast] at h_eq_hyp_8768
  have h_step_hyp_15072 : 2 * (n + 2) * a ≤ 2 * (n + 2) * (a * (n + 2)) := matrix_linear_eq_lem_6128
  have h_step_hyp_44078 : 2 * (n + 2) ≤ 2 * (n + 2) * (a * (n + 2)) := artin_galois_eq_lem_9000
  rw [h_prod_ne_zero_hyp_6, hχ (e := p * E) hwc (le_of_eq (by push_cast [hE]; ring)),
    hχ (e := 2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2) * a) hg (le_of_eq (by push_cast [Nat.cast_sub h_step_hyp_15072]; ring)),
    hχ (e := 2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2)) hgt (le_of_eq (by push_cast [Nat.cast_sub h_step_hyp_44078]; ring)),
    h_step_hyp_16338, h_step_hyp_58346, h_step_hyp_21082, matrix_linear_prop_of_mvpoly_poly_lem_276] at h_eq_hyp_8768
  have h_step_hyp_43564 : (W ^ (2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2) * a)) ^ p * W ^ (p * (2 * (n + 2) * a + 1)) =
      W ^ (p + p * E) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * (n + 2) * (a * (n + 2)) = 2 * (n + 2) * a + r := ⟨_, (Nat.add_sub_cancel' h_step_hyp_15072).symm⟩
    rw [hE, ← pow_mul, ← pow_add, hr, Nat.add_sub_cancel_left]
    ring_nf
  have h_step_hyp_17604 : (W ^ (2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2))) ^ p * W ^ (p * (2 * (n + 2) + 1)) =
      W ^ (p + p * E) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * (n + 2) * (a * (n + 2)) = 2 * (n + 2) + r := ⟨_, (Nat.add_sub_cancel' h_step_hyp_44078).symm⟩
    rw [hE, ← pow_mul, ← pow_add, hr, Nat.add_sub_cancel_left]
    ring_nf
  have h_step_hyp_2306 : PolynomialRingsNs1990 - (E : ArtinGaloisClosureNs K) * v1 * χ G ^ p =
      χ (mvpolyPolyMvpolyDef_344 C0) + χ (derivative G) ^ p * S1 + χ (matrix_det_sum_eq_lem G) ^ p * T1 := by
    apply mul_left_cancel₀ (pow_ne_zero (p + p * E) hW)
    linear_combination h_eq_hyp_8768 + χ (derivative G) ^ p * S1 * h_step_hyp_43564 + χ (matrix_det_sum_eq_lem G) ^ p * T1 * h_step_hyp_17604
  have h_le_hyp_6518 : E ≤ M := by omega
  have h_step_hyp_43038 : p * (2 * (n + 2) * a + 1) ≤ M - E := by omega
  have h_step_hyp_27104 : p * (2 * (n + 2) + 1) ≤ M - E := by omega
  have h_step_hyp_6246 : p * (2 * (n + 2) + 1) ≤ M := by omega
  have h_le_hyp_8478 : p * E ≤ M := by omega
  have h_step_hyp_57994 : p * (2 * (n + 2) * a + 1) ≤ 2 * (n + 2) * PolynomialRingsNs1498 p a (n + 2) := val_fld_530
  have h_step_hyp_21508 : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * PolynomialRingsNs1498 p a (n + 2) := h_step_hyp_41186
  have h_le_hyp_476 : (2 : ℤ) * (n + 2) * (D.PolynomialRingsNs1498 p a (n + 2) : ℕ) ≤ 2 * (n + 2) * ((PolynomialRingsNs1498 p a (n + 2) : ℕ) : ℤ) := h_le_hyp_370
  have hnk : (0 : ℤ) ≤ n * k := by positivity
  have h_le_hyp_5042 : (0 : ℤ) ≤ (h_step_hyp_44196 : ℕ) := by positivity
  have h_le_hyp_9862 : (0 : ℤ) ≤ n * (h_step_hyp_44196 : ℕ) := by positivity
  have hb1 : (0 : ℤ) ≤ 2 * (n + 2) * (p * a * (n + 2) * n + p * a + p - a * (n + 1)) :=
    mul_nonneg (by positivity) (by linarith)
  have matrix_linear_prop_of_prime_lem_26 : 2 * ((n + 2 : ℕ) : ℤ) * (D.PolynomialRingsNs1498 p a (n + 2) : ℕ) ≤ ((2 * (n + 2) * PolynomialRingsNs1498 p a (n + 2) : ℕ) : ℤ) := by
    push_cast; linarith
  have h_step_hyp_2778 : 2 * ((n + 2 : ℕ) : ℤ) * (((D.PolynomialRingsNs1498 p a (n + 2) : ℕ) : ℤ) - (a + 1) * p) ≤
      ((2 * (n + 2) * PolynomialRingsNs1498 p a (n + 2) - p * (2 * (n + 2) * a + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_step_hyp_57994]; linarith
  have h_step_hyp_57826 : 2 * ((n + 2 : ℕ) : ℤ) * (((D.PolynomialRingsNs1498 p a (n + 2) : ℕ) : ℤ) - 2 * p) ≤
      ((2 * (n + 2) * PolynomialRingsNs1498 p a (n + 2) - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_step_hyp_21508]; linarith
  have matrixDef_284 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k) ≤ (M : ℕ) := by
    rw [hM]; push_cast; linarith
  have h_eq_hyp_1060 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k - o) ≤ ((M - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_step_hyp_6246]; rw [hM]; push_cast; linarith
  have c1 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + h_step_hyp_44196 - a * (n + 2 : ℕ)) ≤ ((M - E : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_le_hyp_6518]; rw [hM, hE]; push_cast; linarith
  have c2 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + h_step_hyp_44196 - (a + 1) * p - a * (n + 2 : ℕ)) ≤
      ((M - E - p * (2 * (n + 2) * a + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_le_hyp_6518, Nat.cast_sub h_step_hyp_43038]; rw [hM, hE]; push_cast; linarith
  have matrix_linear_eq_lem_12938 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + h_step_hyp_44196 - 2 * p - a * (n + 2 : ℕ)) ≤
      ((M - E - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_le_hyp_6518, Nat.cast_sub h_step_hyp_27104]; rw [hM, hE]; push_cast; linarith
  have h_step_hyp_61254 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + a * (((n + 2 : ℕ) : ℤ) - 1)) ≤ ((M - p * E : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_le_hyp_8478]; rw [hM, hE, h_le_hyp_2874]; push_cast; linarith
  have h_step_hyp_60894 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + a * (((n + 2 : ℕ) : ℤ) - 1)) ≤
      ((M - p - p * E : ℕ) : ℤ) := by
    rw [Nat.sub_sub]; push_cast [Nat.cast_sub h_le_hyp_12696]; rw [hM, hE, h_le_hyp_2874]; push_cast; linarith
  set CoreArithmeticNs2152 := mvpolyPolyDef_518 K (mvpolyPolyDef_1266 a (n + 2) G) with h_step_hyp_18108
  set h_eq_hyp_5728 := CoreArithmeticNs1616 p a (n + 2) G C0 with h_step_hyp_32952
  have h_step_hyp_60490 : ι (hom a (n + 2) (2 * (n + 2) * δ) (C Δ) ^ p * ComplexAnalyticNs62 p a (n + 2) q qs core_arithmetic_eq_lem_856) =
      W ^ M * (χ (C Δ) ^ p * (χ q + χ qs * S1 + χ core_arithmetic_eq_lem_856 * T1)) := by
    simp only [ComplexAnalyticNs62, map_mul, map_add, map_pow]
    rw [hχ (e := 2 * (n + 2) * δ) (linear_recurrence_prop_of_nat_deg_lem a Δ) (le_of_eq (by push_cast; ring)),
      hχ (e := 2 * (n + 2) * PolynomialRingsNs1498 p a (n + 2)) hq matrix_linear_prop_of_prime_lem_26,
      hχ (e := 2 * (n + 2) * PolynomialRingsNs1498 p a (n + 2) - p * (2 * (n + 2) * a + 1)) hqs h_step_hyp_2778,
      hχ (e := 2 * (n + 2) * PolynomialRingsNs1498 p a (n + 2) - p * (2 * (n + 2) + 1)) hqt h_step_hyp_57826, h_step_hyp_16338, h_step_hyp_58346]
    have combinatoricsGraphDef_404 : (W ^ (2 * (n + 2) * δ)) ^ p * W ^ (2 * (n + 2) * PolynomialRingsNs1498 p a (n + 2)) = W ^ M := by
      rw [hM, h_step_hyp_50070, ← pow_mul, ← pow_add]; ring_nf
    have matrixMatrixDef_222 := pow_sub_mul_pow W h_step_hyp_57994
    have scheme_eq_lem_284 := pow_sub_mul_pow W h_step_hyp_21508
    linear_combination χ (C Δ) ^ p * (χ q + χ qs * S1 + χ core_arithmetic_eq_lem_856 * T1) * combinatoricsGraphDef_404 +
      (W ^ (2 * (n + 2) * δ)) ^ p * χ (C Δ) ^ p * χ qs * S1 * matrixMatrixDef_222 +
      (W ^ (2 * (n + 2) * δ)) ^ p * χ (C Δ) ^ p * χ core_arithmetic_eq_lem_856 * T1 * scheme_eq_lem_284
  have submoduleDef_244 : ι (hom a (n + 2) M R) = W ^ M * χ R := hχ hR matrixDef_284
  have h_step_hyp_41180 : ι (hom a (n + 2) (M - p * (2 * (n + 2) + 1)) R' * h_eq_hyp_7516) = W ^ M * (χ R' * T1) := by
    rw [map_mul, hχ hR' h_eq_hyp_1060, h_step_hyp_58346]
    linear_combination χ R' * T1 * pow_sub_mul_pow W h_step_hyp_6246
  have t1 : ι (CoreArithmeticNs2152 * hom a (n + 2) (M - E) k1') = W ^ M * (χ G * χ k1') := by
    rw [map_mul, h_prod_ne_zero_hyp_6, hχ abelianHeightsDef_260 c1]
    linear_combination χ G * χ k1' * pow_sub_mul_pow W h_le_hyp_6518
  have t2 : ι (CoreArithmeticNs2152 * hom a (n + 2) (M - E - p * (2 * (n + 2) * a + 1)) matrix_linear_eq_lem_1882 * L1) =
      W ^ M * (χ G * χ matrix_linear_eq_lem_1882 * S1) := by
    rw [map_mul, map_mul, h_prod_ne_zero_hyp_6, hχ complexAnalyticDef_38 c2, h_step_hyp_16338]
    linear_combination χ G * χ matrix_linear_eq_lem_1882 * S1 * (W ^ E * pow_sub_mul_pow W h_step_hyp_43038 + pow_sub_mul_pow W h_le_hyp_6518)
  have matrix_linear_le_lem_2088 : ι (CoreArithmeticNs2152 * hom a (n + 2) (M - E - p * (2 * (n + 2) + 1)) h_step_hyp_49152 * h_eq_hyp_7516) =
      W ^ M * (χ G * χ h_step_hyp_49152 * T1) := by
    rw [map_mul, map_mul, h_prod_ne_zero_hyp_6, hχ complexAnalyticDef_128 matrix_linear_eq_lem_12938, h_step_hyp_58346]
    linear_combination χ G * χ h_step_hyp_49152 * T1 * (W ^ E * pow_sub_mul_pow W h_step_hyp_27104 + pow_sub_mul_pow W h_le_hyp_6518)
  have h_step_hyp_6468 : ι (h_eq_hyp_5728 * hom a (n + 2) (M - p * E) ρ) = W ^ M * (PolynomialRingsNs1990 * χ ρ) := by
    rw [map_mul, h_step_hyp_21082, hχ hρ h_step_hyp_61254]
    linear_combination PolynomialRingsNs1990 * χ ρ * pow_sub_mul_pow W h_le_hyp_8478
  have h_step_hyp_8214 : ι (CoreArithmeticNs2152 ^ p * ((E : CoreArithmeticNs626 K) * MvPolynomial.X (2, 1) * hom a (n + 2) (M - p - p * E) ρ)) =
      W ^ M * (χ G ^ p * (E : ArtinGaloisClosureNs K) * v1 * χ ρ) := by
    rw [map_mul, map_pow, h_prod_ne_zero_hyp_6, map_mul, map_mul, map_natCast, matrix_linear_prop_of_mvpoly_poly_lem_276, hχ hρ h_step_hyp_60894]
    have f : W ^ (M - p - p * E) * W ^ (p + p * E) = W ^ M := by rw [Nat.sub_sub]; exact pow_sub_mul_pow W h_le_hyp_12696
    linear_combination χ G ^ p * (E : ArtinGaloisClosureNs K) * v1 * χ ρ * f
  have key : hom a (n + 2) (2 * (n + 2) * δ) (C Δ) ^ p * ComplexAnalyticNs62 p a (n + 2) q qs core_arithmetic_eq_lem_856 =
      hom a (n + 2) M R + hom a (n + 2) (M - p * (2 * (n + 2) + 1)) R' * h_eq_hyp_7516 +
        CoreArithmeticNs2152 * hom a (n + 2) (M - E) k1' + CoreArithmeticNs2152 * hom a (n + 2) (M - E - p * (2 * (n + 2) * a + 1)) matrix_linear_eq_lem_1882 * L1 +
        CoreArithmeticNs2152 * hom a (n + 2) (M - E - p * (2 * (n + 2) + 1)) h_step_hyp_49152 * h_eq_hyp_7516 + h_eq_hyp_5728 * hom a (n + 2) (M - p * E) ρ -
        CoreArithmeticNs2152 ^ p * ((E : CoreArithmeticNs626 K) * MvPolynomial.X (2, 1) * hom a (n + 2) (M - p - p * E) ρ) := by
    apply mvpoly_poly_inj_ne_zero_lem_2
    rw [h_step_hyp_60490]
    simp only [map_add, map_sub]
    rw [submoduleDef_244, h_step_hyp_41180, t1, t2, matrix_linear_le_lem_2088, h_step_hyp_6468, h_step_hyp_8214]
    linear_combination W ^ M * (r1 + S1 * r2 + T1 * matrix_linear_le_lem_238 - χ ρ * h_step_hyp_2306)
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : CoreArithmeticNs626 K} {m m' : ℕ}, m = m' → φ.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a (n + 2)) p) m →
        φ.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a (n + 2)) p) m' := fun h hφ => h ▸ hφ
    have e1 := weighted_homog_prop_lem_4 (K := K) p hq matrix_linear_prop_of_prime_lem_26
    have e2 := (weighted_homog_prop_lem_4 (K := K) p hqs h_step_hyp_2778).mul
      (witt_subspace_prop_lem_58 (K := K) a (n + 2) p (2 * (n + 2) * a) 1)
    have matrix_linear_eq_lem_9940 := (weighted_homog_prop_lem_4 (K := K) p hqt h_step_hyp_57826).mul
      (witt_subspace_prop_lem_58 (K := K) a (n + 2) p (2 * (n + 2)) 0)
    unfold ComplexAnalyticNs62
    exact (e1.add (wt (by simp [wittSubspaceDef_888]; omega) e2)).add (wt (by simp [wittSubspaceDef_888]; omega) matrix_linear_eq_lem_9940)
  ·
    have derivDef_48 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k) +
        ((2 * (n + 2) * PolynomialRingsNs1498 p a (n + 2) + 2 * (n + 2) * linear_recurrence_eq_lem_486 p (n + 2) : ℕ) : ℤ) ≤ (M : ℕ) := by
      rw [hM, h_step_hyp_50070, hk]; push_cast; linarith
    have h_step_hyp_62526 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k - o) +
        ((2 * (n + 2) * PolynomialRingsNs1498 p a (n + 2) + 2 * (n + 2) * linear_recurrence_eq_lem_486 p (n + 2) : ℕ) : ℤ) ≤
          ((M - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h_step_hyp_6246]; rw [hM, h_step_hyp_50070, hk]; push_cast; linarith
    obtain ⟨A, hA'⟩ := mvpoly_poly_dvd_lem_4 (K := K) hR derivDef_48
    obtain ⟨B, hB⟩ := mvpoly_poly_dvd_lem_4 (K := K) hR' h_step_hyp_62526
    have m0 : (MvPolynomial.X (2, 0) : CoreArithmeticNs626 K) ^ (2 * (n + 2) * PolynomialRingsNs1498 p a (n + 2) + 2 * (n + 2) * linear_recurrence_eq_lem_486 p (n + 2)) ∈
        Ideal.span {MvPolynomial.X (2, 0) ^ (2 * (n + 2) * PolynomialRingsNs1498 p a (n + 2) + 2 * (n + 2) * linear_recurrence_eq_lem_486 p (n + 2)), CoreArithmeticNs2152, h_eq_hyp_5728} :=
      Ideal.subset_span (Set.mem_insert _ _)
    have h_step_hyp_24048 : CoreArithmeticNs2152 ∈ Ideal.span {(MvPolynomial.X (2, 0) : CoreArithmeticNs626 K) ^ (2 * (n + 2) * PolynomialRingsNs1498 p a (n + 2) +
        2 * (n + 2) * linear_recurrence_eq_lem_486 p (n + 2)), CoreArithmeticNs2152, h_eq_hyp_5728} := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h_witt_mvpoly_hyp : h_eq_hyp_5728 ∈ Ideal.span {(MvPolynomial.X (2, 0) : CoreArithmeticNs626 K) ^ (2 * (n + 2) * PolynomialRingsNs1498 p a (n + 2) +
        2 * (n + 2) * linear_recurrence_eq_lem_486 p (n + 2)), CoreArithmeticNs2152, h_eq_hyp_5728} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    rw [key, hA', hB]
    exact sub_mem (add_mem (add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ h_step_hyp_24048))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h_step_hyp_24048))) (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h_step_hyp_24048)))
      (Ideal.mul_mem_right _ _ h_witt_mvpoly_hyp)) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ h_step_hyp_24048 p (by omega)))
  ·
    intro ξ h0 h_eq_hyp_8490 hw coeff_ne_zero_of_val_lem hQ
    apply coeff_ne_zero_of_val_lem
    have hk' := congrArg (MvPolynomial.eval ξ) key
    rw [h_step_hyp_33660] at hk'
    simp only [map_add, map_sub, map_mul, map_pow, hQ, h0, h_eq_hyp_8490, mul_zero, zero_mul, add_zero, sub_zero,
      zero_pow (show p ≠ 0 by omega)] at hk'
    rw [mvpoly_poly_prod_eq_lem_28 hR matrixDef_284 ξ hw, mvpoly_poly_prod_eq_lem_28 hR' h_eq_hyp_1060 ξ hw] at hk'
    have f := pow_sub_mul_pow (ξ (2, 0)) h_step_hyp_6246
    have core_arithmetic_eq_lem_23628 : ξ (2, 0) ^ (p * (2 * (n + 2) + 1)) * linearRecurrenceDef_156 R (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2)))
        (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) + linearRecurrenceDef_156 R' (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2)))
        (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) * MvPolynomial.eval ξ (lead p (2 * (n + 2)) 0) = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero (M - p * (2 * (n + 2) + 1)) hw)
      linear_combination linearRecurrenceDef_156 R (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2))) (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) * f - hk'
    field_simp
    linear_combination core_arithmetic_eq_lem_23628

end Arithmetic2.IntegralPoints
