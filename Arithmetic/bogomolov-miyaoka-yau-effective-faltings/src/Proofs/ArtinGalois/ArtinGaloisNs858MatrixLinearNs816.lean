import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs858
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [Field L] [Algebra K L] {R : Subring K} {f z : L} {p q G : K[X][Y]}

def MatrixLinearNs816 (R : Subring K) : Subring K[X][Y] := (mapRingHom (mapRingHom R.subtype)).range

theorem coeff_iff_lem_42 : p ∈ MatrixLinearNs816 R ↔ ∀ i j, (p.coeff i).coeff j ∈ R := by
  refine (lifts_iff_coeff_lifts (f := mapRingHom R.subtype) p).trans (forall_congr' fun i => ?_)
  refine (lifts_iff_coeff_lifts (f := R.subtype) (p.coeff i)).trans (forall_congr' fun j => ?_)
  simp

theorem poly_deriv_supp_eq_lem_6 (n : ℕ) : (mvpoly_poly_tot_deg_le_lem p).coeff n = derivative (p.coeff n) := by
  rw [mvpoly_poly_tot_deg_le_lem, coeff_sum, Polynomial.sum, Finset.sum_eq_single n]
  · simp
  · intro m _ h; simp [coeff_monomial, h]
  · intro h; simp [notMem_support_iff.1 h]

theorem artin_galois_eq_lem_5928 : mvpoly_poly_tot_deg_le_lem (p + q) = mvpoly_poly_tot_deg_le_lem p + mvpoly_poly_tot_deg_le_lem q := by ext1; simp [poly_deriv_supp_eq_lem_6]

theorem artin_galois_eq_lem_2598 : mvpoly_poly_tot_deg_le_lem (p - q) = mvpoly_poly_tot_deg_le_lem p - mvpoly_poly_tot_deg_le_lem q := by ext1; simp [poly_deriv_supp_eq_lem_6]

theorem deriv_coeff_eq_lem_68 : mvpoly_poly_tot_deg_le_lem (p * q) = mvpoly_poly_tot_deg_le_lem p * q + p * mvpoly_poly_tot_deg_le_lem q := by
  ext1; simp [poly_deriv_supp_eq_lem_6, coeff_mul, Finset.sum_add_distrib]

theorem deriv_coeff_eq_zero_lem_6 (a : K[X]) : mvpoly_poly_tot_deg_le_lem (C a) = C (derivative a) := by
  ext1 n; rw [poly_deriv_supp_eq_lem_6, coeff_C, coeff_C]; split_ifs <;> simp

theorem deriv_coeff_eq_zero_lem_10 : mvpoly_poly_tot_deg_le_lem (Y : K[X][Y]) = 0 := by
  ext1 n; rw [poly_deriv_supp_eq_lem_6, coeff_X]; split_ifs <;> simp

theorem deriv_coeff_mem_lem_4 : derivative (mvpoly_poly_tot_deg_le_lem p) = mvpoly_poly_tot_deg_le_lem (derivative p) := by
  ext1 n; simp [poly_deriv_supp_eq_lem_6, coeff_derivative]

theorem deriv_coeff_mem_lem (h : p ∈ MatrixLinearNs816 R) : mvpoly_poly_tot_deg_le_lem p ∈ MatrixLinearNs816 R := coeff_iff_lem_42.2 fun i j => by
  rw [poly_deriv_supp_eq_lem_6, coeff_derivative]
  exact mul_mem (coeff_iff_lem_42.1 h _ _) (add_mem (natCast_mem _ _) (one_mem _))

theorem deriv_mem_lem_50 (h : p ∈ MatrixLinearNs816 R) : derivative p ∈ MatrixLinearNs816 R := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨derivative q, by simp⟩

theorem artin_galois_mem_lem_1074 (h : p ∈ MatrixLinearNs816 R) : deriv_sum_eq_of_diff_lem_2 p ∈ MatrixLinearNs816 R :=
  sub_mem (mul_mem (deriv_coeff_mem_lem (deriv_coeff_mem_lem h)) (deriv_mem_lem_50 (deriv_mem_lem_50 h))) (pow_mem (deriv_coeff_mem_lem (deriv_mem_lem_50 h)) _)

theorem artin_galois_mem_lem_1050 {a : K} (h : a ∈ R) : (C (C a) : K[X][Y]) ∈ MatrixLinearNs816 R := ⟨C (C ⟨a, h⟩), by simp⟩

theorem mvpoly_poly_mem_lem_184 : (C X : K[X][Y]) ∈ MatrixLinearNs816 R := ⟨C X, by simp⟩

theorem artin_galois_mem_lem_996 : (Y : K[X][Y]) ∈ MatrixLinearNs816 R := ⟨Y, by simp⟩

theorem artin_galois_mem_lem_36 (hG : G ∈ MatrixLinearNs816 R) (m : G.Monic) (h : G * q ∈ MatrixLinearNs816 R) : q ∈ MatrixLinearNs816 R := by
  obtain ⟨G', rfl⟩ := hG
  obtain ⟨p', e⟩ := h
  have m' : G'.Monic := (map_injective _ R.subtype_injective).monic_map_iff.2 m
  refine ⟨p' /ₘ G', ?_⟩
  simp only [coe_mapRingHom] at e m ⊢
  rw [map_divByMonic _ m', e, mul_divByMonic_cancel_left _ m]

theorem artin_galois_mem_lem_720 (h : p ∈ MatrixLinearNs816 R) : aevalAeval f z p ∈ gen R {f, z} := by
  obtain ⟨q, rfl⟩ := h
  induction q using Polynomial.induction_on with
  | C a =>
    induction a using Polynomial.induction_on with
    | C a => simpa using core_arithmetic_iff_lem_466 a.2
    | add a b ha hb => simpa using add_mem ha hb
    | monomial n a ih => simpa using mul_mem (core_arithmetic_iff_lem_466 a.2) (pow_mem (witt_subspace_mem_lem_370 (by simp)) _)
  | add a b ha hb => simpa using add_mem ha hb
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]
    exact mul_mem ih (witt_subspace_mem_lem_370 (by simp))

theorem core_arithmetic_exists_lem_704 {y : L} (h : y ∈ gen R {f, z}) : ∃ p ∈ MatrixLinearNs816 R, aevalAeval f z p = y := by
  refine (ideal_eventually_lem (C := (MatrixLinearNs816 R).map (aevalAeval f z : K[X][Y] →ₐ[K] L).toRingHom)).2 ⟨fun a ha => ?_, ?_⟩ h
  · exact ⟨_, artin_galois_mem_lem_1050 ha, by simp⟩
  · rintro _ (rfl | rfl)
    · exact ⟨_, mvpoly_poly_mem_lem_184, by simp⟩
    · exact ⟨_, artin_galois_mem_lem_996, by simp⟩

theorem log_card_sum_le_lem (d : Derivation K L L) (p : K[X][Y]) :
    d (aevalAeval f z p) = aevalAeval f z (mvpoly_poly_tot_deg_le_lem p) * d f + aevalAeval f z (derivative p) * d z := by
  induction p using Polynomial.induction_on with
  | C a => simp [deriv_coeff_eq_zero_lem_6]
  | add a b ha hb => simp only [map_add, artin_galois_eq_lem_5928, ha, hb]; ring
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, d.leibniz, ih, deriv_coeff_eq_lem_68 (q := Y), derivative_mul (g := Y), deriv_coeff_eq_zero_lem_10]
    simp only [map_add, map_mul, aevalAeval_Y, smul_eq_mul, derivative_X, map_one, map_zero]
    ring

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs858
