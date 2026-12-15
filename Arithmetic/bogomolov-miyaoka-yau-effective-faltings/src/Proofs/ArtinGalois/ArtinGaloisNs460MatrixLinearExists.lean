import Proofs.ArtinGalois.ArtinGaloisNs858AbsExists

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs460
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module ArtinGaloisNs858
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L] {R : Subring K}
  {f z : L} {G : K[X][Y]} (E : PolynomialRingsNs1582 f z R G)
include E

theorem matrix_linear_exists_of_poly_lem : aevalAeval f z G = 0 := (E.ker G).2 dvd_rfl

theorem coreArithmeticDef_68 {p : K[X][Y]} (hp : p ∈ MatrixLinearNs816 R) (h : aevalAeval f z p = 0) : ∃ q ∈ MatrixLinearNs816 R, p = G * q := by
  obtain ⟨q, rfl⟩ := (E.ker p).1 h
  exact ⟨q, artin_galois_mem_lem_36 E.mem E.monic hp, rfl⟩

theorem deriv_ne_zero_lem_8 (hf : Transcendental K f) : aevalAeval f z (derivative G) ≠ 0 := fun e => by
  have := separable_exists_lem_6 hf
  have n : G.natDegree ≠ 0 := E.degree ▸ finrank_pos.ne'
  exact n (derivative_eq_zero.1
    (eq_zero_of_dvd_of_natDegree_lt ((E.ker _).1 e) (natDegree_derivative_lt n)))

theorem deg_le_lem_58 : PolynomialRingsNs1582 f z ⊤ G := ⟨coeff_iff_lem_42.2 fun _ _ => trivial, E.monic, E.degree, E.ker, E.top⟩

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (hA : ∀ y ∈ gen R {f, z}, v y ≤ 1)
  {s w r : L} {a c : K}
include hA

omit E in
theorem small {x : L} (h : v x < 1) {p : K[X][Y]} (hp : p ∈ MatrixLinearNs816 R) : v (x * aevalAeval f z p) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le h (hA _ (artin_galois_mem_lem_720 hp))

theorem artin_galois_eq_lem_4792 (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R) (u : v s = 1)
    (h1 : v (f - algebraMap K L a) < 1) (h2 : v (z - algebraMap K L c) < 1)
    (e : s * (f - algebraMap K L a) = (z - algebraMap K L c) * w) : v (aevalAeval f z (mvpoly_poly_tot_deg_le_lem G)) = 1 := by
  replace hs := core_arithmetic_exists_lem_704 hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := core_arithmetic_exists_lem_704 hw
  obtain ⟨w, hw, rfl⟩ := hw
  obtain ⟨q, hq, k⟩ := coreArithmeticDef_68 E (sub_mem (mul_mem hs (sub_mem mvpoly_poly_mem_lem_184 (artin_galois_mem_lem_1050 ha)))
    (mul_mem (sub_mem artin_galois_mem_lem_996 (artin_galois_mem_lem_1050 hc)) hw))
    (by simpa only [map_sub, map_mul, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (mvpoly_poly_tot_deg_le_lem p)) k
  simp only [artin_galois_eq_lem_2598, deriv_coeff_eq_lem_68, deriv_coeff_eq_zero_lem_6, deriv_coeff_eq_zero_lem_10, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, map_one, map_zero, matrix_linear_exists_of_poly_lem E] at k
  refine (hA _ (artin_galois_mem_lem_720 (deriv_coeff_mem_lem E.mem))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_add_lt (v.map_sub_lt (small v hA l hq) (small v hA h1 (deriv_coeff_mem_lem hs))) (small v hA h2 (deriv_coeff_mem_lem hw)) using 2
  linear_combination k

theorem deriv_eq_lem_690 (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R) (u : v s = 1)
    (h1 : v (f - algebraMap K L a) < 1) (h2 : v (z - algebraMap K L c) < 1)
    (e : s * (z - algebraMap K L c) = (f - algebraMap K L a) * w) : v (aevalAeval f z (derivative G)) = 1 := by
  replace hs := core_arithmetic_exists_lem_704 hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := core_arithmetic_exists_lem_704 hw
  obtain ⟨w, hw, rfl⟩ := hw
  obtain ⟨q, hq, k⟩ := coreArithmeticDef_68 E (sub_mem (mul_mem hs (sub_mem artin_galois_mem_lem_996 (artin_galois_mem_lem_1050 hc)))
    (mul_mem (sub_mem mvpoly_poly_mem_lem_184 (artin_galois_mem_lem_1050 ha)) hw))
    (by simpa only [map_sub, map_mul, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (derivative p)) k
  simp only [derivative_mul, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, map_one, map_zero, matrix_linear_exists_of_poly_lem E] at k
  refine (hA _ (artin_galois_mem_lem_720 (deriv_mem_lem_50 E.mem))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_add_lt (v.map_sub_lt (small v hA l hq) (small v hA h2 (deriv_mem_lem_50 hs))) (small v hA h1 (deriv_mem_lem_50 hw)) using 2
  linear_combination k

theorem deriv_eq_lem_480 (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (hr : r ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R)
    (u : v (2 * s) = 1) (h1 : v (f - algebraMap K L a) < 1) (h2 : v z < 1) (h3 : v (algebraMap K L c) < 1)
    (e : s * z * z = (f - algebraMap K L a) * w + algebraMap K L c * r) (h4 : v (aevalAeval f z (derivative G)) < 1) :
    v (aevalAeval f z (derivative (derivative G))) = 1 := by
  replace hs := core_arithmetic_exists_lem_704 hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := core_arithmetic_exists_lem_704 hw
  obtain ⟨w, hw, rfl⟩ := hw
  replace hr := core_arithmetic_exists_lem_704 hr
  obtain ⟨r, hr, rfl⟩ := hr
  obtain ⟨q, hq, k⟩ := coreArithmeticDef_68 E (sub_mem (mul_mem (mul_mem hs artin_galois_mem_lem_996) artin_galois_mem_lem_996)
    (add_mem (mul_mem (sub_mem mvpoly_poly_mem_lem_184 (artin_galois_mem_lem_1050 ha)) hw) (mul_mem (artin_galois_mem_lem_1050 hc) hr)))
    (by simpa only [map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (derivative (derivative p))) k
  simp only [derivative_mul, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, derivative_one, map_one, map_zero, matrix_linear_exists_of_poly_lem E] at k
  refine (hA _ (artin_galois_mem_lem_720 (deriv_mem_lem_50 (deriv_mem_lem_50 E.mem)))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_sub_lt (v.map_add_lt (v.map_add_lt (small v hA l hq) (small v hA h4 (add_mem (deriv_mem_lem_50 hq) (deriv_mem_lem_50 hq))))
    (v.map_add_lt (small v hA h1 (deriv_mem_lem_50 (deriv_mem_lem_50 hw))) (small v hA h3 (deriv_mem_lem_50 (deriv_mem_lem_50 hr)))))
    (small v hA h2 (add_mem (mul_mem (deriv_mem_lem_50 (deriv_mem_lem_50 hs)) artin_galois_mem_lem_996) (nsmul_mem (deriv_mem_lem_50 hs) 4))) using 2
  simp only [map_add, map_mul, map_natCast, aevalAeval_Y, nsmul_eq_mul]
  push_cast
  linear_combination k

end

theorem generic (hf : Transcendental K f) (d : Derivation K L L) (P : CoreArithmeticNs226 K L) (h1 : P.1 f ≤ 1) (h2 : P.1 z ≤ 1)
    (h : ∀ x, P.1 x ≤ 1 → ∃ s ∈ gen (⊤ : Subring K) {f, z}, P.1 s = 1 ∧ s * x ∈ gen (⊤ : Subring K) {f, z}) :
    P.1 (d f / aevalAeval f z (derivative G)) = P.1 (d P.u) := by
  replace E := deg_le_lem_58 E
  have hA : ∀ y ∈ gen (⊤ : Subring K) {f, z}, P.1 y ≤ 1 := (ideal_eventually_lem (C := P.1.valuationSubring.toSubring)).2
    ⟨fun a _ => abs_le_lem_1042 P a, by rintro _ (rfl | rfl); exacts [h1, h2]⟩
  have n := deriv_ne_zero_lem_8 E hf
  have k := log_card_sum_le_lem (f := f) (z := z) d G
  rw [matrix_linear_exists_of_poly_lem E, map_zero] at k
  set θ := d f / aevalAeval f z (derivative G)
  have e1 : d f = aevalAeval f z (derivative G) * θ := (mul_div_cancel₀ _ n).symm
  have e2 : d z = -(aevalAeval f z (mvpoly_poly_tot_deg_le_lem G) * θ) := mul_left_cancel₀ n (by rw [e1] at k; linear_combination -k)
  have le (y) (hy : y ∈ gen (⊤ : Subring K) {f, z}) : P.1 (d y) ≤ P.1 θ := by
    obtain ⟨p, hp, rfl⟩ := core_arithmetic_exists_lem_704 hy
    have : d (aevalAeval f z p) = aevalAeval f z (mvpoly_poly_tot_deg_le_lem p * derivative G - derivative p * mvpoly_poly_tot_deg_le_lem G) * θ := by
      rw [log_card_sum_le_lem, e1, e2, map_sub, map_mul, map_mul]; ring
    rw [this, map_mul]
    exact mul_le_of_le_one_left' (hA _ (artin_galois_mem_lem_720 (coeff_iff_lem_42.2 fun _ _ => trivial)))
  refine le_antisymm ?_ ?_
  · have t1 := P.schemes_curves_le_lem_178 h1
    have t2 := P.schemes_curves_le_lem_178 h2
    have t0 : f - algebraMap K L (P.ev f) ≠ 0 := fun e => artin_galois_iff_lem_116.1 hf ⟨_, (sub_eq_zero.1 e).symm⟩
    rcases le_total (P.1 (z - algebraMap K L (P.ev z))) (P.1 (f - algebraMap K L (P.ev f))) with l | l
    · obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := h (_ / _) ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ l zero_le))
      have := schemes_curves_le_lem_428 d P h1
      rwa [e1, map_mul, deriv_eq_lem_690 E P.1 hA s1 witt_subspace_eq_lem_2272 trivial trivial s2 t1 t2 (by field_simp), one_mul] at this
    · have t0 : z - algebraMap K L (P.ev z) ≠ 0 := fun e => t0 (by simpa [e] using l)
      obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := h (_ / _) ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ l zero_le))
      have := schemes_curves_le_lem_428 d P h2
      rwa [e2, Valuation.map_neg, map_mul, artin_galois_eq_lem_4792 E P.1 hA s1 witt_subspace_eq_lem_2272 trivial trivial s2 t1 t2 (by field_simp),
        one_mul] at this
  · obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := h P.u (artin_galois_ne_zero_lem_778 P).le
    have : s * d P.u = d (s * P.u) - P.u * d s := by simp
    rw [show P.1 (d P.u) = P.1 (s * d P.u) by rw [map_mul, s2, one_mul], this]
    refine P.1.map_sub_le (le _ witt_subspace_eq_lem_2272) ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' (artin_galois_ne_zero_lem_778 P).le).trans (le _ s1)

omit E in
theorem artin_galois_eq_zero_lem_10 {d : Derivation K L L} (hd : d ≠ 0) (P : CoreArithmeticNs226 K L) {y : L} (h : P.1 y < 1) :
    P.nat_deg_exists_lem y = 1 ↔ P.1 (d y) = P.1 (d P.u) := by
  refine ⟨fun e => (schemes_curves_ne_zero_lem_194 hd P e).2, fun e => ?_⟩
  have l := separable_sum_exists_lem P h
  have n : 0 < P.1 (d P.u) := by simpa [zero_lt_iff] using (schemes_curves_ne_zero_lem_194 hd P P.artin_galois_ne_zero_lem_570.2.1).1
  obtain ⟨w, rfl⟩ : ∃ w, y = P.u * w := ⟨_, (mul_div_cancel₀ _ (artin_galois_ne_zero_lem_720 P)).symm⟩
  rw [mul_div_cancel_left₀ _ (artin_galois_ne_zero_lem_720 P)] at l
  rcases l.eq_or_lt with l' | l'
  · rw [CoreArithmeticNs226.nat_deg_exists_lem, map_mul, l', mul_one]; exact P.artin_galois_ne_zero_lem_570.2.1
  · refine (e.not_lt ?_).elim
    rw [d.leibniz, smul_eq_mul, smul_eq_mul]
    refine P.1.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_mul_right (schemes_curves_le_lem_428 d P l) _).trans_lt (mul_lt_of_lt_one_left n (artin_galois_ne_zero_lem_778 P))
    · exact mul_lt_of_lt_one_left n l'

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs460
