import Proofs.ArtinGalois.ArtinGaloisNs1330PolynomialRingsEq

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1330
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x z : L}

theorem val_lt_lem_230 (P : CoreArithmeticNs226 K L) {a b : L} (ha : P.1 a < 1) (hb : P.1 b ≤ 1) : P.1 (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' hb).trans_lt ha

theorem deriv_eq_lem_252 (P : CoreArithmeticNs226 K L) {a b : K} (ha : P.1 (x - algebraMap K L a) < 1) (hb : P.1 (z - algebraMap K L b) < 1)
    (H H' : K[X][Y]) :
    P.1 (aevalAeval x z (mvpoly_poly_tot_deg_le_lem (C (X - C a) * H + (Y - C (C b)) * H')) - aevalAeval x z H) < 1 ∧
      P.1 (aevalAeval x z (derivative (C (X - C a) * H + (Y - C (C b)) * H')) - aevalAeval x z H') < 1 := by
  have hx := artin_galois_le_lem_1170 P ha
  have hz := artin_galois_le_lem_1170 P hb
  constructor
  · convert P.1.map_add_lt (val_lt_lem_230 P ha (val_le_lem_2 P hx hz (derivCoeffDef_4 H))) (val_lt_lem_230 P hb (val_le_lem_2 P hx hz (derivCoeffDef_4 H'))) using 2
    simp only [artin_galois_eq_lem_9018, artin_galois_eq_lem_7852, coeff_eq_lem_902, deriv_eq_lem_814, deriv_coeff_eq_zero_lem_24, coeff_ne_zero_lem_30]
    simp
    ring
  · convert P.1.map_add_lt (val_lt_lem_230 P ha (val_le_lem_2 P hx hz (derivative H)))
      (val_lt_lem_230 P hb (val_le_lem_2 P hx hz (derivative H'))) using 2
    simp
    ring

theorem sum_mem_lem_398 (a b : K) (H H' : K[X][Y]) : aevalAeval x z (C (X - C a) * H + (Y - C (C b)) * H') =
    (x - algebraMap K L a) * aevalAeval x z H + (z - algebraMap K L b) * aevalAeval x z H' := by
  simp

theorem artin_galois_eq_lem_120 (P : CoreArithmeticNs226 K L) {a b : K} (ha : P.1 (x - algebraMap K L a) < 1) (hb : P.1 (z - algebraMap K L b) < 1)
    {p : K[X][Y]} (hp : P.1 (aevalAeval x z p) < 1) : ∃ H H' : K[X][Y], p = C (X - C a) * H + (Y - C (C b)) * H' := by
  obtain ⟨c, H, H', rfl⟩ := deriv_sum_eq_of_mvpoly_poly_lem_4 a b p
  have hx := artin_galois_le_lem_1170 P ha
  have hz := artin_galois_le_lem_1170 P hb
  have : c = 0 := by
    refine artin_galois_eq_lem_8752 P ?_ (by simpa using hp)
    convert P.1.map_add_lt (val_lt_lem_230 P ha (val_le_lem_2 P hx hz H)) (val_lt_lem_230 P hb (val_le_lem_2 P hx hz H')) using 2
    simp
    ring
  exact ⟨H, H', by simp [this]⟩

theorem artin_galois_iff_lem_536 (P : CoreArithmeticNs226 K L) {a b : L} (h : P.1 (a - b) < 1) : P.1 a = 1 ↔ P.1 b = 1 :=
  ⟨fun e => (P.1.map_eq_of_sub_lt (((P.1.map_sub_swap _ _).trans_lt h).trans_eq e.symm)).trans e,
    fun e => (P.1.map_eq_of_sub_lt (h.trans_eq e.symm)).trans e⟩

def cont_eventually_lem_24 (A : Subring L) (P : CoreArithmeticNs226 K L) : Subring L where
  carrier := {y | ∃ s ∈ A, P.1 s = 1 ∧ s * y ∈ A}
  mul_mem' := fun ⟨s, hs, e, m⟩ ⟨t, ht, e', m'⟩ => ⟨s * t, mul_mem hs ht, by simp [e, e'], by
    convert mul_mem m m' using 1; ring⟩
  add_mem' := fun ⟨s, hs, e, m⟩ ⟨t, ht, e', m'⟩ => ⟨s * t, mul_mem hs ht, by simp [e, e'], by
    convert add_mem (mul_mem ht m) (mul_mem hs m') using 1; ring⟩
  one_mem' := ⟨1, one_mem _, by simp, by simp⟩
  zero_mem' := ⟨1, one_mem _, by simp, by simp⟩
  neg_mem' := fun ⟨s, hs, e, m⟩ => ⟨s, hs, e, by simpa using m⟩

theorem artin_galois_mem_lem_766 {A : Subring L} {P : CoreArithmeticNs226 K L} {y : L} (h : y ∈ A) : y ∈ cont_eventually_lem_24 A P := ⟨1, one_mem _, by simp, by simpa⟩

theorem artin_galois_mem_lem_668 {A : Subring L} {P : CoreArithmeticNs226 K L} {y : L} (h : y ∈ cont_eventually_lem_24 A P) (e : P.1 y = 1) : y⁻¹ ∈ cont_eventually_lem_24 A P := by
  obtain ⟨s, hs, e', m⟩ := h
  have : y ≠ 0 := fun z => by simp [z] at e
  exact ⟨_, m, by simp [e, e'], by rwa [mul_inv_cancel_right₀ this]⟩

theorem core_arithmetic_mem_lem_34 (P : CoreArithmeticNs226 K L) (O : Subring L) (le : ∀ a ∈ O, P.1 a ≤ 1) (inv : ∀ a ∈ O, P.1 a = 1 → a⁻¹ ∈ O) {s : L}
    (s0 : s ≠ 0) (hs : P.1 s < 1) (gen : ∀ a ∈ O, P.1 a < 1 → a / s ∈ O) (n : ℕ) :
    ∀ p ∈ O, ∀ q ∈ O, q ≠ 0 → P.nat_deg_exists_lem q ≤ n → P.1 (p / q) ≤ 1 → p / q ∈ O := by
  induction n with
  | zero =>
    intro p hp q hq q0 o _
    rw [div_eq_mul_inv]
    exact mul_mem hp (inv q hq ((le q hq).eq_of_not_lt fun c => ((P.val_lt_lem_2 q0).2 c).not_ge (by simpa using o)))
  | succ n ih =>
    intro p hp q hq q0 o h
    rcases (le q hq).eq_or_lt with e | l
    · rw [div_eq_mul_inv]; exact mul_mem hp (inv q hq e)
    have lp : P.1 p < 1 := by
      have := val_lt_lem_230 P l h
      rwa [mul_div_cancel₀ _ q0] at this
    have e := P.artin_galois_ne_zero_lem_4 (div_ne_zero q0 s0) s0
    rw [div_mul_cancel₀ _ s0] at e
    have := (P.val_lt_lem_2 s0).2 hs
    rw [← div_div_div_cancel_right₀ s0] at h ⊢
    exact ih _ (gen p hp lp) _ (gen q hq l) (div_ne_zero q0 s0) (by omega) h

variable [IsAlgClosed K] [CoreArithmeticNs2252 K L]

theorem combinatorics_graph_prop_lem_1396 (P : CoreArithmeticNs226 K L) (A : Subring L) (le : ∀ a ∈ A, P.1 a ≤ 1) (hc : ∀ a, algebraMap K L a ∈ A)
    (hx : x ∈ A) (hz : z ∈ A) (tr : Transcendental K x) {G : K[X][Y]} (hG : aevalAeval x z G = 0)
    (matrix_linear_le_lem_2338 : P.1 (aevalAeval x z (mvpoly_poly_tot_deg_le_lem G)) = 1 ∨ P.1 (aevalAeval x z (derivative G)) = 1)
    (poly : ∀ a ∈ A, ∃ w ∈ A, P.1 w = 1 ∧ ∃ p : K[X][Y], w * a = aevalAeval x z p) {p q : L} (hp : p ∈ A) (hq : q ∈ A)
    (h : P.1 (p / q) ≤ 1) : p / q ∈ cont_eventually_lem_24 A P := by
  rcases eq_or_ne q 0 with rfl | q0
  · simp
  have ha := P.schemes_curves_le_lem_178 (le x hx)
  have hb := P.schemes_curves_le_lem_178 (le z hz)
  have mem : ∀ H : K[X][Y], aevalAeval x z H ∈ cont_eventually_lem_24 A P := fun H =>
    artin_galois_mem_lem_766 (artin_galois_mem_lem_720 (R := ⊤) (fun a _ => hc a) hx hz fun _ _ => trivial)
  have h_step_hyp_7516 : x - algebraMap K L (P.ev x) ≠ 0 := fun e => artin_galois_iff_lem_116.1 tr ⟨_, (sub_eq_zero.1 e).symm⟩
  obtain ⟨s, s0, hs, m, m'⟩ : ∃ s ≠ 0, P.1 s < 1 ∧ (x - algebraMap K L (P.ev x)) / s ∈ cont_eventually_lem_24 A P ∧
      (z - algebraMap K L (P.ev z)) / s ∈ cont_eventually_lem_24 A P := by
    obtain ⟨H, H', rfl⟩ := artin_galois_eq_lem_120 P ha hb (p := G) (by simp [hG])
    obtain ⟨d, d'⟩ := deriv_eq_lem_252 P ha hb H H'
    rw [artin_galois_iff_lem_536 P d, artin_galois_iff_lem_536 P d'] at matrix_linear_le_lem_2338
    rw [sum_mem_lem_398] at hG
    rcases matrix_linear_le_lem_2338 with e | e
    · have n : aevalAeval x z H ≠ 0 := fun c => by rw [c] at e; simp at e
      have h_lt_hyp_930 : z - algebraMap K L (P.ev z) ≠ 0 := fun c => by
        rw [c, zero_mul, add_zero] at hG; exact mul_ne_zero h_step_hyp_7516 n hG
      refine ⟨_, h_lt_hyp_930, hb, ?_, by rw [div_self h_lt_hyp_930]; exact one_mem _⟩
      convert neg_mem (mul_mem (mem H') (artin_galois_mem_lem_668 (mem H) e)) using 1
      field_simp
      linear_combination hG
    · have n : aevalAeval x z H' ≠ 0 := fun c => by rw [c] at e; simp at e
      refine ⟨_, h_step_hyp_7516, ha, by rw [div_self h_step_hyp_7516]; exact one_mem _, ?_⟩
      convert neg_mem (mul_mem (mem H) (artin_galois_mem_lem_668 (mem H') e)) using 1
      field_simp
      linear_combination hG
  refine core_arithmetic_mem_lem_34 P _ ?_ (fun a => artin_galois_mem_lem_668) s0 hs ?_ (P.nat_deg_exists_lem q).toNat _ (artin_galois_mem_lem_766 hp) _ (artin_galois_mem_lem_766 hq) q0
    (Int.self_le_toNat _) h
  · rintro a ⟨t, -, e, ht⟩
    simpa [e] using le _ ht
  · rintro a ⟨t, ht, e, core_arithmetic_prop_lem_2528⟩ l
    obtain ⟨w, hw, e', r, hr⟩ := poly _ core_arithmetic_prop_lem_2528
    obtain ⟨H, H', rfl⟩ := artin_galois_eq_lem_120 P ha hb (p := r) (by rw [← hr]; simpa [e, e'] using l)
    rw [sum_mem_lem_398] at hr
    have t0 : t ≠ 0 := fun c => by simp [c] at e
    have polynomial_rings_lt_lem_158 : w ≠ 0 := fun c => by simp [c] at e'
    convert mul_mem (mul_mem (add_mem (mul_mem m (mem H)) (mul_mem m' (mem H'))) (artin_galois_mem_lem_668 (artin_galois_mem_lem_766 hw) e'))
      (artin_galois_mem_lem_668 (artin_galois_mem_lem_766 ht) e) using 1
    field_simp
    linear_combination hr

theorem artin_galois_not_of_deriv_lem_2 (P : CoreArithmeticNs226 K L) (hx : P.1 x ≤ 1) (hz : P.1 z ≤ 1) (tr : Transcendental K x) {G : K[X][Y]}
    (hG : ∀ p, aevalAeval x z p = 0 ↔ G ∣ p) (poly : ∀ y, P.1 y ≤ 1 → ∃ p q : K[X][Y],
      P.1 (aevalAeval x z q) = 1 ∧ aevalAeval x z q * y = aevalAeval x z p)
    (h : P.1 (aevalAeval x z (mvpoly_poly_tot_deg_le_lem G)) < 1) (h' : P.1 (aevalAeval x z (derivative G)) < 1) : False := by
  have ha := P.schemes_curves_le_lem_178 hx
  have hb := P.schemes_curves_le_lem_178 hz
  have h_step_hyp_7516 : x - algebraMap K L (P.ev x) ≠ 0 := fun e => artin_galois_iff_lem_116.1 tr ⟨_, (sub_eq_zero.1 e).symm⟩
  have MatrixLinearNs1222 := (hG G).2 dvd_rfl
  have key : ∀ H H' : K[X][Y], (x - algebraMap K L (P.ev x)) * aevalAeval x z H +
      (z - algebraMap K L (P.ev z)) * aevalAeval x z H' = 0 →
      P.1 (aevalAeval x z H) ≠ 1 ∧ P.1 (aevalAeval x z H') ≠ 1 := fun H H' e => by
    rw [← sum_mem_lem_398, hG] at e
    obtain ⟨T, e⟩ := e
    obtain ⟨d, d'⟩ := deriv_eq_lem_252 P ha hb H H'
    rw [Ne, Ne, ← artin_galois_iff_lem_536 P d, ← artin_galois_iff_lem_536 P d', e, artin_galois_eq_lem_9018, coeff_eq_lem_902, derivative_mul]
    simp only [map_add (aevalAeval x z), map_mul (aevalAeval x z), MatrixLinearNs1222, zero_mul, add_zero]
    exact ⟨(val_lt_lem_230 P h (val_le_lem_2 P hx hz T)).ne, (val_lt_lem_230 P h' (val_le_lem_2 P hx hz T)).ne⟩
  rcases le_total (P.1 (z - algebraMap K L (P.ev z))) (P.1 (x - algebraMap K L (P.ev x))) with l | l
  · obtain ⟨p, q, e, r⟩ := poly (-(z - algebraMap K L (P.ev z)) / (x - algebraMap K L (P.ev x)))
      (by rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ l zero_le)
    exact (key p q (by rw [← r]; field_simp; ring)).2 e
  · have h_lt_hyp_930 : z - algebraMap K L (P.ev z) ≠ 0 := fun c => h_step_hyp_7516 (by simpa [c] using l)
    obtain ⟨p, q, e, r⟩ := poly (-(x - algebraMap K L (P.ev x)) / (z - algebraMap K L (P.ev z)))
      (by rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ l zero_le)
    exact (key q p (by rw [← r]; field_simp; ring)).1 e

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1330
