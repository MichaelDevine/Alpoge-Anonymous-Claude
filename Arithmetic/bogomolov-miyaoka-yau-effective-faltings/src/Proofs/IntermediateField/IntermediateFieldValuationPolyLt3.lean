import Proofs.IntermediateField.IntermediateFieldValuationPoly8

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs3036
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x z : L}

theorem aux_lt_lem_1035 (P : aux_sym_360 K L) {a b : L} (ha : P.1 a < 1) (hb : P.1 b ≤ 1) : P.1 (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' hb).trans_lt ha

theorem aux_lem_8247 (P : aux_sym_360 K L) {a b : K} (ha : P.1 (x - algebraMap K L a) < 1) (hb : P.1 (z - algebraMap K L b) < 1)
    (H H' : K[X][Y]) :
    P.1 (aevalAeval x z (aux_decl_278 (C (X - C a) * H + (Y - C (C b)) * H')) - aevalAeval x z H) < 1 ∧
      P.1 (aevalAeval x z (derivative (C (X - C a) * H + (Y - C (C b)) * H')) - aevalAeval x z H') < 1 := by
  have hx := le_of_alg_hom_lem_39 P ha
  have hz := le_of_alg_hom_lem_39 P hb
  constructor
  · convert P.1.map_add_lt (aux_lt_lem_1035 P ha (aux_lem_351 P hx hz (aux_sym_4726 H))) (aux_lt_lem_1035 P hb (aux_lem_351 P hx hz (aux_sym_4726 H'))) using 2
    simp only [eq_of_poly_lem_261, eq_of_poly_lem_231, eq_of_poly_lem_272, eq_of_poly_lem_284, eq_of_poly_lem_297, poly_eq_zero_lem_7]
    simp
    ring
  · convert P.1.map_add_lt (aux_lt_lem_1035 P ha (aux_lem_351 P hx hz (derivative H)))
      (aux_lt_lem_1035 P hb (aux_lem_351 P hx hz (derivative H'))) using 2
    simp
    ring

theorem aux_lem_6052 (a b : K) (H H' : K[X][Y]) : aevalAeval x z (C (X - C a) * H + (Y - C (C b)) * H') =
    (x - algebraMap K L a) * aevalAeval x z H + (z - algebraMap K L b) * aevalAeval x z H' := by
  simp

theorem poly_eq_of_alg_hom_lem (P : aux_sym_360 K L) {a b : K} (ha : P.1 (x - algebraMap K L a) < 1) (hb : P.1 (z - algebraMap K L b) < 1)
    {p : K[X][Y]} (hp : P.1 (aevalAeval x z p) < 1) : ∃ H H' : K[X][Y], p = C (X - C a) * H + (Y - C (C b)) * H' := by
  obtain ⟨c, H, H', rfl⟩ := aux_decl_174 a b p
  have hx := le_of_alg_hom_lem_39 P ha
  have hz := le_of_alg_hom_lem_39 P hb
  have : c = 0 := by
    refine eq_of_alg_hom_lem_251 P ?_ (by simpa using hp)
    convert P.1.map_add_lt (aux_lt_lem_1035 P ha (aux_lem_351 P hx hz H)) (aux_lt_lem_1035 P hb (aux_lem_351 P hx hz H')) using 2
    simp
    ring
  exact ⟨H, H', by simp [this]⟩

theorem aux_iff_lem_1370 (P : aux_sym_360 K L) {a b : L} (h : P.1 (a - b) < 1) : P.1 a = 1 ↔ P.1 b = 1 :=
  ⟨fun e => (P.1.map_eq_of_sub_lt (((P.1.map_sub_swap _ _).trans_lt h).trans_eq e.symm)).trans e,
    fun e => (P.1.map_eq_of_sub_lt (h.trans_eq e.symm)).trans e⟩

def aux_decl_951 (A : Subring L) (P : aux_sym_360 K L) : Subring L where
  carrier := {y | ∃ s ∈ A, P.1 s = 1 ∧ s * y ∈ A}
  mul_mem' := fun ⟨s, hs, e, m⟩ ⟨t, ht, e', m'⟩ => ⟨s * t, mul_mem hs ht, by simp [e, e'], by
    convert mul_mem m m' using 1; ring⟩
  add_mem' := fun ⟨s, hs, e, m⟩ ⟨t, ht, e', m'⟩ => ⟨s * t, mul_mem hs ht, by simp [e, e'], by
    convert add_mem (mul_mem ht m) (mul_mem hs m') using 1; ring⟩
  one_mem' := ⟨1, one_mem _, by simp, by simp⟩
  zero_mem' := ⟨1, one_mem _, by simp, by simp⟩
  neg_mem' := fun ⟨s, hs, e, m⟩ => ⟨s, hs, e, by simpa using m⟩

theorem mem_of_subring_lem_18 {A : Subring L} {P : aux_sym_360 K L} {y : L} (h : y ∈ A) : y ∈ aux_decl_951 A P := ⟨1, one_mem _, by simp, by simpa⟩

theorem mem_of_subring_lem_15 {A : Subring L} {P : aux_sym_360 K L} {y : L} (h : y ∈ aux_decl_951 A P) (e : P.1 y = 1) : y⁻¹ ∈ aux_decl_951 A P := by
  obtain ⟨s, hs, e', m⟩ := h
  have : y ≠ 0 := fun z => by simp [z] at e
  exact ⟨_, m, by simp [e, e'], by rwa [mul_inv_cancel_right₀ this]⟩

theorem aux_lem_535 (P : aux_sym_360 K L) (O : Subring L) (le : ∀ a ∈ O, P.1 a ≤ 1) (inv : ∀ a ∈ O, P.1 a = 1 → a⁻¹ ∈ O) {s : L}
    (s0 : s ≠ 0) (hs : P.1 s < 1) (gen : ∀ a ∈ O, P.1 a < 1 → a / s ∈ O) (n : ℕ) :
    ∀ p ∈ O, ∀ q ∈ O, q ≠ 0 → P.aux_sym_61 q ≤ n → P.1 (p / q) ≤ 1 → p / q ∈ O := by
  induction n with
  | zero =>
    intro p hp q hq q0 o _
    rw [div_eq_mul_inv]
    exact mul_mem hp (inv q hq ((le q hq).eq_of_not_lt fun c => ((P.aux_lem_281 q0).2 c).not_ge (by simpa using o)))
  | succ n ih =>
    intro p hp q hq q0 o h
    rcases (le q hq).eq_or_lt with e | l
    · rw [div_eq_mul_inv]; exact mul_mem hp (inv q hq e)
    have lp : P.1 p < 1 := by
      have := aux_lt_lem_1035 P l h
      rwa [mul_div_cancel₀ _ q0] at this
    have e := P.aux_lem_136 (div_ne_zero q0 s0) s0
    rw [div_mul_cancel₀ _ s0] at e
    have := (P.aux_lem_281 s0).2 hs
    rw [← div_div_div_cancel_right₀ s0] at h ⊢
    exact ih _ (gen p hp lp) _ (gen q hq l) (div_ne_zero q0 s0) (by omega) h

variable [IsAlgClosed K] [aux_sym_6047 K L]

theorem aux_lem_28003 (P : aux_sym_360 K L) (A : Subring L) (le : ∀ a ∈ A, P.1 a ≤ 1) (hc : ∀ a, algebraMap K L a ∈ A)
    (hx : x ∈ A) (hz : z ∈ A) (tr : Transcendental K x) {G : K[X][Y]} (hG : aevalAeval x z G = 0)
    (aux_sym_10448 : P.1 (aevalAeval x z (aux_decl_278 G)) = 1 ∨ P.1 (aevalAeval x z (derivative G)) = 1)
    (poly : ∀ a ∈ A, ∃ w ∈ A, P.1 w = 1 ∧ ∃ p : K[X][Y], w * a = aevalAeval x z p) {p q : L} (hp : p ∈ A) (hq : q ∈ A)
    (h : P.1 (p / q) ≤ 1) : p / q ∈ aux_decl_951 A P := by
  rcases eq_or_ne q 0 with rfl | q0
  · simp
  have ha := P.aux_lem_12156 (le x hx)
  have hb := P.aux_lem_12156 (le z hz)
  have mem : ∀ H : K[X][Y], aevalAeval x z H ∈ aux_decl_951 A P := fun H =>
    mem_of_subring_lem_18 (aux_mem_lem_1421 (R := ⊤) (fun a _ => hc a) hx hz fun _ _ => trivial)
  have h_step_6593 : x - algebraMap K L (P.ev x) ≠ 0 := fun e => alg_hom_iff_lem_7.1 tr ⟨_, (sub_eq_zero.1 e).symm⟩
  obtain ⟨s, s0, hs, m, m'⟩ : ∃ s ≠ 0, P.1 s < 1 ∧ (x - algebraMap K L (P.ev x)) / s ∈ aux_decl_951 A P ∧
      (z - algebraMap K L (P.ev z)) / s ∈ aux_decl_951 A P := by
    obtain ⟨H, H', rfl⟩ := poly_eq_of_alg_hom_lem P ha hb (p := G) (by simp [hG])
    obtain ⟨d, d'⟩ := aux_lem_8247 P ha hb H H'
    rw [aux_iff_lem_1370 P d, aux_iff_lem_1370 P d'] at aux_sym_10448
    rw [aux_lem_6052] at hG
    rcases aux_sym_10448 with e | e
    · have n : aevalAeval x z H ≠ 0 := fun c => by rw [c] at e; simp at e
      have h_step_23458 : z - algebraMap K L (P.ev z) ≠ 0 := fun c => by
        rw [c, zero_mul, add_zero] at hG; exact mul_ne_zero h_step_6593 n hG
      refine ⟨_, h_step_23458, hb, ?_, by rw [div_self h_step_23458]; exact one_mem _⟩
      convert neg_mem (mul_mem (mem H') (mem_of_subring_lem_15 (mem H) e)) using 1
      field_simp
      linear_combination hG
    · have n : aevalAeval x z H' ≠ 0 := fun c => by rw [c] at e; simp at e
      refine ⟨_, h_step_6593, ha, by rw [div_self h_step_6593]; exact one_mem _, ?_⟩
      convert neg_mem (mul_mem (mem H) (mem_of_subring_lem_15 (mem H') e)) using 1
      field_simp
      linear_combination hG
  refine aux_lem_535 P _ ?_ (fun a => mem_of_subring_lem_15) s0 hs ?_ (P.aux_sym_61 q).toNat _ (mem_of_subring_lem_18 hp) _ (mem_of_subring_lem_18 hq) q0
    (Int.self_le_toNat _) h
  · rintro a ⟨t, -, e, ht⟩
    simpa [e] using le _ ht
  · rintro a ⟨t, ht, e, aux_sym_7163⟩ l
    obtain ⟨w, hw, e', r, hr⟩ := poly _ aux_sym_7163
    obtain ⟨H, H', rfl⟩ := poly_eq_of_alg_hom_lem P ha hb (p := r) (by rw [← hr]; simpa [e, e'] using l)
    rw [aux_lem_6052] at hr
    have t0 : t ≠ 0 := fun c => by simp [c] at e
    have aux_sym_6643 : w ≠ 0 := fun c => by simp [c] at e'
    convert mul_mem (mul_mem (add_mem (mul_mem m (mem H)) (mul_mem m' (mem H'))) (mem_of_subring_lem_15 (mem_of_subring_lem_18 hw) e'))
      (mem_of_subring_lem_15 (mem_of_subring_lem_18 ht) e) using 1
    field_simp
    linear_combination hr

theorem of_poly_lem_240 (P : aux_sym_360 K L) (hx : P.1 x ≤ 1) (hz : P.1 z ≤ 1) (tr : Transcendental K x) {G : K[X][Y]}
    (hG : ∀ p, aevalAeval x z p = 0 ↔ G ∣ p) (poly : ∀ y, P.1 y ≤ 1 → ∃ p q : K[X][Y],
      P.1 (aevalAeval x z q) = 1 ∧ aevalAeval x z q * y = aevalAeval x z p)
    (h : P.1 (aevalAeval x z (aux_decl_278 G)) < 1) (h' : P.1 (aevalAeval x z (derivative G)) < 1) : False := by
  have ha := P.aux_lem_12156 hx
  have hb := P.aux_lem_12156 hz
  have h_step_6593 : x - algebraMap K L (P.ev x) ≠ 0 := fun e => alg_hom_iff_lem_7.1 tr ⟨_, (sub_eq_zero.1 e).symm⟩
  have aux_sym_4746 := (hG G).2 dvd_rfl
  have key : ∀ H H' : K[X][Y], (x - algebraMap K L (P.ev x)) * aevalAeval x z H +
      (z - algebraMap K L (P.ev z)) * aevalAeval x z H' = 0 →
      P.1 (aevalAeval x z H) ≠ 1 ∧ P.1 (aevalAeval x z H') ≠ 1 := fun H H' e => by
    rw [← aux_lem_6052, hG] at e
    obtain ⟨T, e⟩ := e
    obtain ⟨d, d'⟩ := aux_lem_8247 P ha hb H H'
    rw [Ne, Ne, ← aux_iff_lem_1370 P d, ← aux_iff_lem_1370 P d', e, eq_of_poly_lem_261, eq_of_poly_lem_272, derivative_mul]
    simp only [map_add (aevalAeval x z), map_mul (aevalAeval x z), aux_sym_4746, zero_mul, add_zero]
    exact ⟨(aux_lt_lem_1035 P h (aux_lem_351 P hx hz T)).ne, (aux_lt_lem_1035 P h' (aux_lem_351 P hx hz T)).ne⟩
  rcases le_total (P.1 (z - algebraMap K L (P.ev z))) (P.1 (x - algebraMap K L (P.ev x))) with l | l
  · obtain ⟨p, q, e, r⟩ := poly (-(z - algebraMap K L (P.ev z)) / (x - algebraMap K L (P.ev x)))
      (by rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ l zero_le)
    exact (key p q (by rw [← r]; field_simp; ring)).2 e
  · have h_step_23458 : z - algebraMap K L (P.ev z) ≠ 0 := fun c => h_step_6593 (by simpa [c] using l)
    obtain ⟨p, q, e, r⟩ := poly (-(x - algebraMap K L (P.ev x)) / (z - algebraMap K L (P.ev z)))
      (by rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ l zero_le)
    exact (key q p (by rw [← r]; field_simp; ring)).1 e

end aux_sym_5167.AuxNs99.AuxNs3036
