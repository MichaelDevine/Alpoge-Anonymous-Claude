import Proofs.Scheme.SchemeValuationDerivationEq

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

def aux_sym_8258 {B : Type} [CommRing B] (al Q w u : B) : B :=
  Q ^ 4 + 4 * al * w * Q ^ 3 + (6 * al ^ 2 * w ^ 2 - 4 * u ^ 2) * Q ^ 2 + (4 * al ^ 3 * w ^ 3 - 8 * al * w * u ^ 2) * Q

theorem aux_lem_18123 {B : Type} [CommRing B] (x t z aux_sym_7014 aux_sym_619 al : B) (eq : x ^ 8 + 1 = t ^ 8 + z ^ 8) (h1 : aux_sym_7014 ^ 8 = -1)
    (h2 : aux_sym_619 ^ 8 = -1) (ha : al ^ 4 = 2) :
    aux_sym_8258 al (x ^ 2 + (aux_sym_7014 * t) ^ 2 - al * (z * aux_sym_619)) (z * aux_sym_619) (x * (aux_sym_7014 * t)) =
      aux_sym_8258 al (z ^ 2 + aux_sym_619 ^ 2 - al * (x * (aux_sym_7014 * t))) (x * (aux_sym_7014 * t)) (z * aux_sym_619) := by
  unfold aux_sym_8258
  linear_combination eq + t ^ 8 * h1 - h2 - ((z * aux_sym_619) ^ 4 - (x * (aux_sym_7014 * t)) ^ 4) * ha

theorem aux_lem_19707 {F : Type} [Field F] (a : Fin 4 → F) (h3 : a 3 = 1) (aux_sym_7014 aux_sym_619 al : F) (h1 : aux_sym_7014 ^ 8 = -1)
    (h2 : aux_sym_619 ^ 8 = -1) (ha : al ^ 4 = 2) (aux_sym_1323 : a 0 ^ 2 + (aux_sym_7014 * a 1) ^ 2 - al * (a 2 * aux_sym_619) = 0)
    (aux_sym_1492 : a 2 ^ 2 + aux_sym_619 ^ 2 - al * (a 0 * (aux_sym_7014 * a 1)) = 0) : auxDef_8992 (aux_sym_10853 a) := by
  refine ⟨1, al, a 0, aux_sym_7014 * a 1, a 2, aux_sym_619, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [aux_sym_10853]
  · simp [aux_sym_10853, mul_pow, h1]
  · simp [aux_sym_10853]
  · simp [aux_sym_10853, h2, h3]
  · linear_combination aux_sym_1323
  · linear_combination aux_sym_1492

section
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [aux_sym_10736 K t]
local notation "A" => aux_sym_3833 K t
local notation "T" => aux_decl_268 K t

theorem aux_eq_lem_3469 {z : A} (hz : z ^ 8 = -1) : aux_sym_6 z = 1 := by
  have := congrArg aux_sym_6 hz
  rw [aux_lem_21375, aux_eq_lem_9090, aux_eq_lem_4886] at this
  exact (pow_eq_one_iff_of_nonneg (aux_sym_3290 z) (by norm_num)).1 this

theorem aux_lt_lem_757 (C : aux_sym_190 K t) {al : A} (ha : al ^ 4 = 2) : aux_sym_6 al ^ 4 = 1 / 2 ∧ 0 < aux_sym_6 al ∧ 1 / 2 < aux_sym_6 al ^ 2 := by
  have aux_sym_9858 : aux_sym_6 al ^ 4 = 1 / 2 := by rw [← aux_lem_21375, ha, C.aux_sym_6544]
  have s0 : 0 < aux_sym_6 al := by
    rcases (aux_sym_3290 al).lt_or_eq with h | h
    · exact h
    · rw [← h] at aux_sym_9858; norm_num at aux_sym_9858
  have s1 := aux_lem_8509 al
  refine ⟨aux_sym_9858, s0, ?_⟩
  by_contra h
  push_neg at h
  nlinarith [sq_nonneg (aux_sym_6 al), mul_nonneg (sq_nonneg (aux_sym_6 al)) (sub_nonneg.2 h)]

theorem aux_eq_lem_14448 (C : aux_sym_190 K t) (hx : aux_sym_6 (C.x - T) < 1) (hz : aux_sym_6 (C.z - 1) < 1) (R : aux_sym_22 K t) (v : R.V) :
    R.ρ v C.x = R.T v ∧ R.ρ v C.z = 1 := by
  have a := R.z hx v
  have b := R.z hz v
  rw [map_sub] at a
  rw [map_sub, map_one] at b
  exact ⟨sub_eq_zero.1 a, sub_eq_zero.1 b⟩

theorem aux_sym_6323 (C : aux_sym_190 K t) {aux_sym_7014 aux_sym_619 al aux_sym_4884 aux_sym_6486 : A} (c1 : aux_sym_10149 aux_sym_7014) (c2 : aux_sym_10149 aux_sym_619) (aux_sym_741 : aux_sym_10149 al)
    (h1 : aux_sym_7014 ^ 8 = -1) (h2 : aux_sym_619 ^ 8 = -1) (ha : al ^ 4 = 2) (hx : aux_sym_6 (C.x - T) < 1) (hz : aux_sym_6 (C.z - 1) < 1)
    (e1 : aux_sym_4884 = C.x ^ 2 + (aux_sym_7014 * T) ^ 2 - al * (C.z * aux_sym_619)) (e2 : aux_sym_6486 = C.z ^ 2 + aux_sym_619 ^ 2 - al * (C.x * (aux_sym_7014 * T)))
    (aux_sym_8407 : aux_sym_6 aux_sym_4884 < aux_sym_6 (2 * al)) (aux_sym_6691 : aux_sym_6 aux_sym_6486 < aux_sym_6 (2 * al)) : aux_sym_4884 = 0 ∧ aux_sym_6486 = 0 := by
  have aux_sym_5889 := C.aux_sym_5889
  have aux_sym_9587 := C.aux_sym_9587
  have g1 : aux_sym_4202 2 aux_sym_4884 := by rw [e1]; gg
  have g2 : aux_sym_4202 2 aux_sym_6486 := by rw [e2]; gg
  have e := aux_lem_18123 C.x T C.z aux_sym_7014 aux_sym_619 al C.eq h1 h2 ha
  rw [← e1, ← e2] at e
  obtain ⟨aux_sym_9858, s0, aux_sym_4074⟩ := aux_lt_lem_757 C ha
  have aux_sym_3207 : aux_sym_6 (2 * al) = aux_sym_6 al / 2 := by rw [(aux_sym_10149.aux_sym_121 2).aux_lem_30898, C.aux_sym_6544]; ring
  by_contra aux_sym_8036
  obtain ⟨π, aux_sym_3453, hπ⟩ := aux_lem_11678 aux_sym_4884 aux_sym_6486
  have hp : 0 < aux_sym_6 π := by
    rw [hπ]
    by_cases aux_sym_1323 : aux_sym_4884 = 0
    · exact (aux_sym_10510 fun aux_sym_1492 => aux_sym_8036 ⟨aux_sym_1323, aux_sym_1492⟩).trans_le (le_max_right _ _)
    · exact (aux_sym_10510 aux_sym_1323).trans_le (le_max_left _ _)
  have h_step_47251 : π ≠ 0 := aux_ne_zero_lem_888 hp
  have hm : aux_sym_6 π < aux_sym_6 al / 2 := by rw [hπ, ← aux_sym_3207]; exact max_lt aux_sym_8407 aux_sym_6691
  obtain ⟨aux_sym_1323, aux_sym_2347, -, h_step_28738⟩ := aux_sym_3453.aux_sym_148 ((le_max_left _ _).trans_eq hπ.symm : aux_sym_6 aux_sym_4884 ≤ aux_sym_6 π)
  obtain ⟨aux_sym_1492, aux_sym_7377, -, h_step_18537⟩ := aux_sym_3453.aux_sym_148 ((le_max_right _ _).trans_eq hπ.symm : aux_sym_6 aux_sym_6486 ≤ aux_sym_6 π)
  have key : (2 ^ 2 * al ^ 3 * π) * ((C.z * aux_sym_619) ^ 3 * aux_sym_1323 - (C.x * (aux_sym_7014 * T)) ^ 3 * aux_sym_1492) =
      -((2 ^ 3 * al * π) * ((C.x * (aux_sym_7014 * T)) * (C.z * aux_sym_619) ^ 2 * aux_sym_1492 - (C.z * aux_sym_619) * (C.x * (aux_sym_7014 * T)) ^ 2 * aux_sym_1323) +
        (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * aux_sym_619) ^ 2 * aux_sym_1323 ^ 2 - (C.x * (aux_sym_7014 * T)) ^ 2 * aux_sym_1492 ^ 2)) +
        (2 ^ 2 * π ^ 2) * ((C.z * aux_sym_619) ^ 2 * aux_sym_1492 ^ 2 - (C.x * (aux_sym_7014 * T)) ^ 2 * aux_sym_1323 ^ 2) +
        (2 ^ 2 * al * π ^ 3) * ((C.z * aux_sym_619) * aux_sym_1323 ^ 3 - (C.x * (aux_sym_7014 * T)) * aux_sym_1492 ^ 3) +
        π ^ 4 * (aux_sym_1323 ^ 4 - aux_sym_1492 ^ 4)) := by
    rw [aux_sym_2347, aux_sym_7377] at e
    unfold aux_sym_8258 at e
    linear_combination e
  have h_step_8279 : aux_sym_10149 (2 ^ 2 * al ^ 3 * π) := (((aux_sym_10149.aux_sym_121 2).pow 2).mul (aux_sym_741.pow 3)).mul aux_sym_3453
  have aux_sym_10046 : aux_sym_6 (2 ^ 2 * al ^ 3 * π) = aux_sym_6 al ^ 3 * aux_sym_6 π / 4 := by
    rw [(((aux_sym_10149.aux_sym_121 2).pow 2).mul (aux_sym_741.pow 3)).aux_lem_30898, ((aux_sym_10149.aux_sym_121 2).pow 2).aux_lem_30898, aux_lem_21375, aux_lem_21375, C.aux_sym_6544]; ring
  have t1 : ∀ g, aux_sym_6 ((2 ^ 3 * al * π) * g) < aux_sym_6 al ^ 3 * aux_sym_6 π / 4 := fun g => by
    refine (aux_le_lem_6500 _ _).trans_lt ?_
    rw [(((aux_sym_10149.aux_sym_121 2).pow 3).mul aux_sym_741).aux_lem_30898, ((aux_sym_10149.aux_sym_121 2).pow 3).aux_lem_30898, aux_lem_21375, C.aux_sym_6544]
    nlinarith [mul_pos (mul_pos s0 hp) (sub_pos.2 aux_sym_4074)]
  have t2 : ∀ g, aux_sym_6 ((2 * al ^ 2 * π ^ 2) * g) < aux_sym_6 al ^ 3 * aux_sym_6 π / 4 := fun g => by
    refine (aux_le_lem_6500 _ _).trans_lt ?_
    rw [((aux_sym_10149.aux_sym_121 2).mul (aux_sym_741.pow 2)).aux_lem_30898, (aux_sym_10149.aux_sym_121 2).aux_lem_30898, aux_lem_21375, aux_lem_21375, C.aux_sym_6544]
    nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp) (by linarith : (0 : ℝ) < aux_sym_6 al - 2 * aux_sym_6 π)]
  have aux_sym_9222 : ∀ g, aux_sym_6 ((2 ^ 2 * π ^ 2) * g) < aux_sym_6 al ^ 3 * aux_sym_6 π / 4 := fun g => by
    refine (aux_le_lem_6500 _ _).trans_lt ?_
    rw [((aux_sym_10149.aux_sym_121 2).pow 2).aux_lem_30898, aux_lem_21375, aux_lem_21375, C.aux_sym_6544]
    have : aux_sym_6 π < aux_sym_6 al ^ 3 := by nlinarith [mul_pos s0 (sub_pos.2 aux_sym_4074)]
    nlinarith [mul_pos hp (sub_pos.2 this)]
  have aux_sym_8421 : ∀ g, aux_sym_6 ((2 ^ 2 * al * π ^ 3) * g) < aux_sym_6 al ^ 3 * aux_sym_6 π / 4 := fun g => by
    refine (aux_le_lem_6500 _ _).trans_lt ?_
    rw [(((aux_sym_10149.aux_sym_121 2).pow 2).mul aux_sym_741).aux_lem_30898, ((aux_sym_10149.aux_sym_121 2).pow 2).aux_lem_30898, aux_lem_21375, aux_lem_21375, C.aux_sym_6544]
    nlinarith [mul_pos (mul_pos s0 hp) (mul_pos (by linarith : (0 : ℝ) < aux_sym_6 al - aux_sym_6 π)
      (by linarith : (0 : ℝ) < aux_sym_6 al + aux_sym_6 π))]
  have aux_sym_9739 : ∀ g, aux_sym_6 (π ^ 4 * g) < aux_sym_6 al ^ 3 * aux_sym_6 π / 4 := fun g => by
    refine (aux_le_lem_6500 _ _).trans_lt ?_
    rw [aux_lem_21375]
    have hd : (0 : ℝ) < aux_sym_6 al / 2 - aux_sym_6 π := by linarith
    nlinarith [pow_pos hp 4, mul_pos (pow_pos hp 3) hd, mul_pos (pow_pos hp 2) (pow_pos hd 2), mul_pos hp (pow_pos hd 3)]
  have hw : aux_sym_6 ((C.z * aux_sym_619) ^ 3 * aux_sym_1323 - (C.x * (aux_sym_7014 * T)) ^ 3 * aux_sym_1492) < 1 := by
    refine h_step_8279.aux_sym_9148 ?_
    rw [key, aux_eq_lem_9090, aux_sym_10046]
    exact aux_lt_lem_234 (aux_lt_lem_234 (aux_lt_lem_234 (aux_lt_lem_234 (t1 _) (t2 _)) (aux_sym_9222 _)) (aux_sym_8421 _)) (aux_sym_9739 _)
  obtain ⟨R, -, -, r1, r2⟩ := C.red [(2, aux_sym_1323), (2, aux_sym_1492)] ⟨h_step_28738 2 g1, h_step_18537 2 g2⟩
  have aux_sym_3395 : ∀ v, R.ρ v aux_sym_1323 = 0 ∧ R.ρ v aux_sym_1492 = 0 := fun v => by
    have e0 := R.z hw v
    obtain ⟨ex, aux_sym_3994⟩ := aux_eq_lem_14448 C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, aux_sym_3994, one_mul] at e0
    have n1 : R.ρ v aux_sym_7014 ≠ 0 := R.nz c1 (aux_eq_lem_3469 h1) v
    have aux_sym_6544 : R.ρ v aux_sym_619 ≠ 0 := R.nz c2 (aux_eq_lem_3469 h2) v
    have aux_sym_5270 := AuxStruct114.aux_sym_256 (y := R.ρ v aux_sym_619 ^ 3 * R.ρ v aux_sym_1323) (x := R.ρ v aux_sym_7014 ^ 3 * R.ρ v aux_sym_1492) (R.aux_sym_2812 v) (AuxStruct114.aux_sym_1867 6)
      ((AuxStruct114.H.aux_sym_135 (pow_mem (aux_sym_22.aux_sym_135 (R := R) c1 v) 3)).mul (r2.1 v))
      ((AuxStruct114.H.aux_sym_135 (pow_mem (aux_sym_22.aux_sym_135 (R := R) c2 v) 3)).mul (r1.1 v)) (by linear_combination e0) (by norm_num)
    have aux_sym_5555 : R.ρ v aux_sym_1492 = 0 := (mul_eq_zero.1 aux_sym_5270).resolve_left (pow_ne_zero 3 n1)
    rw [aux_sym_5555, mul_zero, sub_zero] at e0
    exact ⟨(mul_eq_zero.1 e0).resolve_left (pow_ne_zero 3 aux_sym_6544), aux_sym_5555⟩
  have l1 : aux_sym_6 aux_sym_4884 < aux_sym_6 π := by rw [aux_sym_2347]; exact aux_sym_3453.aux_sym_117 h_step_47251 ((R.ker aux_sym_1323).2 fun v => (aux_sym_3395 v).1)
  have aux_sym_1247 : aux_sym_6 aux_sym_6486 < aux_sym_6 π := by rw [aux_sym_7377]; exact aux_sym_3453.aux_sym_117 h_step_47251 ((R.ker aux_sym_1492).2 fun v => (aux_sym_3395 v).2)
  have := max_lt l1 aux_sym_1247
  rw [← hπ] at this
  exact lt_irrefl _ this

theorem aux_eq_lem_2919 (C : aux_sym_190 K t) {aux_sym_7014 aux_sym_619 : A} (c1 : aux_sym_10149 aux_sym_7014) (c2 : aux_sym_10149 aux_sym_619) (h1 : aux_sym_7014 ^ 8 = -1) (h2 : aux_sym_619 ^ 8 = -1)
    (hx : aux_sym_6 (C.x - T) < 1) (hz : aux_sym_6 (C.z - 1) < 1) :
    aux_sym_6 (C.z * aux_sym_619) = 1 ∧ aux_sym_6 (C.x * (aux_sym_7014 * T)) = 1 := by
  constructor
  · have := C.aux_decl_445 (u := C.z * aux_sym_619) (g := 1) fun R v => by
      rw [map_mul, (aux_eq_lem_14448 C hx hz R v).2, one_mul]; exact R.nz c2 (aux_eq_lem_3469 h2) v
    simpa [aux_eq_lem_4886] using this
  · have := C.aux_decl_445 (u := C.x * (aux_sym_7014 * T)) (g := 1) fun R v => by
      rw [map_mul, map_mul, (aux_eq_lem_14448 C hx hz R v).1]
      exact mul_ne_zero (AuxStruct114.aux_lem_4187 (R.aux_sym_2812 v)) (mul_ne_zero (R.nz c1 (aux_eq_lem_3469 h1) v) (AuxStruct114.aux_lem_4187 (R.aux_sym_2812 v)))
    simpa [aux_eq_lem_4886] using this

theorem aux_lt_lem_181 {π Q e w : A} (aux_sym_3453 : aux_sym_10149 π) (ce : aux_sym_10149 e) (hw : aux_sym_6 w = 1) (hQ : aux_sym_6 Q ≤ aux_sym_6 π)
    (h : aux_sym_6 (Q - e * w) < aux_sym_6 π) : ∃ q f, Q = π * q ∧ e = π * f ∧ aux_sym_10149 f ∧ aux_sym_6 (q - f * w) < 1 := by
  have he : aux_sym_6 e ≤ aux_sym_6 π := by
    have : aux_sym_6 (e * w) ≤ aux_sym_6 π := by
      have := aux_le_lem_8268 hQ h.le
      rwa [sub_sub_cancel] at this
    rwa [ce.aux_lem_30898, hw, mul_one] at this
  obtain ⟨f, rfl, cf, -⟩ := aux_sym_3453.aux_sym_148 he
  obtain ⟨q, rfl, -, -⟩ := aux_sym_3453.aux_sym_148 hQ
  refine ⟨q, f, rfl, rfl, cf ce, aux_sym_3453.aux_sym_9148 ?_⟩
  rw [show π * (q - f * w) = π * q - π * f * w by ring]
  exact h

theorem aux_lt_lem_650 {s m : ℝ} (s0 : 0 < s) (aux_sym_4074 : 1 / 2 < s ^ 2) (aux_sym_9858 : s ^ 4 = 1 / 2) (hp : s / 2 < m)
    (aux_sym_4595 : 2 * s * m < 1) (m1 : m ≤ 1) :
    (1 / 2) ^ 2 * s ^ 3 * m < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 3 * s * m < s ^ 2 * m ^ 2 / 2 ∧
      (1 / 2) ^ 2 * m ^ 2 < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 2 * s * m ^ 3 < s ^ 2 * m ^ 2 / 2 ∧
      m ^ 4 < s ^ 2 * m ^ 2 / 2 := by
  have hp0 : 0 < m := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp0) (by linarith : (0 : ℝ) < 2 * m - s)]
  · have : 0 < 4 * s * m - 1 := by nlinarith [mul_pos s0 (by linarith : (0 : ℝ) < m - s / 2)]
    nlinarith [mul_pos (mul_pos s0 hp0) this]
  · nlinarith [mul_pos (pow_pos hp0 2) (sub_pos.2 aux_sym_4074)]
  · have s1 : s ≤ 1 := by nlinarith
    have : 0 < 2 * s - m := by nlinarith
    nlinarith [mul_pos (mul_pos s0 (pow_pos hp0 2)) this]
  · have h_step_15217 : 2 * m ^ 2 < s ^ 2 := by
      nlinarith [mul_pos (pow_pos s0 2) (pow_pos hp0 2), mul_pos (mul_pos s0 hp0) (by linarith : (0 : ℝ) < 1 - 2 * s * m)]
    nlinarith [mul_pos (pow_pos hp0 2) (by linarith : (0 : ℝ) < s ^ 2 - 2 * m ^ 2)]

theorem aux_lem_6149 (C : aux_sym_190 K t) {aux_sym_7014 aux_sym_619 al e1 e2 : A} (c1 : aux_sym_10149 aux_sym_7014) (c2 : aux_sym_10149 aux_sym_619) (aux_sym_741 : aux_sym_10149 al) (h_step_10781 : aux_sym_10149 e1)
    (h_step_41612 : aux_sym_10149 e2) (h1 : aux_sym_7014 ^ 8 = -1) (h2 : aux_sym_619 ^ 8 = -1) (ha : al ^ 4 = 2) (hx : aux_sym_6 (C.x - T) < 1)
    (hz : aux_sym_6 (C.z - 1) < 1) (aux_sym_8407 : aux_sym_6 (al * e1) < aux_sym_6 (2 : A)) (aux_sym_6691 : aux_sym_6 (al * e2) < aux_sym_6 (2 : A))
    (r1 : aux_sym_6 (C.x ^ 2 + (aux_sym_7014 * T) ^ 2 - al * (C.z * aux_sym_619) - e1 * (C.z * aux_sym_619)) < aux_sym_6 (2 * al))
    (r2 : aux_sym_6 (C.z ^ 2 + aux_sym_619 ^ 2 - al * (C.x * (aux_sym_7014 * T)) - e2 * (C.x * (aux_sym_7014 * T))) < aux_sym_6 (2 * al)) :
    ∃ aux_sym_3055 aux_sym_2416 : A, aux_sym_10149 aux_sym_3055 ∧ aux_sym_10149 aux_sym_2416 ∧ aux_sym_3055 ^ 8 = -1 ∧ aux_sym_2416 ^ 8 = -1 ∧ C.x ^ 2 + (aux_sym_3055 * T) ^ 2 - al * (C.z * aux_sym_2416) = 0 ∧
      C.z ^ 2 + aux_sym_2416 ^ 2 - al * (C.x * (aux_sym_3055 * T)) = 0 := by
  have aux_sym_5889 := C.aux_sym_5889
  have aux_sym_9587 := C.aux_sym_9587
  obtain ⟨aux_sym_9858, s0, aux_sym_4074⟩ := aux_lt_lem_757 C ha
  have aux_sym_3207 : aux_sym_6 (2 * al) = aux_sym_6 al / 2 := by rw [(aux_sym_10149.aux_sym_121 2).aux_lem_30898, C.aux_sym_6544]; ring
  have h_step_5387 : aux_sym_10149 (2 * al) := (aux_sym_10149.aux_sym_121 2).mul aux_sym_741
  have s1 : aux_sym_6 al < 1 := by nlinarith [aux_lem_8509 al]
  obtain ⟨h_step_46635, aux_sym_6170⟩ := aux_eq_lem_2919 C c1 c2 h1 h2 hx hz
  set aux_sym_4884 := C.x ^ 2 + (aux_sym_7014 * T) ^ 2 - al * (C.z * aux_sym_619) with h_step_45687
  set aux_sym_6486 := C.z ^ 2 + aux_sym_619 ^ 2 - al * (C.x * (aux_sym_7014 * T)) with h_step_15349
  have g1 : aux_sym_4202 2 aux_sym_4884 := by rw [h_step_45687]; gg
  have g2 : aux_sym_4202 2 aux_sym_6486 := by rw [h_step_15349]; gg
  have e := aux_lem_18123 C.x T C.z aux_sym_7014 aux_sym_619 al C.eq h1 h2 ha
  rw [← h_step_45687, ← h_step_15349] at e
  have h_step_15417 : aux_sym_6 e1 < 1 / (2 * aux_sym_6 al) := by
    rw [aux_sym_741.aux_lem_30898, C.aux_sym_6544] at aux_sym_8407; rw [lt_div_iff₀ (by positivity)]; linarith
  have h_step_36734 : aux_sym_6 e2 < 1 / (2 * aux_sym_6 al) := by
    rw [aux_sym_741.aux_lem_30898, C.aux_sym_6544] at aux_sym_6691; rw [lt_div_iff₀ (by positivity)]; linarith
  have aux_sym_1386 : aux_sym_6 aux_sym_4884 < 1 / (2 * aux_sym_6 al) := by
    have : aux_sym_6 (e1 * (C.z * aux_sym_619)) < 1 / (2 * aux_sym_6 al) := by rw [h_step_10781.aux_lem_30898, h_step_46635, mul_one]; exact h_step_15417
    have hh := aux_lt_lem_234 (r1.trans_le (by rw [aux_sym_3207]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  have aux_sym_5010 : aux_sym_6 aux_sym_6486 < 1 / (2 * aux_sym_6 al) := by
    have : aux_sym_6 (e2 * (C.x * (aux_sym_7014 * T))) < 1 / (2 * aux_sym_6 al) := by rw [h_step_41612.aux_lem_30898, aux_sym_6170, mul_one]; exact h_step_36734
    have hh := aux_lt_lem_234 (r2.trans_le (by rw [aux_sym_3207]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  rcases lt_trichotomy (max (aux_sym_6 aux_sym_4884) (aux_sym_6 aux_sym_6486)) (aux_sym_6 (2 * al)) with hM | hM | hM
  · obtain ⟨a1, a2⟩ := aux_sym_6323 C c1 c2 aux_sym_741 h1 h2 ha hx hz h_step_45687 h_step_15349 ((le_max_left _ _).trans_lt hM)
      ((le_max_right _ _).trans_lt hM)
    exact ⟨aux_sym_7014, aux_sym_619, c1, c2, h1, h2, a1, a2⟩
  ·
    obtain ⟨aux_sym_1323, f1, aux_sym_2347, -, h_step_3724, d1⟩ := aux_lt_lem_181 h_step_5387 h_step_10781 h_step_46635 ((le_max_left _ _).trans_eq hM) r1
    obtain ⟨aux_sym_1492, f2, aux_sym_7377, -, h_step_38395, d2⟩ := aux_lt_lem_181 h_step_5387 h_step_41612 aux_sym_6170 ((le_max_right _ _).trans_eq hM) r2
    have key : (2 : A) ^ 4 * (((C.z * aux_sym_619) ^ 2 * aux_sym_1323 * (C.z * aux_sym_619 + aux_sym_1323) - (C.x * (aux_sym_7014 * T)) ^ 2 * aux_sym_1492 * (C.x * (aux_sym_7014 * T) + aux_sym_1492)) +
        (2 * (aux_sym_1323 ^ 4 - aux_sym_1492 ^ 4) + 2 ^ 2 * ((C.z * aux_sym_619) * aux_sym_1323 ^ 3 - (C.x * (aux_sym_7014 * T)) * aux_sym_1492 ^ 3) +
          2 * ((C.z * aux_sym_619) ^ 2 * aux_sym_1323 ^ 2 - (C.x * (aux_sym_7014 * T)) ^ 2 * aux_sym_1492 ^ 2) -
          al ^ 2 * ((C.x * (aux_sym_7014 * T)) ^ 2 * aux_sym_1323 ^ 2 - (C.z * aux_sym_619) ^ 2 * aux_sym_1492 ^ 2) -
          al ^ 2 * ((C.z * aux_sym_619) * (C.x * (aux_sym_7014 * T)) ^ 2 * aux_sym_1323 - (C.x * (aux_sym_7014 * T)) * (C.z * aux_sym_619) ^ 2 * aux_sym_1492))) = 0 := by
      rw [aux_sym_2347, aux_sym_7377] at e
      unfold aux_sym_8258 at e
      linear_combination e - (16 * (aux_sym_1323 ^ 4 - aux_sym_1492 ^ 4) + 32 * ((C.z * aux_sym_619) * aux_sym_1323 ^ 3 - (C.x * (aux_sym_7014 * T)) * aux_sym_1492 ^ 3) +
        24 * ((C.z * aux_sym_619) ^ 2 * aux_sym_1323 ^ 2 - (C.x * (aux_sym_7014 * T)) ^ 2 * aux_sym_1492 ^ 2) +
        8 * ((C.z * aux_sym_619) ^ 3 * aux_sym_1323 - (C.x * (aux_sym_7014 * T)) ^ 3 * aux_sym_1492)) * ha
    have aux_sym_4918 := (mul_eq_zero.1 key).resolve_left (pow_ne_zero 4 C.aux_sym_2390)
    have aux_sym_10448 : ∀ g : A, aux_sym_6 (2 * g) < 1 := fun g => (aux_le_lem_6500 _ _).trans_lt (by rw [C.aux_sym_6544]; norm_num)
    have aux_sym_10915 : ∀ g : A, aux_sym_6 (2 ^ 2 * g) < 1 := fun g => (aux_le_lem_6500 _ _).trans_lt (by rw [aux_lem_21375, C.aux_sym_6544]; norm_num)
    have h_step_18421 : ∀ g : A, aux_sym_6 (al ^ 2 * g) < 1 := fun g => (aux_le_lem_6500 _ _).trans_lt (by
      rw [aux_lem_21375]; nlinarith [aux_sym_3290 al])
    have hw : aux_sym_6 ((C.z * aux_sym_619) ^ 2 * aux_sym_1323 * (C.z * aux_sym_619 + aux_sym_1323) - (C.x * (aux_sym_7014 * T)) ^ 2 * aux_sym_1492 * (C.x * (aux_sym_7014 * T) + aux_sym_1492)) < 1 := by
      rw [eq_neg_of_add_eq_zero_left aux_sym_4918, aux_eq_lem_9090]
      exact aux_lt_lem_538 (aux_lt_lem_538 (aux_lt_lem_234 (aux_lt_lem_234 (aux_sym_10448 _) (aux_sym_10915 _)) (aux_sym_10448 _)) (h_step_18421 _)) (h_step_18421 _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have h_step_44587 := R.z d1 v
    have h_step_21217 := R.z d2 v
    obtain ⟨ex, aux_sym_3994⟩ := aux_eq_lem_14448 C hx hz R v
    simp only [map_sub, map_mul, map_add, map_pow, ex, aux_sym_3994, one_mul] at e0 h_step_44587 h_step_21217
    rw [sub_eq_zero.1 h_step_44587, sub_eq_zero.1 h_step_21217] at e0
    have n1 : R.ρ v aux_sym_7014 ≠ 0 := R.nz c1 (aux_eq_lem_3469 h1) v
    have aux_sym_6544 : R.ρ v aux_sym_619 ≠ 0 := R.nz c2 (aux_eq_lem_3469 h2) v
    have aux_sym_5270 := AuxStruct114.aux_sym_256 (y := R.ρ v aux_sym_619 ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)))
      (x := R.ρ v aux_sym_7014 ^ 4 * (R.ρ v f2 * (1 + R.ρ v f2))) (R.aux_sym_2812 v) (AuxStruct114.aux_sym_1867 8)
      (AuxStruct114.H.aux_sym_135 (mul_mem (pow_mem (aux_sym_22.aux_sym_135 (R := R) c1 v) 4) (mul_mem (aux_sym_22.aux_sym_135 (R := R) h_step_38395 v)
        (add_mem (one_mem _) (aux_sym_22.aux_sym_135 (R := R) h_step_38395 v)))))
      (AuxStruct114.H.aux_sym_135 (mul_mem (pow_mem (aux_sym_22.aux_sym_135 (R := R) c2 v) 4) (mul_mem (aux_sym_22.aux_sym_135 (R := R) h_step_3724 v)
        (add_mem (one_mem _) (aux_sym_22.aux_sym_135 (R := R) h_step_3724 v))))) (by linear_combination e0) (by norm_num)
    have aux_sym_5555 := (mul_eq_zero.1 aux_sym_5270).resolve_left (pow_ne_zero 4 n1)
    have aux_sym_5336 : R.ρ v aux_sym_619 ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)) = 0 := by
      linear_combination e0 + (R.T v) ^ 8 * R.ρ v aux_sym_7014 ^ 4 * aux_sym_5555
    have k1' := (mul_eq_zero.1 aux_sym_5336).resolve_left (pow_ne_zero 4 aux_sym_6544)
    have ch : ∀ f q w : A, aux_sym_10149 f → aux_sym_6 (q - f * w) < 1 → R.ρ v f * (1 + R.ρ v f) = 0 →
        aux_sym_6 q < 1 ∨ aux_sym_6 (q + w) < 1 := fun f q w cf d k => by
      rcases mul_eq_zero.1 k with k | k
      · left
        have aux_sym_1319 : aux_sym_6 f < 1 := R.fld_625 f cf v k
        have := aux_lt_lem_234 d ((aux_le_lem_6500 f w).trans_lt aux_sym_1319)
        rwa [sub_add_cancel] at this
      · right
        have aux_sym_1319 : aux_sym_6 (1 + f) < 1 := R.fld_625 (1 + f) (aux_sym_10149.aux_sym_62.add cf) v (by rw [map_add, map_one]; exact k)
        have := aux_lt_lem_234 d ((aux_le_lem_6500 (1 + f) w).trans_lt aux_sym_1319)
        rwa [show q - f * w + (1 + f) * w = q + w by ring] at this
    have h_step_1241 : ∀ {z : A}, z ^ 8 = -1 → (-z) ^ 8 = -1 := fun h => by rw [neg_pow, h]; norm_num
    obtain ⟨aux_sym_2416, aux_sym_7057, aux_sym_5848, aux_sym_1410, h_step_50005⟩ : ∃ aux_sym_2416 : A, aux_sym_10149 aux_sym_2416 ∧ aux_sym_2416 ^ 8 = -1 ∧ aux_sym_2416 ^ 2 = aux_sym_619 ^ 2 ∧
        aux_sym_6 (C.x ^ 2 + (aux_sym_7014 * T) ^ 2 - al * (C.z * aux_sym_2416)) < aux_sym_6 (2 * al) := by
      rcases ch _ _ _ h_step_3724 d1 k1' with h | h
      · exact ⟨aux_sym_619, c2, h2, rfl, by rw [← h_step_45687, aux_sym_2347]; exact h_step_5387.aux_sym_117 (aux_ne_zero_lem_888 (by rw [aux_sym_3207]; linarith)) h⟩
      · refine ⟨-aux_sym_619, c2.aux_sym_191, h_step_1241 h2, neg_sq aux_sym_619, ?_⟩
        rw [show C.x ^ 2 + (aux_sym_7014 * T) ^ 2 - al * (C.z * -aux_sym_619) = aux_sym_4884 + 2 * al * (C.z * aux_sym_619) by rw [h_step_45687]; ring, aux_sym_2347,
          show 2 * al * aux_sym_1323 + 2 * al * (C.z * aux_sym_619) = 2 * al * (aux_sym_1323 + C.z * aux_sym_619) by ring]
        exact h_step_5387.aux_sym_117 (aux_ne_zero_lem_888 (by rw [aux_sym_3207]; linarith)) h
    obtain ⟨aux_sym_3055, aux_sym_4149, hw1, aux_sym_10582, h_step_27774⟩ : ∃ aux_sym_3055 : A, aux_sym_10149 aux_sym_3055 ∧ aux_sym_3055 ^ 8 = -1 ∧ aux_sym_3055 ^ 2 = aux_sym_7014 ^ 2 ∧
        aux_sym_6 (C.z ^ 2 + aux_sym_619 ^ 2 - al * (C.x * (aux_sym_3055 * T))) < aux_sym_6 (2 * al) := by
      rcases ch _ _ _ h_step_38395 d2 aux_sym_5555 with h | h
      · exact ⟨aux_sym_7014, c1, h1, rfl, by rw [← h_step_15349, aux_sym_7377]; exact h_step_5387.aux_sym_117 (aux_ne_zero_lem_888 (by rw [aux_sym_3207]; linarith)) h⟩
      · refine ⟨-aux_sym_7014, c1.aux_sym_191, h_step_1241 h1, neg_sq aux_sym_7014, ?_⟩
        rw [show C.z ^ 2 + aux_sym_619 ^ 2 - al * (C.x * (-aux_sym_7014 * T)) = aux_sym_6486 + 2 * al * (C.x * (aux_sym_7014 * T)) by rw [h_step_15349]; ring, aux_sym_7377,
          show 2 * al * aux_sym_1492 + 2 * al * (C.x * (aux_sym_7014 * T)) = 2 * al * (aux_sym_1492 + C.x * (aux_sym_7014 * T)) by ring]
        exact h_step_5387.aux_sym_117 (aux_ne_zero_lem_888 (by rw [aux_sym_3207]; linarith)) h
    have s1' : (aux_sym_3055 * T) ^ 2 = (aux_sym_7014 * T) ^ 2 := by rw [mul_pow, mul_pow, aux_sym_10582]
    obtain ⟨a1, a2⟩ := aux_sym_6323 C aux_sym_4149 aux_sym_7057 aux_sym_741 hw1 aux_sym_5848 ha hx hz rfl rfl (by rw [s1']; exact h_step_50005)
      (by rw [aux_sym_1410]; exact h_step_27774)
    exact ⟨aux_sym_3055, aux_sym_2416, aux_sym_4149, aux_sym_7057, hw1, aux_sym_5848, a1, a2⟩
  ·
    exfalso
    obtain ⟨π, aux_sym_3453, hπ⟩ := aux_lem_11678 aux_sym_4884 aux_sym_6486
    have hp : aux_sym_6 (2 * al) < aux_sym_6 π := hπ ▸ hM
    have hp0 : 0 < aux_sym_6 π := (aux_sym_3290 _).trans_lt hp
    have h_step_47251 : π ≠ 0 := aux_ne_zero_lem_888 hp0
    have hm1 : aux_sym_6 π < 1 / (2 * aux_sym_6 al) := by rw [hπ]; exact max_lt aux_sym_1386 aux_sym_5010
    rw [aux_sym_3207] at hp
    have aux_sym_4595 : 2 * aux_sym_6 al * aux_sym_6 π < 1 := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hm1
    obtain ⟨aux_sym_1323, f1, aux_sym_2347, -, h_step_3724, d1⟩ := aux_lt_lem_181 aux_sym_3453 h_step_10781 h_step_46635 ((le_max_left _ _).trans_eq hπ.symm) (r1.trans (by rw [aux_sym_3207]; exact hp))
    obtain ⟨aux_sym_1492, f2, aux_sym_7377, -, h_step_38395, d2⟩ := aux_lt_lem_181 aux_sym_3453 h_step_41612 aux_sym_6170 ((le_max_right _ _).trans_eq hπ.symm) (r2.trans (by rw [aux_sym_3207]; exact hp))
    have key : (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * aux_sym_619) ^ 2 * aux_sym_1323 ^ 2 - (C.x * (aux_sym_7014 * T)) ^ 2 * aux_sym_1492 ^ 2)) =
        -((2 ^ 2 * al ^ 3 * π) * ((C.z * aux_sym_619) ^ 3 * aux_sym_1323 - (C.x * (aux_sym_7014 * T)) ^ 3 * aux_sym_1492) +
          (2 ^ 3 * al * π) * ((C.x * (aux_sym_7014 * T)) * (C.z * aux_sym_619) ^ 2 * aux_sym_1492 - (C.z * aux_sym_619) * (C.x * (aux_sym_7014 * T)) ^ 2 * aux_sym_1323) +
          (2 ^ 2 * π ^ 2) * ((C.z * aux_sym_619) ^ 2 * aux_sym_1492 ^ 2 - (C.x * (aux_sym_7014 * T)) ^ 2 * aux_sym_1323 ^ 2) +
          (2 ^ 2 * al * π ^ 3) * ((C.z * aux_sym_619) * aux_sym_1323 ^ 3 - (C.x * (aux_sym_7014 * T)) * aux_sym_1492 ^ 3) + π ^ 4 * (aux_sym_1323 ^ 4 - aux_sym_1492 ^ 4)) := by
      rw [aux_sym_2347, aux_sym_7377] at e
      unfold aux_sym_8258 at e
      linear_combination e
    have h_step_46974 : aux_sym_10149 (2 * al ^ 2 * π ^ 2) := ((aux_sym_10149.aux_sym_121 2).mul (aux_sym_741.pow 2)).mul (aux_sym_3453.pow 2)
    have aux_sym_6327 : aux_sym_6 (2 * al ^ 2 * π ^ 2) = aux_sym_6 al ^ 2 * aux_sym_6 π ^ 2 / 2 := by
      rw [((aux_sym_10149.aux_sym_121 2).mul (aux_sym_741.pow 2)).aux_lem_30898, (aux_sym_10149.aux_sym_121 2).aux_lem_30898, aux_lem_21375, aux_lem_21375, C.aux_sym_6544]; ring
    have u1 : ∀ g, aux_sym_6 ((2 ^ 2 * al ^ 3 * π) * g) < aux_sym_6 al ^ 2 * aux_sym_6 π ^ 2 / 2 := fun g => by
      refine (aux_le_lem_6500 _ _).trans_lt ?_
      rw [(((aux_sym_10149.aux_sym_121 2).pow 2).mul (aux_sym_741.pow 3)).aux_lem_30898, ((aux_sym_10149.aux_sym_121 2).pow 2).aux_lem_30898, aux_lem_21375, aux_lem_21375, C.aux_sym_6544]
      linarith only [(aux_lt_lem_650 s0 aux_sym_4074 aux_sym_9858 hp aux_sym_4595 (aux_lem_8509 π)).1]
    have aux_sym_8753 : ∀ g, aux_sym_6 ((2 ^ 3 * al * π) * g) < aux_sym_6 al ^ 2 * aux_sym_6 π ^ 2 / 2 := fun g => by
      refine (aux_le_lem_6500 _ _).trans_lt ?_
      rw [(((aux_sym_10149.aux_sym_121 2).pow 3).mul aux_sym_741).aux_lem_30898, ((aux_sym_10149.aux_sym_121 2).pow 3).aux_lem_30898, aux_lem_21375, C.aux_sym_6544]
      linarith only [(aux_lt_lem_650 s0 aux_sym_4074 aux_sym_9858 hp aux_sym_4595 (aux_lem_8509 π)).2.1]
    have aux_sym_10939 : ∀ g, aux_sym_6 ((2 ^ 2 * π ^ 2) * g) < aux_sym_6 al ^ 2 * aux_sym_6 π ^ 2 / 2 := fun g => by
      refine (aux_le_lem_6500 _ _).trans_lt ?_
      rw [((aux_sym_10149.aux_sym_121 2).pow 2).aux_lem_30898, aux_lem_21375, aux_lem_21375, C.aux_sym_6544]
      linarith only [(aux_lt_lem_650 s0 aux_sym_4074 aux_sym_9858 hp aux_sym_4595 (aux_lem_8509 π)).2.2.1]
    have u4 : ∀ g, aux_sym_6 ((2 ^ 2 * al * π ^ 3) * g) < aux_sym_6 al ^ 2 * aux_sym_6 π ^ 2 / 2 := fun g => by
      refine (aux_le_lem_6500 _ _).trans_lt ?_
      rw [(((aux_sym_10149.aux_sym_121 2).pow 2).mul aux_sym_741).aux_lem_30898, ((aux_sym_10149.aux_sym_121 2).pow 2).aux_lem_30898, aux_lem_21375, aux_lem_21375, C.aux_sym_6544]
      linarith only [(aux_lt_lem_650 s0 aux_sym_4074 aux_sym_9858 hp aux_sym_4595 (aux_lem_8509 π)).2.2.2.1]
    have h_step_45198 : ∀ g, aux_sym_6 (π ^ 4 * g) < aux_sym_6 al ^ 2 * aux_sym_6 π ^ 2 / 2 := fun g => by
      refine (aux_le_lem_6500 _ _).trans_lt ?_
      rw [aux_lem_21375]
      linarith only [(aux_lt_lem_650 s0 aux_sym_4074 aux_sym_9858 hp aux_sym_4595 (aux_lem_8509 π)).2.2.2.2]
    have hw : aux_sym_6 (3 * ((C.z * aux_sym_619) ^ 2 * aux_sym_1323 ^ 2 - (C.x * (aux_sym_7014 * T)) ^ 2 * aux_sym_1492 ^ 2)) < 1 := by
      refine h_step_46974.aux_sym_9148 ?_
      rw [key, aux_eq_lem_9090, aux_sym_6327]
      exact aux_lt_lem_234 (aux_lt_lem_234 (aux_lt_lem_234 (aux_lt_lem_234 (u1 _) (aux_sym_8753 _)) (aux_sym_10939 _)) (u4 _)) (h_step_45198 _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have h_step_44587 := R.z d1 v
    have h_step_21217 := R.z d2 v
    have h_step_11474 : R.ρ v (2 : A) = 0 := R.z (by rw [C.aux_sym_6544]; norm_num) v
    have aux_sym_1252 : R.ρ v (3 : A) = 1 := by
      rw [show (3 : A) = 1 + 2 by norm_num, map_add, map_one, h_step_11474, add_zero]
    obtain ⟨ex, aux_sym_3994⟩ := aux_eq_lem_14448 C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, aux_sym_3994, one_mul, aux_sym_1252] at e0 h_step_44587 h_step_21217
    rw [sub_eq_zero.1 h_step_44587, sub_eq_zero.1 h_step_21217] at e0
    have aux_sym_7858 := (R.G v).aux_sym_58 (x := R.ρ v aux_sym_619 * (R.ρ v f1 * R.ρ v aux_sym_619))
      (y := R.T v * (R.ρ v aux_sym_7014 * R.T v) * (R.ρ v f2 * (R.T v * (R.ρ v aux_sym_7014 * R.T v)))) (by linear_combination e0)
    have n1 : R.ρ v aux_sym_7014 ≠ 0 := R.nz c1 (aux_eq_lem_3469 h1) v
    have aux_sym_6544 : R.ρ v aux_sym_619 ≠ 0 := R.nz c2 (aux_eq_lem_3469 h2) v
    have aux_sym_5270 := AuxStruct114.aux_sym_256 (y := R.ρ v aux_sym_619 ^ 2 * R.ρ v f1) (x := R.ρ v aux_sym_7014 ^ 2 * R.ρ v f2) (R.aux_sym_2812 v) (AuxStruct114.aux_sym_1867 4)
      (AuxStruct114.H.aux_sym_135 (mul_mem (pow_mem (aux_sym_22.aux_sym_135 (R := R) c1 v) 2) (aux_sym_22.aux_sym_135 (R := R) h_step_38395 v)))
      (AuxStruct114.H.aux_sym_135 (mul_mem (pow_mem (aux_sym_22.aux_sym_135 (R := R) c2 v) 2) (aux_sym_22.aux_sym_135 (R := R) h_step_3724 v))) (by linear_combination aux_sym_7858)
      (by norm_num)
    have aux_sym_5555 := (mul_eq_zero.1 aux_sym_5270).resolve_left (pow_ne_zero 2 n1)
    have aux_sym_5336 : R.ρ v aux_sym_619 ^ 2 * R.ρ v f1 = 0 := by linear_combination aux_sym_7858 + (R.T v) ^ 4 * R.ρ v aux_sym_7014 ^ 2 * aux_sym_5555
    have k1' := (mul_eq_zero.1 aux_sym_5336).resolve_left (pow_ne_zero 2 aux_sym_6544)
    have l1 : aux_sym_6 aux_sym_1323 < 1 := by
      have := aux_lt_lem_234 d1 ((aux_le_lem_6500 f1 (C.z * aux_sym_619)).trans_lt (R.fld_625 f1 h_step_3724 v k1'))
      rwa [sub_add_cancel] at this
    have aux_sym_1247 : aux_sym_6 aux_sym_1492 < 1 := by
      have := aux_lt_lem_234 d2 ((aux_le_lem_6500 f2 (C.x * (aux_sym_7014 * T))).trans_lt (R.fld_625 f2 h_step_38395 v aux_sym_5555))
      rwa [sub_add_cancel] at this
    have m1 : aux_sym_6 aux_sym_4884 < aux_sym_6 π := by rw [aux_sym_2347]; exact aux_sym_3453.aux_sym_117 h_step_47251 l1
    have aux_sym_1112 : aux_sym_6 aux_sym_6486 < aux_sym_6 π := by rw [aux_sym_7377]; exact aux_sym_3453.aux_sym_117 h_step_47251 aux_sym_1247
    have := max_lt m1 aux_sym_1112
    rw [← hπ] at this
    exact lt_irrefl _ this

end
end aux_sym_5167.AuxNs1900
