import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace AuxNs4836

theorem aux_sym_5371 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp only [aux_sym_6360, ha, hb, dite_false, WithZero.unzero_coe]
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem aux_le_lem_5596 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ha' : aux_sym_9748 a = 0) (hb' : aux_sym_9748 b = 0)
    (h : aux_sym_6360 a ≤ aux_sym_6360 b) : a ≤ b := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp only [aux_sym_6360, ha, hb, dite_false, WithZero.unzero_coe] at h
  simp only [aux_sym_9748, ha, dite_false, WithZero.unzero_coe,
    neg_eq_zero] at ha'
  simp only [aux_sym_9748, hb, dite_false, WithZero.unzero_coe,
    neg_eq_zero] at hb'
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

section Dir
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  (S : aux_sym_348 2 K F D) (d : S.Dir)

theorem aux_le_lem_2105 {x y : F} (h : S.w d x ≤ S.w d y) : S.aux_sym_6643 x ≤ S.aux_sym_6643 y := by
  by_cases hx : x = 0
  · simp [hx]
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h)
  have h1 := aux_sym_5371 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h
  rw [S.size, S.size] at h1
  exact aux_le_lem_5596 ((S.aux_sym_6643).ne_zero_iff.mpr hx) ((S.aux_sym_6643).ne_zero_iff.mpr hy) (S.aux_sym_4058 x) (S.aux_sym_4058 y) h1

theorem aux_le_lem_3961 {x c a b : F} {n : ℕ}
    (h : S.w d x ≤ S.w d c * max (S.w d a) (S.w d b) ^ n) :
    S.aux_sym_6643 x ≤ S.aux_sym_6643 c * max (S.aux_sym_6643 a) (S.aux_sym_6643 b) ^ n := by
  rcases le_total (S.w d a) (S.w d b) with hab | hab
  · rw [max_eq_right hab] at h
    have e : S.w d c * S.w d b ^ n = S.w d (c * b ^ n) := by rw [map_mul, map_pow]
    rw [e] at h
    have h' := aux_le_lem_2105 S d h
    rw [map_mul, map_pow] at h'
    exact h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) n))
  · rw [max_eq_left hab] at h
    have e : S.w d c * S.w d a ^ n = S.w d (c * a ^ n) := by rw [map_mul, map_pow]
    rw [e] at h
    have h' := aux_le_lem_2105 S d h
    rw [map_mul, map_pow] at h'
    exact h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) n))

theorem aux_lem_24909 {δ q : F → F} (h : AuxStruct248 (S.w d) δ q) : AuxStruct248 S.aux_sym_6643 δ q where
  bound g := by
    have h1 := h.bound g
    rw [← map_pow] at h1
    rw [← map_pow]
    exact aux_le_lem_2105 S d h1
  add g g' := aux_le_lem_3961 S d (h.add g g')
  mul g g' := by
    have h1 := h.mul g g'
    have e : S.w d 2 * (S.w d g * S.w d g') ^ 2 = S.w d (2 * (g * g') ^ 2) := by
      rw [map_mul, map_pow, map_mul]
    rw [e] at h1
    have h2 := aux_le_lem_2105 S d h1
    rwa [map_mul, map_pow, map_mul] at h2

end Dir

end AuxNs4836

namespace AuxNs4836

section Core
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (v : Valuation F Γ) (δ0 h_step_52365 q0 aux_sym_1323 : F → F) (φ : F)

omit [CharZero F] in
theorem aux_le_lem_115 : v (2 : F) ≤ 1 := by
  rw [← one_add_one_eq_two]
  exact v.map_add_le (by simp) (by simp)

theorem aux_lt_lem_9 : 0 < v (2 : F) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr two_ne_zero)

def r (g : F) : F := (h_step_52365 g - δ0 g - φ * D g) / 2

def aux_sym_5344 (g : F) : F := aux_sym_1323 g - q0 g - r D δ0 h_step_52365 φ g ^ 2

theorem aux_eq_lem_3486 (g : F) : h_step_52365 g = δ0 g + φ * D g + 2 * r D δ0 h_step_52365 φ g := by
  unfold r; ring

variable {D v δ0 h_step_52365 q0 aux_sym_1323 φ}
variable (hc : ∀ g, v (h_step_52365 g - δ0 g - φ * D g) ≤ v 2 * v g) (aux_sym_1305 : AuxStruct248 v δ0 q0)
  (f1 : AuxStruct248 v h_step_52365 aux_sym_1323) (a0 : aux_sym_49 2 v δ0)
include hc

theorem aux_le_lem_32 (g : F) : v (r D δ0 h_step_52365 φ g) ≤ v g := by
  have e : h_step_52365 g - δ0 g - φ * D g = 2 * r D δ0 h_step_52365 φ g := by unfold r; ring
  have h := hc g
  rw [e, map_mul] at h
  exact (mul_le_mul_iff_right₀ (aux_lt_lem_9 v)).mp h

include aux_sym_1305 f1

theorem aux_le_lem_4751 (x : F) : v (aux_sym_5344 D δ0 h_step_52365 q0 aux_sym_1323 φ x) ≤ v x ^ 2 := by
  unfold aux_sym_5344
  refine v.map_sub_le (v.map_sub_le (f1.bound x) (aux_sym_1305.bound x)) ?_
  rw [map_pow]
  exact pow_le_pow_left' (aux_le_lem_32 hc x) 2

include a0

theorem aux_le_lem_7364 (x y : F) :
    v (aux_sym_5344 D δ0 h_step_52365 q0 aux_sym_1323 φ (x + y) - aux_sym_5344 D δ0 h_step_52365 q0 aux_sym_1323 φ x - aux_sym_5344 D δ0 h_step_52365 q0 aux_sym_1323 φ y) ≤
      v 2 * max (v x) (v y) ^ 2 := by
  have hA1 := f1.add x y
  have h_step_37854 := aux_sym_1305.add x y
  have hΔ := a0.add x y
  simp only [Nat.cast_ofNat] at hΔ
  have e : aux_sym_5344 D δ0 h_step_52365 q0 aux_sym_1323 φ (x + y) - aux_sym_5344 D δ0 h_step_52365 q0 aux_sym_1323 φ x - aux_sym_5344 D δ0 h_step_52365 q0 aux_sym_1323 φ y =
      (aux_sym_1323 (x + y) - aux_sym_1323 x - aux_sym_1323 y - x * y - ((h_step_52365 (x + y) - h_step_52365 x - h_step_52365 y) / 2) ^ 2) -
      (q0 (x + y) - q0 x - q0 y - x * y - ((δ0 (x + y) - δ0 x - δ0 y) / 2) ^ 2) +
      (δ0 (x + y) - δ0 x - δ0 y) *
        (r D δ0 h_step_52365 φ (x + y) - r D δ0 h_step_52365 φ x - r D δ0 h_step_52365 φ y) -
      2 * (r D δ0 h_step_52365 φ x * r D δ0 h_step_52365 φ y) -
      2 * ((r D δ0 h_step_52365 φ (x + y) - r D δ0 h_step_52365 φ x - r D δ0 h_step_52365 φ y) * r D δ0 h_step_52365 φ x) -
      2 * ((r D δ0 h_step_52365 φ (x + y) - r D δ0 h_step_52365 φ x - r D δ0 h_step_52365 φ y) * r D δ0 h_step_52365 φ y) := by
    rw [aux_eq_lem_3486 D δ0 h_step_52365 φ (x + y), aux_eq_lem_3486 D δ0 h_step_52365 φ x, aux_eq_lem_3486 D δ0 h_step_52365 φ y, map_add D x y]
    unfold aux_sym_5344; ring
  rw [e]
  have hx : v x ≤ max (v x) (v y) := le_max_left _ _
  have hy : v y ≤ max (v x) (v y) := le_max_right _ _
  have h_step_33415 := (aux_le_lem_32 hc x).trans hx
  have h_step_9160 := (aux_le_lem_32 hc y).trans hy
  have hRs := (aux_le_lem_32 hc (x + y)).trans (v.map_add x y)
  have hX : v (r D δ0 h_step_52365 φ (x + y) - r D δ0 h_step_52365 φ x - r D δ0 h_step_52365 φ y) ≤ max (v x) (v y) :=
    v.map_sub_le (v.map_sub_le hRs h_step_33415) h_step_9160
  have sq' : max (v x) (v y) ^ 2 = max (v x) (v y) * max (v x) (v y) := sq _
  have h3 : v ((δ0 (x + y) - δ0 x - δ0 y) *
      (r D δ0 h_step_52365 φ (x + y) - r D δ0 h_step_52365 φ x - r D δ0 h_step_52365 φ y)) ≤ v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, sq', ← mul_assoc]; exact mul_le_mul' hΔ hX
  have h4 : v (2 * (r D δ0 h_step_52365 φ x * r D δ0 h_step_52365 φ y)) ≤ v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' h_step_33415 h_step_9160)
  have h5 : v (2 * ((r D δ0 h_step_52365 φ (x + y) - r D δ0 h_step_52365 φ x - r D δ0 h_step_52365 φ y) * r D δ0 h_step_52365 φ x)) ≤
      v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hX h_step_33415)
  have aux_sym_10106 : v (2 * ((r D δ0 h_step_52365 φ (x + y) - r D δ0 h_step_52365 φ x - r D δ0 h_step_52365 φ y) * r D δ0 h_step_52365 φ y)) ≤
      v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hX h_step_9160)
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le hA1 h_step_37854) h3) h4) h5) aux_sym_10106

theorem aux_lem_22763 (x y : F) :
    v (aux_sym_5344 D δ0 h_step_52365 q0 aux_sym_1323 φ (x * y) - x ^ 2 * aux_sym_5344 D δ0 h_step_52365 q0 aux_sym_1323 φ y -
      y ^ 2 * aux_sym_5344 D δ0 h_step_52365 q0 aux_sym_1323 φ x) ≤ v 2 * (v x * v y) ^ 2 := by
  have hA1 := f1.mul x y
  have h_step_37854 := aux_sym_1305.mul x y
  have hΔ := a0.mul x y
  simp only [Nat.cast_ofNat] at hΔ
  have e : aux_sym_5344 D δ0 h_step_52365 q0 aux_sym_1323 φ (x * y) - x ^ 2 * aux_sym_5344 D δ0 h_step_52365 q0 aux_sym_1323 φ y -
      y ^ 2 * aux_sym_5344 D δ0 h_step_52365 q0 aux_sym_1323 φ x =
      (aux_sym_1323 (x * y) - x ^ 2 * aux_sym_1323 y - y ^ 2 * aux_sym_1323 x - ((h_step_52365 (x * y) - x * h_step_52365 y - y * h_step_52365 x) / 2) ^ 2) -
      (q0 (x * y) - x ^ 2 * q0 y - y ^ 2 * q0 x - ((δ0 (x * y) - x * δ0 y - y * δ0 x) / 2) ^ 2) +
      (δ0 (x * y) - x * δ0 y - y * δ0 x) *
        (r D δ0 h_step_52365 φ (x * y) - x * r D δ0 h_step_52365 φ y - y * r D δ0 h_step_52365 φ x) -
      2 * ((x * y) * (r D δ0 h_step_52365 φ x * r D δ0 h_step_52365 φ y)) -
      2 * ((r D δ0 h_step_52365 φ (x * y) - x * r D δ0 h_step_52365 φ y - y * r D δ0 h_step_52365 φ x) *
        (x * r D δ0 h_step_52365 φ y)) -
      2 * ((r D δ0 h_step_52365 φ (x * y) - x * r D δ0 h_step_52365 φ y - y * r D δ0 h_step_52365 φ x) *
        (y * r D δ0 h_step_52365 φ x)) := by
    rw [aux_eq_lem_3486 D δ0 h_step_52365 φ (x * y), aux_eq_lem_3486 D δ0 h_step_52365 φ x, aux_eq_lem_3486 D δ0 h_step_52365 φ y, D.leibniz x y,
      smul_eq_mul, smul_eq_mul]
    unfold aux_sym_5344; ring
  rw [e]
  have h_step_33415 := aux_le_lem_32 hc x
  have h_step_9160 := aux_le_lem_32 hc y
  have hxy : v (x * r D δ0 h_step_52365 φ y) ≤ v x * v y := by rw [map_mul]; exact mul_le_mul' le_rfl h_step_9160
  have hyx : v (y * r D δ0 h_step_52365 φ x) ≤ v x * v y := by
    rw [map_mul, mul_comm (v x)]; exact mul_le_mul' le_rfl h_step_33415
  have hRs : v (r D δ0 h_step_52365 φ (x * y)) ≤ v x * v y := (aux_le_lem_32 hc (x * y)).trans (map_mul v x y).le
  have hY : v (r D δ0 h_step_52365 φ (x * y) - x * r D δ0 h_step_52365 φ y - y * r D δ0 h_step_52365 φ x) ≤ v x * v y :=
    v.map_sub_le (v.map_sub_le hRs hxy) hyx
  have sq' : (v x * v y) ^ 2 = (v x * v y) * (v x * v y) := sq _
  have h3 : v ((δ0 (x * y) - x * δ0 y - y * δ0 x) *
      (r D δ0 h_step_52365 φ (x * y) - x * r D δ0 h_step_52365 φ y - y * r D δ0 h_step_52365 φ x)) ≤
        v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, sq', ← mul_assoc]; exact mul_le_mul' hΔ hY
  have h4 : v (2 * ((x * y) * (r D δ0 h_step_52365 φ x * r D δ0 h_step_52365 φ y))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, map_mul, map_mul, sq']
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' h_step_33415 h_step_9160))
  have h5 : v (2 * ((r D δ0 h_step_52365 φ (x * y) - x * r D δ0 h_step_52365 φ y - y * r D δ0 h_step_52365 φ x) *
      (x * r D δ0 h_step_52365 φ y))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hY hxy)
  have aux_sym_10106 : v (2 * ((r D δ0 h_step_52365 φ (x * y) - x * r D δ0 h_step_52365 φ y - y * r D δ0 h_step_52365 φ x) *
      (y * r D δ0 h_step_52365 φ x))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hY hyx)
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le hA1 h_step_37854) h3) h4) h5) aux_sym_10106

end Core

end AuxNs4836

namespace AuxNs4836

section Key
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ}

omit [Algebra K F] in
theorem aux_sym_6165 {x y x' y' : F} (hx : v x ≤ v x') (hy : v y ≤ v y') : v (x * y) ≤ v (x' * y') := by
  rw [map_mul, map_mul]; exact mul_le_mul' hx hy

omit [Algebra K F] in
theorem aux_le_lem_3172 {x y : F} (n : ℕ) (h : v x ≤ v y) : v (x ^ n) ≤ v (y ^ n) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h n

omit [Algebra K F] in
theorem aux_le_lem_10292 (x : F) : v (2 * x) ≤ v x := by
  rw [map_mul]
  refine mul_le_of_le_one_left' ?_
  rw [← one_add_one_eq_two]
  exact v.map_add_le (by simp) (by simp)

omit [Algebra K F] in
theorem aux_sym_4440 (c : Γ) {P Q : F} (hP : v P ≤ c) (hQ : v Q ≤ c) : v (2 * (P * Q)) ≤ v 2 * c ^ 2 := by
  rw [map_mul, map_mul, sq]; exact mul_le_mul' le_rfl (mul_le_mul' hP hQ)

variable (T : F → F)
  (aux_sym_1264 : ∀ x y, v (T (x + y) - T x - T y) ≤ v 2 * max (v x) (v y) ^ 2)
  (hmul : ∀ x y, v (T (x * y) - x ^ 2 * T y - y ^ 2 * T x) ≤ v 2 * (v x * v y) ^ 2)
  (hle : ∀ x, v (T x) ≤ v x ^ 2) {t : F} (ht : auxDef_7003 v t)
  (hB : ∀ g, v (D g * t) ≤ v g * v (D t))
include aux_sym_1264 hmul hle ht hB

theorem aux_sym_110 (g : F) : v (D t ^ 2 * T g - D g ^ 2 * T t) ≤ v (2 * g ^ 2 * D t ^ 2) := by
  obtain ⟨a, b, he⟩ := ht.2.2 g
  obtain ⟨e, h_step_49467⟩ : ∃ e, e = g - a ^ 2 - t * b ^ 2 := ⟨_, rfl⟩
  have hg : g = a ^ 2 + t * b ^ 2 + e := by rw [h_step_49467]; ring
  rw [← h_step_49467] at he
  have h2 : v (2 : F) ≤ 1 := by
    rw [← one_add_one_eq_two]; exact v.map_add_le (by simp) (by simp)
  have aux_sym_5187 : v e ≤ v g := he.trans (mul_le_of_le_one_left' h2)
  have hS : v (a ^ 2 + t * b ^ 2) ≤ v g := by
    rw [show a ^ 2 + t * b ^ 2 = g - e by rw [hg]; ring]
    exact (v.map_sub g e).trans (max_le le_rfl aux_sym_5187)
  have aux_sym_6589 := ht.2.1 a b
  rw [aux_sym_6589] at hS
  have ha : v a ^ 2 ≤ v g := (le_max_left _ _).trans hS
  have aux_sym_8993 : v t * v b ^ 2 ≤ v g := (le_max_right _ _).trans hS
  have aux_sym_2090 : v (a ^ 2) ≤ v g := by rw [map_pow]; exact ha
  have h_step_5246 : v (t * b ^ 2) ≤ v g := by rw [map_mul, map_pow]; exact aux_sym_8993
  have hS2 : v (a ^ 2 + t * b ^ 2) ≤ v g := by rw [aux_sym_6589]; exact max_le ha aux_sym_8993
  have aux_sym_10280 : v (T e) ≤ v 2 * v g ^ 2 := by
    refine (hle e).trans ?_
    rw [sq, sq, ← mul_assoc]; exact mul_le_mul' he aux_sym_5187
  have E2 := (aux_sym_1264 (a ^ 2 + t * b ^ 2) e).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hS2 aux_sym_5187) 2))
  have aux_sym_2639 := (aux_sym_1264 (a ^ 2) (t * b ^ 2)).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (max_le aux_sym_2090 h_step_5246) 2))
  have aux_sym_6929 : v (2 * (a ^ 2 * T a)) ≤ v 2 * v g ^ 2 :=
    aux_sym_4440 _ aux_sym_2090 ((hle a).trans ha)
  have aux_sym_3065 := hmul a a
  rw [← sq a, ← sq (v a)] at aux_sym_3065
  have h_step_20163 := aux_sym_3065.trans (mul_le_mul' le_rfl (pow_le_pow_left' ha 2))
  have E6 : v (2 * ((t * b ^ 2) * (t * T b))) ≤ v 2 * v g ^ 2 := by
    refine aux_sym_4440 _ h_step_5246 ((aux_sym_6165 le_rfl ((hle b).trans_eq (map_pow v b 2).symm)).trans h_step_5246)
  have E7 : v (t ^ 2 * (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b)) ≤ v 2 * v g ^ 2 := by
    have h7 := hmul b b
    rw [← sq b, ← sq (v b)] at h7
    rw [map_mul, map_pow]
    calc v t ^ 2 * v (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b)
        ≤ v t ^ 2 * (v 2 * (v b ^ 2) ^ 2) := mul_le_mul' le_rfl h7
      _ = v 2 * (v t * v b ^ 2) ^ 2 := by rw [mul_pow, mul_left_comm]
      _ ≤ v 2 * v g ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' aux_sym_8993 2)
  have E8 := hmul t (b ^ 2)
  rw [map_pow] at E8
  have h_step_15162 := E8.trans (mul_le_mul' le_rfl (pow_le_pow_left' aux_sym_8993 2))
  have hA : v (T g - (b ^ 2) ^ 2 * T t) ≤ v (2 * g ^ 2) := by
    rw [map_mul, map_pow]
    have eq : T g - (b ^ 2) ^ 2 * T t =
        T e + (T (a ^ 2 + t * b ^ 2 + e) - T (a ^ 2 + t * b ^ 2) - T e) +
        (T (a ^ 2 + t * b ^ 2) - T (a ^ 2) - T (t * b ^ 2)) + 2 * (a ^ 2 * T a) +
        (T (a ^ 2) - a ^ 2 * T a - a ^ 2 * T a) + 2 * ((t * b ^ 2) * (t * T b)) +
        t ^ 2 * (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b) +
        (T (t * b ^ 2) - t ^ 2 * T (b ^ 2) - (b ^ 2) ^ 2 * T t) := by
      rw [← hg]; ring
    rw [eq]
    exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le aux_sym_10280 E2) aux_sym_2639) aux_sym_6929) h_step_20163) E6) E7) h_step_15162
  obtain ⟨Z, h_step_35724⟩ : ∃ Z, Z = 2 * a * D a + 2 * t * b * D b + D e := ⟨_, rfl⟩
  have h_step_5815 : D g = b ^ 2 * D t + Z := by
    rw [h_step_35724, hg, map_add, map_add, sq, sq, D.leibniz, D.leibniz, D.leibniz]
    simp only [smul_eq_mul]; ring
  have aux_sym_9408 : ∀ x, v (D x * t) ≤ v (x * D t) := fun x => (hB x).trans_eq (map_mul v x (D t)).symm
  have aux_sym_5944 : v (t * Z) ≤ v (2 * (g * D t)) := by
    rw [show t * Z = 2 * (a * (D a * t)) + 2 * ((t * b) * (D b * t)) + D e * t by
      rw [h_step_35724]; ring]
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · refine (aux_sym_6165 le_rfl (aux_sym_6165 le_rfl (aux_sym_9408 a))).trans ?_
      rw [show a * (a * D t) = a ^ 2 * D t by ring]
      exact aux_sym_6165 le_rfl (aux_sym_6165 aux_sym_2090 le_rfl)
    · refine (aux_sym_6165 le_rfl (aux_sym_6165 le_rfl (aux_sym_9408 b))).trans ?_
      rw [show t * b * (b * D t) = (t * b ^ 2) * D t by ring]
      exact aux_sym_6165 le_rfl (aux_sym_6165 h_step_5246 le_rfl)
    · refine (aux_sym_9408 e).trans ?_
      rw [map_mul, map_mul, map_mul, ← mul_assoc]
      exact mul_le_mul' he le_rfl
  have h_step_23726 : v (T t) ≤ v (t ^ 2) := (hle t).trans_eq (map_pow v t 2).symm
  rw [h_step_5815]
  rw [show D t ^ 2 * T g - (b ^ 2 * D t + Z) ^ 2 * T t =
      D t ^ 2 * (T g - (b ^ 2) ^ 2 * T t) - T t * (2 * (b ^ 2 * D t * Z)) - T t * Z ^ 2 by ring]
  refine v.map_sub_le (v.map_sub_le ?_ ?_) ?_
  · refine (aux_sym_6165 le_rfl hA).trans (le_of_eq ?_)
    congr 1; ring
  · refine (aux_sym_6165 h_step_23726 le_rfl).trans ?_
    rw [show t ^ 2 * (2 * (b ^ 2 * D t * Z)) = (t * b ^ 2) * (t * Z) * (2 * D t) by ring]
    refine (aux_sym_6165 (aux_sym_6165 h_step_5246 aux_sym_5944) le_rfl).trans ?_
    rw [show g * (2 * (g * D t)) * (2 * D t) = 2 * (2 * (g ^ 2 * D t ^ 2)) by ring]
    refine (aux_le_lem_10292 _).trans (le_of_eq ?_)
    congr 1; ring
  · refine (aux_sym_6165 h_step_23726 le_rfl).trans ?_
    rw [show t ^ 2 * Z ^ 2 = (t * Z) ^ 2 by ring]
    refine (aux_le_lem_3172 2 aux_sym_5944).trans ?_
    rw [show (2 * (g * D t)) ^ 2 = 2 * (2 * (g ^ 2 * D t ^ 2)) by ring]
    refine (aux_le_lem_10292 _).trans (le_of_eq ?_)
    congr 1; ring

end Key

end AuxNs4836

namespace AuxNs4836

section AuxNs781
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ} {δ0 h_step_52365 q0 aux_sym_1323 : F → F} {φ : F}
  (hc : ∀ g, v (h_step_52365 g - δ0 g - φ * D g) ≤ v 2 * v g) (aux_sym_1305 : AuxStruct248 v δ0 q0)
  (f1 : AuxStruct248 v h_step_52365 aux_sym_1323) (a0 : aux_sym_49 2 v δ0) {t : F} (ht : auxDef_7003 v t)
  (hB : ∀ g, v (D g * t) ≤ v g * v (D t)) (h_step_21322 : D t ≠ 0)
include hc aux_sym_1305 f1 a0 ht hB h_step_21322

theorem aux_le_lem_5182 {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v (aux_sym_198 D h_step_52365 aux_sym_1323 g h - aux_sym_198 D δ0 q0 g h) ≤ v 2 * size D v δ0 g h ^ 2 := by
  have aux_sym_4918 := aux_sym_110 (aux_sym_5344 D δ0 h_step_52365 q0 aux_sym_1323 φ) (aux_le_lem_7364 hc aux_sym_1305 f1 a0) (aux_lem_22763 hc aux_sym_1305 f1 a0)
    (aux_le_lem_4751 hc aux_sym_1305 f1) ht hB
  have aux_sym_1386 : ∀ z, aux_sym_1323 z = q0 z + aux_sym_5344 D δ0 h_step_52365 q0 aux_sym_1323 φ z + r D δ0 h_step_52365 φ z ^ 2 := fun z => by
    unfold aux_sym_5344; ring
  have aux_sym_1538 : ∀ z, h_step_52365 z = δ0 z + φ * D z + 2 * r D δ0 h_step_52365 φ z := aux_eq_lem_3486 D δ0 h_step_52365 φ
  have h_step_16490 := aux_le_lem_4751 hc aux_sym_1305 f1
  have hR := aux_le_lem_32 hc
  generalize aux_sym_5344 D δ0 h_step_52365 q0 aux_sym_1323 φ = T at aux_sym_4918 aux_sym_1386 h_step_16490
  generalize r D δ0 h_step_52365 φ = R at aux_sym_1386 aux_sym_1538 hR
  have hκ : ∀ z, v (T z - D z ^ 2 * (T t / D t ^ 2)) ≤ v (2 * z ^ 2) := by
    intro z
    have hpos : 0 < v (D t ^ 2) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr (pow_ne_zero 2 h_step_21322))
    have e : D t ^ 2 * (T z - D z ^ 2 * (T t / D t ^ 2)) = D t ^ 2 * T z - D z ^ 2 * T t := by
      field_simp
    have k := aux_sym_4918 z
    rw [← e, show 2 * z ^ 2 * D t ^ 2 = D t ^ 2 * (2 * z ^ 2) by ring, map_mul, map_mul] at k
    exact (mul_le_mul_iff_right₀ hpos).mp k
  have hj : v (aux_sym_4775 D δ0 g h) ≤ size D v δ0 g h := le_max_left _ _
  have h_step_41157 : v (aux_sym_165 D g) ≤ size D v δ0 g h := (le_max_left _ _).trans (le_max_right _ _)
  have h_step_35954 : v (aux_sym_165 D h) ≤ size D v δ0 g h := (le_max_right _ _).trans (le_max_right _ _)
  have hρ : ∀ z, z ≠ 0 → v (R z / z) ≤ 1 := fun z hz => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr hz))).mpr (hR z)
  have eq : aux_sym_198 D h_step_52365 aux_sym_1323 g h - aux_sym_198 D δ0 q0 g h =
      2 * (aux_sym_4775 D δ0 g h * (R g / g * aux_sym_165 D h - R h / h * aux_sym_165 D g)) +
      2 * ((R g / g) ^ 2 * aux_sym_165 D h ^ 2 + (R h / h) ^ 2 * aux_sym_165 D g ^ 2 -
        (R g / g * (R h / h)) * (aux_sym_165 D g * aux_sym_165 D h)) +
      2 * ((T t / D t ^ 2 * aux_sym_165 D h ^ 2) * aux_sym_165 D g ^ 2) +
      (T g - D g ^ 2 * (T t / D t ^ 2)) / g ^ 2 * aux_sym_165 D h ^ 2 +
      (T h - D h ^ 2 * (T t / D t ^ 2)) / h ^ 2 * aux_sym_165 D g ^ 2 := by
    simp only [aux_sym_198, aux_sym_4775, symbol, aux_sym_165]
    rw [aux_sym_1538 g, aux_sym_1538 h, aux_sym_1386 g, aux_sym_1386 h]
    ring
  rw [eq]
  have hL : v (R g / g * aux_sym_165 D h - R h / h * aux_sym_165 D g) ≤ size D v δ0 g h :=
    v.map_sub_le (by rw [map_mul]; exact (mul_le_of_le_one_left' (hρ g hg)).trans h_step_35954)
      (by rw [map_mul]; exact (mul_le_of_le_one_left' (hρ h hh)).trans h_step_41157)
  have T1 := aux_sym_4440 _ hj hL
  have aux_sym_1183 : v (2 * ((R g / g) ^ 2 * aux_sym_165 D h ^ 2 + (R h / h) ^ 2 * aux_sym_165 D g ^ 2 -
      (R g / g * (R h / h)) * (aux_sym_165 D g * aux_sym_165 D h))) ≤ v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul]
    refine mul_le_mul' le_rfl (v.map_sub_le (v.map_add_le ?_ ?_) ?_)
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' (hρ g hg) 2)).trans (pow_le_pow_left' h_step_35954 2)
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' (hρ h hh) 2)).trans (pow_le_pow_left' h_step_41157 2)
    · rw [map_mul, map_mul, map_mul]
      refine (mul_le_of_le_one_left' (mul_le_one' (hρ g hg) (hρ h hh))).trans ?_
      rw [sq]; exact mul_le_mul' h_step_41157 h_step_35954
  have hC : v (T t / D t ^ 2 * aux_sym_165 D h ^ 2) ≤ 1 := by
    rw [aux_sym_165, div_pow, div_mul_div_comm, Valuation.map_div]
    refine (div_le_one₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr
      (mul_ne_zero (pow_ne_zero 2 h_step_21322) (pow_ne_zero 2 hh))))).mpr ?_
    calc v (T t * D h ^ 2) ≤ v (t ^ 2 * D h ^ 2) :=
          aux_sym_6165 ((h_step_16490 t).trans_eq (map_pow v t 2).symm) le_rfl
      _ = v ((D h * t) ^ 2) := by rw [show t ^ 2 * D h ^ 2 = (D h * t) ^ 2 by ring]
      _ ≤ v ((h * D t) ^ 2) := aux_le_lem_3172 2 ((hB h).trans_eq (map_mul v h (D t)).symm)
      _ = v (D t ^ 2 * h ^ 2) := by rw [show (h * D t) ^ 2 = D t ^ 2 * h ^ 2 by ring]
  have aux_sym_6445 : v (2 * ((T t / D t ^ 2 * aux_sym_165 D h ^ 2) * aux_sym_165 D g ^ 2)) ≤ v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_mul]
    refine mul_le_mul' le_rfl ((mul_le_of_le_one_left' hC).trans ?_)
    rw [map_pow]; exact pow_le_pow_left' h_step_41157 2
  have hk : ∀ z, z ≠ 0 → v ((T z - D z ^ 2 * (T t / D t ^ 2)) / z ^ 2) ≤ v 2 := fun z hz => by
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr (pow_ne_zero 2 hz)))]
    exact (hκ z).trans_eq (map_mul v 2 (z ^ 2))
  have aux_sym_3388 : v ((T g - D g ^ 2 * (T t / D t ^ 2)) / g ^ 2 * aux_sym_165 D h ^ 2) ≤
      v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_pow]; exact mul_le_mul' (hk g hg) (pow_le_pow_left' h_step_35954 2)
  have T5 : v ((T h - D h ^ 2 * (T t / D t ^ 2)) / h ^ 2 * aux_sym_165 D g ^ 2) ≤
      v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_pow]; exact mul_le_mul' (hk h hh) (pow_le_pow_left' h_step_41157 2)
  exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le T1 aux_sym_1183) aux_sym_6445) aux_sym_3388) T5

end AuxNs781

end AuxNs4836

theorem AuxNs4836 : auxDef_9370 := by
  intro K F _ _ _ _ _ D u hu S q0 q hb aux_sym_706 hf d g h hg hh
  obtain ⟨t, ht⟩ := hb
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have h_step_21322 : D t ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij⟩ := hu.aux_sym_8187
    have h1 := ht.2 (u i / u j)
    rw [h0, map_zero, mul_zero] at h1
    have h2 : D (u i / u j) * t = 0 := (S.aux_sym_6643).zero_iff.mp (le_antisymm h1 zero_le)
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hij h3
    · exact ht.1.1 h3
  exact aux_sym_5167.aux_sym_6426.AuxNs4836.aux_le_lem_5182 hφ aux_sym_706 (aux_sym_5167.aux_sym_6426.AuxNs4836.aux_lem_24909 S d (hf d)) S.aux_sym_1668
    ht.1 ht.2 h_step_21322 hg hh

end aux_sym_5167.aux_sym_6426
