import Proofs.General.AuxEqLemmas38
import Proofs.Valuation.ValuationIdealRingHomEq

noncomputable section
namespace aux_sym_5167.AuxNs1900
open aux_sym_5167.AuxNs3564

theorem aux_eq_lem_5926 {B : Type} [CommRing B] (m s t : B) (h : 2 = m ^ 4 * 1 ^ 8) :
    ∃ W, (t + m * s) ^ 8 - t ^ 8 = m ^ 8 * ((s ^ 2 + s * t) ^ 4 + m ^ 2 * s ^ 2 * t ^ 6 + m ^ 4 * W) :=
  ⟨m * s * t ^ 7 + 3 * m ^ 2 * s ^ 2 * t ^ 6 + 7 * m ^ 3 * s ^ 3 * t ^ 5 + 17 * s ^ 4 * t ^ 4 + 7 * m ^ 5 * s ^ 5 * t ^ 3 +
    7 * m ^ 2 * s ^ 6 * t ^ 2 + m ^ 7 * s ^ 7 * t - (2 * s ^ 7 * t + 3 * s ^ 6 * t ^ 2 + 2 * s ^ 5 * t ^ 3), by
    linear_combination ((m * s * t ^ 7 + 3 * m ^ 2 * s ^ 2 * t ^ 6 + 7 * m ^ 3 * s ^ 3 * t ^ 5 + 7 * m ^ 5 * s ^ 5 * t ^ 3 +
      m ^ 7 * s ^ 7 * t) * (4 + 2 * m ^ 4 + m ^ 8) + (m ^ 2 * s ^ 2 * t ^ 6 + 17 * m ^ 4 * s ^ 4 * t ^ 4 +
      7 * m ^ 6 * s ^ 6 * t ^ 2) * (2 + m ^ 4) + m ^ 4 * s ^ 4 * t ^ 4 -
      m ^ 8 * (2 * s ^ 7 * t + 3 * s ^ 6 * t ^ 2 + 2 * s ^ 5 * t ^ 3)) * h⟩
theorem aux_lem_10621 {B : Type} [CommRing B] (two : (2 : B) = 0) {m s r t k l y G i h n N : B}
    (h1 : s ^ 2 + s = k * t ^ 2 + l + y * G) (h2 : (r ^ 2 + r * t) ^ 2 - (s ^ 2 + s) ^ 2 - m * (s + r * t ^ 3) = m ^ 2 * n)
    (h3 : k ^ 2 + l ^ 2 = y ^ 2 * i) (h4 : m = y ^ 2 * h) (hN : N = (t + m * r) * (1 + m * s)) (g1 : y ^ 2 * m = 0)
    (g2 : m ^ 2 = 0) : (s * (1 + t) + 1 * (r - s) * (t + m * s)) ^ 4 * N =
      y ^ 2 * (i * t ^ 5 + (1 + t) ^ 4 * G ^ 2 * t + h * (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5)) +
      t ^ 7 * (r ^ 2 + k ^ 2 * t * N + m * (r ^ 2 * s + r * t)) + (s ^ 2 * t + l ^ 2 * N + m * s ^ 2 * r) := by
  have a1 : (s * (1 + t) + 1 * (r - s) * (t + m * s)) ^ 4 = s ^ 2 + r ^ 2 * t ^ 6 + m * t ^ 4 * (s + r * t ^ 3) +
      k ^ 2 * t ^ 8 + l ^ 2 + y ^ 2 * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2) := by
    c2 two, (1 + t) ^ 4 * (s ^ 2 + s + k * t ^ 2 + l + y * G) * h1 + t ^ 4 * h2 + t ^ 4 * h3 +
      (t ^ 4 * n + m ^ 2 * ((r + s) * s) ^ 4) * g2
  have a2 : N = t + m * (s * t + r) := by linear_combination hN + r * s * g2
  rw [a1]
  linear_combination (s ^ 2 + r ^ 2 * t ^ 6 + m * t ^ 4 * (s + r * t ^ 3) + y ^ 2 * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2)) * a2 +
    (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5) * h4 + (s * t + r) * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2) * g1 +
    (s * t + r) * t ^ 4 * (s + r * t ^ 3) * g2
theorem AuxStruct114.aux_eq_zero_lem_497 {κ : Type} [Field κ] {G : AuxStruct114 κ} {t s r k i h g y y' u u' : κ} (ht : t ∉ G.C) (hk : k ∈ G.C)
    (aux_sym_5270 : k ≠ 0) (hi : i ∈ G.C) (hh' : h ∈ G.C) (hs : G.H t 1 s) (hr : G.H t 1 r) (hg : G.H t 2 g) (hy : G.H t 3 y)
    (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u') (aux_sym_4847 : s ^ 2 + s = k * (1 + t) ^ 2)
    (aux_sym_5656 : r ^ 2 + r * t = k * (1 + t) ^ 2)
    (e1 : i * t ^ 5 + (1 + t) ^ 4 * g ^ 2 * t + h * (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5) = t ^ 7 * y + y')
    (e2 : g ^ 4 * t = t ^ 7 * u + u') : ∃ c ∈ G.C, h = 0 ∧ g ^ 2 = c * t ^ 4 + (c + i) ∧ u = c ^ 2 * t ^ 2 := by
  have two := G.two
  obtain ⟨a, b, ha, hb, rfl, -, aux_sym_7858⟩ := AuxStruct114.aux_sym_1247 ht hg hu hu' e2
  rw [aux_sym_7858] at e1
  obtain ⟨z, hz⟩ : ∃ z, z = i * t + a + t * b + t ^ 4 * a + t ^ 3 * y + h * (s * t + r ^ 3 * t ^ 2) := ⟨_, rfl⟩
  have aux_sym_9587 : G.H t 6 z := by rw [hz]; hh
  have h1 := (AuxStruct114.aux_lem_114 (G := G) (t := t) (k := 7) (j := 0) (x := h * k * s + t * z)
    (y := y' + t * b + h * (s * t + k * t + k * t ^ 3 + k * s * t)) (AuxStruct114.aux_sym_1867 3) (by hh) (by hh)
    (by c2 two, e1 + t ^ 4 * hz + h * t * (s + 1) * aux_sym_4847)).toC
  obtain ⟨c, hc⟩ : ∃ c, c = h * k * s + t * z := ⟨_, rfl⟩
  rw [← hc] at h1
  have h2 := (AuxStruct114.aux_lem_114 (G := G) (t := t) (j := 0) (y := c + h * k * s) (AuxStruct114.aux_sym_1867 1) aux_sym_9587 (by hh) (by c2 two, hc)).toC
  have hw := mul_mem hh' hk
  obtain ⟨-, aux_sym_8407, aux_sym_6691⟩ := AuxStruct114.aux_sym_294 ht (add_mem (add_mem (pow_mem h1 2) (mul_mem hw h1)) (mul_mem (pow_mem hw 2) hk))
    (mul_mem hw h2) (add_mem (pow_mem h2 2) (mul_mem (pow_mem hw 2) hk))
    (by c2 two, (h * k) ^ 2 * aux_sym_4847 + (c + h * k * s + t * z + h * k) * hc)
  obtain rfl : h = 0 := by
    have : h ^ 4 * k ^ 5 = 0 := by linear_combination (h * k) ^ 2 * aux_sym_6691 - h * k * z * aux_sym_8407
    exact pow_eq_zero_iff four_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 5 aux_sym_5270))
  obtain ⟨d, hd, aux_sym_755, aux_sym_6595⟩ := AuxStruct114.aux_sym_378 ht ha hb hh' hi hh' (AuxStruct114.aux_sym_2187 (y := y + t * a) (y' := y' + t * b) ht (by hh) (by hh) (by hh)
    (by c2 two, e1))
  exact ⟨d, hd, rfl, by rw [aux_sym_7858, aux_sym_755, aux_sym_6595]; ring, by rw [aux_sym_755]; ring⟩

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [aux_sym_10736 K t]
local notation "T" => aux_decl_268 K t
theorem AuxStruct196.aux_sym_162 {C : aux_sym_190 K t} {m s r : aux_sym_3833 K t} (N : AuxStruct196 C m 1 s (r - s)) (aux_sym_8744 : aux_sym_4202 1 r) : aux_sym_6 (r ^ 2 + r * T) < 1 := by
  by_contra aux_sym_3399
  have aux_sym_7356 := N.ga; have cm := N.aux_sym_1713; have := C.aux_sym_5889; have := C.aux_sym_9587; have := C.gp; have := C.aux_sym_2925; have := C.aux_sym_8704
  have m0 := N.aux_sym_3731
  have hx : C.x = T + m * r := by linear_combination N.hx
  have hm : aux_sym_6 m < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by
    rw [← aux_lem_21375, show m ^ 4 = 2 by linear_combination -N.two, C.aux_sym_6544]; norm_num)
  have aux_sym_10513 : ∀ (R : aux_sym_22 K t) v, R.ρ v C.x = R.T v := fun R v => by rw [hx, map_add, map_mul, R.z hm, zero_mul, add_zero]
  have aux_sym_8374 : ∀ (R : aux_sym_22 K t) v, R.ρ v C.z = 1 := fun R v => by
    rw [N.hz, map_add, map_mul, R.z hm, zero_mul, add_zero, map_one]
  have aux_sym_5381 : ∀ (R : aux_sym_22 K t) v, R.ρ v C.p = R.T v := fun R v => by
    have := R.z C.speed v
    rwa [map_sub, map_mul, aux_sym_10513, aux_sym_8374, mul_one, sub_eq_zero] at this
  obtain ⟨W, hW⟩ := aux_eq_lem_5926 m s 1 N.two
  obtain ⟨W', hW'⟩ := aux_eq_lem_5926 m r T N.two
  rw [← N.hz, one_pow, one_pow, mul_one, mul_one] at hW
  rw [← hx] at hW'
  obtain ⟨n, hn, -⟩ := (cm.pow 2).aux_sym_148 (g := (r ^ 2 + r * T) ^ 2 - (s ^ 2 + s) ^ 2 - m * (s + r * T ^ 3))
    (aux_le_lem_3800 two_ne_zero (by
      obtain ⟨B, _, ψ, g1, hψ⟩ := ring_hom_eq_zero_lem_2 ((m ^ 2) ^ 2)
      have a0 := congrArg ψ N.two
      have a1 := congrArg ψ (mul_left_cancel₀ (pow_ne_zero 8 m0) (hW.symm.trans
        ((show C.z ^ 8 - 1 = C.x ^ 8 - T ^ 8 by linear_combination -C.eq).trans hW')))
      refine hψ _ ?_
      generalize r ^ 2 + r * T = x at *
      generalize s ^ 2 + s = y at *
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + g1
      c2 two, a1 + (ψ W + ψ W') * g1))
  have h_step_37178 : ∀ (R : aux_sym_22 K t) v, R.ρ v s ^ 2 + R.ρ v s = R.ρ v r ^ 2 + R.ρ v r * R.T v := fun R v => by
    have := congrArg (R.ρ v) hn
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [R.z hm] at this
    exact (R.G v).aux_sym_58 (by linear_combination -this)
  have aux_sym_2634 : aux_sym_4202 3 (0 : aux_sym_3833 K t) := (aux_sym_4202.aux_decl_458 aux_sym_10149.aux_sym_256).mono (by decide)
  obtain ⟨k, aux_sym_3549, hk⟩ : ∃ k, aux_sym_10149 k ∧ aux_sym_6 (s ^ 2 + s - k ^ 2 * (1 + T) ^ 2) < 1 := by
    obtain ⟨u, u', aux_sym_9835, h_step_5191, e2⟩ := C.aux_sym_2567 (s := (s ^ 2 + s) ^ 4 * C.p) (cm.pow 8) aux_sym_2634 aux_sym_2634
      ((congrArg aux_sym_6 (by rw [hW]; ring)).trans_lt ((cm.pow 8).aux_sym_117 (pow_ne_zero 8 m0)
        ((aux_le_lem_6500 m (m * (s ^ 2 + m ^ 2 * W) * C.p)).trans_lt hm)))
    obtain ⟨R, ⟨o, aux_sym_2141, hs, hr, hu, hu'⟩, y, y', hy, hy', e1⟩ := N.aux_decl_129 [(1, s), (1, r), (3, u), (3, u')]
      (s := (s * (1 + T) + 1 * (r - s) * (T + m * s)) ^ 4 * C.p) ⟨aux_sym_7356, aux_sym_8744, aux_sym_9835, h_step_5191⟩ aux_sym_10149.aux_sym_62
      (by rw [aux_eq_lem_4886, one_pow, one_mul, pow_two]; exact (aux_le_lem_6500 _ _).trans_lt hm) aux_sym_2634 aux_sym_2634 (by simp [aux_sym_7391, aux_eq_lem_4886])
    replace hs : R.aux_sym_8606 1 fun v => R.ρ v s := hs
    replace hu : R.aux_sym_8606 3 fun v => R.ρ v u := hu
    have h_step_10825 : R.aux_sym_8606 1 fun v => R.T v := aux_sym_2141
    choose c hc aux_sym_7858 aux_sym_755 using fun v => AuxStruct114.aux_sym_3779 (s := R.ρ v s) (s' := R.ρ v r) (u := R.ρ v u) (u' := R.ρ v u') (R.aux_sym_2812 v)
      (hs.1 v) (hr.1 v) (hy.1 v) (hy'.1 v) (hu.1 v) (hu'.1 v) (h_step_37178 R v) (by
        have := e1 v
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
        rw [R.z hm, aux_sym_5381] at this
        linear_combination this) (by
        have := e2 R v
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
        rwa [aux_sym_5381] at this)
    obtain ⟨d, cd, hd⟩ := aux_sym_22.aux_eq_lem_1409 (j := 3) (k := 8) (y := fun v => R.T v ^ 2) o aux_sym_2141 hc 1 1 (by aux_sym_1573 o)
      (fun v d b => AuxStruct114.aux_eq_lem_2099 d b) (hu.congr fun v => (aux_sym_7858 v).symm) (aux_sym_22.aux_sym_8606.congr (by aux_sym_1573 o) fun v => (aux_sym_755 v).symm)
    obtain ⟨k, aux_sym_3549, rfl⟩ := cd.aux_sym_196 four_pos
    refine ⟨k, aux_sym_3549, (R.ker _).2 fun v => ?_⟩
    have := aux_sym_755 v
    rw [hd v] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.2 (aux_sym_22.aux_decl_111 (R.G v) 2 _ _ (by linear_combination this))
  have aux_sym_4847 : ∀ (R : aux_sym_22 K t) v, R.ρ v s ^ 2 + R.ρ v s = R.ρ v (k ^ 2) * (1 + R.T v) ^ 2 := fun R v => by
    have := R.z hk v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.1 this
  obtain ⟨R₀, -⟩ := C.red [] trivial
  have hk' : aux_sym_6 (r ^ 2 + r * T - k ^ 2 * (1 + T) ^ 2) < 1 := (R₀.ker _).2 fun v => by
    have := aux_sym_4847 R₀ v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    linear_combination this - h_step_37178 R₀ v
  have aux_sym_2375 : aux_sym_6 k = 1 := le_antisymm (aux_lem_8509 _) (le_of_not_gt fun b => aux_sym_3399 ((congrArg aux_sym_6 (by ring)).trans_lt
    (aux_lt_lem_234 hk' ((aux_le_lem_6500 k (k * (1 + T) ^ 2)).trans_lt b))))
  obtain ⟨j, aux_sym_4629, hj⟩ : ∃ j, aux_sym_10149 j ∧ aux_sym_6 (C.p - j * C.x * C.z) ≤ aux_sym_6 (m ^ 2) := by
    have aux_sym_3389 : aux_sym_6 (m * k) = aux_sym_6 m := by rw [cm.aux_lem_30898, aux_sym_2375, mul_one]
    have aux_sym_8407 := (C.aux_sym_9138 (y := -(C.z * (T * C.x' - C.x * C.t'))) (y' := C.x * C.z') (by gg) (by gg)).trans
      ((congrArg aux_sym_6 (by rw [← C.aux_sym_246, hW]; ring)).trans_le
        (aux_le_lem_6500 (m * m ^ 2) (m ^ 5 * ((s ^ 2 + s) ^ 4 + m ^ 2 * s ^ 2 + m ^ 4 * W) * C.p)))
    rw [aux_eq_lem_9090, C.aux_decl_445 fun R v => by rw [aux_sym_8374]; exact one_ne_zero,
      C.aux_decl_445 fun R v => by rw [aux_sym_10513]; exact AuxStruct114.aux_lem_4187 (R.aux_sym_2812 v), max_le_iff] at aux_sym_8407
    have aux_sym_6691 : ∀ {x y : aux_sym_3833 K t}, x = m ^ 2 * y → aux_sym_6 y < 1 → aux_sym_6 x < aux_sym_6 (m * k) ^ 2 := fun e h => by
      rw [aux_sym_3389, ← aux_lem_21375, e]; exact (cm.pow 2).aux_sym_117 (pow_ne_zero 2 m0) h
    obtain ⟨j, aux_sym_4629, hj⟩ := C.aux_le_lem_6293 (cm.mul aux_sym_3549) cm aux_sym_10149.aux_sym_256 aux_sym_10149.aux_sym_256 (aux_ne_zero_lem_888 ((aux_sym_10510 m0).trans_eq aux_sym_3389.symm)) aux_sym_3389.ge (aux_sym_3290 _)
      (aux_sym_6691 (by rw [N.hz]; ring) hk) (aux_sym_6691 (by rw [hx]; ring) hk') (by simpa using aux_sym_8407.1) (by simpa using aux_sym_8407.2)
    rw [aux_sym_3389, cm.aux_lem_30898, mul_div_cancel_left₀ _ (aux_sym_10510 m0).ne', add_zero, sub_zero] at hj
    exact ⟨j, aux_sym_4629, hj⟩
  have sep : ∀ (n : ℕ) (R : aux_sym_22 K t) w, ∀ x ∈ (R.G w).C, ∀ y ∈ (R.G w).C, x * R.T w ^ (n + 1) + y = 0 →
      x = 0 ∧ y = 0 := fun n R w x hx y hy e => by
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := AuxStruct114.zero' (R.aux_sym_2812 w) hy ((AuxStruct114.H.aux_sym_135 hx).mul (AuxStruct114.H.aux_decl_268.pow n)) (by c2 (R.G w).two, e)
    exact ⟨(mul_eq_zero.1 aux_sym_6691).resolve_right (pow_ne_zero n (AuxStruct114.aux_lem_4187 (R.aux_sym_2812 w))), aux_sym_8407⟩
  obtain ⟨aux_sym_5336, aux_sym_5555, c1, aux_sym_10146, -, -, ho⟩ := C.aux_ne_zero_lem_885 (k := 2) (f := T ^ 2) (f' := 1) (g := s ^ 2 + s) (by gg) (by gg)
    (fun R w x hx y hy e => sep 1 R w x hx y hy (by rwa [map_pow, map_one, mul_one] at e)) (by gg)
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + s - (aux_sym_5336 * T ^ 2 + aux_sym_5555 * 1) = g := ⟨_, rfl⟩
  have aux_sym_1876 : aux_sym_4202 2 g := by rw [← hg]; gg
  obtain ⟨L1, -, e1⟩ := aux_lem_11678 (g ^ 2) (aux_sym_5336 ^ 2 + aux_sym_5555 ^ 2)
  obtain ⟨L, aux_sym_9065, eL⟩ := aux_lem_11678 L1 m
  rw [e1] at eL
  obtain ⟨y, aux_sym_1371, rfl⟩ := aux_sym_9065.aux_sym_196 two_pos
  have aux_sym_5404 := (le_max_right _ _).trans eL.ge
  have p0 := (aux_sym_10510 m0).trans_le aux_sym_5404
  have aux_sym_3129 := aux_ne_zero_lem_888 p0
  have m1 : aux_sym_6 (m ^ 2) < aux_sym_6 (y ^ 2) := ((congrArg aux_sym_6 (pow_two m)).trans_lt (cm.aux_sym_117 m0 hm)).trans_le aux_sym_5404
  obtain ⟨G, rfl, -, h_step_19571⟩ := aux_sym_1371.aux_sym_148 (aux_le_lem_3800 two_ne_zero (((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge))
  replace aux_sym_1876 := h_step_19571 2 aux_sym_1876
  obtain ⟨i, hi, ci, -⟩ := aux_sym_9065.aux_sym_148 (((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge)
  obtain ⟨h, hh', ch, -⟩ := aux_sym_9065.aux_sym_148 aux_sym_5404
  replace ci := ci (by cn)
  replace ch := ch cm
  have hg' : s ^ 2 + s = aux_sym_5336 * T ^ 2 + aux_sym_5555 + y * G := by linear_combination hg
  obtain ⟨u, u', aux_sym_9835, h_step_5191, e2⟩ := C.aux_sym_2567 (π := m ^ 8 * (y ^ 2) ^ 2) (s := G ^ 4 * C.p) (y := m ^ 8 * (aux_sym_5336 ^ 4 * T * C.p))
    (y' := m ^ 8 * (aux_sym_5555 ^ 4 * C.p + m ^ 2 * s ^ 2 * T)) (by cn) (by gg) (by gg)
    ((congrArg aux_sym_6 (by rw [hW]; ring)).trans_lt (N.up 8 (f := ((s ^ 2 + s) ^ 4 + m ^ 2 * s ^ 2 + m ^ 4 * W) * C.p -
      (y ^ 2) ^ 2 * (G ^ 4 * C.p) - T ^ 7 * (aux_sym_5336 ^ 4 * T * C.p) - (aux_sym_5555 ^ 4 * C.p + m ^ 2 * s ^ 2 * T)) (by
      obtain ⟨B, _, ψ, hψ⟩ := aux_decl_65 (K := K) (t := t) (aux_sym_10510 (pow_ne_zero 2 aux_sym_3129))
      have g1 := (hψ _).2 (aux_lt_lem_277 m1 m1.le)
      have g2 := (hψ _).2 (aux_lt_lem_277 ((cm.aux_sym_117 (g := C.p - T) m0 ((R₀.ker _).2 fun v => by
        rw [map_sub, aux_sym_5381, sub_self])).trans_le aux_sym_5404) aux_sym_5404)
      have a0 := congrArg ψ N.two
      rw [← hψ, hg']
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + g1
      c2 two, ψ W * ψ C.p * g1 + ψ s ^ 2 * g2)))
  obtain ⟨R, ⟨o, aux_sym_2141, hs, hr, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.aux_decl_129 [(1, s), (1, r), (2, G), (3, u), (3, u')]
    (s := j * (i * T ^ 5 + (1 + T) ^ 4 * G ^ 2 * T + h * (s ^ 3 * T + r ^ 3 * T ^ 6 + s * T ^ 5)))
    (y₀ := j * (r ^ 2 + aux_sym_5336 ^ 2 * T * (C.x * C.z) + m * (r ^ 2 * s + r * T)))
    (y₁ := j * (s ^ 2 * T + aux_sym_5555 ^ 2 * (C.x * C.z) + m * s ^ 2 * r)) ⟨aux_sym_7356, aux_sym_8744, aux_sym_1876, aux_sym_9835, h_step_5191⟩ aux_sym_9065
    (by rwa [one_pow, one_mul]) (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := aux_decl_65 (K := K) (t := t) p0
      have g1 := (hψ _).2 (aux_sym_9065.aux_sym_117 aux_sym_3129 hm)
      have g2 := (hψ _).2 m1
      have aux_sym_8244 := (hψ _).2 (hj.trans_lt m1)
      have a0 := congrArg ψ N.two
      have a1 := congrArg ψ hg'
      have a2 := congrArg ψ hn
      have a3 := congrArg ψ hi
      have aux_sym_6438 := congrArg ψ hh'
      have aux_sym_6135 := congrArg ψ (congrArg₂ (· * ·) hx N.hz)
      rw [← hψ]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 aux_sym_8244 a0 a1 a2 a3 aux_sym_6438 aux_sym_6135 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ m ^ 2 * g2
      have := aux_lem_10621 two a1 a2 a3 aux_sym_6438 aux_sym_6135 g1 g2
      generalize (ψ s * (1 + ψ T) + 1 * (ψ r - ψ s) * (ψ T + ψ m * ψ s)) ^ 4 = q at this ⊢
      linear_combination ψ j * this + q * aux_sym_8244)
  replace hG : R.aux_sym_8606 2 fun v => R.ρ v G := hG
  replace hu : R.aux_sym_8606 3 fun v => R.ρ v u := hu
  have h_step_10825 : R.aux_sym_8606 1 fun v => R.T v := aux_sym_2141
  choose d hd aux_sym_7858 aux_sym_755 aux_sym_6595 using fun v => AuxStruct114.aux_eq_zero_lem_497 (s := R.ρ v s) (r := R.ρ v r) (g := R.ρ v G) (u := R.ρ v u)
    (u' := R.ρ v u') (R.aux_sym_2812 v) (aux_sym_22.aux_sym_135 (aux_sym_3549.pow 2) v) (R.nz (aux_sym_3549.pow 2) (by rw [aux_lem_21375, aux_sym_2375, one_pow]) v) (aux_sym_22.aux_sym_135 ci v)
    (aux_sym_22.aux_sym_135 ch v) (hs.1 v) (hr.1 v) (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (aux_sym_4847 R v)
    ((h_step_37178 R v).symm.trans (aux_sym_4847 R v)) (by
      have a1 := R.z ((hj.trans_lt m1).trans_le (aux_lem_8509 _)) v
      have a2 := e1 v
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2
      rw [aux_sym_5381, aux_sym_10513, aux_sym_8374] at a1
      rwa [mul_right_cancel₀ (AuxStruct114.aux_lem_4187 (R.aux_sym_2812 v)) (show R.ρ v j * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, aux_sym_5381] at this)
  obtain ⟨d', cd, hd'⟩ := aux_sym_22.aux_eq_lem_1409 (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o aux_sym_2141 hd 1 0 (by aux_sym_1573 o)
    (fun v d b => AuxStruct114.aux_eq_lem_2099 d b) (hu.congr fun v => (aux_sym_6595 v).symm)
    (aux_sym_22.aux_sym_8606.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i) (by aux_sym_1573 o) fun v => by c2 (R.G v).two, aux_sym_755 v)
  obtain ⟨d1, aux_sym_10046, f1⟩ := cd.aux_sym_196 two_pos
  obtain ⟨d2, aux_sym_4544, f2⟩ := (cd.add ci).aux_sym_196 two_pos
  have h_step_2443 := ho y G d1 d2 aux_sym_1371 (left_ne_zero_of_mul (pow_two y ▸ aux_sym_3129)) hg aux_sym_10046 aux_sym_4544 ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have aux_sym_6438 := aux_sym_755 v
    rw [hd' v] at aux_sym_6438
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 aux_sym_6438 ⊢
    exact sub_eq_zero.2 ((R.G v).aux_sym_58 (by c2 (R.G v).two, aux_sym_6438 + R.T v ^ 4 * a1 + a2)))
  have aux_sym_6438 := aux_sym_755 R.root
  rw [R.z h_step_2443, zero_pow two_ne_zero] at aux_sym_6438
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := sep 3 R _ _ (hd _) _ (add_mem (hd _) (aux_sym_22.aux_sym_135 ci _)) aux_sym_6438.symm
  rw [aux_sym_7014, zero_add] at aux_sym_619
  refine (max_lt (max_lt ?_ ?_) ?_).ne eL.symm
  · rw [mul_pow]; exact aux_sym_9065.aux_sym_117 aux_sym_3129 ((congrArg aux_sym_6 (pow_two G)).trans_lt ((aux_le_lem_6500 _ _).trans_lt h_step_2443))
  · rw [hi]; exact aux_sym_9065.aux_sym_117 aux_sym_3129 (R.fld_625 _ ci _ aux_sym_619)
  · exact (congrArg aux_sym_6 hh').trans_lt (aux_sym_9065.aux_sym_117 aux_sym_3129 (R.fld_625 _ ch _ (aux_sym_7858 R.root)))

end aux_sym_5167.AuxNs1900
