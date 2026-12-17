module

public import Proofs.Convex.ConvexDerivFilterEq2

@[expose] public section

open Set

namespace aux_sym_4249

namespace AuxNs4312
variable {P : Type}

theorem aux_le_lem_4245 (F : AuxStruct18 P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v = q)
    (h : F.d x v = p + q) (z : P) :
    (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp := h₁ ▸ F.aux_sym_1976 x c
  have hq := h₂ ▸ F.aux_sym_1976 c v
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by linarith) h0.le⟩
  have k := F.aux_decl_458 (c := c) hr (by rw [h, h₁, div_mul_cancel₀ _ h0.ne'])
    (by rw [h, h₂]; field_simp; ring) z
  rw [h] at k
  calc _ ≤ (p + q) * _ := mul_le_mul_of_nonneg_left k h0.le
    _ = _ := by field_simp; ring

structure AuxNs22 (F : AuxStruct18 P) (L : ℝ) (A B C D : P) : Prop where
  aux_sym_1303 : F.d A B = L
  aux_sym_10091 : F.d B C = L
  cd : F.d C D = L
  aux_sym_572 : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  aux_sym_2926 : F.d B D ^ 2 = 2 * L ^ 2

theorem aux_lem_13731 (F : AuxStruct18 P) {L : ℝ} {A B C D : P} (aux_sym_1303 : F.d A B ≤ L) (aux_sym_10091 : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (aux_sym_572 : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) :
    AuxNs22 F L A B C D := by
  have q := F.aux_sym_1413 A B C D
  have n := F.aux_sym_1976
  have hL := (n A B).trans aux_sym_1303
  have h_step_21241 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two] at h_step_21241
  have s : ∀ {a b : P}, F.d a b ≤ L → F.d a b ^ 2 ≤ L ^ 2 := fun h => pow_le_pow_left₀ (n _ _) h 2
  have := s aux_sym_1303; have := s aux_sym_10091; have := s cd; have := s aux_sym_572
  have e : F.d A C = F.d B D := by nlinarith [sq_nonneg (F.d A C - F.d B D)]
  have ac : F.d A C ^ 2 = 2 * L ^ 2 := by rw [← e] at h_step_21241 q; nlinarith
  have t : ∀ {a b : P}, F.d a b ≤ L → L ^ 2 ≤ F.d a b ^ 2 → F.d a b = L :=
    fun {a b} h h' => le_antisymm h (by nlinarith [n a b])
  exact ⟨t aux_sym_1303 (by nlinarith), t aux_sym_10091 (by nlinarith), t cd (by nlinarith), t aux_sym_572 (by nlinarith), ac,
    e ▸ ac⟩

namespace AuxNs22
variable {F : AuxStruct18 P} {G : AuxNs4435 P} {L : ℝ} {A B C D : P}

theorem aux_sym_189 (h : AuxNs22 F L A B C D) : 0 ≤ L := h.aux_sym_1303 ▸ F.aux_sym_1976 A B

theorem aux_decl_301 (h : AuxNs22 F L A B C D) : AuxNs22 F L B C D A :=
  ⟨h.aux_sym_10091, h.cd, h.aux_sym_572, h.aux_sym_1303, h.aux_sym_2926, F.aux_sym_336 A C ▸ h.ac⟩

theorem aux_lem_567 (h : AuxNs22 F L A B C D) : AuxNs22 F L B A D C :=
  ⟨F.aux_sym_336 A B ▸ h.aux_sym_1303, F.aux_sym_336 D A ▸ h.aux_sym_572, F.aux_sym_336 C D ▸ h.cd, F.aux_sym_336 B C ▸ h.aux_sym_10091, h.aux_sym_2926, h.ac⟩

private theorem aux_sym_41 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem aux_le_lem_5525 (h : AuxNs22 G.toAuxStruct18 L A B C D) : L ^ 2 / 2 ≤ G.d (G.aux_sym_3431 A C (1 / 2)) B ^ 2 := by
  obtain ⟨h₁, h₂⟩ := G.d_interpolate_eq A C _ aux_sym_41
  have k := G.aux_decl_458 aux_sym_41 h₁ h₂ D
  rw [G.aux_sym_336 A D, h.aux_sym_572, h.cd, h.ac] at k
  have t := pow_le_pow_left₀ (G.aux_sym_1976 _ _) (G.aux_le_lem_7654 B (G.aux_sym_3431 A C (1 / 2)) D) 2
  rw [h.aux_sym_2926, G.aux_sym_336 B] at t
  nlinarith [sq_nonneg (G.d (G.aux_sym_3431 A C (1 / 2)) B - G.d (G.aux_sym_3431 A C (1 / 2)) D)]

theorem aux_le_lem_1595 (h : AuxNs22 G.toAuxStruct18 L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.aux_sym_3431 A C t) B := by
  rcases h.aux_sym_189.eq_or_lt with hL | hL
  · rw [← hL, mul_zero]; exact G.aux_sym_1976 _ _
  have hs : 0 < G.d A C := by nlinarith [h.ac, G.aux_sym_1976 A C]
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have e := G.aux_eq_lem_8821 A C ht aux_sym_41
  rw [abs_of_nonpos (by linarith)] at e
  have k := aux_le_lem_4245 G.toAuxStruct18 e (G.d_interpolate_eq A C _ aux_sym_41).2 (by rw [(G.d_interpolate_eq A C t ht).2]; ring) B
  rw [G.aux_sym_336 C B, h.aux_sym_10091] at k
  have k' : (1 - t) * G.d (G.aux_sym_3431 A C (1 / 2)) B ^ 2 ≤ G.d (G.aux_sym_3431 A C t) B ^ 2 / 2
      + (1 / 2 - t) * L ^ 2 - (1 / 2 - t) * (1 - t) * (G.d A C ^ 2 / 2) :=
    le_of_mul_le_mul_left (by linarith) hs
  rw [h.ac] at k'
  have := mul_le_mul_of_nonneg_left h.aux_le_lem_5525 (by linarith : (0 : ℝ) ≤ 1 - t)
  have : ((1 - t) * L) ^ 2 ≤ G.d (G.aux_sym_3431 A C t) B ^ 2 := by nlinarith [sq_nonneg (t * L)]
  nlinarith [G.aux_sym_1976 (G.aux_sym_3431 A C t) B, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) hL.le]

theorem aux_le_lem_1723 (h : AuxNs22 G.toAuxStruct18 L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r)
    (h₁ : G.d A u = r * L) (h₂ : G.d u B = (1 - r) * L) :
    L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.aux_sym_189
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := by
    intro t t0 t1
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, by linarith⟩
    obtain ⟨e₁, e₂⟩ := G.d_interpolate_eq A C t ht
    have c := G.aux_decl_458 ht e₁ e₂ u
    rw [h₁, h.ac, G.aux_sym_336 C u] at c
    have aux_sym_9805 := G.aux_le_lem_7654 (G.aux_sym_3431 A C t) u B
    rw [h₂] at aux_sym_9805
    have w := mul_le_mul_of_nonneg_left (by linarith [h.aux_le_lem_1595 t0.le t1] :
      (r - t) * L ≤ G.d (G.aux_sym_3431 A C t) u) (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ t0
    nlinarith [sq_nonneg (G.d (G.aux_sym_3431 A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 < 2 * L ^ 2 + 1 := by positivity
  have t0 : 0 < min (1 / 2) (ε / (2 * L ^ 2 + 1)) := lt_min (by norm_num) (div_pos hε hd)
  have := (le_div_iff₀ hd).1 (min_le_right (1 / 2 : ℝ) (ε / (2 * L ^ 2 + 1)))
  nlinarith [key _ t0 (min_le_left _ _)]

theorem aux_le_lem_187 (h : AuxNs22 G.toAuxStruct18 L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1)
    (z₁ : G.d A z = r * L) (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L)
    (aux_sym_2424 : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have c₁ := h.aux_lem_567.aux_le_lem_1723 (u := z) (r := 1 - r) (by linarith) (by rw [G.aux_sym_336, z₂])
    (by rw [G.aux_sym_336, z₁]; ring)
  have c₂ := h.aux_decl_301.aux_decl_301.aux_le_lem_1723 (u := u) (r := 1 - r) (by linarith) (by rw [G.aux_sym_336, aux_sym_2424])
    (by rw [G.aux_sym_336, u₁]; ring)
  have q := G.aux_sym_1413 A z u D
  rw [z₁, G.aux_sym_336 u D, u₁, h.aux_sym_572, G.aux_sym_336 A u] at q
  have : L ^ 2 ≤ G.d z u ^ 2 := by nlinarith
  nlinarith [G.aux_sym_1976 z u, h.aux_sym_189]

end AuxNs22

end AuxNs4312

end aux_sym_4249
