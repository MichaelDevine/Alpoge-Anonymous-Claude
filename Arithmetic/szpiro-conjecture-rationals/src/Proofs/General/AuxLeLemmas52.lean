module

public import Proofs.Convex.ConvexDerivFilterEq

@[expose] public section

open Set

namespace aux_sym_4249

namespace AuxNs4312
variable {P : Type}

theorem aux_le_lem_4245 (F : AuxStruct18 P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v = q) (h : F.d x v = p + q)
    (z : P) : (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp : 0 ≤ p := h₁ ▸ F.aux_sym_1976 _ _
  have hq : 0 ≤ q := h₂ ▸ F.aux_sym_1976 _ _
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h0).2 (by linarith)⟩
  have key := F.aux_decl_458 (x := x) (v := v) (c := c) hr (by rw [h₁, h]; field_simp)
    (by rw [h₂, h]; field_simp; ring) z
  have := mul_le_mul_of_nonneg_left key h0.le
  refine this.trans_eq ?_
  rw [h]
  field_simp
  ring

structure AuxNs22 (F : AuxStruct18 P) (L : ℝ) (A B C D : P) : Prop where
  aux_sym_1303 : F.d A B = L
  aux_sym_10091 : F.d B C = L
  cd : F.d C D = L
  aux_sym_572 : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  aux_sym_2926 : F.d B D ^ 2 = 2 * L ^ 2

theorem aux_lem_13731 (F : AuxStruct18 P) {L : ℝ} {A B C D : P} (aux_sym_1303 : F.d A B ≤ L) (aux_sym_10091 : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (aux_sym_572 : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) : AuxNs22 F L A B C D := by
  have hL : 0 ≤ L := (F.aux_sym_1976 _ _).trans aux_sym_1303
  have hq := F.aux_sym_1413 A B C D
  have hs : 8 * L ^ 2 ≤ (F.d A C + F.d B D) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, show (2 : ℝ) ^ 2 * 2 = 8 by norm_num] at this
  have h1 := pow_le_pow_left₀ (F.aux_sym_1976 _ _) aux_sym_1303 2
  have h2 := pow_le_pow_left₀ (F.aux_sym_1976 _ _) aux_sym_10091 2
  have h3 := pow_le_pow_left₀ (F.aux_sym_1976 _ _) cd 2
  have h4 := pow_le_pow_left₀ (F.aux_sym_1976 _ _) aux_sym_572 2
  have hd : (F.d A C - F.d B D) ^ 2 ≤ 0 := by nlinarith
  have he : F.d A C = F.d B D := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd (sq_nonneg _)))
  rw [he] at hq hs
  have side : ∀ {s : ℝ}, 0 ≤ s → s ≤ L → L ^ 2 ≤ s ^ 2 → s = L := fun h0 h1 h2 =>
    le_antisymm h1 (le_of_sq_le_sq h2 h0)
  refine ⟨side (F.aux_sym_1976 _ _) aux_sym_1303 ?_, side (F.aux_sym_1976 _ _) aux_sym_10091 ?_, side (F.aux_sym_1976 _ _) cd ?_,
    side (F.aux_sym_1976 _ _) aux_sym_572 ?_, ?_, ?_⟩
  all_goals try rw [he]
  all_goals nlinarith

namespace AuxNs22
variable {F : AuxStruct18 P} {G : AuxNs4435 P} {L : ℝ} {A B C D : P}

theorem aux_sym_189 (h : AuxNs22 F L A B C D) : 0 ≤ L := h.aux_sym_1303 ▸ F.aux_sym_1976 _ _

theorem aux_decl_301 (h : AuxNs22 F L A B C D) : AuxNs22 F L B C D A :=
  ⟨h.aux_sym_10091, h.cd, h.aux_sym_572, h.aux_sym_1303, h.aux_sym_2926, F.aux_sym_336 A C ▸ h.ac⟩

theorem aux_lem_567 (h : AuxNs22 F L A B C D) : AuxNs22 F L B A D C :=
  ⟨F.aux_sym_336 A B ▸ h.aux_sym_1303, F.aux_sym_336 D A ▸ h.aux_sym_572, F.aux_sym_336 C D ▸ h.cd, F.aux_sym_336 B C ▸ h.aux_sym_10091, h.aux_sym_2926, h.ac⟩

theorem aux_le_lem_5525 (h : AuxNs22 G.toAuxStruct18 L A B C D) : L ^ 2 / 2 ≤ G.d (G.aux_sym_3431 A C (1 / 2)) B ^ 2 := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h₁, h₂⟩ := G.d_interpolate_eq A C _ hr
  have hD := G.aux_decl_458 hr h₁ h₂ D
  have ht := G.aux_le_lem_7654 B (G.aux_sym_3431 A C (1 / 2)) D
  rw [G.aux_sym_336 A D, h.aux_sym_572, h.cd, h.ac] at hD
  rw [G.aux_sym_336 B (G.aux_sym_3431 A C (1 / 2))] at ht
  have := pow_le_pow_left₀ (G.aux_sym_1976 _ _) ht 2
  rw [h.aux_sym_2926] at this
  nlinarith [sq_nonneg (G.d (G.aux_sym_3431 A C (1 / 2)) B - G.d (G.aux_sym_3431 A C (1 / 2)) D)]

theorem aux_le_lem_1595 (h : AuxNs22 G.toAuxStruct18 L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.aux_sym_3431 A C t) B := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hL := h.aux_sym_189
  rcases hL.eq_or_lt with rfl | hL'
  · simpa using G.aux_sym_1976 _ _
  have he : 0 < G.d A C := by
    refine (G.aux_sym_1976 _ _).lt_of_ne' fun h0 => ?_
    have := h.ac
    rw [h0] at this
    nlinarith
  have e₁ : G.d (G.aux_sym_3431 A C t) (G.aux_sym_3431 A C (1 / 2)) = (1 / 2 - t) * G.d A C := by
    rw [G.aux_eq_lem_8821 A C ht hr, abs_of_nonpos (by linarith), neg_sub]
  have key := aux_le_lem_4245 G.toAuxStruct18 e₁ (G.d_interpolate_eq A C _ hr).2 (by rw [(G.d_interpolate_eq A C t ht).2]; ring) B
  rw [G.aux_sym_336 C B, h.aux_sym_10091] at key
  have hm := mul_le_mul_of_nonneg_left h.aux_le_lem_5525 (show 0 ≤ 1 - t by linarith)
  have aux_sym_4918 : (1 - t) * G.d (G.aux_sym_3431 A C (1 / 2)) B ^ 2 ≤ G.d (G.aux_sym_3431 A C t) B ^ 2 / 2 + (1 / 2 - t) * L ^ 2 -
      (1 / 2 - t) * (1 - t) * G.d A C ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) he
  rw [h.ac] at aux_sym_4918
  refine le_of_sq_le_sq ?_ (G.aux_sym_1976 _ _)
  nlinarith [sq_nonneg (t * L)]

theorem aux_le_lem_1723 (h : AuxNs22 G.toAuxStruct18 L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r) (h₁ : G.d A u = r * L)
    (h₂ : G.d u B = (1 - r) * L) : L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.aux_sym_189
  have key : ∀ t, 0 < t → t ≤ 1 / 2 → L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := fun t h0 h1 => by
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0.le, by linarith⟩
    have aux_sym_7077 := G.aux_decl_458 ht (G.d_interpolate_eq A C t ht).1 (G.d_interpolate_eq A C t ht).2 u
    have aux_sym_6778 := G.aux_le_lem_7654 (G.aux_sym_3431 A C t) u B
    have hB := h.aux_le_lem_1595 h0.le h1
    rw [h₁, h.ac, G.aux_sym_336 C u] at aux_sym_7077
    have hu : (r - t) * L ≤ G.d (G.aux_sym_3431 A C t) u := by linarith
    have := mul_le_mul_of_nonneg_left hu (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [sq_nonneg (G.d (G.aux_sym_3431 A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < 2 * L ^ 2 + 1 := by positivity
  refine (key (min (1 / 2) (ε / (2 * L ^ 2 + 1))) (by positivity) (min_le_left ..)).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith

theorem aux_le_lem_187 (h : AuxNs22 G.toAuxStruct18 L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1) (z₁ : G.d A z = r * L)
    (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L) (aux_sym_2424 : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have hz := h.aux_lem_567.aux_le_lem_1723 (u := z) (r := 1 - r) (by linarith) (G.aux_sym_336 z B ▸ z₂)
    (by rw [G.aux_sym_336, z₁]; ring)
  have hu := h.aux_decl_301.aux_decl_301.aux_le_lem_1723 (u := u) (r := 1 - r) (by linarith) (G.aux_sym_336 u C ▸ aux_sym_2424)
    (by rw [G.aux_sym_336, u₁]; ring)
  have hq := G.aux_sym_1413 A z u D
  rw [z₁, G.aux_sym_336 u D, u₁, h.aux_sym_572, G.aux_sym_336 A u] at hq
  refine le_of_sq_le_sq ?_ (G.aux_sym_1976 _ _)
  nlinarith

end AuxNs22

end AuxNs4312

end aux_sym_4249
