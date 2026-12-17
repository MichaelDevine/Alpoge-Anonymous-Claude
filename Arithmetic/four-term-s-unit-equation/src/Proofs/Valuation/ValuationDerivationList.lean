import Proofs.Valuation.ValuationDerivationEq

noncomputable section
namespace aux_sym_5167.AuxNs1603
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426 AuxNs1900

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {E : Derivation K F F} {u θ η : Fin 4 → F} {δ : F → F}
variable (E u θ η δ) in
def aux_sym_4070 : List F := [1, aux_sym_157 u 0, aux_sym_157 u 1, aux_sym_157 u 2, aux_sym_10006 E u, aux_sym_157 u 0 * aux_decl_181 E u ^ 7, aux_sym_2275 u * aux_sym_1443 E u ^ 4, aux_sym_2275 u * aux_sym_1100 E u θ ^ 4,
  AuxStruct291 E u θ η δ, aux_sym_7019 E u θ η δ 1, aux_sym_157 u 0 * aux_sym_5372 E u θ η δ ^ 4, aux_sym_157 u 0 * aux_sym_2701 E u 0 3 ^ 8, aux_sym_157 u 0 * aux_sym_2033 E u δ ^ 8,
  aux_sym_2701 E u 1 3 * aux_sym_2701 E u 0 3 ^ 2 / 56, aux_sym_1100 E u θ - aux_sym_2701 E u 1 3 * aux_sym_2701 E u 0 3 ^ 2 / 56,
  -aux_sym_9659 E u θ η δ * aux_sym_2701 E u 0 3 ^ 2 / 56, aux_sym_5372 E u θ η δ - -aux_sym_9659 E u θ η δ * aux_sym_2701 E u 0 3 ^ 2 / 56,
  δ (aux_sym_157 u 0) / aux_sym_157 u 0 * aux_sym_2701 E u 1 3, δ (aux_sym_157 u 1) / aux_sym_157 u 1 * aux_sym_2701 E u 0 3, δ (aux_sym_157 u 1) / aux_sym_157 u 1,
  aux_sym_9659 E u θ η δ / aux_sym_10006 E u * aux_sym_2701 E u 1 3, aux_sym_2701 E u 1 3]
section
variable {σ : Type} [SetLike σ F] [SubringClass σ F] {O : σ}
variable (E u θ η δ O) in
structure aux_sym_8954 : Prop extends AuxStruct54 E u θ η where
  aux_sym_6275 : ∀ g ∈ O, E g ∈ O
  aux_sym_4684 : ∀ g ∈ O, δ g ∈ O
  g : ∀ i, i ≠ 0 → aux_sym_157 u i ∈ O ∧ (aux_sym_157 u i)⁻¹ ∈ O
  c : ∀ i, θ i ∈ O ∧ η i ∈ O
  aux_sym_6329 : (7 : F)⁻¹ ∈ O
variable (h : aux_sym_8954 E u θ η δ O)
include h
omit [CharZero F] in
theorem aux_sym_8954.all : ∀ i, i ≠ 0 → aux_sym_2701 E u i 3 ∈ O ∧ E (aux_sym_2701 E u i 3) ∈ O ∧ aux_sym_4711 E u θ η δ i 3 ∈ O ∧ δ (aux_sym_157 u i) / aux_sym_157 u i ∈ O :=
  fun i hi => by
    have a : aux_sym_2701 E u i 3 ∈ O := by
      rw [← h.toAuxStruct54.aux_sym_3928, aux_sym_165, div_eq_mul_inv]; exact mul_mem (h.aux_sym_6275 _ (h.g i hi).1) (h.g i hi).2
    exact ⟨a, h.aux_sym_6275 _ a, add_mem (sub_mem (h.c i).2 (h.c 3).2) (h.aux_sym_4684 _ (sub_mem a (sub_mem (h.c i).1 (h.c 3).1))),
      by rw [div_eq_mul_inv]; exact mul_mem (h.aux_sym_4684 _ (h.g i hi).1) (h.g i hi).2⟩
omit [CharZero F] in
theorem aux_sym_8954.aux_sym_2275 : ∃ r ∈ O, aux_sym_2275 u = aux_sym_157 u 0 * r :=
  ⟨_, mul_mem (h.g 1 (by decide)).1 (pow_mem (h.g 2 (by decide)).2 3), by rw [AuxNs1603.aux_sym_2275]; ring⟩
theorem aux_sym_8954.aux_sym_364 : ∃ β ∈ O, ∃ β' ∈ O, aux_sym_1100 E u θ = aux_sym_2701 E u 1 3 * (E (aux_sym_2701 E u 0 3) + aux_sym_2701 E u 0 3 ^ 2 / 7) + β * aux_sym_2701 E u 0 3 + β' := by
  obtain ⟨_, _, -⟩ := h.all 1 (by decide)
  have := (h.c 0).1; have := (h.c 3).1; have := h.aux_sym_6329
  exact ⟨12 * 7⁻¹ * aux_sym_2701 E u 1 3 * (θ 0 - θ 3) - E (aux_sym_2701 E u 1 3) - aux_sym_2701 E u 1 3 ^ 2, by vr,
    -(6 * 7⁻¹ * aux_sym_2701 E u 1 3 * (θ 0 - θ 3) ^ 2), by vr, by simp only [aux_sym_1100, aux_sym_1443, aux_sym_1028, aux_sym_6886]; ring⟩
omit [CharZero F] in
theorem aux_sym_8954.aux_sym_74 : aux_sym_10006 E u ∈ O ∧ aux_sym_9659 E u θ η δ ∈ O ∧ ((aux_sym_10006 E u)⁻¹ ∈ O → aux_sym_7019 E u θ η δ 1 ∈ O) := by
  obtain ⟨_, _, _, _⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  have : aux_sym_9659 E u θ η δ ∈ O := by rw [aux_sym_9659]; vr
  exact ⟨by rw [aux_sym_10006, aux_sym_1028]; vr, this, fun _ => by rw [aux_sym_7019, div_eq_mul_inv (aux_sym_9659 E u θ η δ)]; vr⟩
theorem aux_sym_8954.aux_sym_3429 (M0 : aux_sym_10006 E u ≠ 0) {r r' : F} (hr : r ∈ O) (hr' : r' ∈ O) (e : δ (aux_decl_181 E u) = aux_decl_181 E u * r + r')
    (h0 : δ (aux_sym_157 u 0) / aux_sym_157 u 0 ∈ O) : ∃ β ∈ O, ∃ β' ∈ O,
      aux_sym_5372 E u θ η δ = -aux_sym_9659 E u θ η δ * (E (aux_sym_2701 E u 0 3) + aux_sym_2701 E u 0 3 ^ 2 / 7) + β * aux_sym_2701 E u 0 3 + β' := by
  obtain ⟨_, _, _, -⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  obtain ⟨_, _, -⟩ := h.aux_sym_74
  have := h.aux_sym_6329
  obtain ⟨n, hn⟩ : ∃ n, n = r * aux_sym_10006 E u - (aux_sym_4711 E u θ η δ 1 3 * E (aux_sym_2701 E u 2 3) - aux_sym_4711 E u θ η δ 2 3 * E (aux_sym_2701 E u 1 3)) +
    aux_sym_10006 E u * (δ (aux_sym_157 u 0) / aux_sym_157 u 0) * 7⁻¹ := ⟨_, rfl⟩
  have : n ∈ O := by rw [hn]; vr
  refine ⟨n - aux_sym_9659 E u θ η δ * (aux_sym_2701 E u 2 3 - aux_sym_2701 E u 1 3) * 7⁻¹, by vr, (aux_sym_2701 E u 2 3 - aux_sym_2701 E u 1 3) * n +
    aux_sym_9659 E u θ η δ * (E (aux_sym_2701 E u 1 3) - E (aux_sym_2701 E u 2 3)) + r' * aux_sym_10006 E u, by vr, ?_⟩
  have e1 := mul_div_cancel₀ (aux_sym_9659 E u θ η δ) M0
  rw [aux_sym_5372, aux_sym_7019, AuxStruct291, e, hn]
  generalize aux_sym_9659 E u θ η δ / aux_sym_10006 E u = ρ at e1
  simp only [aux_sym_9659, aux_sym_1028, aux_decl_181, map_add, map_sub] at e1 ⊢
  linear_combination -(aux_sym_2701 E u 0 3 - aux_sym_2701 E u 1 3 + aux_sym_2701 E u 2 3) * aux_sym_2701 E u 0 3 / 7 * e1
theorem aux_sym_8954.aux_decl_202 (h0 : aux_sym_157 u 0 ∈ O ∧ (aux_sym_157 u 0)⁻¹ ∈ O) : aux_sym_157 u 0 * aux_decl_181 E u ^ 7 ∈ O ∧ AuxNs1603.aux_sym_2275 u * aux_sym_1443 E u ^ 4 ∈ O ∧
    AuxNs1603.aux_sym_2275 u * aux_sym_1100 E u θ ^ 4 ∈ O ∧ AuxStruct291 E u θ η δ ∈ O ∧ (aux_sym_10006 E u ≠ 0 → aux_sym_157 u 0 * aux_sym_5372 E u θ η δ ^ 4 ∈ O) ∧
    aux_sym_157 u 0 * aux_sym_2701 E u 0 3 ^ 8 ∈ O ∧ aux_sym_157 u 0 * aux_sym_2033 E u δ ^ 8 ∈ O := by
  obtain ⟨_, _, _, _⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  obtain ⟨_, _, -⟩ := h.aux_sym_74
  obtain ⟨r, _, e⟩ := h.aux_sym_2275
  obtain ⟨b, _, b', _, e'⟩ := h.aux_sym_364
  have := h.aux_sym_6329; have := h0.1
  have c : aux_sym_2701 E u 0 3 ∈ O := by rw [← h.toAuxStruct54.aux_sym_3928, aux_sym_165, div_eq_mul_inv]; exact mul_mem (h.aux_sym_6275 _ h0.1) h0.2
  have x : δ (aux_sym_157 u 0) / aux_sym_157 u 0 ∈ O := by rw [div_eq_mul_inv]; exact mul_mem (h.aux_sym_4684 _ h0.1) h0.2
  have g : aux_decl_181 E u ∈ O := by rw [aux_decl_181]; vr
  have := h.aux_sym_6275 _ c; have := h.aux_sym_6275 _ g; have dg := h.aux_sym_4684 _ g
  refine ⟨by vr, by rw [e, aux_sym_1443, aux_sym_1028]; vr, by rw [e, e', div_eq_mul_inv]; vr, by rw [AuxStruct291, aux_sym_1028, aux_sym_1028]; vr, fun M0 => ?_, by vr,
    by rw [aux_sym_2033]; vr⟩
  obtain ⟨b, _, b', _, e⟩ := h.aux_sym_3429 M0 (zero_mem _) dg (by ring) x
  rw [e, div_eq_mul_inv]; vr
end

theorem aux_decl_348 {w v : Valuation F Γ} {t : F} {Y : Γ} (aux_sym_6589 : aux_sym_9762 K v) (ht : aux_sym_9748 (v t) = 1)
    (h : aux_sym_8954 E u θ η δ v.valuationSubring) (hd : ∀ g, v (δ g) ≤ v g) (hm : aux_sym_9748 (v (aux_sym_157 u 0)) = (8 : ℕ))
    (aux_sym_4091 : ∀ x ∈ aux_sym_4070 E u θ η δ, ∀ y ∈ aux_sym_4070 E u θ η δ, v y < v x → w y < w x) (h_step_51333 : v (aux_sym_10006 E u) = 1) (va : v (aux_sym_2701 E u 1 3) = 1)
    (aux_sym_3417 : v (aux_sym_157 u 0 * aux_sym_5372 E u θ η δ ^ 4) = 1) (h2 : w 2 < 1) (aux_sym_5691 : w (aux_sym_10006 E u) = 1) (aux_sym_4203 : w (aux_sym_2701 E u 1 3) = 1)
    (hY : w 2 ≤ Y) (hz : w (aux_sym_157 u 0 * aux_sym_1100 E u θ ^ 4) ≤ w 2 ^ 12) (hA : w (aux_sym_7019 E u θ η δ 1) ≤ Y)
    (aux_sym_5952 : w (aux_sym_157 u 0 * aux_sym_2033 E u δ ^ 8) < w 2 ^ 8) : w (aux_sym_157 u 0 * aux_sym_5372 E u θ η δ ^ 4) < Y ^ 4 := by
  have aux_sym_6713 := h.toAuxStruct54.aux_sym_6713 0
  have M0 : aux_sym_10006 E u ≠ 0 := fun z => by simpa [z] using h_step_51333
  have x0 : δ (aux_sym_157 u 0) / aux_sym_157 u 0 ∈ v.valuationSubring := by
    show v _ ≤ 1
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 aux_sym_6713))]; exact hd _
  obtain ⟨r, hr, e⟩ := aux_lem_13051 (hd (aux_decl_181 E u))
  obtain ⟨b, aux_sym_8407, b', aux_sym_6691, e1⟩ := h.aux_sym_3429 M0 hr (zero_mem _) (by linear_combination e) x0
  obtain ⟨c, c1, c', aux_sym_10146, e2⟩ := h.aux_sym_364
  have l1 := (lead aux_sym_6589 ht h.aux_sym_6275 aux_sym_6713 hm (neg_mem h.aux_sym_74.2.1) aux_sym_8407 aux_sym_6691 (by rwa [h.toAuxStruct54.aux_sym_3928]) (by omega)).2.2 rfl (Or.inr aux_sym_3417)
  have aux_sym_1247 := (lead (X := aux_sym_1100 E u θ) aux_sym_6589 ht h.aux_sym_6275 aux_sym_6713 hm va.le c1 aux_sym_10146 (by rwa [h.toAuxStruct54.aux_sym_3928]) (by omega)).2.2 rfl
  rw [h.toAuxStruct54.aux_sym_3928] at l1 aux_sym_1247
  replace aux_sym_1247 := aux_sym_1247 (Or.inl (by
    rw [← aux_sym_3417, map_mul, map_mul, map_pow, map_pow, v.map_eq_of_sub_lt l1.1]
    simp only [map_div₀, map_mul, va, l1.2.1]))
  have aux_sym_3055 := w.map_eq_of_sub_lt (aux_sym_4091 _ (by simp [aux_sym_4070]) _ (by simp [aux_sym_4070]) l1.1)
  have aux_sym_2416 := w.map_eq_of_sub_lt (aux_sym_4091 _ (by simp [aux_sym_4070]) _ (by simp [aux_sym_4070]) aux_sym_1247.1)
  have p2 : 0 < w 2 := zero_lt_iff.2 (w.ne_zero_iff.2 two_ne_zero)
  have h_step_24576 : w 56 = w 2 ^ 3 := by
    rw [show (56 : F) = 2 ^ 3 * 7 by norm_num, map_mul, map_pow,
      aux_lem_16503 (x := 7) h2 w.map_one (aux_sym_8340 (r := 3) (ofNat_mem _ _) (by norm_num)), mul_one]
  have sz : ∀ α X, w X = w (α * aux_sym_2701 E u 0 3 ^ 2 / 56) → w (aux_sym_157 u 0 * X ^ 4) * w 2 ^ 12 =
      w (aux_sym_157 u 0 * aux_sym_2701 E u 0 3 ^ 8) * w α ^ 4 := fun α X e => by
    rw [map_mul, map_pow, e, show 12 = 3 * 4 from rfl, pow_mul, ← h_step_24576]
    simp only [← map_pow, ← map_mul]
    congr 1; ring
  have s1 := sz _ _ aux_sym_3055
  have s2 := (sz _ _ aux_sym_2416).ge.trans (mul_le_mul' hz le_rfl)
  rw [aux_sym_4203, one_pow, mul_one] at s2
  have aux_sym_3783 : w (-aux_sym_9659 E u θ η δ) = w (aux_sym_9659 E u θ η δ / aux_sym_10006 E u * aux_sym_2701 E u 1 3) := by
    rw [Valuation.map_neg, map_mul, map_div₀, aux_sym_5691, aux_sym_4203, div_one, mul_one]
  have aux_sym_3415 : 0 < Y ^ 4 := pow_pos (p2.trans_le hY) 4
  refine lt_of_mul_lt_mul_right (a := w 2 ^ 12) ?_ zero_le'
  rw [s1]
  rcases le_or_gt (w (-aux_sym_9659 E u θ η δ)) Y with k | k
  · refine (mul_le_mul' s2 (pow_le_pow_left' k 4)).trans_lt ?_
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left aux_sym_3415 (pow_lt_one₀ zero_le' h2 (by norm_num))) (pow_pos p2 12)
  · have aux_sym_5336 : w (δ (aux_sym_157 u 1) / aux_sym_157 u 1) = w (aux_sym_9659 E u θ η δ / aux_sym_10006 E u * aux_sym_2701 E u 1 3) :=
      w.map_eq_of_sub_lt (hA.trans_lt (k.trans_eq aux_sym_3783))
    have aux_sym_5555 : v (δ (aux_sym_157 u 1) / aux_sym_157 u 1) = 1 := le_antisymm (h.all 1 (by decide)).2.2.2 (le_of_not_gt fun z =>
      (aux_sym_4091 _ (by simp [aux_sym_4070]) _ (by simp [aux_sym_4070]) (by
        rwa [map_mul, map_div₀ v (aux_sym_9659 E u θ η δ), h_step_51333, va, ← Valuation.map_neg v (aux_sym_9659 E u θ η δ), l1.2.1, div_one, mul_one])).ne aux_sym_5336)
    have aux_sym_3657 : w (aux_sym_2033 E u δ) = w (δ (aux_sym_157 u 1) / aux_sym_157 u 1 * aux_sym_2701 E u 0 3) :=
      w.map_sub_eq_of_lt_right (aux_sym_4091 _ (by simp [aux_sym_4070]) _ (by simp [aux_sym_4070]) (by
        rw [map_mul, map_mul, va, aux_sym_5555, mul_one, one_mul]; exact lt_of_le_of_lt x0 l1.2.2))
    rw [map_mul, map_pow, aux_sym_3657, map_mul, aux_sym_5336, ← aux_sym_3783, mul_pow, mul_left_comm, ← map_pow w (aux_sym_2701 E u 0 3), ← map_mul] at aux_sym_5952
    refine lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 2 zero_le' ?_) (mul_le_mul' (pow_le_pow_left' hY 4) le_rfl)
    rw [mul_pow, ← pow_mul, pow_two, mul_assoc, mul_comm _ (w _ ^ (4 * 2))]
    refine (mul_le_mul' s2 le_rfl).trans_lt ((mul_lt_mul_of_pos_left aux_sym_5952 (mul_pos (pow_pos p2 12) (pow_pos p2 12))).trans_eq ?_)
    simp only [← pow_add, ← pow_mul]

theorem aux_lt_lem_887 {κ : Type} [Field κ] {G : AuxStruct114 κ} {z P a b : κ} {t : Fin 3 → κ} (hz : z ∉ G.C) (ht : ∀ i, t i ∈ G.C ∧ t i ≠ 0)
    (e : t 0 = t 1 + t 2) (ha : a ∈ G.C) (hb : b ∈ G.C) (hP : G.H z 4 P) (h0 : b ≠ 0 ∨ a = 0 ∧ P ≠ 0)
    (h : ∀ d, G.v d z < 1 → G.v d (P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2) ≤ G.v d z ^ 4) :
    ∃ d i, G.v d (1 + t i * z) < 1 ∧ G.v d P = 1 := by
  have two := G.two
  have c0 := (ht 0).1; have c1 := (ht 1).1; have aux_sym_10146 := (ht 2).1
  have z0 := AuxStruct114.aux_lem_4187 hz
  have hN : G.H z 4 (P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2) := by hh
  obtain ⟨k, hk, aux_sym_6527⟩ : ∃ k ∈ G.C, P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2 = k * z ^ 4 := by
    refine ⟨_, G.reg _ fun d => ?_, (div_mul_cancel₀ _ (pow_ne_zero 4 z0)).symm⟩
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((G.v d).ne_zero_iff.2 z0)) 4)]
    exact (lt_or_ge (G.v d z) 1).elim (h d) fun c => by simpa [max_eq_right c] using hN d
  by_contra no
  have key : ∀ i, k + b ^ 2 * t i ^ 2 = 0 := fun i => by
    obtain ⟨d, hd⟩ : ∃ d, G.v d (1 + t i * z) < 1 := by_contra fun c => hz (by
      have := G.C.inv_mem (G.reg (1 + t i * z)⁻¹ fun d => by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt fun y => c ⟨d, y⟩))
      rw [inv_inv] at this
      have := mul_mem (G.C.inv_mem (ht i).1) (sub_mem this (one_mem _))
      rwa [add_sub_cancel_left, inv_mul_cancel_left₀ (ht i).2] at this)
    have aux_sym_7014 : G.v d z = 1 := by
      have := (G.v d).map_one_add_of_lt hd
      rwa [show 1 + (1 + t i * z) = t i * z by c2 two, two, map_mul, AuxStruct114.aux_sym_303 (ht i).1 (ht i).2, one_mul] at this
    have r : ∀ {n x}, G.H z n x → G.v d x ≤ 1 := fun c => by simpa [aux_sym_7014] using c d
    obtain ⟨y, hy, aux_sym_5223⟩ : ∃ y, G.H z 2 y ∧ (1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z) = (1 + t i * z) * y := by
      fin_cases i
      exacts [⟨(1 + t 1 * z) * (1 + t 2 * z), by hh, mul_assoc _ _ _⟩, ⟨(1 + t 0 * z) * (1 + t 2 * z), by hh,
        show _ = (1 + t 1 * z) * _ by ring⟩, ⟨(1 + t 0 * z) * (1 + t 1 * z), by hh, mul_comm _ _⟩]
    have ci := (ht i).1
    have s1 := mul_lt_one_of_lt_of_le hd (r (show G.H z 3 (a * y + b ^ 2 * z ^ 2 * (1 + t i * z)) by hh))
    rw [← map_mul] at s1
    have s2 := (G.v d).map_add_lt ((r hP).lt_of_ne fun c => no ⟨d, i, hd, c⟩) s1
    rw [show P + (1 + t i * z) * (a * y + b ^ 2 * z ^ 2 * (1 + t i * z)) = (k + b ^ 2 * t i ^ 2) * z ^ 4 by
      c2 two, aux_sym_6527 + a * aux_sym_5223, map_mul, map_pow, aux_sym_7014, one_pow, mul_one] at s2
    exact by_contra fun c => s2.ne (AuxStruct114.aux_sym_303 (add_mem hk (mul_mem (pow_mem hb 2) (pow_mem ci 2))) c d)
  have aux_sym_3389 : b = 0 := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (show (b * t 0) ^ 2 = 0 by
    rw [e]; c2 two, key 1 + key 2))).resolve_right (ht 0).2
  obtain ⟨a0, P0⟩ := h0.resolve_left fun c => c aux_sym_3389
  have := key 0
  rw [aux_sym_3389] at this aux_sym_6527
  rw [a0] at aux_sym_6527
  exact P0 (by linear_combination aux_sym_6527 + z ^ 4 * this)

end aux_sym_5167.AuxNs1603
