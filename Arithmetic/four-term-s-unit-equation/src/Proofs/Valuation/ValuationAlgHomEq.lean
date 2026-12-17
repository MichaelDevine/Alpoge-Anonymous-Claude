import Proofs.Valuation.ValuationAlgHom2

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899
open Classical

namespace AuxNs5781

theorem aux_lem_10337 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

section
variable {F : Type} [Field F] {w : Valuation F Γ}

theorem aux_sym_8686 {t : F} (ht : Odd (aux_sym_9748 (w t))) (a b : F) :
    w (a ^ 2 + t * b ^ 2) = max (w a ^ 2) (w t * w b ^ 2) := by
  have aux_sym_9449 : w t ≠ 0 := by
    intro h; rw [h] at ht; simp [aux_sym_9748] at ht
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have ha' : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).mpr hb
  rw [Valuation.map_add_of_distinct_val, map_pow, map_mul, map_pow]
  rw [map_pow, map_mul, map_pow]
  intro h
  have h2 := congrArg aux_sym_9748 h
  rw [pow_two, pow_two, aux_lem_10337 ha' ha', aux_lem_10337 aux_sym_9449 (mul_ne_zero hb' hb'), aux_lem_10337 hb' hb'] at h2
  obtain ⟨k, hk⟩ := ht
  omega

theorem aux_decl_370 {x y x' y' : F} (h : w x ≤ w y) (h' : w x' ≤ w y') : w (x * x') ≤ w (y * y') := by
  rw [map_mul, map_mul]; exact mul_le_mul' h h'

theorem aux_sym_9586 {x y x' y' : F} (h : w x ≤ w y) (hx : x' = x) (hy : y = y') : w x' ≤ w y' := by
  subst hx hy; exact h

theorem aux_lem_29694 {x y : F} (h : w (x ^ 2) ≤ w (y ^ 2)) : w x ≤ w y := by
  rw [map_pow, map_pow] at h
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h

theorem aux_le_lem_550 {x y : F} (h : w x ≤ w y) : w (x ^ 2) ≤ w (y ^ 2) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h 2

theorem aux_sym_266 {x y r : F} (hx : w x ≤ w r) (hy : w y ≤ w r) : w (x + y) ≤ w r :=
  Valuation.map_add_le w hx hy

def aux_sym_10453 (w : Valuation F Γ) (r T : F) : Prop := w (T ^ 2) ≤ w (2 * r ^ 2)

theorem aux_sym_10453.add {r x y : F} (hx : aux_sym_10453 w r x) (hy : aux_sym_10453 w r y) : aux_sym_10453 w r (x + y) := by
  unfold aux_sym_10453 at *
  rw [map_pow] at *
  rcases le_total (w x) (w y) with h | h
  · exact (pow_le_pow_left' (Valuation.map_add_le w h le_rfl) 2).trans hy
  · exact (pow_le_pow_left' (Valuation.map_add_le w le_rfl h) 2).trans hx

theorem aux_sym_10453.aux_sym_191 {r x : F} (hx : aux_sym_10453 w r x) : aux_sym_10453 w r (-x) := by
  unfold aux_sym_10453 at *; rwa [neg_sq]

theorem aux_sym_10453.aux_sym_60 {r x y : F} (hx : aux_sym_10453 w r x) (hy : aux_sym_10453 w r y) : aux_sym_10453 w r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.aux_sym_191

theorem aux_sym_10453.aux_sym_256 {r : F} : aux_sym_10453 w r 0 := by
  unfold aux_sym_10453; simp

theorem aux_sym_10453.congr {r x y : F} (hx : aux_sym_10453 w r x) (h : x = y) : aux_sym_10453 w r y := h ▸ hx

end
end AuxNs5781
namespace AuxNs5781
section
variable {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)

structure AuxNs327 : Prop where
  two : (2 : F) ≠ 0
  small : w 2 < 1
  add : ∀ x y, w (δ (x + y) - δ x - δ y) ≤ w 2 * max (w x) (w y)
  mul : ∀ x y, w (δ (x * y) - x * δ y - y * δ x) ≤ w 2 * (w x * w y)
  prime : w (δ 2 - 2) ≤ w 2 * w 2

variable (t : F)

def X (g A B C : F) : F := (δ g - 2 * A * δ A - 2 * t * B * δ B - B ^ 2 * δ t) / 2 - C - δ C

def Q (g A B C : F) : F := A ^ 2 * t * B ^ 2 + X δ t g A B C ^ 2

def AuxNs998 (r g A B C : F) : Prop :=
  g = A ^ 2 + t * B ^ 2 + 2 * C ∧ w (A ^ 2) ≤ w r ∧ w (t * B ^ 2) ≤ w r ∧ w C ≤ w r

variable {w δ t}

theorem AuxNs327.aux_le_lem_115 (H : AuxNs327 w δ) : w 2 ≤ w 1 := by rw [map_one]; exact H.small.le

theorem AuxNs327.aux_decl_754 (H : AuxNs327 w δ) {x y : F} (h : w x ≤ w y) : w (2 * x) ≤ w y := by
  rw [map_mul]; exact (mul_le_mul' H.aux_le_lem_115 h).trans (by rw [map_one, one_mul])

theorem AuxNs327.aux_sym_8482 (H : AuxNs327 w δ) {x y : F} (h : w x ≤ w (2 * y)) : w (x / 2) ≤ w y := by
  have h2 : 0 < w 2 := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr H.two
  rw [Valuation.map_div, div_le_iff₀ h2]; rw [map_mul] at h; rwa [mul_comm]

theorem AuxNs327.aux_sym_8077 (H : AuxNs327 w δ) (x y : F) : w (δ (x * y) - x * δ y - y * δ x) ≤ w (2 * (x * y)) := by
  rw [map_mul, map_mul]; exact H.mul x y

theorem AuxNs327.aux_le_lem_9232 (H : AuxNs327 w δ) (x : F) : w (δ (x ^ 2) - 2 * x * δ x) ≤ w (2 * x ^ 2) := by
  have := H.aux_sym_8077 x x
  rw [← pow_two] at this
  convert this using 2; ring

theorem AuxNs327.aux_sym_253 (H : AuxNs327 w δ) {x y r : F} (hx : w x ≤ w r) (hy : w y ≤ w r) :
    w (δ (x + y) - δ x - δ y) ≤ w (2 * r) := by
  rw [map_mul]; exact (H.add x y).trans (mul_le_mul' le_rfl (max_le hx hy))

theorem AuxNs327.aux_sym_2418 (H : AuxNs327 w δ) : w (δ 2 - 2) ≤ w (2 * 2) := by
  rw [map_mul]; exact H.prime

theorem AuxNs327.aux_le_lem_6656 (H : AuxNs327 w δ) {r g A B C : F} (hd : AuxNs998 w t r g A B C) :
    w (X δ t g A B C) ≤ w r := by
  obtain ⟨rfl, hA, hB, hC⟩ := hd
  have h2C : w (2 * C) ≤ w r := H.aux_decl_754 hC
  have hAB : w (A ^ 2 + t * B ^ 2) ≤ w r := aux_sym_266 hA hB
  have e : X δ t (A ^ 2 + t * B ^ 2 + 2 * C) A B C =
      (δ (A ^ 2 + t * B ^ 2 + 2 * C) - δ (A ^ 2 + t * B ^ 2) - δ (2 * C)) / 2 +
      (δ (A ^ 2 + t * B ^ 2) - δ (A ^ 2) - δ (t * B ^ 2)) / 2 +
      (δ (A ^ 2) - 2 * A * δ A) / 2 + (δ (t * B ^ 2) - t * δ (B ^ 2) - B ^ 2 * δ t) / 2 +
      t * (δ (B ^ 2) - 2 * B * δ B) / 2 + (δ (2 * C) - 2 * δ C - C * δ 2) / 2 +
      C * (δ 2 - 2) / 2 := by
    unfold X; field_simp [H.two]; ring
  rw [e]
  refine aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact H.aux_sym_8482 (H.aux_sym_253 hAB h2C)
  · exact H.aux_sym_8482 (H.aux_sym_253 hA hB)
  · exact H.aux_sym_8482 ((H.aux_le_lem_9232 A).trans (aux_decl_370 le_rfl hA))
  · exact H.aux_sym_8482 ((H.aux_sym_8077 t (B ^ 2)).trans (aux_decl_370 le_rfl hB))
  · exact H.aux_sym_8482 ((aux_decl_370 (le_refl (w t)) (H.aux_le_lem_9232 B)).trans (aux_sym_9586 (aux_decl_370 le_rfl hB) (by ring) rfl))
  · exact H.aux_sym_8482 ((H.aux_sym_8077 2 C).trans (aux_decl_370 le_rfl h2C))
  · exact H.aux_sym_8482 ((aux_decl_370 (le_refl (w C)) H.aux_sym_2418).trans (aux_sym_9586 (aux_decl_370 le_rfl h2C) (by ring) rfl))

end
end AuxNs5781
namespace AuxNs5781
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem AuxNs327.aux_lem_1309 (H : AuxNs327 w δ) {x r : F} (h : w (x ^ 2) ≤ w (r ^ 2)) : aux_sym_10453 w r (2 * x) := by
  have := aux_decl_370 (le_refl (w 2)) (H.aux_decl_754 h)
  unfold aux_sym_10453; exact aux_sym_9586 this (by ring) rfl

theorem aux_lem_7760 {x r : F} (h : w (x ^ 2) ≤ w (2 * r ^ 2)) : aux_sym_10453 w r x := h

theorem AuxNs327.aux_lem_30086 (H : AuxNs327 w δ) {k x y r : F} (h : w ((k * x * y) ^ 2) ≤ w (r ^ 2)) :
    aux_sym_10453 w r (k * (δ (x * y) - x * δ y - y * δ x)) := by
  have h1 := aux_le_lem_550 (aux_decl_370 (le_refl (w k)) (H.aux_sym_8077 x y))
  have h2 := H.aux_lem_1309 h
  unfold aux_sym_10453 at *; exact h1.trans (aux_sym_9586 h2 (by ring) rfl)

theorem AuxNs327.aux_lem_2988 (H : AuxNs327 w δ) {k x y r : F} (h : w ((k * x * y) ^ 2) ≤ w (2 * r ^ 2)) :
    aux_sym_10453 w r (k * (δ (x * y) - x * δ y - y * δ x) / 2) := by
  have h1 := aux_decl_370 (le_refl (w k)) (H.aux_sym_8077 x y)
  have h2 := aux_le_lem_550 (H.aux_sym_8482 (aux_sym_9586 h1 rfl (show k * (2 * (x * y)) = 2 * (k * x * y) by ring)))
  unfold aux_sym_10453; exact h2.trans h

theorem AuxNs327.aux_lem_3671 (H : AuxNs327 w δ) {k x r : F} (h : w ((k * x ^ 2) ^ 2) ≤ w (2 * r ^ 2)) :
    aux_sym_10453 w r (k * (δ (x ^ 2) - 2 * x * δ x) / 2) := by
  have h1 := aux_decl_370 (le_refl (w k)) (H.aux_le_lem_9232 x)
  have h2 := aux_le_lem_550 (H.aux_sym_8482 (aux_sym_9586 h1 rfl (show k * (2 * x ^ 2) = 2 * (k * x ^ 2) by ring)))
  unfold aux_sym_10453; exact h2.trans h

theorem AuxNs327.aux_lem_21440 (H : AuxNs327 w δ) {k r : F} (h : w (k ^ 2) ≤ w (r ^ 2)) :
    aux_sym_10453 w r (k * (δ 2 - 2) / 2) := by
  have h1 := aux_decl_370 (le_refl (w k)) H.aux_sym_2418
  have h2 := aux_le_lem_550 (H.aux_sym_8482 (aux_sym_9586 h1 rfl (show k * (2 * 2) = 2 * (2 * k) by ring)))
  have h3 := H.aux_lem_1309 h
  unfold aux_sym_10453 at *; exact h2.trans h3

theorem aux_lem_165 (x y : F) : ∃ s, w x ≤ w s ∧ w y ≤ w s ∧ (s = x ∨ s = y) := by
  rcases le_total (w x) (w y) with h | h
  · exact ⟨y, h, le_rfl, Or.inr rfl⟩
  · exact ⟨x, le_rfl, h, Or.inl rfl⟩

theorem AuxNs327.aux_lem_17723 (H : AuxNs327 w δ) {k x y r : F} (hx : w ((k * x) ^ 2) ≤ w (r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (r ^ 2)) : aux_sym_10453 w r (k * (δ (x + y) - δ x - δ y)) := by
  obtain ⟨s, hxs, aux_sym_3988, hs⟩ := aux_lem_165 (w := w) x y
  have h1 := aux_le_lem_550 (aux_decl_370 (le_refl (w k)) (H.aux_sym_253 hxs aux_sym_3988))
  have aux_sym_1427 : w ((k * s) ^ 2) ≤ w (r ^ 2) := by rcases hs with rfl | rfl <;> assumption
  have h2 := H.aux_lem_1309 aux_sym_1427
  unfold aux_sym_10453 at *; exact h1.trans (aux_sym_9586 h2 (by ring) rfl)

theorem AuxNs327.aux_lem_20073 (H : AuxNs327 w δ) {k x y r : F} (hx : w ((k * x) ^ 2) ≤ w (2 * r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (2 * r ^ 2)) : aux_sym_10453 w r (k * (δ (x + y) - δ x - δ y) / 2) := by
  obtain ⟨s, hxs, aux_sym_3988, hs⟩ := aux_lem_165 (w := w) x y
  have h1 := aux_decl_370 (le_refl (w k)) (H.aux_sym_253 hxs aux_sym_3988)
  have h2 := aux_le_lem_550 (H.aux_sym_8482 (aux_sym_9586 h1 rfl (show k * (2 * s) = 2 * (k * s) by ring)))
  have aux_sym_1427 : w ((k * s) ^ 2) ≤ w (2 * r ^ 2) := by rcases hs with rfl | rfl <;> assumption
  unfold aux_sym_10453; exact h2.trans aux_sym_1427

theorem aux_sym_10453.le (H : AuxNs327 w δ) {r x : F} (h : aux_sym_10453 w r x) : w x ≤ w r :=
  aux_lem_29694 (h.trans (H.aux_decl_754 le_rfl))

end
end AuxNs5781
namespace AuxNs5781
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem AuxNs327.drop (H : AuxNs327 w δ) {x y : F} (h : w x ≤ w (2 * y)) : w x ≤ w y :=
  h.trans (H.aux_decl_754 le_rfl)

theorem AuxNs327.aux_decl_17 (H : AuxNs327 w δ) (ht : Odd (aux_sym_9748 (w t))) {r A B α β D : F}
    (he : α ^ 2 + t * β ^ 2 = 2 * D - 2 * (A * α) - 2 * (t * B * β))
    (hA : w (A ^ 2) ≤ w r) (hB : w (t * B ^ 2) ≤ w r) (hD : w D ≤ w r) :
    w (α ^ 2) ≤ w (2 * r) ∧ w (t * β ^ 2) ≤ w (2 * r) := by
  have ho := aux_sym_8686 ht α β
  have hα : w (α ^ 2) ≤ w (α ^ 2 + t * β ^ 2) := by rw [ho, map_pow]; exact le_max_left _ _
  have hβ : w (t * β ^ 2) ≤ w (α ^ 2 + t * β ^ 2) := by
    rw [ho, map_mul, map_pow]; exact le_max_right _ _
  suffices hS : w (α ^ 2 + t * β ^ 2) ≤ w (2 * r) from ⟨hα.trans hS, hβ.trans hS⟩
  have key : ∀ u, w (u ^ 2) ≤ w (r * (α ^ 2 + t * β ^ 2)) →
      w (α ^ 2 + t * β ^ 2) ≤ w (2 * u) → w (α ^ 2 + t * β ^ 2) ≤ w (2 * r) := by
    intro u hu h
    by_cases h0 : w (α ^ 2 + t * β ^ 2) = 0
    · rw [h0]; exact zero_le
    have h1 := (aux_decl_370 h h).trans (aux_sym_9586 (aux_decl_370 (le_refl (w (2 * 2))) hu) (by ring)
      (show (2 : F) * 2 * (r * (α ^ 2 + t * β ^ 2)) = 2 * 2 * r * (α ^ 2 + t * β ^ 2) by ring))
    have h_step_48525 : w (α ^ 2 + t * β ^ 2) * w (α ^ 2 + t * β ^ 2) ≤
        w (2 * 2 * r) * w (α ^ 2 + t * β ^ 2) := by
      rw [← map_mul, ← map_mul]; exact h1
    exact (le_of_mul_le_mul_right h_step_48525 (zero_lt_iff.mpr h0)).trans
      (aux_sym_9586 (H.aux_decl_754 (le_refl (w (2 * r)))) (by ring) rfl)
  have hle : w (α ^ 2 + t * β ^ 2) ≤
      max (max (w (2 * D)) (w (2 * (A * α)))) (w (2 * (t * B * β))) := by
    rw [he]; exact (Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl)
  rcases le_max_iff.mp hle with h | h
  · rcases le_max_iff.mp h with h' | h'
    · exact h'.trans (aux_decl_370 le_rfl hD)
    · exact key (A * α) (aux_sym_9586 (aux_decl_370 hA hα) (by ring) rfl) h'
  · exact key (t * B * β) (aux_sym_9586 (aux_decl_370 hB hβ) (by ring) rfl) h

theorem AuxNs327.aux_lem_361 [CharZero F] (H : AuxNs327 w δ) (ht : Odd (aux_sym_9748 (w t))) {r g A B C A' B' C' : F}
    (h1 : AuxNs998 w t r g A B C) (h2 : AuxNs998 w t r g A' B' C') :
    w (Q δ t g A' B' C' - Q δ t g A B C) ≤ w (2 * r ^ 2) := by
  obtain ⟨hg1, hA, hB, hC⟩ := h1
  have aux_sym_1538 : AuxNs998 w t r g A B C := ⟨hg1, hA, hB, hC⟩
  obtain ⟨hg2, hA', hB', hC'⟩ := h2
  obtain ⟨α, rfl⟩ : ∃ α, A' = A + α := ⟨A' - A, by ring⟩
  obtain ⟨β, rfl⟩ : ∃ β, B' = B + β := ⟨B' - B, by ring⟩
  obtain ⟨D, rfl⟩ : ∃ D, C = C' + D := ⟨C - C', by ring⟩
  have hD : w D ≤ w r := by
    have e : D = (C' + D) - C' := by ring
    rw [e]; exact Valuation.map_sub_le w hC hC'
  have he : α ^ 2 + t * β ^ 2 = 2 * D - 2 * (A * α) - 2 * (t * B * β) := by
    linear_combination hg1 - hg2
  obtain ⟨hα, hβ⟩ := H.aux_decl_17 ht he hA hB hD
  have h_step_13381 : w ((A * α) ^ 2) ≤ w (r ^ 2) := H.drop (aux_sym_9586 (aux_decl_370 hA hα) (by ring) (by ring))
  have h_step_6508 : w ((t * B * β) ^ 2) ≤ w (r ^ 2) := H.drop (aux_sym_9586 (aux_decl_370 hB hβ) (by ring) (by ring))
  have hα2 : w ((α ^ 2) ^ 2) ≤ w (2 * r ^ 2) :=
    H.drop (aux_sym_9586 (aux_le_lem_550 hα) rfl (by ring))
  have h_step_6493 : w ((t * β ^ 2) ^ 2) ≤ w (2 * r ^ 2) :=
    H.drop (aux_sym_9586 (aux_le_lem_550 hβ) rfl (by ring))
  have hU : aux_sym_10453 w r (2 * (A * α) + α ^ 2) := (H.aux_lem_1309 h_step_13381).add hα2
  have hW : aux_sym_10453 w r (t * (2 * (B * β) + β ^ 2)) :=
    ((H.aux_lem_1309 h_step_6508).add h_step_6493).congr (by ring)
  have aux_sym_8118 : w (2 * (A * α) + α ^ 2) ≤ w (2 * r) := aux_sym_266 (aux_decl_370 le_rfl (aux_lem_29694 h_step_13381)) hα
  have aux_sym_6200 : w (t * (2 * (B * β) + β ^ 2)) ≤ w (2 * r) :=
    aux_sym_9586 (aux_sym_266 (aux_decl_370 le_rfl (aux_lem_29694 h_step_6508)) hβ) (by ring) rfl
  have hδ : δ (2 * D) = δ (2 * (A * α) + α ^ 2 + t * (2 * (B * β) + β ^ 2)) :=
    congrArg δ (by linear_combination -he)
  have hX : aux_sym_10453 w r (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) := by
    have e : X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D) =
        A * α + t * B * β +
        -(A + α) * (δ (A + α) - δ A - δ α) +
        -(t * (B + β)) * (δ (B + β) - δ B - δ β) +
        1 * (δ (C' + D) - δ C' - δ D) +
        -1 * (δ (2 * D) - 2 * δ D - D * δ 2) / 2 +
        -D * (δ 2 - 2) / 2 +
        1 * (δ (2 * (A * α) + α ^ 2 + t * (2 * (B * β) + β ^ 2)) - δ (2 * (A * α) + α ^ 2) -
          δ (t * (2 * (B * β) + β ^ 2))) / 2 +
        1 * (δ (A * α) - A * δ α - α * δ A) +
        A * α * (δ 2 - 2) / 2 +
        1 * (δ (2 * (A * α)) - 2 * δ (A * α) - A * α * δ 2) / 2 +
        1 * (δ (2 * (A * α) + α ^ 2) - δ (2 * (A * α)) - δ (α ^ 2)) / 2 +
        1 * (δ (α ^ 2) - 2 * α * δ α) / 2 +
        1 * (δ (t * (2 * (B * β) + β ^ 2)) - t * δ (2 * (B * β) + β ^ 2) -
          (2 * (B * β) + β ^ 2) * δ t) / 2 +
        t * (δ (B * β) - B * δ β - β * δ B) +
        t * (B * β) * (δ 2 - 2) / 2 +
        t * (δ (2 * (B * β)) - 2 * δ (B * β) - B * β * δ 2) / 2 +
        t * (δ (2 * (B * β) + β ^ 2) - δ (2 * (B * β)) - δ (β ^ 2)) / 2 +
        t * (δ (β ^ 2) - 2 * β * δ β) / 2 := by
      unfold X; linear_combination (1 / 2 : F) * hδ
    rw [e]
    repeat' refine aux_sym_10453.add ?_ ?_
    · exact aux_lem_7760 (aux_sym_9586 (aux_decl_370 hA hα) (by ring) (by ring))
    · exact aux_lem_7760 (aux_sym_9586 (aux_decl_370 hB hβ) (by ring) (by ring))
    · exact H.aux_lem_17723 (aux_sym_9586 (aux_decl_370 hA' hA) (by ring) (by ring))
        (H.drop (aux_sym_9586 (aux_decl_370 hA' hα) (by ring) (by ring)))
    · exact H.aux_lem_17723 (aux_sym_9586 (aux_decl_370 hB' hB) (by ring) (by ring))
        (H.drop (aux_sym_9586 (aux_decl_370 hB' hβ) (by ring) (by ring)))
    · exact H.aux_lem_17723 (aux_sym_9586 (aux_le_lem_550 hC') (by ring) rfl) (aux_sym_9586 (aux_le_lem_550 hD) (by ring) rfl)
    · exact H.aux_lem_2988 (aux_sym_9586 (H.aux_lem_1309 (aux_le_lem_550 hD)) (by ring) rfl)
    · exact H.aux_lem_21440 (aux_sym_9586 (aux_le_lem_550 hD) (by ring) rfl)
    · exact H.aux_lem_20073 (aux_sym_9586 hU (by ring) rfl) (aux_sym_9586 hW (by ring) rfl)
    · exact H.aux_lem_30086 (aux_sym_9586 h_step_13381 (by ring) rfl)
    · exact H.aux_lem_21440 h_step_13381
    · exact H.aux_lem_2988 (aux_sym_9586 (H.aux_lem_1309 h_step_13381) (by ring) rfl)
    · exact H.aux_lem_20073 (aux_sym_9586 (H.aux_lem_1309 h_step_13381) (by ring) rfl) (aux_sym_9586 hα2 (by ring) rfl)
    · exact H.aux_lem_3671 (aux_sym_9586 hα2 (by ring) rfl)
    · exact H.aux_lem_2988 (aux_sym_9586 hW (by ring) rfl)
    · exact H.aux_lem_30086 (aux_sym_9586 h_step_6508 (by ring) rfl)
    · exact H.aux_lem_21440 (aux_sym_9586 h_step_6508 (by ring) rfl)
    · exact H.aux_lem_2988 (aux_sym_9586 (H.aux_lem_1309 h_step_6508) (by ring) rfl)
    · exact H.aux_lem_20073 (aux_sym_9586 (H.aux_lem_1309 h_step_6508) (by ring) rfl) (aux_sym_9586 h_step_6493 (by ring) rfl)
    · exact H.aux_lem_3671 (aux_sym_9586 h_step_6493 (by ring) rfl)
  have hX1 := H.aux_le_lem_6656 aux_sym_1538
  have e : Q δ t g (A + α) (B + β) C' - Q δ t g A B (C' + D) =
      A ^ 2 * (t * (2 * (B * β) + β ^ 2)) + (2 * (A * α) + α ^ 2) * (t * B ^ 2) +
      (2 * (A * α) + α ^ 2) * (t * (2 * (B * β) + β ^ 2)) +
      (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) ^ 2 +
      2 * X δ t g A B (C' + D) * (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) := by
    unfold Q; ring
  rw [e]
  refine aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 ?_ ?_) ?_) hX) ?_
  · exact aux_sym_9586 (aux_decl_370 hA aux_sym_6200) rfl (by ring)
  · exact aux_sym_9586 (aux_decl_370 aux_sym_8118 hB) rfl (by ring)
  · exact H.drop (aux_sym_9586 (aux_decl_370 aux_sym_8118 aux_sym_6200) rfl (by ring))
  · exact aux_sym_9586 (aux_decl_370 (aux_decl_370 (le_refl (w 2)) hX1) (aux_sym_10453.le H hX)) rfl (by ring)

end
end AuxNs5781
namespace AuxNs5781
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem AuxNs998.mono {s r g A B C : F} (h : AuxNs998 w t s g A B C) (hs : w s ≤ w r) : AuxNs998 w t r g A B C :=
  ⟨h.1, h.2.1.trans hs, h.2.2.1.trans hs, h.2.2.2.trans hs⟩

theorem AuxNs327.aux_lem_4815 (H : AuxNs327 w δ) {k x y r : F} (hx : w ((k * (x - y)) ^ 2) ≤ w (r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (r ^ 2)) : aux_sym_10453 w r (k * (δ x - δ (x - y) - δ y)) := by
  have := H.aux_lem_17723 hx hy; rwa [sub_add_cancel] at this

theorem AuxNs327.aux_lem_11818 (H : AuxNs327 w δ) {r g h a b c a' b' c' : F} (hg : AuxNs998 w t r g a b c)
    (hh : AuxNs998 w t r h a' b' c') :
    AuxNs998 w t r (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) := by
  obtain ⟨rfl, ha, hb, hc⟩ := hg
  obtain ⟨rfl, ha', hb', hc'⟩ := hh
  have aux_sym_9233 : w (a * a') ≤ w r := aux_lem_29694 (aux_sym_9586 (aux_decl_370 ha ha') (by ring) (by ring))
  have h_step_51704 : w (t * (b * b')) ≤ w r := aux_lem_29694 (aux_sym_9586 (aux_decl_370 hb hb') (by ring) (by ring))
  refine ⟨by ring, ?_, ?_, ?_⟩
  · exact aux_sym_9586 (aux_sym_266 (aux_sym_266 ha ha') (H.aux_decl_754 aux_sym_9233)) (by ring) rfl
  · exact aux_sym_9586 (aux_sym_266 (aux_sym_266 hb hb') (H.aux_decl_754 h_step_51704)) (by ring) rfl
  · exact Valuation.map_sub_le w (aux_sym_266 hc hc') (aux_sym_266 aux_sym_9233 h_step_51704)

theorem AuxNs327.aux_le_lem_9887 [CharZero F] (H : AuxNs327 w δ) {r g h a b c a' b' c' : F} (hg : AuxNs998 w t r g a b c)
    (hh : AuxNs998 w t r h a' b' c') (hgr : w g ≤ w r) (h_step_11681 : w h ≤ w r) :
    w (Q δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) - Q δ t g a b c -
      Q δ t h a' b' c' - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤ w (2 * r ^ 2) := by
  have hs := H.aux_lem_11818 hg hh
  have h_step_22154 := H.aux_le_lem_6656 hg
  have h_step_22194 := H.aux_le_lem_6656 hh
  have hE : w ((δ (g + h) - δ g - δ h) / 2) ≤ w r := H.aux_sym_8482 (H.aux_sym_253 hgr h_step_11681)
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  have hCs := hs.2.2.2
  have hAs := hs.2.1
  have hBs := hs.2.2.1
  have aux_sym_9233 : w (a * a') ≤ w r := aux_lem_29694 (aux_sym_9586 (aux_decl_370 ha ha') (by ring) (by ring))
  have h_step_51704 : w (t * (b * b')) ≤ w r := aux_lem_29694 (aux_sym_9586 (aux_decl_370 hb hb') (by ring) (by ring))
  have hP : w (a * a' + t * (b * b')) ≤ w r := aux_sym_266 aux_sym_9233 h_step_51704
  set aux_sym_2741 := X δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b')))
  set h_step_9089 := X δ t g a b c
  set aux_sym_1849 := X δ t h a' b' c'
  have aux_sym_5944 : aux_sym_10453 w r (aux_sym_2741 - (h_step_9089 + aux_sym_1849 + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b')))) := by
    have e : aux_sym_2741 - (h_step_9089 + aux_sym_1849 + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) =
        -(a + a') * (δ (a + a') - δ a - δ a') +
        -(t * (b + b')) * (δ (b + b') - δ b - δ b') +
        -1 * (δ (c + c') - δ c - δ c') +
        1 * (δ (c + c') - δ (c + c' - (a * a' + t * (b * b'))) - δ (a * a' + t * (b * b'))) +
        1 * (δ (a * a' + t * (b * b')) - δ (a * a') - δ (t * (b * b'))) +
        1 * (δ (a * a') - a * δ a' - a' * δ a) +
        t * (δ (b * b') - b * δ b' - b' * δ b) +
        1 * (δ (t * (b * b')) - t * δ (b * b') - b * b' * δ t) := by
      simp only [aux_sym_2741, h_step_9089, aux_sym_1849, X]; ring
    rw [e]
    repeat' refine aux_sym_10453.add ?_ ?_
    · exact H.aux_lem_17723 (aux_sym_9586 (aux_decl_370 hAs ha) (by ring) (by ring)) (aux_sym_9586 (aux_decl_370 hAs ha') (by ring) (by ring))
    · exact H.aux_lem_17723 (aux_sym_9586 (aux_decl_370 hBs hb) (by ring) (by ring)) (aux_sym_9586 (aux_decl_370 hBs hb') (by ring) (by ring))
    · exact H.aux_lem_17723 (aux_sym_9586 (aux_le_lem_550 hc) (by ring) rfl) (aux_sym_9586 (aux_le_lem_550 hc') (by ring) rfl)
    · exact H.aux_lem_4815 (aux_sym_9586 (aux_le_lem_550 hCs) (by ring) rfl) (aux_sym_9586 (aux_le_lem_550 hP) (by ring) rfl)
    · exact H.aux_lem_17723 (aux_sym_9586 (aux_le_lem_550 aux_sym_9233) (by ring) rfl) (aux_sym_9586 (aux_le_lem_550 h_step_51704) (by ring) rfl)
    · exact H.aux_lem_30086 (aux_sym_9586 (aux_le_lem_550 aux_sym_9233) (by ring) rfl)
    · exact H.aux_lem_30086 (aux_sym_9586 (aux_le_lem_550 h_step_51704) (by ring) rfl)
    · exact H.aux_lem_30086 (aux_sym_9586 (aux_le_lem_550 h_step_51704) (by ring) rfl)
  have hY : w (h_step_9089 + aux_sym_1849 + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) ≤ w r := aux_sym_266
      (aux_sym_266 (aux_sym_266 h_step_22154 h_step_22194) hE) hP
  have aux_sym_1266 := aux_sym_10453.le H aux_sym_5944
  have e0 : Q δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) - Q δ t g a b c - Q δ
      t h a' b' c' -
      g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 = ((a + a') ^ 2 * t * (b + b') ^ 2 + aux_sym_2741 ^ 2) - (a ^
          2 * t * b ^ 2 + h_step_9089 ^ 2) -
      (a' ^ 2 * t * b' ^ 2 + aux_sym_1849 ^ 2) - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 := rfl
  have e : ((a + a') ^ 2 * t * (b + b') ^ 2 + aux_sym_2741 ^ 2) - (a ^ 2 * t * b ^ 2 + h_step_9089 ^ 2) -
      (a' ^ 2 * t * b' ^ 2 + aux_sym_1849 ^ 2) - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 = (aux_sym_2741 - (h_step_9089 + aux_sym_1849 +
          ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b')))) ^ 2 +
      2 * ((h_step_9089 + aux_sym_1849 + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) * (aux_sym_2741 - (h_step_9089 + aux_sym_1849 +
          ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))))) +
      2 * (h_step_9089 * aux_sym_1849 + h_step_9089 * ((δ (g + h) - δ g - δ h) / 2) + h_step_9089 * (a * a' + t * (b * b')) + aux_sym_1849 * ((δ (g
          + h) - δ g - δ h) / 2) + aux_sym_1849 * (a * a' + t * (b * b')) + ((δ (g + h) - δ g - δ h) / 2) * (a
          * a' + t * (b * b'))) +
      2 * (t * a ^ 2 * (b * b') + t * (a * a') * b ^ 2 + 3 * ((a * a') * (t * (b * b'))) +
        t * (a * a') * b' ^ 2 + t * a' ^ 2 * (b * b') - c * (a' ^ 2 + t * b' ^ 2) -
        c' * (a ^ 2 + t * b ^ 2) - 2 * (c * c')) := by
    linear_combination (-h) * hg' + (-(a ^ 2 + t * b ^ 2 + 2 * c)) * hh'
  rw [e0, e]
  have h_step_12771 : ∀ {x y : F}, w x ≤ w r → w y ≤ w r → w (x * y) ≤ w (r ^ 2) :=
    fun hx hy => aux_sym_9586 (aux_decl_370 hx hy) rfl (by ring)
  have h_step_6399 : w (a ^ 2 + t * b ^ 2) ≤ w r := aux_sym_266 ha hb
  have h_step_6766 : w (a' ^ 2 + t * b' ^ 2) ≤ w r := aux_sym_266 ha' hb'
  refine aux_sym_266 (aux_sym_266 (aux_sym_266 aux_sym_5944 ?_) ?_) ?_
  · exact aux_decl_370 le_rfl (h_step_12771 hY aux_sym_1266)
  · refine aux_decl_370 le_rfl ?_
    refine aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 ?_ ?_) ?_) ?_) ?_) ?_ <;> exact h_step_12771 ‹_› ‹_›
  · refine aux_decl_370 le_rfl ?_
    have h_step_38560 : w (t * a ^ 2 * (b * b')) ≤ w (r ^ 2) :=
      aux_lem_29694 (aux_sym_9586 (aux_decl_370 (aux_decl_370 ha ha) (aux_decl_370 hb hb')) (by ring) (by ring))
    have h_step_25969 : w (t * a' ^ 2 * (b * b')) ≤ w (r ^ 2) :=
      aux_lem_29694 (aux_sym_9586 (aux_decl_370 (aux_decl_370 ha' ha') (aux_decl_370 hb hb')) (by ring) (by ring))
    have h_step_45814 : w (t * (a * a') * b ^ 2) ≤ w (r ^ 2) := aux_sym_9586 (h_step_12771 aux_sym_9233 hb) (by ring) rfl
    have h_step_21922 : w (t * (a * a') * b' ^ 2) ≤ w (r ^ 2) := aux_sym_9586 (h_step_12771 aux_sym_9233 hb') (by ring) rfl
    refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w
      (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 h_step_38560 h_step_45814) ?_) h_step_21922) h_step_25969) (h_step_12771 hc h_step_6766)) (h_step_12771 hc' h_step_6399)) ?_
    · have h3 : w (3 : F) ≤ w 1 := by
        rw [show (3 : F) = 2 + 1 by norm_num]; exact aux_sym_266 H.aux_le_lem_115 le_rfl
      exact aux_sym_9586 (aux_decl_370 h3 (h_step_12771 aux_sym_9233 h_step_51704)) rfl (one_mul _)
    · exact H.aux_decl_754 (h_step_12771 hc hc')

end
end AuxNs5781
namespace AuxNs5781
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem aux_sym_185 {x y : F} (h : w x ≤ w y) : w (-x) ≤ w y := by rwa [Valuation.map_neg]

theorem AuxNs327.aux_lem_4599 (H : AuxNs327 w δ) {k x r : F} (h : w ((k * x ^ 2) ^ 2) ≤ w (r ^ 2)) :
    aux_sym_10453 w r (k * (δ (x ^ 2) - 2 * x * δ x)) := by
  have h1 := aux_le_lem_550 (aux_decl_370 (le_refl (w k)) (H.aux_le_lem_9232 x))
  have h2 := H.aux_lem_1309 h
  unfold aux_sym_10453 at *; exact h1.trans (aux_sym_9586 h2 (by ring) rfl)

theorem AuxNs327.aux_lem_14960 (H : AuxNs327 w δ) {k r : F} (h : w (k ^ 2) ≤ w (r ^ 2)) :
    aux_sym_10453 w r (k * (δ 2 - 2)) := by
  have h1 := aux_le_lem_550 (aux_decl_370 (le_refl (w k)) H.aux_sym_2418)
  have h2 := H.aux_lem_1309 h
  unfold aux_sym_10453 at *; exact h1.trans (aux_sym_9586 (H.aux_decl_754 (H.aux_decl_754 h2)) (by ring) rfl)


theorem aux_le_lem_4531 {g h a b c a' b' c' : F} (ha : w (a ^ 2) ≤ w g) (hb : w (t * b ^ 2) ≤ w g)
    (hc : w c ≤ w g) (ha' : w (a' ^ 2) ≤ w h) (hb' : w (t * b' ^ 2) ≤ w h) (hc' : w c' ≤ w h) :
    w (t * a ^ 3 * b * a' ^ 3 * b' + t ^ 2 * a ^ 3 * b * a' * b' ^ 3 - t * a ^ 2 * b ^ 2 * a' ^ 2 *
        c' - t * a ^ 2 * b ^ 2 * a' ^ 2 * c' - t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c' - t ^ 2 * a ^ 2 *
        b ^ 2 * b' ^ 2 * c' - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 *
        c * a' ^ 2 * b' ^ 2 - t * a ^ 2 * c * a' ^ 2 * b' ^ 2 + t ^ 2 * a * b ^ 3 * a' ^ 3 * b' + t
        ^ 3 * a * b ^ 3 * a' * b' ^ 3 - t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2 - t ^ 2 * b ^ 2 * c * a'
        ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2)
        := by
  have m0 : w (t * a ^ 3 * b * a' ^ 3 * b') ≤ w ((g * h) ^ 2) :=
    aux_lem_29694 (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha ha) ha) hb) ha') ha') ha') hb') (by ring) (by ring))
  have m1 : w (t ^ 2 * a ^ 3 * b * a' * b' ^ 3) ≤ w ((g * h) ^ 2) :=
    aux_lem_29694 (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha ha) ha) hb) ha') hb') hb') hb') (by ring) (by ring))
  have aux_sym_1112 : w (t * a ^ 2 * b ^ 2 * a' ^ 2 * c') ≤ w ((g * h) ^ 2) :=
    aux_lem_29694 (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha ha) hb) hb) ha') ha') hc') hc') (by ring) (by ring))
  have aux_sym_9946 : w (t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c') ≤ w ((g * h) ^ 2) :=
    aux_lem_29694 (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha ha) hb) hb) hb') hb') hc') hc') (by ring) (by ring))
  have aux_sym_3185 : w (t * a ^ 2 * b ^ 2 * c' ^ 2) ≤ w ((g * h) ^ 2) :=
    aux_lem_29694 (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha ha) hb) hb) hc') hc') hc') hc') (by ring) (by ring))
  have aux_sym_8362 : w (t * a ^ 2 * c * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    aux_lem_29694 (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha ha) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  have aux_sym_4723 : w (t ^ 2 * a * b ^ 3 * a' ^ 3 * b') ≤ w ((g * h) ^ 2) :=
    aux_lem_29694 (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha hb) hb) hb) ha') ha') ha') hb') (by ring) (by ring))
  have aux_sym_6905 : w (t ^ 3 * a * b ^ 3 * a' * b' ^ 3) ≤ w ((g * h) ^ 2) :=
    aux_lem_29694 (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha hb) hb) hb) ha') hb') hb') hb') (by ring) (by ring))
  have aux_sym_9427 : w (t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    aux_lem_29694 (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 hb hb) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  have aux_sym_5558 : w (t * c ^ 2 * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    aux_lem_29694 (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  exact aux_sym_9586 (show w ((t * a ^ 3 * b * a' ^ 3 * b') + (t ^ 2 * a ^ 3 * b * a' * b' ^ 3) + (-(t * a ^
      2 * b ^ 2 * a' ^ 2 * c')) + (-(t * a ^ 2 * b ^ 2 * a' ^ 2 * c')) + (-(t ^ 2 * a ^ 2 * b ^ 2 *
      b' ^ 2 * c')) + (-(t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c')) + (-(t * a ^ 2 * b ^ 2 * c' ^ 2)) +
      (-(t * a ^ 2 * b ^ 2 * c' ^ 2)) + (-(t * a ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t * a ^ 2 * c * a'
      ^ 2 * b' ^ 2)) + (t ^ 2 * a * b ^ 3 * a' ^ 3 * b') + (t ^ 3 * a * b ^ 3 * a' * b' ^ 3) + (-(t
      ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t * c ^ 2
      * a' ^ 2 * b' ^ 2)) + (-(t * c ^ 2 * a' ^ 2 * b' ^ 2))) ≤ w ((g * h) ^ 2) from
    (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266
        (aux_sym_266 (aux_sym_266 (aux_sym_266 m0 m1) (aux_sym_185 aux_sym_1112)) (aux_sym_185 aux_sym_1112)) (aux_sym_185 aux_sym_9946)) (aux_sym_185 aux_sym_9946)) (aux_sym_185
        aux_sym_3185)) (aux_sym_185 aux_sym_3185)) (aux_sym_185 aux_sym_8362)) (aux_sym_185 aux_sym_8362)) aux_sym_4723) aux_sym_6905) (aux_sym_185 aux_sym_9427)) (aux_sym_185 aux_sym_9427)) (aux_sym_185 aux_sym_5558))
        (aux_sym_185 aux_sym_5558))) (by ring) rfl

theorem AuxNs327.aux_le_lem_6108 [CharZero F] (H : AuxNs327 w δ) {g h a b c a' b' c' : F} (hg : AuxNs998 w t g g a b c)
    (hh : AuxNs998 w t h h a' b' c') :
    w (Q δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^ 2)))
        * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b *
        b')))) - g ^ 2 * Q δ t h a' b' c' - h ^ 2 * Q δ t g a b c -
      ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤ w (2 * (g * h) ^ 2) := by
  have h_step_22154 := H.aux_le_lem_6656 hg
  have h_step_22194 := H.aux_le_lem_6656 hh
  have hE : w ((δ (g * h) - g * δ h - h * δ g) / 2) ≤ w (g * h) := H.aux_sym_8482 (H.aux_sym_8077 g h)
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  set aux_sym_2741 := X δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^
      2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b
      * b'))))
  set h_step_9089 := X δ t g a b c
  set aux_sym_1849 := X δ t h a' b' c'
  set aux_sym_9407 := (δ (g * h) - g * δ h - h * δ g) / 2 with h_step_7437
  have aux_sym_5944 : aux_sym_10453 w (g * h) (aux_sym_2741 - (g * aux_sym_1849 + h * h_step_9089 + aux_sym_9407)) := by
    have e : aux_sym_2741 - (g * aux_sym_1849 + h * h_step_9089 + aux_sym_9407) =
        2 * (t * a * b * a' * b' + t * a * b * a' * b') +
        (-a * a' + t * b * b') * (δ (a * a') - a * δ a' - a' * δ a) +
        (t * a * a' - t ^ 2 * b * b') * (δ (b * b') - b * δ b' - b' * δ b) +
        (-a * a' - t * b * b') * (δ (t * (b * b')) - t * δ (b * b') - (b * b') * δ t) +
        (-a * a' - t * b * b') * (δ ((a * a') + (t * (b * b'))) - δ (a * a') - δ (t * (b * b'))) +
        (-t * a * b' - t * b * a') * (δ (a * b') - a * δ b' - b' * δ a) +
        (-t * a * b' - t * b * a') * (δ (b * a') - b * δ a' - a' * δ b) +
        (-t * a * b' - t * b * a') * (δ ((a * b') + (b * a')) - δ (a * b') - δ (b * a')) +
        (-c') * (δ (a ^ 2) - 2 * a * δ a) +
        (-t * c') * (δ (b ^ 2) - 2 * b * δ b) +
        (-c') * (δ (t * (b ^ 2)) - t * δ (b ^ 2) - (b ^ 2) * δ t) +
        (-c') * (δ ((a ^ 2) + (t * (b ^ 2))) - δ (a ^ 2) - δ (t * (b ^ 2))) +
        (-1) * (δ (((a ^ 2) + (t * (b ^ 2))) * c') - ((a ^ 2) + (t * (b ^ 2))) * δ c' - c' * δ ((a ^
            2) + (t * (b ^ 2)))) +
        (-c) * (δ (a' ^ 2) - 2 * a' * δ a') +
        (-t * c) * (δ (b' ^ 2) - 2 * b' * δ b') +
        (-c) * (δ (t * (b' ^ 2)) - t * δ (b' ^ 2) - (b' ^ 2) * δ t) +
        (-c) * (δ ((a' ^ 2) + (t * (b' ^ 2))) - δ (a' ^ 2) - δ (t * (b' ^ 2))) +
        (-1) * (δ (c * ((a' ^ 2) + (t * (b' ^ 2)))) - c * δ ((a' ^ 2) + (t * (b' ^ 2))) - ((a' ^ 2)
            + (t * (b' ^ 2))) * δ c) +
        (-1) * (δ ((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) - δ (((a ^
            2) + (t * (b ^ 2))) * c') - δ (c * ((a' ^ 2) + (t * (b' ^ 2))))) +
        (-1 - 1) * (δ (c * c') - c * δ c' - c' * δ c) +
        (t * a * b * a' * b' - c * c') * (δ 2 - 2) +
        (-1) * (δ (2 * (c * c')) - 2 * δ (c * c') - (c * c') * δ 2) +
        (-1) * (δ (((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c
            * c'))) - δ ((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) - δ
            (2 * (c * c'))) +
        (b * b' + b * b') * (δ (t * (a * a')) - t * δ (a * a') - (a * a') * δ t) +
        (1 + 1) * (δ ((t * (a * a')) * (b * b')) - (t * (a * a')) * δ (b * b') - (b * b') * δ (t *
            (a * a'))) +
        (1) * (δ (2 * ((t * (a * a')) * (b * b'))) - 2 * δ ((t * (a * a')) * (b * b')) - ((t * (a *
            a')) * (b * b')) * δ 2) +
        (1) * (δ (((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c *
            c'))) - δ ((((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2
            * (c * c'))) - (2 * ((t * (a * a')) * (b * b')))) - δ (2 * ((t * (a * a')) * (b * b'))))
            := by
      simp only [aux_sym_2741, h_step_9089, aux_sym_1849, X, h_step_7437]; rw [hg', hh']; ring
    rw [e]
    repeat' refine aux_sym_10453.add ?_ ?_
    · exact H.aux_lem_1309 (aux_le_lem_550 (aux_sym_9586 (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (aux_sym_266 (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha hb) ha')
        hb') (by ring) (by ring))) (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.aux_lem_30086 (aux_le_lem_550 (aux_sym_9586 (show w ((-(a ^ 2 * a' ^ 2)) + (t * a * b * a' * b')) ≤ w (g * h)
        from (aux_sym_266 (aux_sym_185 (aux_lem_29694 (x := a ^ 2 * a' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha ha) ha')
        ha') (by ring) (by ring)))) (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.aux_lem_30086 (aux_le_lem_550 (aux_sym_9586 (show w ((t * a * b * a' * b') + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w (g
        * h) from (aux_sym_266 (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha hb)
        ha') hb') (by ring) (by ring))) (aux_sym_185 (aux_lem_29694 (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g * h)
        (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hb hb) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.aux_lem_30086 (aux_le_lem_550 (aux_sym_9586 (show w ((-(t * a * b * a' * b')) + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w
        (g * h) from (aux_sym_266 (aux_sym_185 (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370
        ha hb) ha') hb') (by ring) (by ring)))) (aux_sym_185 (aux_lem_29694 (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g
        * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hb hb) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.aux_lem_17723 (aux_le_lem_550 (aux_sym_9586 (show w ((-(a ^ 2 * a' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g * h)
        from (aux_sym_266 (aux_sym_185 (aux_lem_29694 (x := a ^ 2 * a' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha ha) ha')
        ha') (by ring) (by ring)))) (aux_sym_185 (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370
        (aux_decl_370 (aux_decl_370 ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl)) (aux_le_lem_550 (aux_sym_9586 (show w ((-(t
        * a * b * a' * b')) + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w (g * h) from (aux_sym_266 (aux_sym_185 (aux_lem_29694
        (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha hb) ha') hb') (by ring) (by
        ring)))) (aux_sym_185 (aux_lem_29694 (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hb hb)
        hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.aux_lem_30086 (aux_le_lem_550 (aux_sym_9586 (show w ((-(t * a ^ 2 * b' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g
        * h) from (aux_sym_266 (aux_sym_185 (aux_lem_29694 (x := t * a ^ 2 * b' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha
        ha) hb') hb') (by ring) (by ring)))) (aux_sym_185 (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h)
        (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.aux_lem_30086 (aux_le_lem_550 (aux_sym_9586 (show w ((-(t * a * b * a' * b')) + (-(t * b ^ 2 * a' ^ 2))) ≤ w (g
        * h) from (aux_sym_266 (aux_sym_185 (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha
        hb) ha') hb') (by ring) (by ring)))) (aux_sym_185 (aux_lem_29694 (x := t * b ^ 2 * a' ^ 2) (y := g * h)
        (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hb hb) ha') ha') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.aux_lem_17723 (aux_le_lem_550 (aux_sym_9586 (show w ((-(t * a ^ 2 * b' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g
        * h) from (aux_sym_266 (aux_sym_185 (aux_lem_29694 (x := t * a ^ 2 * b' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha
        ha) hb') hb') (by ring) (by ring)))) (aux_sym_185 (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h)
        (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl)) (aux_le_lem_550 (aux_sym_9586 (show
        w ((-(t * a * b * a' * b')) + (-(t * b ^ 2 * a' ^ 2))) ≤ w (g * h) from (aux_sym_266 (aux_sym_185
        (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha hb) ha') hb') (by ring)
        (by ring)))) (aux_sym_185 (aux_lem_29694 (x := t * b ^ 2 * a' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hb hb)
        ha') ha') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.aux_lem_4599 (aux_le_lem_550 (aux_sym_9586 (show w ((-(a ^ 2 * c'))) ≤ w (g * h) from (aux_sym_185 (aux_lem_29694 (x := a ^
        2 * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha ha) hc') hc') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.aux_lem_4599 (aux_le_lem_550 (aux_sym_9586 (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (aux_sym_185 (aux_lem_29694 (x :=
        t * b ^ 2 * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hb hb) hc') hc') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.aux_lem_30086 (aux_le_lem_550 (aux_sym_9586 (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (aux_sym_185 (aux_lem_29694 (x :=
        t * b ^ 2 * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hb hb) hc') hc') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.aux_lem_17723 (aux_le_lem_550 (aux_sym_9586 (show w ((-(a ^ 2 * c'))) ≤ w (g * h) from (aux_sym_185 (aux_lem_29694 (x := a ^
        2 * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha ha) hc') hc') (by ring) (by ring))))) (by ring)
        rfl)) (aux_le_lem_550 (aux_sym_9586 (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (aux_sym_185 (aux_lem_29694 (x := t * b
        ^ 2 * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hb hb) hc') hc') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.aux_lem_30086 (aux_le_lem_550 (aux_sym_9586 (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c'))) ≤ w (g * h) from
        (aux_sym_266 (aux_sym_185 (aux_lem_29694 (x := a ^ 2 * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha ha) hc') hc') (by
        ring) (by ring)))) (aux_sym_185 (aux_lem_29694 (x := t * b ^ 2 * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hb hb)
        hc') hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.aux_lem_4599 (aux_le_lem_550 (aux_sym_9586 (show w ((-(c * a' ^ 2))) ≤ w (g * h) from (aux_sym_185 (aux_lem_29694 (x := c *
        a' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc) ha') ha') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.aux_lem_4599 (aux_le_lem_550 (aux_sym_9586 (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (aux_sym_185 (aux_lem_29694 (x :=
        t * c * b' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc) hb') hb') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.aux_lem_30086 (aux_le_lem_550 (aux_sym_9586 (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (aux_sym_185 (aux_lem_29694 (x :=
        t * c * b' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc) hb') hb') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.aux_lem_17723 (aux_le_lem_550 (aux_sym_9586 (show w ((-(c * a' ^ 2))) ≤ w (g * h) from (aux_sym_185 (aux_lem_29694 (x := c *
        a' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc) ha') ha') (by ring) (by ring))))) (by ring)
        rfl)) (aux_le_lem_550 (aux_sym_9586 (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (aux_sym_185 (aux_lem_29694 (x := t * c
        * b' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc) hb') hb') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.aux_lem_30086 (aux_le_lem_550 (aux_sym_9586 (show w ((-(c * a' ^ 2)) + (-(t * c * b' ^ 2))) ≤ w (g * h) from
        (aux_sym_266 (aux_sym_185 (aux_lem_29694 (x := c * a' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc) ha') ha') (by
        ring) (by ring)))) (aux_sym_185 (aux_lem_29694 (x := t * c * b' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc)
        hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.aux_lem_17723 (aux_le_lem_550 (aux_sym_9586 (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c'))) ≤ w (g * h) from
        (aux_sym_266 (aux_sym_185 (aux_lem_29694 (x := a ^ 2 * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha ha) hc') hc') (by
        ring) (by ring)))) (aux_sym_185 (aux_lem_29694 (x := t * b ^ 2 * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hb hb)
        hc') hc') (by ring) (by ring)))))) (by ring) rfl)) (aux_le_lem_550 (aux_sym_9586 (show w ((-(c * a' ^ 2)) +
        (-(t * c * b' ^ 2))) ≤ w (g * h) from (aux_sym_266 (aux_sym_185 (aux_lem_29694 (x := c * a' ^ 2) (y := g * h)
        (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc) ha') ha') (by ring) (by ring)))) (aux_sym_185 (aux_lem_29694 (x := t * c * b' ^
        2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.aux_lem_30086 (aux_le_lem_550 (aux_sym_9586 (show w ((-(c * c')) + (-(c * c'))) ≤ w (g * h) from (aux_sym_266 (aux_sym_185
        (aux_lem_29694 (x := c * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc) hc') hc') (by ring) (by ring))))
        (aux_sym_185 (aux_lem_29694 (x := c * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc) hc') hc') (by ring) (by
        ring)))))) (by ring) rfl))
    · exact H.aux_lem_14960 (aux_le_lem_550 (aux_sym_9586 (show w ((t * a * b * a' * b') + (-(c * c'))) ≤ w (g * h) from
        (aux_sym_266 (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha hb) ha') hb') (by
        ring) (by ring))) (aux_sym_185 (aux_lem_29694 (x := c * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc) hc')
        hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.aux_lem_30086 (aux_le_lem_550 (aux_sym_9586 (show w ((-(c * c')) + (-(c * c'))) ≤ w (g * h) from (aux_sym_266 (aux_sym_185
        (aux_lem_29694 (x := c * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc) hc') hc') (by ring) (by ring))))
        (aux_sym_185 (aux_lem_29694 (x := c * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc) hc') hc') (by ring) (by
        ring)))))) (by ring) rfl))
    · exact H.aux_lem_17723 (aux_le_lem_550 (aux_sym_9586 (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c')) + (-(c * a' ^ 2)) +
        (-(t * c * b' ^ 2))) ≤ w (g * h) from (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_185 (aux_lem_29694 (x := a ^ 2 *
        c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha ha) hc') hc') (by ring) (by ring)))) (aux_sym_185 (aux_lem_29694 (x
        := t * b ^ 2 * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hb hb) hc') hc') (by ring) (by ring)))))
        (aux_sym_185 (aux_lem_29694 (x := c * a' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc) ha') ha') (by ring)
        (by ring))))) (aux_sym_185 (aux_lem_29694 (x := t * c * b' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc) hb')
        hb') (by ring) (by ring)))))) (by ring) rfl)) (aux_le_lem_550 (aux_sym_9586 (show w ((-(c * c')) + (-(c *
        c'))) ≤ w (g * h) from (aux_sym_266 (aux_sym_185 (aux_lem_29694 (x := c * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc
        hc) hc') hc') (by ring) (by ring)))) (aux_sym_185 (aux_lem_29694 (x := c * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370
        (aux_decl_370 hc hc) hc') hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.aux_lem_30086 (aux_le_lem_550 (aux_sym_9586 (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (aux_sym_266 (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha hb) ha')
        hb') (by ring) (by ring))) (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.aux_lem_30086 (aux_le_lem_550 (aux_sym_9586 (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (aux_sym_266 (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha hb) ha')
        hb') (by ring) (by ring))) (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.aux_lem_30086 (aux_le_lem_550 (aux_sym_9586 (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (aux_sym_266 (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha hb) ha')
        hb') (by ring) (by ring))) (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.aux_lem_4815 (aux_le_lem_550 (aux_sym_9586 (show w ((a ^ 2 * c') + (-(t * a * b * a' * b')) + (-(t * a * b * a'
        * b')) + (t * b ^ 2 * c') + (c * a' ^ 2) + (t * c * b' ^ 2) + (c * c') + (c * c')) ≤ w (g *
        h) from (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_sym_266 (aux_lem_29694 (x := a ^ 2 * c') (y
        := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha ha) hc') hc') (by ring) (by ring))) (aux_sym_185 (aux_lem_29694 (x := t * a
        * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha hb) ha') hb') (by ring) (by ring)))))
        (aux_sym_185 (aux_lem_29694 (x := t * a * b * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha hb) ha') hb') (by
        ring) (by ring))))) (aux_lem_29694 (x := t * b ^ 2 * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hb hb) hc')
        hc') (by ring) (by ring)))) (aux_lem_29694 (x := c * a' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 hc hc)
        ha') ha') (by ring) (by ring)))) (aux_lem_29694 (x := t * c * b' ^ 2) (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370
        hc hc) hb') hb') (by ring) (by ring)))) (aux_lem_29694 (x := c * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370
        hc hc) hc') hc') (by ring) (by ring)))) (aux_lem_29694 (x := c * c') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370
        hc hc) hc') hc') (by ring) (by ring))))) (by ring) rfl)) (aux_le_lem_550 (aux_sym_9586 (show w ((t * a * b *
        a' * b') + (t * a * b * a' * b')) ≤ w (g * h) from (aux_sym_266 (aux_lem_29694 (x := t * a * b * a' * b')
        (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha hb) ha') hb') (by ring) (by ring))) (aux_lem_29694 (x := t * a * b
        * a' * b') (y := g * h) (aux_sym_9586 (aux_decl_370 (aux_decl_370 (aux_decl_370 ha hb) ha') hb') (by ring) (by ring))))) (by ring)
        rfl))
  have hY : w (g * aux_sym_1849 + h * h_step_9089 + aux_sym_9407) ≤ w (g * h) :=
    aux_sym_266 (aux_sym_266 (aux_decl_370 le_rfl h_step_22194) (aux_sym_9586 (aux_decl_370 (le_refl (w h)) h_step_22154) rfl (by ring))) hE
  have aux_sym_1266 := aux_sym_10453.le H aux_sym_5944
  have e0 : Q δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^
      2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b
      * b')))) - g ^ 2 * Q δ t h a' b' c' - h ^ 2 * Q δ t g a b c -
      aux_sym_9407 ^ 2 = (((a * a') + (t * (b * b'))) ^ 2 * t * ((a * b') + (b * a')) ^ 2 + aux_sym_2741 ^ 2) - g ^ 2 *
          (a' ^ 2 * t * b' ^ 2 + aux_sym_1849 ^ 2) -
      h ^ 2 * (a ^ 2 * t * b ^ 2 + h_step_9089 ^ 2) - aux_sym_9407 ^ 2 := rfl
  have e : (((a * a') + (t * (b * b'))) ^ 2 * t * ((a * b') + (b * a')) ^ 2 + aux_sym_2741 ^ 2) - g ^ 2 * (a'
      ^ 2 * t * b' ^ 2 + aux_sym_1849 ^ 2) -
      h ^ 2 * (a ^ 2 * t * b ^ 2 + h_step_9089 ^ 2) - aux_sym_9407 ^ 2 = (aux_sym_2741 - (g * aux_sym_1849 + h * h_step_9089 + aux_sym_9407)) ^ 2 +
      2 * ((g * aux_sym_1849 + h * h_step_9089 + aux_sym_9407) * (aux_sym_2741 - (g * aux_sym_1849 + h * h_step_9089 + aux_sym_9407))) + 2 * (g * aux_sym_1849 * (h * h_step_9089) + g * aux_sym_1849
          * aux_sym_9407 + h * h_step_9089 * aux_sym_9407) +
      2 * (t * a ^ 3 * b * a' ^ 3 * b' + t ^ 2 * a ^ 3 * b * a' * b' ^ 3 - t * a ^ 2 * b ^ 2 * a' ^
          2 * c' - t * a ^ 2 * b ^ 2 * a' ^ 2 * c' - t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c' - t ^ 2 * a
          ^ 2 * b ^ 2 * b' ^ 2 * c' - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 * b ^ 2 * c' ^ 2 - t *
          a ^ 2 * c * a' ^ 2 * b' ^ 2 - t * a ^ 2 * c * a' ^ 2 * b' ^ 2 + t ^ 2 * a * b ^ 3 * a' ^ 3
          * b' + t ^ 3 * a * b ^ 3 * a' * b' ^ 3 - t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2 - t ^ 2 * b ^
          2 * c * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2) := by
    linear_combination (-(g + (a ^ 2 + t * b ^ 2 + 2 * c)) * (a' ^ 2 * t * b' ^ 2)) * hg' +
      (-(h + (a' ^ 2 + t * b' ^ 2 + 2 * c')) * (a ^ 2 * t * b ^ 2)) * hh'
  rw [e0, e]
  refine aux_sym_266 (aux_sym_266 (aux_sym_266 aux_sym_5944 ?_) ?_) ?_
  · exact aux_decl_370 le_rfl (aux_sym_9586 (aux_decl_370 hY aux_sym_1266) rfl (by ring))
  · refine aux_decl_370 le_rfl (aux_sym_266 (aux_sym_266 ?_ ?_) ?_)
    · exact aux_sym_9586 (aux_decl_370 (aux_decl_370 (le_refl (w g)) h_step_22194) (aux_decl_370 (le_refl (w h)) h_step_22154)) rfl (by ring)
    · exact aux_sym_9586 (aux_decl_370 (aux_decl_370 (le_refl (w g)) h_step_22194) hE) rfl (by ring)
    · exact aux_sym_9586 (aux_decl_370 (aux_decl_370 (le_refl (w h)) h_step_22154) hE) rfl (by ring)
  · exact aux_decl_370 le_rfl (aux_le_lem_4531 ha hb hc ha' hb' hc')

end
end AuxNs5781
namespace AuxNs5781
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem AuxNs327.aux_lem_19355 (H : AuxNs327 w δ) {g h a b c a' b' c' : F} (hg : AuxNs998 w t g g a b c)
    (hh : AuxNs998 w t h h a' b' c') : AuxNs998 w t (g * h) (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b
        * a')) ((((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c *
        c'))) - (2 * ((t * (a * a')) * (b * b')))) := by
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  refine ⟨by rw [hg', hh']; ring, ?_, ?_, ?_⟩
  · obtain ⟨s, h1, h2, hs⟩ := aux_lem_165 (w := w) (a * a') (t * (b * b'))
    refine (aux_le_lem_550 (aux_sym_266 h1 h2)).trans ?_
    rcases hs with rfl | rfl
    · exact aux_sym_9586 (aux_decl_370 ha ha') (by ring) rfl
    · exact aux_sym_9586 (aux_decl_370 hb hb') (by ring) rfl
  · obtain ⟨s, h1, h2, hs⟩ := aux_lem_165 (w := w) (a * b') (b * a')
    refine (aux_decl_370 (le_refl (w t)) (aux_le_lem_550 (aux_sym_266 h1 h2))).trans ?_
    rcases hs with rfl | rfl
    · exact aux_sym_9586 (aux_decl_370 ha hb') (by ring) rfl
    · exact aux_sym_9586 (aux_decl_370 hb ha') (by ring) (by ring)
  · have hK : w ((t * (a * a')) * (b * b')) ≤ w (g * h) :=
      aux_lem_29694 (aux_sym_9586 (aux_decl_370 (aux_decl_370 ha ha') (aux_decl_370 hb hb')) (by ring) (by ring))
    exact Valuation.map_sub_le w (aux_sym_266 (aux_sym_266 (aux_decl_370 (aux_sym_266 ha hb) hc')
      (aux_sym_9586 (aux_decl_370 hc (aux_sym_266 ha' hb')) rfl rfl)) (H.aux_decl_754 (aux_decl_370 hc hc'))) (H.aux_decl_754 hK)

end
end AuxNs5781

theorem AuxNs5781 : AuxNs67 := by
  intro K F _ _ _ _ _ w δ t A B C hw hap hodd h_step_31253 h_step_21121
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : ((2 : ℕ) : F) = 2 := by norm_num
  have H : AuxNs5781.AuxNs327 w δ :=
    { two := two_ne_zero
      small := hw
      add := fun x y => by have := hap.add x y; rwa [h2] at this
      mul := fun x y => by have := hap.mul x y; rwa [h2] at this
      prime := by have := hap.prime; rwa [h2] at this }
  have hd : ∀ g, AuxNs5781.AuxNs998 w t g g (A g) (B g) (C g) :=
    fun g => ⟨h_step_31253 g, (h_step_21121 g).1, (h_step_21121 g).2.1, (h_step_21121 g).2.2⟩
  refine ⟨fun g => ?_, fun g h => ?_, fun g h => ?_⟩
  · rw [← map_pow]
    exact AuxNs5781.aux_sym_266 (AuxNs5781.aux_sym_9586 (AuxNs5781.aux_decl_370 (hd g).2.1 (hd g).2.2.1)
      (by ring) (by ring)) (AuxNs5781.aux_le_lem_550 (H.aux_le_lem_6656 (hd g)))
  · obtain ⟨r, hgr, h_step_11681, hr⟩ := AuxNs5781.aux_lem_165 (w := w) g h
    have hs := H.aux_lem_11818 ((hd g).mono hgr) ((hd h).mono h_step_11681)
    have e1 := H.aux_lem_361 hodd hs ((hd (g + h)).mono (AuxNs5781.aux_sym_266 hgr h_step_11681))
    have e2 := H.aux_le_lem_9887 ((hd g).mono hgr) ((hd h).mono h_step_11681) hgr h_step_11681
    have hle : w (2 * r ^ 2) ≤ w 2 * max (w g) (w h) ^ 2 := by
      rw [map_mul, map_pow]
      rcases hr with rfl | rfl
      · exact le_refl _ |>.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) 2))
      · exact le_refl _ |>.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) 2))
    refine le_trans ?_ hle
    refine AuxNs5781.aux_sym_9586 (AuxNs5781.aux_sym_266 e1 e2) ?_ rfl
    simp only [lift, AuxNs5781.Q, AuxNs5781.X]; ring
  · have e1 := H.aux_lem_361 hodd (H.aux_lem_19355 (hd g) (hd h)) (hd (g * h))
    have e2 := H.aux_le_lem_6108 (hd g) (hd h)
    have hle : w (2 * (g * h) ^ 2) = w 2 * (w g * w h) ^ 2 := by
      rw [map_mul, map_pow, map_mul]
    rw [← hle]
    refine AuxNs5781.aux_sym_9586 (AuxNs5781.aux_sym_266 e1 e2) ?_ rfl
    simp only [lift, AuxNs5781.Q, AuxNs5781.X]; ring

end aux_sym_5167.aux_sym_6426
