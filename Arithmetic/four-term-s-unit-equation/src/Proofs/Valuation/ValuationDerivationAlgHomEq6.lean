import Proofs.Valuation.ValuationDerivationAlgHomEqZero3

noncomputable section
namespace aux_sym_5167.AuxNs1603
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426

macro "vr" : tactic => `(tactic| (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {v : Valuation F Γ}
theorem aux_lem_13051 {x y : F} (h : v x ≤ v y) : ∃ r ∈ v.valuationSubring, x = y * r := by
  rcases eq_or_ne y 0 with rfl | n
  · exact ⟨0, zero_mem _, by simpa using h⟩
  · refine ⟨x / y, ?_, (mul_div_cancel₀ _ n).symm⟩
    show v _ ≤ 1
    rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 n))]
theorem aux_sym_8340 {x y r : F} (hr : r ∈ v.valuationSubring) (h : x = y * r) : v x ≤ v y := by
  rw [h, map_mul]; exact mul_le_of_le_one_right' hr
theorem aux_lem_26548 {x : F} (h : v x = 1) : x⁻¹ ∈ v.valuationSubring := by
  show v _ ≤ 1
  rw [map_inv₀, h, inv_one]
variable (aux_sym_6589 : aux_sym_9762 K v)
include aux_sym_6589
theorem aux_lem_31275 {g h : F} (aux_sym_6713 : g ≠ 0) (h0 : h ≠ 0) : v g ≤ v h ↔ aux_sym_9748 (v h) ≤ aux_sym_9748 (v g) := by
  rw [aux_sym_2097 (by simpa) (by simpa), aux_sym_6589.1, aux_sym_6589.1]; simp
theorem aux_iff_lem_1548 {g : F} : v g ≤ 1 ↔ 0 ≤ aux_sym_9748 (v g) := by
  rcases eq_or_ne g 0 with rfl | n
  · simp [aux_sym_8994]
  · simpa [aux_lem_10182] using aux_lem_31275 aux_sym_6589 n one_ne_zero
theorem aux_eq_lem_13886 {g : F} (aux_sym_6713 : g ≠ 0) (h : aux_sym_9748 (v g) = 0) : v g = 1 :=
  aux_eq_lem_1849 (by simpa) one_ne_zero (by rw [aux_sym_6589.1, aux_sym_1385]) (by rw [h, aux_lem_10182])
theorem aux_lem_19099 (c : K) : algebraMap K F c ∈ v.valuationSubring := (aux_iff_lem_1548 aux_sym_6589).2 (aux_sym_6589.2 c).ge
theorem aux_mem_lem_1462 (n : ℕ) : (n : F)⁻¹ ∈ v.valuationSubring := by simpa using aux_lem_19099 aux_sym_6589 (n : K)⁻¹
theorem aux_mem_lem_2383 (h : ∀ g, D g ≠ 0 → (0 ≤ aux_sym_9748 (v g) → 0 ≤ aux_sym_9748 (v (D g))) ∧ -1 ≤ aux_sym_9748 (v (D g)) - aux_sym_9748 (v g)) (c : K) (g : F)
    (hg : g ∈ v.valuationSubring) : (c • D) g ∈ v.valuationSubring := by
  rw [Derivation.smul_apply, Algebra.smul_def]
  refine mul_mem (aux_lem_19099 aux_sym_6589 c) ?_
  rcases eq_or_ne (D g) 0 with z | z
  · rw [z]; exact zero_mem _
  · exact (aux_iff_lem_1548 aux_sym_6589).2 ((h g z).1 ((aux_iff_lem_1548 aux_sym_6589).1 hg))
variable [CharZero F] {t g : F} (ht : aux_sym_9748 (v t) = 1) (hE : ∀ g ∈ v.valuationSubring, E g ∈ v.valuationSubring) (aux_sym_6713 : g ≠ 0)
  {m : ℕ} (hm : aux_sym_9748 (v g) = m)
include ht hE aux_sym_6713 hm
omit [CharZero F] in
theorem aux_sym_308 : v t < 1 ∧ v g = v t ^ m ∧ (m = 0 → aux_sym_165 E g ∈ v.valuationSubring) ∧ t * aux_sym_165 E g ∈ v.valuationSubring ∧
    t * (m * E (aux_sym_165 E g) + aux_sym_165 E g ^ 2) ∈ v.valuationSubring := by
  have t0 : t ≠ 0 := fun z => by simp [z, aux_sym_8994] at ht
  have t1 : v t < 1 := lt_of_not_ge fun z => by
    have := (aux_lem_31275 aux_sym_6589 one_ne_zero t0).1 (by rwa [map_one])
    rw [ht, map_one, aux_lem_10182] at this; omega
  have h_step_15089 : t ∈ v.valuationSubring := t1.le
  have e : v g = v t ^ m := aux_eq_lem_1849 (by simpa) (by simp [t0]) (by rw [← map_pow, aux_sym_6589.1, aux_sym_6589.1])
    (by rw [aux_eq_lem_11043 (by simpa), hm, ht, mul_one])
  obtain ⟨f, hf⟩ : ∃ f, g = t ^ m * f := ⟨g / t ^ m, (mul_div_cancel₀ _ (pow_ne_zero m t0)).symm⟩
  have aux_sym_1305 : f ≠ 0 := right_ne_zero_of_mul (hf ▸ aux_sym_6713)
  have f1 : v f = 1 := by
    rw [hf, map_mul, map_pow] at e
    exact mul_left_cancel₀ (pow_ne_zero m (v.ne_zero_iff.2 t0)) (e.trans (mul_one _).symm)
  have r1 : aux_sym_165 E f ∈ v.valuationSubring := by rw [aux_sym_165, div_eq_mul_inv]; exact mul_mem (hE f f1.le) (aux_lem_26548 f1)
  have e1 : t * aux_sym_165 E g = m * E t + t * aux_sym_165 E f := by
    rw [hf, aux_sym_165, aux_sym_165, Derivation.leibniz, Derivation.leibniz_pow]
    rcases m with _ | m
    · simp
    · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ]; field_simp; ring
  have e2 := congrArg E e1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, Derivation.map_natCast, mul_zero, add_zero] at e2
  have r2 := hE _ r1
  have aux_sym_1252 := hE _ h_step_15089
  have aux_sym_8663 := hE _ aux_sym_1252
  refine ⟨t1, e, fun z => ?_, by rw [e1]; vr, ?_⟩
  · rw [hf, z, pow_zero, one_mul]; exact r1
  · rw [show t * (m * E (aux_sym_165 E g) + aux_sym_165 E g ^ 2) = m * (m * E (E t) + t * E (aux_sym_165 E f) + 2 * aux_sym_165 E f * E t) + t * aux_sym_165 E f ^ 2 by
      linear_combination m * e2 + (aux_sym_165 E g + aux_sym_165 E f) * e1]
    vr
omit [CharZero F] in
theorem aux_le_lem_714 {β β' : F} (h1 : β ∈ v.valuationSubring) (h2 : β' ∈ v.valuationSubring) {n : ℕ} (hn : m = 0 ∨ n ≤ m) :
    v (g * (β * aux_sym_165 E g + β') ^ n) ≤ 1 := by
  obtain ⟨t1, e, a0, a1, -⟩ := aux_sym_308 aux_sym_6589 ht hE aux_sym_6713 hm
  have h_step_15089 : t ∈ v.valuationSubring := t1.le
  rw [map_mul, e]
  rcases hn with rfl | hn
  · have := a0 rfl
    rw [pow_zero, one_mul]; exact (show _ ∈ v.valuationSubring by vr)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← map_pow, ← map_mul, show t ^ (n + k) * (β * aux_sym_165 E g + β') ^ n = t ^ k * (β * (t * aux_sym_165 E g) + t * β') ^ n by
      rw [show β * (t * aux_sym_165 E g) + t * β' = t * (β * aux_sym_165 E g + β') by ring, mul_pow]; ring]
    exact (show _ ∈ v.valuationSubring by vr)
theorem lead {X α β β' : F} (h0 : α ∈ v.valuationSubring) (h1 : β ∈ v.valuationSubring) (h2 : β' ∈ v.valuationSubring)
    (hX : X = α * (E (aux_sym_165 E g) + aux_sym_165 E g ^ 2 / 7) + β * aux_sym_165 E g + β') (hn : m = 0 ∨ 7 ≤ m) :
    v (g * X ^ 4) ≤ 1 ∧ (m ≠ 0 → v (g * X ^ 4) = 1 → m = 8) ∧ (m = 8 → v (g * (α * aux_sym_165 E g ^ 2 / 56) ^ 4) = 1 ∨
      v (g * X ^ 4) = 1 → v (X - α * aux_sym_165 E g ^ 2 / 56) < v (α * aux_sym_165 E g ^ 2 / 56) ∧ v α = 1 ∧ 1 < v (aux_sym_165 E g)) := by
  obtain ⟨t1, e, a0, a1, a2⟩ := aux_sym_308 aux_sym_6589 ht hE aux_sym_6713 hm
  have h_step_15089 : t ∈ v.valuationSubring := t1.le
  have aux_sym_6329 : (7 : F)⁻¹ ∈ v.valuationSubring := by simpa using aux_mem_lem_1462 aux_sym_6589 7
  rcases hn with rfl | hn
  · have aux_sym_8407 := a0 rfl
    have aux_sym_6691 := hE _ aux_sym_8407
    refine ⟨?_, fun z => (z rfl).elim, fun z => by omega⟩
    rw [map_mul, e, pow_zero, one_mul, hX, div_eq_mul_inv]; exact (show _ ∈ v.valuationSubring by vr)
  have aux_sym_10448 := aux_mem_lem_1462 aux_sym_6589 m
  have m0 : (m : F) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have aux_sym_8407 : t * (X - α * aux_sym_165 E g ^ 2 * (7⁻¹ - (m : F)⁻¹)) ∈ v.valuationSubring := by
    rw [show t * (X - α * aux_sym_165 E g ^ 2 * (7⁻¹ - (m : F)⁻¹)) = α * (m : F)⁻¹ * (t * (m * E (aux_sym_165 E g) + aux_sym_165 E g ^ 2)) +
      β * (t * aux_sym_165 E g) + t * β' by rw [hX]; field_simp; ring]
    vr
  have sh : ∀ {k : ℕ} {Y : F}, Y ∈ v.valuationSubring → v (g * X ^ 4) = v (t ^ k * Y ^ 4) →
      v (g * X ^ 4) ≤ 1 ∧ (v (g * X ^ 4) = 1 → k = 0) := fun {k Y} hY z => by
    rw [z]
    refine ⟨show _ ∈ v.valuationSubring by vr, fun z' => by_contra fun aux_sym_5270 => ?_⟩
    rw [map_mul, map_pow] at z'
    exact (mul_lt_one_of_lt_of_le (pow_lt_one₀ zero_le' t1 aux_sym_5270) (pow_mem hY 4)).ne z'
  rcases hn.eq_or_lt with rfl | hn
  · rw [Nat.cast_ofNat, sub_self, mul_zero, sub_zero] at aux_sym_8407
    obtain ⟨c1, c2⟩ := sh (k := 3) aux_sym_8407 (by rw [map_mul, e, ← map_pow, ← map_mul]; congr 1; ring)
    exact ⟨c1, fun _ z => by have := c2 z; omega, fun z => by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have aux_sym_6691 : t ^ 2 * X ∈ v.valuationSubring := by
    have := add_mem (mul_mem h_step_15089 aux_sym_8407) (mul_mem (mul_mem h0 (pow_mem a1 2)) (sub_mem aux_sym_6329 aux_sym_10448))
    convert this using 1; ring
  obtain ⟨c1, c2⟩ := sh (k := k) aux_sym_6691 (by rw [map_mul, e, ← map_pow, ← map_mul]; congr 1; rw [pow_add]; ring)
  refine ⟨c1, fun _ z => by rw [c2 z], fun z h => ?_⟩
  rw [z] at e aux_sym_8407
  rw [show α * aux_sym_165 E g ^ 2 * (7⁻¹ - ((8 : ℕ) : F)⁻¹) = α * aux_sym_165 E g ^ 2 / 56 by push_cast; ring] at aux_sym_8407
  have t0 : 0 < v (t ^ 2) := zero_lt_iff.2 fun z => by
    rw [map_pow] at z
    rw [pow_eq_zero_iff two_ne_zero |>.1 z, aux_sym_8994] at ht; omega
  have un : ∀ Y, v (g * Y ^ 4) = 1 → v (t ^ 2 * Y) = 1 := fun Y z =>
    (pow_eq_one_iff_of_nonneg zero_le' four_ne_zero).1 (by
      rw [← z, map_mul v g, e, ← map_pow, ← map_pow, ← map_mul]; congr 1; ring)
  have d1 : v (t ^ 2 * X - t ^ 2 * (α * aux_sym_165 E g ^ 2 / 56)) < 1 := by
    have := mul_lt_one_of_lt_of_le t1 aux_sym_8407
    rw [← map_mul] at this
    exact (congrArg v (by ring)).trans_lt this
  have d2 : v (t ^ 2 * (α * aux_sym_165 E g ^ 2 / 56)) = 1 := h.elim (un _) fun z =>
    (v.map_eq_of_sub_lt (by rw [Valuation.map_sub_swap, un _ z]; exact d1)).trans (un _ z)
  have h_step_53653 : (56 : F)⁻¹ ∈ v.valuationSubring := by simpa using aux_mem_lem_1462 aux_sym_6589 56
  refine ⟨?_, le_antisymm h0 (d2.ge.trans (aux_sym_8340 (r := (t * aux_sym_165 E g) ^ 2 * 56⁻¹) (by vr) (by ring))),
    lt_of_not_ge fun z => ?_⟩
  · rw [← d2, ← mul_sub, map_mul, map_mul v (t ^ 2)] at d1
    exact lt_of_mul_lt_mul_left d1 zero_le'
  · have z' : aux_sym_165 E g ∈ v.valuationSubring := z
    exact t1.not_ge (d2.ge.trans (aux_sym_8340 (r := t * α * aux_sym_165 E g ^ 2 * 56⁻¹) (by vr) (by ring)))

end aux_sym_5167.AuxNs1603
