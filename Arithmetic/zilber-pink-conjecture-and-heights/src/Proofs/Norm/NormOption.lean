module

public import Proofs.Measure.MeasureIntegralComplex24

@[expose] public section

open Bornology Real
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5795
variable {V V' : Type} [Fintype V] [Fintype V'] {θ : ℝ}

theorem aux_lem_14154 (p q r : AuxNs119) (θ : ℝ) :
    aux_decl_429 (Set.range ![p, q, r]) θ + aux_decl_429 (Set.range ![p, q, r]) (θ + π) =
      (|aux_sym_3581 θ (p - q)| + |aux_sym_3581 θ (q - r)| + |aux_sym_3581 θ (r - p)|) / 2 := by
  rw [aux_eq_lem_6708, aux_eq_lem_6708, aux_eq_lem_9875, aux_eq_lem_9875, aux_eq_lem_9875, aux_eq_lem_8386,
    aux_eq_lem_8386, aux_eq_lem_8386]
  rcases abs_cases (aux_sym_3581 θ p - aux_sym_3581 θ q) with ⟨h1, h_step_48525⟩ | ⟨h1, h_step_48525⟩ <;>
  rcases abs_cases (aux_sym_3581 θ q - aux_sym_3581 θ r) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (aux_sym_3581 θ r - aux_sym_3581 θ p) with ⟨h3, h_step_54981⟩ | ⟨h3, h_step_54981⟩ <;>
  rw [h1, h2, h3] <;> simp only [max_def] <;> split_ifs <;> linarith

theorem aux_lem_33127 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : 0 ≤ cos θ) :
    aux_decl_429 (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (aux_sym_3581 θ !₂[a', 0]) (aux_sym_3581 θ !₂[c', L]) := by
  refine le_antisymm (aux_le_lem_3019 fun i => ?_) (max_le
    (aux_le_lem_9286 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 1 θ)
    (aux_le_lem_9286 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 3 θ))
  fin_cases i <;> simp [aux_eq_lem_12343, le_max_iff] <;>
    first
    | exact Or.inl (by nlinarith [mul_le_mul_of_nonneg_right ha h])
    | exact Or.inr (by nlinarith [mul_le_mul_of_nonneg_right hc h])

theorem aux_lem_4623 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : cos θ ≤ 0) :
    aux_decl_429 (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (aux_sym_3581 θ !₂[a, 0]) (aux_sym_3581 θ !₂[c, L]) := by
  refine le_antisymm (aux_le_lem_3019 fun i => ?_) (max_le
    (aux_le_lem_9286 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 0 θ)
    (aux_le_lem_9286 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 2 θ))
  fin_cases i <;> simp [aux_eq_lem_12343, le_max_iff] <;>
    first
    | exact Or.inl (by nlinarith [mul_le_mul_of_nonpos_right ha h])
    | exact Or.inr (by nlinarith [mul_le_mul_of_nonpos_right hc h])

theorem aux_eq_lem_15219 (k : V → AuxNs119) {a a' d : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') (hθ : 0 ≤ sin θ) :
    aux_decl_429 (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = aux_decl_429 (Set.range k) θ := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨i', hi'⟩ := ha'
  have : Nonempty V := ⟨i⟩
  refine le_antisymm (aux_le_lem_3019 ?_) (aux_le_lem_3019 fun v =>
    aux_le_lem_9286 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inl v) θ)
  rintro (v | j)
  · exact aux_le_lem_9286 k v θ
  · fin_cases j
    · refine le_trans ?_ (aux_le_lem_9286 k i θ)
      simp [aux_eq_lem_12343, aux_sym_3581, hi]
      nlinarith [mul_le_mul_of_nonneg_right (h i) hθ]
    · refine le_trans ?_ (aux_le_lem_9286 k i' θ)
      simp [aux_eq_lem_12343, aux_sym_3581, hi']
      nlinarith [mul_le_mul_of_nonneg_right (h i') hθ]

theorem aux_lem_5250 (k : V → AuxNs119) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ : sin θ ≤ 0) :
    aux_decl_429 (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (aux_sym_3581 θ !₂[a, -d]) (aux_sym_3581 θ !₂[a', -d]) := by
  refine le_antisymm (aux_le_lem_3019 ?_)
    (max_le (aux_le_lem_9286 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 0) θ)
      (aux_le_lem_9286 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 1) θ))
  rintro (v | j)
  · obtain ⟨h1, h2, h3⟩ := h v
    rw [Sum.elim_inl, aux_eq_lem_12343, aux_eq_lem_12343, aux_sym_3581, le_max_iff]
    have := mul_le_mul_of_nonpos_right h3 hθ
    rcases le_total 0 (cos θ) with hc | hc
    · right; nlinarith [mul_le_mul_of_nonneg_right h2 hc]
    · left; nlinarith [mul_le_mul_of_nonpos_right h1 hc]
  · fin_cases j <;> simp

theorem aux_le_lem_2434 {p : AuxNs119} {H : ℝ} (h0 : p 0 * cos θ ≤ 0) (h1 : 0 ≤ p 1) (h2 : p 1 ≤ H) :
    aux_sym_3581 θ p ≤ max (aux_sym_3581 θ 0) (aux_sym_3581 θ !₂[0, H]) := by
  rw [aux_eq_zero_lem_1202, aux_eq_lem_12343, aux_sym_3581, le_max_iff]
  rcases le_total 0 (sin θ) with hs | hs
  · right; nlinarith [mul_le_mul_of_nonneg_right h2 hs]
  · left; nlinarith [mul_le_mul_of_nonpos_right h1 hs]

theorem option_lem_8 (y : V → AuxNs119) {u v : V} {H : ℝ} (hu : y u = 0) (aux_sym_6589 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : AuxNs119)
    (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ : ℝ) :
    aux_decl_429 (Set.range fun o : Option V => o.elim b y) θ - aux_decl_429 (Set.range y) θ =
      aux_decl_429 (Set.range ![0, !₂[0, H], b]) θ - aux_decl_429 (Set.range ![0, !₂[0, H]]) θ := by
  have : Nonempty V := ⟨u⟩
  have hM : max (aux_sym_3581 θ 0) (aux_sym_3581 θ !₂[0, H]) ≤ aux_decl_429 (Set.range y) θ :=
    max_le (by rw [← hu]; exact aux_le_lem_9286 y u θ) (by rw [← aux_sym_6589]; exact aux_le_lem_9286 y v θ)
  rw [option_eq_lem_5, aux_eq_lem_6708, aux_eq_lem_10107]
  rcases le_total 0 (cos θ) with hc | hc
  · have hb' := aux_le_lem_2434 (θ := θ) (p := b) (H := H) (by nlinarith [hb.1]) hb.2.1 hb.2.2
    rw [max_eq_right (hb'.trans hM), ← max_assoc, max_eq_left hb', sub_self, sub_self]
  · have hS : aux_decl_429 (Set.range y) θ = max (aux_sym_3581 θ 0) (aux_sym_3581 θ !₂[0, H]) :=
      le_antisymm (aux_le_lem_3019 fun w => aux_le_lem_2434 (θ := θ) (p := y w) (H := H)
        (by nlinarith [(hy w).1]) (hy w).2.1 (hy w).2.2) hM
    rw [hS, max_comm (aux_sym_3581 θ b), max_assoc]

theorem aux_le_lem_3763 {s : ℝ} (hs : 0 ≤ s) (h1 : min s (π / 2) ≤ θ) (h2 : θ ≤ π / 2) :
    s * cos θ ≤ sin θ := by
  have h0 : 0 ≤ θ := (le_min hs (by positivity)).trans h1
  rcases eq_or_lt_of_le h2 with rfl | h2
  · simp
  have h_step_41910 : s ≤ θ := by
    rcases le_total s (π / 2) with h | h
    · rwa [min_eq_left h] at h1
    · rw [min_eq_right h] at h1; linarith
  have := h_step_41910.trans (le_tan h0 h2)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩)] at this

theorem aux_le_lem_8640 {p : AuxNs119} {ϖ Y H : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ)
    (h2 : θ ≤ π - min (ϖ / H) (π / 2)) :
    aux_sym_3581 θ p ≤ aux_sym_3581 θ !₂[0, H] := by
  have hY' := le_min (div_nonneg hY hH.le) (by positivity : (0 : ℝ) ≤ π / 2)
  have h_step_615 := le_min (div_nonneg hϖ hH.le) (by positivity : (0 : ℝ) ≤ π / 2)
  rw [aux_sym_3581, aux_eq_lem_12343, hp.1]
  rcases le_total θ (π / 2) with h | h
  · have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h⟩
    have := aux_le_lem_3763 (div_nonneg hY hH.le) h1 h
    rw [div_mul_eq_mul_div, div_le_iff₀ hH] at this
    nlinarith [mul_le_mul_of_nonneg_right hp.2.2 hc]
  · have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
    have := aux_le_lem_3763 (θ := π - θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀ hH] at this
    nlinarith [mul_le_mul_of_nonpos_right hp.2.1 hc]

theorem option_le_lem_2 (base : V → AuxNs119) (k : V' → AuxNs119) (t : AuxNs119) (h0 : ∃ i, k i = 0) (θ : ℝ) :
    aux_decl_429 (Set.range fun o : Option V => o.elim t base) θ ≤
      aux_decl_429 (Set.range (Sum.elim base fun i => t + k i)) θ := by
  obtain ⟨i, hi⟩ := h0
  refine aux_le_lem_3019 ?_
  rintro (_ | v)
  · show aux_sym_3581 θ t ≤ _
    simpa only [Sum.elim_inr, hi, add_zero] using
      aux_le_lem_9286 (Sum.elim base fun i => t + k i) (.inr i) θ
  · exact aux_le_lem_9286 (Sum.elim base fun i => t + k i) (.inl v) θ

theorem option_le_lem_3 [Nonempty V'] (base : V → AuxNs119) (k : V' → AuxNs119) (t : AuxNs119)
    (h : ∀ v, aux_sym_3581 θ (base v) ≤ aux_sym_3581 θ t) :
    aux_decl_429 (Set.range fun o : Option V => o.elim t base) θ + aux_decl_429 (Set.range k) θ ≤
      aux_decl_429 (Set.range (Sum.elim base fun i => t + k i)) θ := by
  have h1 : aux_decl_429 (Set.range fun o : Option V => o.elim t base) θ ≤ aux_sym_3581 θ t :=
    aux_le_lem_3019 fun o => by cases o; exacts [le_rfl, h _]
  have h2 : aux_decl_429 (Set.range k) θ ≤
      aux_decl_429 (Set.range (Sum.elim base fun i => t + k i)) θ - aux_sym_3581 θ t :=
    aux_le_lem_3019 fun i => by
      rw [le_sub_iff_add_le, add_comm, ← aux_eq_lem_13105]
      exact aux_le_lem_9286 (Sum.elim base fun i => t + k i) (.inr i) θ
  linarith

omit [Fintype V'] in
theorem le_of_norm_lem_3 [Nonempty V'] {k : V' → AuxNs119} {δ : ℝ} (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) :
    aux_decl_429 (Set.range k) θ ≤ δ :=
  aux_le_lem_3019 fun i => (le_abs_self _).trans ((norm_le_lem_43 θ (k i)).trans (hk i))

omit [Fintype V'] in
theorem le_of_norm_lem_25 [Nonempty V'] {k : V' → AuxNs119} {δ s : ℝ} (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ)
    (h0 : 0 ≤ θ)
    (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : aux_decl_429 (Set.range k) θ ≤ δ * s := by
  refine aux_le_lem_3019 fun i => ?_
  obtain ⟨h_step_45449, hi⟩ := hk i
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have h_step_48525 : |k i 1| ≤ δ := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (k i) 1).trans hi
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h_step_48525
  rw [aux_sym_3581]
  nlinarith [mul_le_mul_of_nonneg_right h_step_45449 hc, mul_le_mul_of_nonneg_right (le_abs_self (k i 1)) hs,
    mul_le_mul_of_nonneg_right h_step_48525 hs, mul_le_mul_of_nonneg_left ((sin_le h0).trans h1) hδ]

end aux_sym_4249.AuxNs65.AuxNs5795
