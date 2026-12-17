module

public import Proofs.Integration.IntegralComplexContinuousEq

@[expose] public section

open Bornology Real
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5795
variable {V V' : Type} [Fintype V] [Fintype V'] {θ : ℝ}

theorem aux_eq_lem_1829 (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) = (|a - b| + |b - c| + |c - a|) / 2 := by
  simp only [max_def, abs]
  split_ifs <;> linarith

theorem aux_lem_14154 (p q r : AuxNs119) (θ : ℝ) :
    aux_decl_429 (Set.range ![p, q, r]) θ + aux_decl_429 (Set.range ![p, q, r]) (θ + π) =
      (|aux_sym_3581 θ (p - q)| + |aux_sym_3581 θ (q - r)| + |aux_sym_3581 θ (r - p)|) / 2 := by
  simp only [aux_eq_lem_6708, aux_eq_lem_9875, aux_eq_lem_8386, aux_eq_lem_1829]

theorem aux_lem_33127 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : 0 ≤ cos θ) :
    aux_decl_429 (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (aux_sym_3581 θ !₂[a', 0]) (aux_sym_3581 θ !₂[c', L]) := by
  refine le_antisymm (aux_le_lem_3019 fun i => ?_) (max_le
    (aux_le_lem_9286 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 1 θ)
    (aux_le_lem_9286 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 3 θ))
  have h1 : aux_sym_3581 θ !₂[a, 0] ≤ aux_sym_3581 θ !₂[a', 0] := by
    simpa only [aux_eq_lem_12343, add_le_add_iff_right] using mul_le_mul_of_nonneg_right ha h
  have h2 : aux_sym_3581 θ !₂[c, L] ≤ aux_sym_3581 θ !₂[c', L] := by
    simpa only [aux_eq_lem_12343, add_le_add_iff_right] using mul_le_mul_of_nonneg_right hc h
  fin_cases i
  exacts [h1.trans (le_max_left _ _), le_max_left _ _, h2.trans (le_max_right _ _), le_max_right _ _]

theorem aux_lem_4623 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : cos θ ≤ 0) :
    aux_decl_429 (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (aux_sym_3581 θ !₂[a, 0]) (aux_sym_3581 θ !₂[c, L]) := by
  refine le_antisymm (aux_le_lem_3019 fun i => ?_) (max_le
    (aux_le_lem_9286 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 0 θ)
    (aux_le_lem_9286 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 2 θ))
  have h1 : aux_sym_3581 θ !₂[a', 0] ≤ aux_sym_3581 θ !₂[a, 0] := by
    simpa only [aux_eq_lem_12343, add_le_add_iff_right] using mul_le_mul_of_nonpos_right ha h
  have h2 : aux_sym_3581 θ !₂[c', L] ≤ aux_sym_3581 θ !₂[c, L] := by
    simpa only [aux_eq_lem_12343, add_le_add_iff_right] using mul_le_mul_of_nonpos_right hc h
  fin_cases i
  exacts [le_max_left _ _, h1.trans (le_max_left _ _), le_max_right _ _, h2.trans (le_max_right _ _)]

theorem aux_eq_lem_15219 (k : V → AuxNs119) {a a' d : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') (hθ : 0 ≤ sin θ) :
    aux_decl_429 (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = aux_decl_429 (Set.range k) θ := by
  have corner : ∀ x : ℝ, (∃ i, k i 0 = x) → aux_sym_3581 θ !₂[x, -d] ≤ aux_decl_429 (Set.range k) θ := by
    rintro _ ⟨i, rfl⟩
    refine le_trans ?_ (aux_le_lem_9286 k i θ)
    rw [aux_eq_lem_12343, aux_sym_3581]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (h i) hθ) _
  have : Nonempty V := ⟨ha.choose⟩
  refine le_antisymm (aux_le_lem_3019 ?_)
    (aux_le_lem_3019 fun i => aux_le_lem_9286 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inl i) θ)
  rintro (i | i)
  · exact aux_le_lem_9286 k i θ
  · fin_cases i
    exacts [corner a ha, corner a' ha']

theorem aux_lem_5250 (k : V → AuxNs119) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ : sin θ ≤ 0) :
    aux_decl_429 (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (aux_sym_3581 θ !₂[a, -d]) (aux_sym_3581 θ !₂[a', -d]) := by
  refine le_antisymm (aux_le_lem_3019 ?_) (max_le
    (aux_le_lem_9286 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 0) θ)
    (aux_le_lem_9286 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 1) θ))
  rintro (i | i)
  · obtain ⟨h1, h2, h3⟩ := h i
    have hs := mul_le_mul_of_nonpos_right h3 hθ
    rw [Sum.elim_inl, aux_eq_lem_12343, aux_eq_lem_12343, aux_sym_3581]
    rcases le_total 0 (cos θ) with hc | hc
    · exact le_max_of_le_right (add_le_add (mul_le_mul_of_nonneg_right h2 hc) hs)
    · exact le_max_of_le_left (add_le_add (mul_le_mul_of_nonpos_right h1 hc) hs)
  · fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]

theorem aux_le_lem_2434 {p : AuxNs119} {H : ℝ} (h0 : p 0 * cos θ ≤ 0) (h1 : 0 ≤ p 1) (h2 : p 1 ≤ H) :
    aux_sym_3581 θ p ≤ max (aux_sym_3581 θ 0) (aux_sym_3581 θ !₂[0, H]) := by
  rw [aux_eq_zero_lem_1202, aux_eq_lem_12343, aux_sym_3581]
  rcases le_total 0 (sin θ) with hs | hs
  · exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_right h2 hs])
  · exact le_max_of_le_left (by linarith [mul_nonpos_of_nonneg_of_nonpos h1 hs])

theorem option_lem_8 (y : V → AuxNs119) {u v : V} {H : ℝ} (hu : y u = 0) (aux_sym_6589 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : AuxNs119) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ : ℝ) :
    aux_decl_429 (Set.range fun o : Option V => o.elim b y) θ - aux_decl_429 (Set.range y) θ =
      aux_decl_429 (Set.range ![0, !₂[0, H], b]) θ - aux_decl_429 (Set.range ![0, !₂[0, H]]) θ := by
  have : Nonempty V := ⟨u⟩
  have h_step_5968 : max (aux_sym_3581 θ 0) (aux_sym_3581 θ !₂[0, H]) ≤ aux_decl_429 (Set.range y) θ :=
    max_le (hu ▸ aux_le_lem_9286 y u θ) (aux_sym_6589 ▸ aux_le_lem_9286 y v θ)
  rw [option_eq_lem_5, aux_eq_lem_6708, aux_eq_lem_10107, ← max_assoc]
  rcases le_total 0 (cos θ) with hc | hc
  · have hle := aux_le_lem_2434 (θ := θ) (mul_nonpos_of_nonpos_of_nonneg hb.1 hc) hb.2.1 hb.2.2
    rw [max_eq_right (hle.trans h_step_5968), max_eq_left hle, sub_self, sub_self]
  · have heq : aux_decl_429 (Set.range y) θ = max (aux_sym_3581 θ 0) (aux_sym_3581 θ !₂[0, H]) :=
      le_antisymm (aux_le_lem_3019 fun w =>
        aux_le_lem_2434 (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2) h_step_5968
    rw [heq, max_comm]

theorem aux_le_lem_3763 {s : ℝ} (hs : 0 ≤ s) (h1 : min s (π / 2) ≤ θ) (h2 : θ ≤ π / 2) : s * cos θ ≤ sin θ := by
  rcases h2.eq_or_lt with rfl | hlt
  · simp
  have h_step_41910 : s ≤ θ := (min_le_iff.1 h1).resolve_right (not_le.2 hlt)
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt⟩
  have htan := h_step_41910.trans (le_tan (hs.trans h_step_41910) hlt)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan

theorem aux_le_lem_8640 {p : AuxNs119} {ϖ Y H : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ) (h2 : θ ≤ π - min (ϖ / H) (π / 2)) :
    aux_sym_3581 θ p ≤ aux_sym_3581 θ !₂[0, H] := by
  rw [aux_eq_lem_12343, aux_sym_3581, hp.1, zero_mul, zero_mul, add_zero, zero_add]
  rcases le_total θ (π / 2) with hθ | hθ
  · have h_step_44231 := aux_le_lem_3763 (div_nonneg hY hH.le) h1 hθ
    have h0 : 0 ≤ θ := (le_min (div_nonneg hY hH.le) pi_div_two_pos.le).trans h1
    have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], hθ⟩
    rw [div_mul_eq_mul_div, div_le_iff₀' hH] at h_step_44231
    exact (mul_le_mul_of_nonneg_right hp.2.2 hc).trans h_step_44231
  · have h_step_44231 := aux_le_lem_3763 (θ := π - θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    have h0 : 0 ≤ min (ϖ / H) (π / 2) := le_min (div_nonneg hϖ hH.le) pi_div_two_pos.le
    have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [pi_div_two_pos])
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀' hH] at h_step_44231
    linarith [mul_le_mul_of_nonpos_right hp.2.1 hc]

theorem option_le_lem_2 (base : V → AuxNs119) (k : V' → AuxNs119) (t : AuxNs119) (h0 : ∃ i, k i = 0) (θ : ℝ) :
    aux_decl_429 (Set.range fun o : Option V => o.elim t base) θ ≤ aux_decl_429 (Set.range (Sum.elim base fun i => t + k i)) θ := by
  obtain ⟨i, hi⟩ := h0
  refine aux_le_lem_3019 ?_
  rintro (_ | v)
  · simpa [hi] using aux_le_lem_9286 (Sum.elim base fun i => t + k i) (.inr i) θ
  · exact aux_le_lem_9286 (Sum.elim base fun i => t + k i) (.inl v) θ

theorem option_le_lem_3 [Nonempty V'] (base : V → AuxNs119) (k : V' → AuxNs119) (t : AuxNs119)
    (h : ∀ v, aux_sym_3581 θ (base v) ≤ aux_sym_3581 θ t) :
    aux_decl_429 (Set.range fun o : Option V => o.elim t base) θ + aux_decl_429 (Set.range k) θ ≤
      aux_decl_429 (Set.range (Sum.elim base fun i => t + k i)) θ := by
  have h1 : aux_decl_429 (Set.range fun o : Option V => o.elim t base) θ ≤ aux_sym_3581 θ t := by
    refine aux_le_lem_3019 ?_
    rintro (_ | v)
    exacts [le_rfl, h v]
  have h2 : aux_decl_429 (Set.range k) θ ≤ aux_decl_429 (Set.range (Sum.elim base fun i => t + k i)) θ - aux_sym_3581 θ t :=
    aux_le_lem_3019 fun i => by
      rw [le_sub_iff_add_le', ← aux_eq_lem_13105]
      exact aux_le_lem_9286 (Sum.elim base fun i => t + k i) (.inr i) θ
  linarith

omit [Fintype V'] in
theorem le_of_norm_lem_3 [Nonempty V'] {k : V' → AuxNs119} {δ : ℝ} (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) :
    aux_decl_429 (Set.range k) θ ≤ δ :=
  aux_le_lem_3019 fun i => (le_abs_self _).trans ((norm_le_lem_43 θ _).trans (hk i))

omit [Fintype V'] in
theorem le_of_norm_lem_25 [Nonempty V'] {k : V' → AuxNs119} {δ s : ℝ} (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) (h0 : 0 ≤ θ)
    (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : aux_decl_429 (Set.range k) θ ≤ δ * s := by
  refine aux_le_lem_3019 fun i => ?_
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], h2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_div_two_pos])
  have aux_sym_6640 : k i 1 ≤ δ := (le_abs_self _).trans ((PiLp.norm_apply_le (k i) 1).trans (hk i).2)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk i).2
  have := mul_le_mul aux_sym_6640 ((sin_le h0).trans h1) hs hδ
  rw [aux_sym_3581]
  linarith [mul_nonpos_of_nonpos_of_nonneg (hk i).1 hc]

end aux_sym_4249.AuxNs65.AuxNs5795
