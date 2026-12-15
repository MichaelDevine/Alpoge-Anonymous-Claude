module

public import Proofs.ConvexMeasure.CoreArithmeticNs3408IntegralEq332

@[expose] public section

open Bornology Real
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3408
variable {V V' : Type} [Fintype V] [Fintype V'] {θ : ℝ}

theorem abs_eq_lem_174 (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) = (|a - b| + |b - c| + |c - a|) / 2 := by
  simp only [max_def, abs]
  split_ifs <;> linarith

theorem abs_eq_lem_676 (p q r : EuclideanPlaneR2) (θ : ℝ) :
    coreArithmeticDef_100 (Set.range ![p, q, r]) θ + coreArithmeticDef_100 (Set.range ![p, q, r]) (θ + π) =
      (|coreArithmeticDef_940 θ (p - q)| + |coreArithmeticDef_940 θ (q - r)| + |coreArithmeticDef_940 θ (r - p)|) / 2 := by
  simp only [tensor_liouville_eq_lem_384, norm_eq_lem_284, tensor_liouville_eq_lem_486, abs_eq_lem_174]

theorem core_arithmetic_eq_lem_25534 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : 0 ≤ cos θ) :
    coreArithmeticDef_100 (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (coreArithmeticDef_940 θ !₂[a', 0]) (coreArithmeticDef_940 θ !₂[c', L]) := by
  refine le_antisymm (tensor_liouville_le_lem_92 fun i => ?_) (max_le
    (tensor_liouville_le_lem_242 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 1 θ)
    (tensor_liouville_le_lem_242 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 3 θ))
  have h1 : coreArithmeticDef_940 θ !₂[a, 0] ≤ coreArithmeticDef_940 θ !₂[a', 0] := by
    simpa only [tensor_liouville_eq_lem_728, add_le_add_iff_right] using mul_le_mul_of_nonneg_right ha h
  have h2 : coreArithmeticDef_940 θ !₂[c, L] ≤ coreArithmeticDef_940 θ !₂[c', L] := by
    simpa only [tensor_liouville_eq_lem_728, add_le_add_iff_right] using mul_le_mul_of_nonneg_right hc h
  fin_cases i
  exacts [h1.trans (le_max_left _ _), le_max_left _ _, h2.trans (le_max_right _ _), le_max_right _ _]

theorem core_arithmetic_eq_lem_3542 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : cos θ ≤ 0) :
    coreArithmeticDef_100 (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (coreArithmeticDef_940 θ !₂[a, 0]) (coreArithmeticDef_940 θ !₂[c, L]) := by
  refine le_antisymm (tensor_liouville_le_lem_92 fun i => ?_) (max_le
    (tensor_liouville_le_lem_242 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 0 θ)
    (tensor_liouville_le_lem_242 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 2 θ))
  have h1 : coreArithmeticDef_940 θ !₂[a', 0] ≤ coreArithmeticDef_940 θ !₂[a, 0] := by
    simpa only [tensor_liouville_eq_lem_728, add_le_add_iff_right] using mul_le_mul_of_nonpos_right ha h
  have h2 : coreArithmeticDef_940 θ !₂[c', L] ≤ coreArithmeticDef_940 θ !₂[c, L] := by
    simpa only [tensor_liouville_eq_lem_728, add_le_add_iff_right] using mul_le_mul_of_nonpos_right hc h
  fin_cases i
  exacts [le_max_left _ _, h1.trans (le_max_left _ _), le_max_right _ _, h2.trans (le_max_right _ _)]

theorem core_arithmetic_eq_lem_23586 (k : V → EuclideanPlaneR2) {a a' d : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') (hθ : 0 ≤ sin θ) :
    coreArithmeticDef_100 (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = coreArithmeticDef_100 (Set.range k) θ := by
  have corner : ∀ x : ℝ, (∃ i, k i 0 = x) → coreArithmeticDef_940 θ !₂[x, -d] ≤ coreArithmeticDef_100 (Set.range k) θ := by
    rintro _ ⟨i, rfl⟩
    refine le_trans ?_ (tensor_liouville_le_lem_242 k i θ)
    rw [tensor_liouville_eq_lem_728, coreArithmeticDef_940]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (h i) hθ) _
  have : Nonempty V := ⟨ha.choose⟩
  refine le_antisymm (tensor_liouville_le_lem_92 ?_)
    (tensor_liouville_le_lem_92 fun i => tensor_liouville_le_lem_242 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inl i) θ)
  rintro (i | i)
  · exact tensor_liouville_le_lem_242 k i θ
  · fin_cases i
    exacts [corner a ha, corner a' ha']

theorem core_arithmetic_eq_lem_4040 (k : V → EuclideanPlaneR2) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ : sin θ ≤ 0) :
    coreArithmeticDef_100 (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (coreArithmeticDef_940 θ !₂[a, -d]) (coreArithmeticDef_940 θ !₂[a', -d]) := by
  refine le_antisymm (tensor_liouville_le_lem_92 ?_) (max_le
    (tensor_liouville_le_lem_242 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 0) θ)
    (tensor_liouville_le_lem_242 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 1) θ))
  rintro (i | i)
  · obtain ⟨h1, h2, h3⟩ := h i
    have hs := mul_le_mul_of_nonpos_right h3 hθ
    rw [Sum.elim_inl, tensor_liouville_eq_lem_728, tensor_liouville_eq_lem_728, coreArithmeticDef_940]
    rcases le_total 0 (cos θ) with hc | hc
    · exact le_max_of_le_right (add_le_add (mul_le_mul_of_nonneg_right h2 hc) hs)
    · exact le_max_of_le_left (add_le_add (mul_le_mul_of_nonpos_right h1 hc) hs)
  · fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]

theorem core_arithmetic_le_lem_1670 {p : EuclideanPlaneR2} {H : ℝ} (h0 : p 0 * cos θ ≤ 0) (h1 : 0 ≤ p 1) (h2 : p 1 ≤ H) :
    coreArithmeticDef_940 θ p ≤ max (coreArithmeticDef_940 θ 0) (coreArithmeticDef_940 θ !₂[0, H]) := by
  rw [tensor_liouville_eq_zero_lem_46, tensor_liouville_eq_lem_728, coreArithmeticDef_940]
  rcases le_total 0 (sin θ) with hs | hs
  · exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_right h2 hs])
  · exact le_max_of_le_left (by linarith [mul_nonpos_of_nonneg_of_nonpos h1 hs])

theorem core_arithmetic_eq_lem_8558 (y : V → EuclideanPlaneR2) {u v : V} {H : ℝ} (hu : y u = 0) (core_arithmetic_eq_lem_15176 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlaneR2) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ : ℝ) :
    coreArithmeticDef_100 (Set.range fun o : Option V => o.elim b y) θ - coreArithmeticDef_100 (Set.range y) θ =
      coreArithmeticDef_100 (Set.range ![0, !₂[0, H], b]) θ - coreArithmeticDef_100 (Set.range ![0, !₂[0, H]]) θ := by
  have : Nonempty V := ⟨u⟩
  have h_step_hyp_6826 : max (coreArithmeticDef_940 θ 0) (coreArithmeticDef_940 θ !₂[0, H]) ≤ coreArithmeticDef_100 (Set.range y) θ :=
    max_le (hu ▸ tensor_liouville_le_lem_242 y u θ) (core_arithmetic_eq_lem_15176 ▸ tensor_liouville_le_lem_242 y v θ)
  rw [tensor_liouville_eq_lem_228, tensor_liouville_eq_lem_384, tensor_liouville_lt_lem_28, ← max_assoc]
  rcases le_total 0 (cos θ) with hc | hc
  · have hle := core_arithmetic_le_lem_1670 (θ := θ) (mul_nonpos_of_nonpos_of_nonneg hb.1 hc) hb.2.1 hb.2.2
    rw [max_eq_right (hle.trans h_step_hyp_6826), max_eq_left hle, sub_self, sub_self]
  · have heq : coreArithmeticDef_100 (Set.range y) θ = max (coreArithmeticDef_940 θ 0) (coreArithmeticDef_940 θ !₂[0, H]) :=
      le_antisymm (tensor_liouville_le_lem_92 fun w =>
        core_arithmetic_le_lem_1670 (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2) h_step_hyp_6826
    rw [heq, max_comm]

theorem abs_le_lem_842 {s : ℝ} (hs : 0 ≤ s) (h1 : min s (π / 2) ≤ θ) (h2 : θ ≤ π / 2) : s * cos θ ≤ sin θ := by
  rcases h2.eq_or_lt with rfl | hlt
  · simp
  have h_le_hyp_11650 : s ≤ θ := (min_le_iff.1 h1).resolve_right (not_le.2 hlt)
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt⟩
  have htan := h_le_hyp_11650.trans (le_tan (hs.trans h_le_hyp_11650) hlt)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan

theorem core_arithmetic_le_lem_5510 {p : EuclideanPlaneR2} {ϖ Y H : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ) (h2 : θ ≤ π - min (ϖ / H) (π / 2)) :
    coreArithmeticDef_940 θ p ≤ coreArithmeticDef_940 θ !₂[0, H] := by
  rw [tensor_liouville_eq_lem_728, coreArithmeticDef_940, hp.1, zero_mul, zero_mul, add_zero, zero_add]
  rcases le_total θ (π / 2) with hθ | hθ
  · have h_step_hyp_49996 := abs_le_lem_842 (div_nonneg hY hH.le) h1 hθ
    have h0 : 0 ≤ θ := (le_min (div_nonneg hY hH.le) pi_div_two_pos.le).trans h1
    have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], hθ⟩
    rw [div_mul_eq_mul_div, div_le_iff₀' hH] at h_step_hyp_49996
    exact (mul_le_mul_of_nonneg_right hp.2.2 hc).trans h_step_hyp_49996
  · have h_step_hyp_49996 := abs_le_lem_842 (θ := π - θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    have h0 : 0 ≤ min (ϖ / H) (π / 2) := le_min (div_nonneg hϖ hH.le) pi_div_two_pos.le
    have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [pi_div_two_pos])
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀' hH] at h_step_hyp_49996
    linarith [mul_le_mul_of_nonpos_right hp.2.1 hc]

theorem core_arithmetic_le_lem_4934 (base : V → EuclideanPlaneR2) (k : V' → EuclideanPlaneR2) (t : EuclideanPlaneR2) (h0 : ∃ i, k i = 0) (θ : ℝ) :
    coreArithmeticDef_100 (Set.range fun o : Option V => o.elim t base) θ ≤ coreArithmeticDef_100 (Set.range (Sum.elim base fun i => t + k i)) θ := by
  obtain ⟨i, hi⟩ := h0
  refine tensor_liouville_le_lem_92 ?_
  rintro (_ | v)
  · simpa [hi] using tensor_liouville_le_lem_242 (Sum.elim base fun i => t + k i) (.inr i) θ
  · exact tensor_liouville_le_lem_242 (Sum.elim base fun i => t + k i) (.inl v) θ

theorem core_arithmetic_le_lem_5960 [Nonempty V'] (base : V → EuclideanPlaneR2) (k : V' → EuclideanPlaneR2) (t : EuclideanPlaneR2)
    (h : ∀ v, coreArithmeticDef_940 θ (base v) ≤ coreArithmeticDef_940 θ t) :
    coreArithmeticDef_100 (Set.range fun o : Option V => o.elim t base) θ + coreArithmeticDef_100 (Set.range k) θ ≤
      coreArithmeticDef_100 (Set.range (Sum.elim base fun i => t + k i)) θ := by
  have h1 : coreArithmeticDef_100 (Set.range fun o : Option V => o.elim t base) θ ≤ coreArithmeticDef_940 θ t := by
    refine tensor_liouville_le_lem_92 ?_
    rintro (_ | v)
    exacts [le_rfl, h v]
  have h2 : coreArithmeticDef_100 (Set.range k) θ ≤ coreArithmeticDef_100 (Set.range (Sum.elim base fun i => t + k i)) θ - coreArithmeticDef_940 θ t :=
    tensor_liouville_le_lem_92 fun i => by
      rw [le_sub_iff_add_le', ← tensor_liouville_eq_lem_776]
      exact tensor_liouville_le_lem_242 (Sum.elim base fun i => t + k i) (.inr i) θ
  linarith

omit [Fintype V'] in
theorem core_arithmetic_le_of_norm_lem_2 [Nonempty V'] {k : V' → EuclideanPlaneR2} {δ : ℝ} (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) :
    coreArithmeticDef_100 (Set.range k) θ ≤ δ :=
  tensor_liouville_le_lem_92 fun i => (le_abs_self _).trans ((norm_abs_le_lem_18 θ _).trans (hk i))

omit [Fintype V'] in
theorem core_arithmetic_le_of_norm_lem_22 [Nonempty V'] {k : V' → EuclideanPlaneR2} {δ s : ℝ} (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) (h0 : 0 ≤ θ)
    (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : coreArithmeticDef_100 (Set.range k) θ ≤ δ * s := by
  refine tensor_liouville_le_lem_92 fun i => ?_
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], h2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_div_two_pos])
  have schemes_curves_mem_lem_272 : k i 1 ≤ δ := (le_abs_self _).trans ((PiLp.norm_apply_le (k i) 1).trans (hk i).2)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk i).2
  have := mul_le_mul schemes_curves_mem_lem_272 ((sin_le h0).trans h1) hs hδ
  rw [coreArithmeticDef_940]
  linarith [mul_nonpos_of_nonpos_of_nonneg (hk i).1 hc]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3408
