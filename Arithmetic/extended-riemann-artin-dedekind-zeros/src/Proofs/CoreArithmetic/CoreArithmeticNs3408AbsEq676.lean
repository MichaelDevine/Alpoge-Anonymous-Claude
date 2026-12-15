module

public import Proofs.ConvexMeasure.CoreArithmeticNs3408MatrixLinearEq

@[expose] public section

open Bornology Real
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3408
variable {V V' : Type} [Fintype V] [Fintype V'] {θ : ℝ}

theorem abs_eq_lem_676 (p q r : EuclideanPlaneR2) (θ : ℝ) :
    coreArithmeticDef_100 (Set.range ![p, q, r]) θ + coreArithmeticDef_100 (Set.range ![p, q, r]) (θ + π) =
      (|coreArithmeticDef_940 θ (p - q)| + |coreArithmeticDef_940 θ (q - r)| + |coreArithmeticDef_940 θ (r - p)|) / 2 := by
  rw [tensor_liouville_eq_lem_384, tensor_liouville_eq_lem_384, norm_eq_lem_284, norm_eq_lem_284, norm_eq_lem_284, tensor_liouville_eq_lem_486,
    tensor_liouville_eq_lem_486, tensor_liouville_eq_lem_486]
  rcases abs_cases (coreArithmeticDef_940 θ p - coreArithmeticDef_940 θ q) with ⟨h1, h_eq_hyp_8490⟩ | ⟨h1, h_eq_hyp_8490⟩ <;>
  rcases abs_cases (coreArithmeticDef_940 θ q - coreArithmeticDef_940 θ r) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (coreArithmeticDef_940 θ r - coreArithmeticDef_940 θ p) with ⟨h3, h_eq_hyp_9622⟩ | ⟨h3, h_eq_hyp_9622⟩ <;>
  rw [h1, h2, h3] <;> simp only [max_def] <;> split_ifs <;> linarith

theorem core_arithmetic_eq_lem_25534 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : 0 ≤ cos θ) :
    coreArithmeticDef_100 (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (coreArithmeticDef_940 θ !₂[a', 0]) (coreArithmeticDef_940 θ !₂[c', L]) := by
  refine le_antisymm (tensor_liouville_le_lem_92 fun i => ?_) (max_le
    (tensor_liouville_le_lem_242 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 1 θ)
    (tensor_liouville_le_lem_242 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 3 θ))
  fin_cases i <;> simp [tensor_liouville_eq_lem_728, le_max_iff] <;>
    first
    | exact Or.inl (by nlinarith [mul_le_mul_of_nonneg_right ha h])
    | exact Or.inr (by nlinarith [mul_le_mul_of_nonneg_right hc h])

theorem core_arithmetic_eq_lem_3542 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : cos θ ≤ 0) :
    coreArithmeticDef_100 (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (coreArithmeticDef_940 θ !₂[a, 0]) (coreArithmeticDef_940 θ !₂[c, L]) := by
  refine le_antisymm (tensor_liouville_le_lem_92 fun i => ?_) (max_le
    (tensor_liouville_le_lem_242 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 0 θ)
    (tensor_liouville_le_lem_242 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 2 θ))
  fin_cases i <;> simp [tensor_liouville_eq_lem_728, le_max_iff] <;>
    first
    | exact Or.inl (by nlinarith [mul_le_mul_of_nonpos_right ha h])
    | exact Or.inr (by nlinarith [mul_le_mul_of_nonpos_right hc h])

theorem core_arithmetic_eq_lem_23586 (k : V → EuclideanPlaneR2) {a a' d : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') (hθ : 0 ≤ sin θ) :
    coreArithmeticDef_100 (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = coreArithmeticDef_100 (Set.range k) θ := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨i', hi'⟩ := ha'
  have : Nonempty V := ⟨i⟩
  refine le_antisymm (tensor_liouville_le_lem_92 ?_) (tensor_liouville_le_lem_92 fun v =>
    tensor_liouville_le_lem_242 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inl v) θ)
  rintro (v | j)
  · exact tensor_liouville_le_lem_242 k v θ
  · fin_cases j
    · refine le_trans ?_ (tensor_liouville_le_lem_242 k i θ)
      simp [tensor_liouville_eq_lem_728, coreArithmeticDef_940, hi]
      nlinarith [mul_le_mul_of_nonneg_right (h i) hθ]
    · refine le_trans ?_ (tensor_liouville_le_lem_242 k i' θ)
      simp [tensor_liouville_eq_lem_728, coreArithmeticDef_940, hi']
      nlinarith [mul_le_mul_of_nonneg_right (h i') hθ]

theorem core_arithmetic_eq_lem_4040 (k : V → EuclideanPlaneR2) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ : sin θ ≤ 0) :
    coreArithmeticDef_100 (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (coreArithmeticDef_940 θ !₂[a, -d]) (coreArithmeticDef_940 θ !₂[a', -d]) := by
  refine le_antisymm (tensor_liouville_le_lem_92 ?_)
    (max_le (tensor_liouville_le_lem_242 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 0) θ)
      (tensor_liouville_le_lem_242 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 1) θ))
  rintro (v | j)
  · obtain ⟨h1, h2, h3⟩ := h v
    rw [Sum.elim_inl, tensor_liouville_eq_lem_728, tensor_liouville_eq_lem_728, coreArithmeticDef_940, le_max_iff]
    have := mul_le_mul_of_nonpos_right h3 hθ
    rcases le_total 0 (cos θ) with hc | hc
    · right; nlinarith [mul_le_mul_of_nonneg_right h2 hc]
    · left; nlinarith [mul_le_mul_of_nonpos_right h1 hc]
  · fin_cases j <;> simp

theorem core_arithmetic_le_lem_1670 {p : EuclideanPlaneR2} {H : ℝ} (h0 : p 0 * cos θ ≤ 0) (h1 : 0 ≤ p 1) (h2 : p 1 ≤ H) :
    coreArithmeticDef_940 θ p ≤ max (coreArithmeticDef_940 θ 0) (coreArithmeticDef_940 θ !₂[0, H]) := by
  rw [tensor_liouville_eq_zero_lem_46, tensor_liouville_eq_lem_728, coreArithmeticDef_940, le_max_iff]
  rcases le_total 0 (sin θ) with hs | hs
  · right; nlinarith [mul_le_mul_of_nonneg_right h2 hs]
  · left; nlinarith [mul_le_mul_of_nonpos_right h1 hs]

theorem core_arithmetic_eq_lem_8558 (y : V → EuclideanPlaneR2) {u v : V} {H : ℝ} (hu : y u = 0) (core_arithmetic_eq_lem_15176 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlaneR2)
    (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ : ℝ) :
    coreArithmeticDef_100 (Set.range fun o : Option V => o.elim b y) θ - coreArithmeticDef_100 (Set.range y) θ =
      coreArithmeticDef_100 (Set.range ![0, !₂[0, H], b]) θ - coreArithmeticDef_100 (Set.range ![0, !₂[0, H]]) θ := by
  have : Nonempty V := ⟨u⟩
  have hM : max (coreArithmeticDef_940 θ 0) (coreArithmeticDef_940 θ !₂[0, H]) ≤ coreArithmeticDef_100 (Set.range y) θ :=
    max_le (by rw [← hu]; exact tensor_liouville_le_lem_242 y u θ) (by rw [← core_arithmetic_eq_lem_15176]; exact tensor_liouville_le_lem_242 y v θ)
  rw [tensor_liouville_eq_lem_228, tensor_liouville_eq_lem_384, tensor_liouville_lt_lem_28]
  rcases le_total 0 (cos θ) with hc | hc
  · have hb' := core_arithmetic_le_lem_1670 (θ := θ) (p := b) (H := H) (by nlinarith [hb.1]) hb.2.1 hb.2.2
    rw [max_eq_right (hb'.trans hM), ← max_assoc, max_eq_left hb', sub_self, sub_self]
  · have hS : coreArithmeticDef_100 (Set.range y) θ = max (coreArithmeticDef_940 θ 0) (coreArithmeticDef_940 θ !₂[0, H]) :=
      le_antisymm (tensor_liouville_le_lem_92 fun w => core_arithmetic_le_lem_1670 (θ := θ) (p := y w) (H := H)
        (by nlinarith [(hy w).1]) (hy w).2.1 (hy w).2.2) hM
    rw [hS, max_comm (coreArithmeticDef_940 θ b), max_assoc]

theorem abs_le_lem_842 {s : ℝ} (hs : 0 ≤ s) (h1 : min s (π / 2) ≤ θ) (h2 : θ ≤ π / 2) :
    s * cos θ ≤ sin θ := by
  have h0 : 0 ≤ θ := (le_min hs (by positivity)).trans h1
  rcases eq_or_lt_of_le h2 with rfl | h2
  · simp
  have h_le_hyp_11650 : s ≤ θ := by
    rcases le_total s (π / 2) with h | h
    · rwa [min_eq_left h] at h1
    · rw [min_eq_right h] at h1; linarith
  have := h_le_hyp_11650.trans (le_tan h0 h2)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩)] at this

theorem core_arithmetic_le_lem_5510 {p : EuclideanPlaneR2} {ϖ Y H : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ)
    (h2 : θ ≤ π - min (ϖ / H) (π / 2)) :
    coreArithmeticDef_940 θ p ≤ coreArithmeticDef_940 θ !₂[0, H] := by
  have hY' := le_min (div_nonneg hY hH.le) (by positivity : (0 : ℝ) ≤ π / 2)
  have h_irred_hyp := le_min (div_nonneg hϖ hH.le) (by positivity : (0 : ℝ) ≤ π / 2)
  rw [coreArithmeticDef_940, tensor_liouville_eq_lem_728, hp.1]
  rcases le_total θ (π / 2) with h | h
  · have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h⟩
    have := abs_le_lem_842 (div_nonneg hY hH.le) h1 h
    rw [div_mul_eq_mul_div, div_le_iff₀ hH] at this
    nlinarith [mul_le_mul_of_nonneg_right hp.2.2 hc]
  · have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
    have := abs_le_lem_842 (θ := π - θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀ hH] at this
    nlinarith [mul_le_mul_of_nonpos_right hp.2.1 hc]

theorem core_arithmetic_le_lem_4934 (base : V → EuclideanPlaneR2) (k : V' → EuclideanPlaneR2) (t : EuclideanPlaneR2) (h0 : ∃ i, k i = 0) (θ : ℝ) :
    coreArithmeticDef_100 (Set.range fun o : Option V => o.elim t base) θ ≤
      coreArithmeticDef_100 (Set.range (Sum.elim base fun i => t + k i)) θ := by
  obtain ⟨i, hi⟩ := h0
  refine tensor_liouville_le_lem_92 ?_
  rintro (_ | v)
  · show coreArithmeticDef_940 θ t ≤ _
    simpa only [Sum.elim_inr, hi, add_zero] using
      tensor_liouville_le_lem_242 (Sum.elim base fun i => t + k i) (.inr i) θ
  · exact tensor_liouville_le_lem_242 (Sum.elim base fun i => t + k i) (.inl v) θ

theorem core_arithmetic_le_lem_5960 [Nonempty V'] (base : V → EuclideanPlaneR2) (k : V' → EuclideanPlaneR2) (t : EuclideanPlaneR2)
    (h : ∀ v, coreArithmeticDef_940 θ (base v) ≤ coreArithmeticDef_940 θ t) :
    coreArithmeticDef_100 (Set.range fun o : Option V => o.elim t base) θ + coreArithmeticDef_100 (Set.range k) θ ≤
      coreArithmeticDef_100 (Set.range (Sum.elim base fun i => t + k i)) θ := by
  have h1 : coreArithmeticDef_100 (Set.range fun o : Option V => o.elim t base) θ ≤ coreArithmeticDef_940 θ t :=
    tensor_liouville_le_lem_92 fun o => by cases o; exacts [le_rfl, h _]
  have h2 : coreArithmeticDef_100 (Set.range k) θ ≤
      coreArithmeticDef_100 (Set.range (Sum.elim base fun i => t + k i)) θ - coreArithmeticDef_940 θ t :=
    tensor_liouville_le_lem_92 fun i => by
      rw [le_sub_iff_add_le, add_comm, ← tensor_liouville_eq_lem_776]
      exact tensor_liouville_le_lem_242 (Sum.elim base fun i => t + k i) (.inr i) θ
  linarith

omit [Fintype V'] in
theorem core_arithmetic_le_of_norm_lem_2 [Nonempty V'] {k : V' → EuclideanPlaneR2} {δ : ℝ} (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) :
    coreArithmeticDef_100 (Set.range k) θ ≤ δ :=
  tensor_liouville_le_lem_92 fun i => (le_abs_self _).trans ((norm_abs_le_lem_18 θ (k i)).trans (hk i))

omit [Fintype V'] in
theorem core_arithmetic_le_of_norm_lem_22 [Nonempty V'] {k : V' → EuclideanPlaneR2} {δ s : ℝ} (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ)
    (h0 : 0 ≤ θ)
    (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : coreArithmeticDef_100 (Set.range k) θ ≤ δ * s := by
  refine tensor_liouville_le_lem_92 fun i => ?_
  obtain ⟨h_coeff_eq_zero_hyp_8, hi⟩ := hk i
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have h_eq_hyp_8490 : |k i 1| ≤ δ := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (k i) 1).trans hi
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h_eq_hyp_8490
  rw [coreArithmeticDef_940]
  nlinarith [mul_le_mul_of_nonneg_right h_coeff_eq_zero_hyp_8 hc, mul_le_mul_of_nonneg_right (le_abs_self (k i 1)) hs,
    mul_le_mul_of_nonneg_right h_eq_hyp_8490 hs, mul_le_mul_of_nonneg_left ((sin_le h0).trans h1) hδ]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3408
