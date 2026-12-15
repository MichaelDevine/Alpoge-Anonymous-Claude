module

public import Proofs.AbelianHeights.CorollariesAbelianHeights358

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve Polynomial

section WittSubspaceWeightsNs4

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
private theorem abelian_heights_eq_lem_1892 (t : K) :
    abelianHeightsDef_358 1728 t = { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27, a₆ := -54 * t } := by
  simp [abelianHeightsDef_358]

omit [CharZero K] in
private theorem abelian_heights_eq_lem_704 (t : K) :
    abelianHeightsDef_358 0 t = { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27 * t, a₆ := -54 } := by
  simp [abelianHeightsDef_358]

private noncomputable def abelianHeightsDef_844 (W : WeierstrassCurve K) (u : Kˣ) :
    VariableChange K :=
  letI : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  letI : Invertible (3 : K) := invertibleOfNonzero three_ne_zero
  ⟨u, 0, 0, 0⟩ * W.toShortNF

private theorem abelian_heights_eq_lem_2020 (W : WeierstrassCurve K) (u : Kˣ) :
    abelianHeightsDef_844 W u • W =
      { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -W.c₄ / (48 * (u : K) ^ 4),
        a₆ := -W.c₆ / (864 * (u : K) ^ 6) } := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let : Invertible (3 : K) := invertibleOfNonzero three_ne_zero
  have hs : (W.toShortNF • W).IsShortNF := W.toShortNF_spec
  have hu : W.toShortNF.u = 1 := by
    simp [toShortNF, toCharNeTwoNF, VariableChange.mul_def]
  have h4 : (W.toShortNF • W).c₄ = W.c₄ := by
    rw [variableChange_c₄, hu]; simp
  have core_arithmetic_eq_lem_23628 : (W.toShortNF • W).c₆ = W.c₆ := by
    rw [variableChange_c₆, hu]; simp
  have ha4 : (W.toShortNF • W).a₄ = -W.c₄ / 48 := by
    rw [← h4, c₄_of_isShortNF]; field_simp
  have h_step_hyp_38414 : (W.toShortNF • W).a₆ = -W.c₆ / 864 := by
    rw [← core_arithmetic_eq_lem_23628, c₆_of_isShortNF]; field_simp
  have hu0 : (u : K) ≠ 0 := u.ne_zero
  rw [abelianHeightsDef_844, mul_smul]
  ext
  · simp [variableChange_a₁]
  · simp [variableChange_a₂, a₂_of_isShortNF]
  · simp [variableChange_a₃]
  · simp only [variableChange_a₄, a₁_of_isShortNF, a₂_of_isShortNF, a₃_of_isShortNF, ha4,
      Units.val_inv_eq_inv_val]
    field_simp
    ring
  · simp only [variableChange_a₆, a₁_of_isShortNF, a₂_of_isShortNF, a₃_of_isShortNF, ha4, h_step_hyp_38414,
      Units.val_inv_eq_inv_val]
    field_simp
    ring

private theorem abelian_heights_eq_lem_550 (W : WeierstrassCurve K) (v : K) (core_arithmetic_eq_lem_15176 : v ^ 4 = W.c₄)
    (abs_sum_le_lem_246 : v ≠ 0) : ∃ C : VariableChange K, C • W = abelianHeightsDef_358 1728 (W.c₆ / v ^ 6) := by
  refine ⟨abelianHeightsDef_844 W (Units.mk0 (v / 6) (by simpa using abs_sum_le_lem_246)), ?_⟩
  rw [abelian_heights_eq_lem_2020, abelian_heights_eq_lem_1892, ← core_arithmetic_eq_lem_15176]
  simp only [Units.val_mk0]
  congr 1 <;> field_simp <;> ring

private theorem abelian_heights_eq_lem_2890 (W : WeierstrassCurve K) (v : K) (core_arithmetic_eq_lem_15176 : v ^ 6 = W.c₆)
    (abs_sum_le_lem_246 : v ≠ 0) : ∃ C : VariableChange K, C • W = abelianHeightsDef_358 0 (W.c₄ / v ^ 4) := by
  refine ⟨abelianHeightsDef_844 W (Units.mk0 (v / 6) (by simpa using abs_sum_le_lem_246)), ?_⟩
  rw [abelian_heights_eq_lem_2020, abelian_heights_eq_lem_704, ← core_arithmetic_eq_lem_15176]
  simp only [Units.val_mk0]
  congr 1 <;> field_simp <;> ring

end WittSubspaceWeightsNs4

section WittSubspaceNs360

variable {L : Type} [Field L] [NumberField L]

private theorem val_le_lem_128 (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) :
    w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

private theorem val_eq_of_prime_spectrum_lem_68 (w : HeightOneSpectrum (𝓞 L)) (core_arithmetic_eq_lem_23628 : w.valuation L 6 = 1) :
    w.valuation L 1728 = 1 := by
  have h_val_le_hyp_16 := val_le_lem_128 w 2
  have h_le_hyp_12092 := val_le_lem_128 w 3
  have h23 : w.valuation L (2 : ℕ) * w.valuation L (3 : ℕ) = 1 := by
    rw [← map_mul, ← core_arithmetic_eq_lem_23628]; norm_num
  have h2 : w.valuation L (2 : ℕ) = 1 :=
    le_antisymm h_val_le_hyp_16 (h23 ▸ mul_le_of_le_one_right' h_le_hyp_12092)
  have h3 : w.valuation L (3 : ℕ) = 1 := by rw [h2, one_mul] at h23; exact h23
  have : (1728 : L) = (2 : ℕ) ^ 6 * (3 : ℕ) ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, h2, h3, one_pow, one_pow, one_mul]

private theorem val_lt_of_prime_spectrum_lem_14 (W : WeierstrassCurve L) (w : HeightOneSpectrum (𝓞 L))
    (hΔ : W.Δ ≠ 0) (hc : W.c₄ ≠ 0) (core_arithmetic_eq_lem_23628 : w.valuation L 6 = 1)
    (hj : w.valuation L (jInv W - 1728) < 1) : w.valuation L (W.c₆ ^ 2 / W.c₄ ^ 3) < 1 := by
  have h1728 := val_eq_of_prime_spectrum_lem_68 w core_arithmetic_eq_lem_23628
  have h_ne_hyp_74 : w.valuation L (jInv W) = 1 := by
    have : jInv W = 1728 + (jInv W - 1728) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (h1728 ▸ hj), h1728]
  have hrel : W.c₆ ^ 2 / W.c₄ ^ 3 = (jInv W - 1728) / jInv W := by
    have hc3 : W.c₄ ^ 3 ≠ 0 := pow_ne_zero 3 hc
    have := W.c_relation
    simp only [jInv]
    field_simp
    linear_combination this
  rw [hrel, map_div₀, h_ne_hyp_74, div_one]
  exact hj

private theorem val_lt_of_prime_spectrum_lem_20 (W : WeierstrassCurve L) (w : HeightOneSpectrum (𝓞 L))
    (hΔ : W.Δ ≠ 0) (hc : W.c₆ ≠ 0) (core_arithmetic_eq_lem_23628 : w.valuation L 6 = 1)
    (hj : w.valuation L (jInv W) < 1) : w.valuation L (W.c₄ ^ 3 / W.c₆ ^ 2) < 1 := by
  have h1728 := val_eq_of_prime_spectrum_lem_68 w core_arithmetic_eq_lem_23628
  have h_ne_hyp_74 : w.valuation L (jInv W - 1728) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (h1728 ▸ hj), h1728]
  have hrel : W.c₄ ^ 3 / W.c₆ ^ 2 = jInv W / (jInv W - 1728) := by
    have := W.c_relation
    have h2 : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination this
    have coeff_ne_zero_of_val_lem : W.c₄ ^ 3 - 1728 * W.Δ ≠ 0 := h2 ▸ pow_ne_zero 2 hc
    have hne' : W.c₄ ^ 3 / W.Δ - 1728 ≠ 0 := by
      rw [div_sub' hΔ]
      exact div_ne_zero (by simpa [mul_comm] using coeff_ne_zero_of_val_lem) hΔ
    simp only [jInv]
    rw [h2, eq_div_iff hne', div_mul_eq_mul_div, div_eq_iff coeff_ne_zero_of_val_lem]
    field_simp
  rw [hrel, map_div₀, h_ne_hyp_74, div_one]
  exact hj

private theorem abelian_heights_lt_lem_10 {x : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n < 1) : x < 1 := by
  have := hn
  by_contra hx
  exact (not_lt.2 (one_le_pow₀ (not_lt.1 hx))) h

end WittSubspaceNs360

section Torsion

private theorem abelian_heights_eq_lem_2752 {K A : Type} [Field K] [Field A] [Algebra K A]
    (j₀ : ℤ) : (abelianHeightsDef_358 j₀ (0 : K)).baseChange A = abelianHeightsDef_358 j₀ (0 : A) := by
  unfold abelianHeightsDef_358
  split_ifs <;> ext <;> simp [WeierstrassCurve.baseChange, map_ofNat]

private theorem abelian_heights_ne_zero_lem_46 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) :
    (abelianHeightsDef_358 j₀ (0 : K)).Δ ≠ 0 := by
  unfold abelianHeightsDef_358
  split_ifs <;> norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

open Classical in
private theorem abelian_heights_ne_zero_lem_184 {K : Type} [Field K] (W : WeierstrassCurve K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (x : K) (hx : x ^ 3 + W.a₄ * x + W.a₆ = 0)
    (hd : 3 * x ^ 2 + W.a₄ ≠ 0) :
    ∃ P : W.toAffine.Point, P.xRep 0 = x ∧ P ≠ 0 ∧ 2 • P = 0 := by
  have h : W.toAffine.Nonsingular x 0 := by
    rw [Affine.nonsingular_iff', Affine.equation_iff']
    refine ⟨by rw [h1, h2, h3]; linear_combination -hx, Or.inl ?_⟩
    rw [h1, h2]
    exact fun h => hd (by linear_combination -h)
  refine ⟨.some x 0 h, by simp, Affine.Point.some_ne_zero h, ?_⟩
  rw [two_nsmul]
  exact Affine.Point.add_of_Y_eq rfl (by simp [Affine.negY, h1, h3])

open Classical in
private theorem card_eq_zero_lem_8 {K : Type} [Field K] (W : WeierstrassCurve K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (x₁ x₂ x₃ : K)
    (hx : ∀ x ∈ [x₁, x₂, x₃], x ^ 3 + W.a₄ * x + W.a₆ = 0 ∧ 3 * x ^ 2 + W.a₄ ≠ 0)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ∃ S : Finset W.toAffine.Point, S.card = 2 ^ 2 ∧ ∀ P ∈ S, 2 • P = 0 := by
  obtain ⟨P₁, e₁, n₁, t₁⟩ := abelian_heights_ne_zero_lem_184 W h1 h2 h3 x₁ (hx x₁ (by simp)).1
    (hx x₁ (by simp)).2
  obtain ⟨P₂, e₂, n₂, t₂⟩ := abelian_heights_ne_zero_lem_184 W h1 h2 h3 x₂ (hx x₂ (by simp)).1
    (hx x₂ (by simp)).2
  obtain ⟨P₃, e₃, n₃, t₃⟩ := abelian_heights_ne_zero_lem_184 W h1 h2 h3 x₃ (hx x₃ (by simp)).1
    (hx x₃ (by simp)).2
  have d : ∀ {P Q : W.toAffine.Point}, P.xRep 0 ≠ Q.xRep 0 → P ≠ Q := fun h e => h (e ▸ rfl)
  have polynomial_rings_eq_lem_5398 : P₁ ≠ P₂ := d (by rw [e₁, e₂]; exact h12)
  have h_step_hyp_6212 : P₁ ≠ P₃ := d (by rw [e₁, e₃]; exact h13)
  have h_step_hyp_27486 : P₂ ≠ P₃ := d (by rw [e₂, e₃]; exact h23)
  have m1 : P₁ ∉ ({P₂, P₃} : Finset W.toAffine.Point) := by
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    obtain h | h := hmem
    exacts [polynomial_rings_eq_lem_5398 h, h_step_hyp_6212 h]
  have m0 : (0 : W.toAffine.Point) ∉ ({P₁, P₂, P₃} : Finset W.toAffine.Point) := by
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    obtain h | h | h := hmem
    exacts [n₁ h.symm, n₂ h.symm, n₃ h.symm]
  refine ⟨{0, P₁, P₂, P₃}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem m0, Finset.card_insert_of_notMem m1, Finset.card_pair h_step_hyp_27486]
    norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro P (rfl | rfl | rfl | rfl)
    exacts [smul_zero 2, t₁, t₂, t₃]

open Classical in
private theorem card_eq_zero_of_prime_lem_2 (h_step_hyp_44922 : PrimeProdZmodStruct) {L : Type} [Field L]
    [NumberField L] (j₀ : ℤ) (p : ℕ) (hp : p.Prime) :
    ∃ S : Finset (SchemesCurvesStruct92 (abelianHeightsDef_358 j₀ (0 : L))), S.card = p ^ 2 ∧
      ∀ P ∈ S, p • P = 0 := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have hW := abelian_heights_eq_lem_2752 (K := L) (A := AlgebraicClosure L) j₀
    set W := (abelianHeightsDef_358 j₀ (0 : L)).baseChange (AlgebraicClosure L)
    have h1 : W.a₁ = 0 := by rw [hW]; unfold abelianHeightsDef_358; split_ifs <;> rfl
    have h2 : W.a₂ = 0 := by rw [hW]; unfold abelianHeightsDef_358; split_ifs <;> rfl
    have h3 : W.a₃ = 0 := by rw [hW]; unfold abelianHeightsDef_358; split_ifs <;> rfl
    by_cases hj : j₀ = 1728
    · have h4 : W.a₄ = -27 := by rw [hW]; simp [abelianHeightsDef_358, hj]
      have core_arithmetic_eq_lem_23628 : W.a₆ = 0 := by rw [hW]; simp [abelianHeightsDef_358, hj]
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (27 : AlgebraicClosure L) two_pos
      have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
      refine card_eq_zero_lem_8              W h1 h2 h3 0 r (-r) ?_ hr0.symm ?_ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, h4, core_arithmetic_eq_lem_23628]
        rintro x (h | h | h) <;> rw [h]
        · norm_num
        · refine ⟨by linear_combination r * hr, ?_⟩
          rw [show 3 * r ^ 2 + -27 = (54 : AlgebraicClosure L) by linear_combination 3 * hr]
          norm_num
        · refine ⟨by linear_combination -r * hr, ?_⟩
          rw [show 3 * (-r) ^ 2 + -27 = (54 : AlgebraicClosure L) by linear_combination 3 * hr]
          norm_num
      · simpa using hr0
      · intro h
        exact hr0 (by linear_combination h / 2)
    · have h4 : W.a₄ = 0 := by rw [hW]; simp [abelianHeightsDef_358, hj]
      have core_arithmetic_eq_lem_23628 : W.a₆ = -54 := by rw [hW]; simp [abelianHeightsDef_358, hj]
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (54 : AlgebraicClosure L) three_pos
      obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root
        (C 1 * X ^ 2 + C 1 * X + C 1 : (AlgebraicClosure L)[X])
        (by rw [degree_quadratic one_ne_zero]; simp)
      simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C, one_mul] at hω
      have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
      have h_step_hyp_2520 : ω ≠ 0 := by rintro rfl; norm_num at hω
      have h_step_hyp_27902 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
      have h_eq_hyp_6882 : ω ≠ 1 := by rintro rfl; norm_num at hω
      have h_step_hyp_19594 : ω ^ 2 ≠ 1 := by
        intro h
        have : ω = -2 := by linear_combination hω - h
        rw [this] at h
        norm_num at h
      have h_step_hyp_44520 : ω ≠ ω ^ 2 := by
        intro h
        have : ω = -1 / 2 := by linear_combination (hω + h) / 2
        rw [this] at h
        norm_num at h
      refine card_eq_zero_lem_8            W h1 h2 h3 r (ω * r) (ω ^ 2 * r) ?_ ?_ ?_ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, h4, core_arithmetic_eq_lem_23628, zero_mul, add_zero]
        rintro x (h | h | h) <;> rw [h]
        · exact ⟨by linear_combination hr, by simp [hr0]⟩
        · exact ⟨by linear_combination ω ^ 3 * hr + 54 * h_step_hyp_27902, by simp [hr0, h_step_hyp_2520]⟩
        · exact ⟨by linear_combination ω ^ 6 * hr + 54 * (ω ^ 3 + 1) * h_step_hyp_27902,
            by simp [hr0, h_step_hyp_2520]⟩
      · intro h
        exact h_eq_hyp_6882 (mul_right_cancel₀ hr0 (by rw [one_mul]; exact h)).symm
      · intro h
        exact h_step_hyp_19594 (mul_right_cancel₀ hr0 (by rw [one_mul]; exact h)).symm
      · intro h
        exact h_step_hyp_44520 (mul_right_cancel₀ hr0 h)
  · have h3 : 3 ≤ p := by
      rcases hodd with ⟨k, rfl⟩
      have := hp.two_le
      omega
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨e, ⟨he, -⟩, -⟩ := h_step_hyp_44922 L (abelianHeightsDef_358 j₀ (0 : L)) p (abelian_heights_ne_zero_lem_46 j₀) h3
    refine ⟨Finset.univ.image e, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ he, Finset.card_univ]
      simp [ZMod.card]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ ⟨a, rfl⟩
      rw [← map_nsmul]
      convert e.map_zero
      ext i
      simp

open Classical in
private noncomputable def absDef_282 {K : Type} [Field K]
    {W : WeierstrassCurve K} : W.toAffine.Point → Finset K
  | 0 => ∅
  | .some x y _ => {x, y}

open Classical in
private theorem val_lt_lem_66 {L E : Type} [Field L] [Field E] [Algebra L E]
    (W : WeierstrassCurve L) (K : IntermediateField L E)
    (S : Finset (W.baseChange E).toAffine.Point) (p : ℕ) (hS : ∀ P ∈ S, p • P = 0)
    (hK : ∀ P ∈ S, ∀ x ∈ absDef_282 P, x ∈ K) :
    ∃ s : Finset (W.baseChange K).toAffine.Point, s.card = S.card ∧ ∀ P ∈ s, p • P = 0 := by
  have hpre : ∀ P ∈ S, ∃ Q : (W.baseChange K).toAffine.Point,
      Affine.Point.map (W' := W) K.val Q = P := by
    intro P hP
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨0, rfl⟩
    · have hx := hK _ hP x (by simp [absDef_282])
      have hy := hK _ hP y (by simp [absDef_282])
      exact ⟨.some (⟨x, hx⟩ : K) ⟨y, hy⟩
        ((W.toAffine.baseChange_nonsingular K.val.injective _ _).mp h), rfl⟩
  choose! g hg using hpre
  refine ⟨S.image g, Finset.card_image_of_injOn fun P hP Q hQ h => ?_, ?_⟩
  · rw [← hg P hP, ← hg Q hQ]
    exact congrArg _ h
  · simp only [Finset.mem_image]
    rintro _ ⟨P, hP, rfl⟩
    apply Affine.Point.map_injective (W' := W) K.val
    rw [map_nsmul, hg P hP, hS P hP, map_zero]

end Torsion

section WittSubspaceWeightNs6

private theorem abelian_heights_exists_of_prime_spectrum_val_lem {L : Type} [Field L] [NumberField L] (W : WeierstrassCurve L)
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (hΔ : W.Δ ≠ 0) (prop_fld_236 : j₀ = 0 ∨ j₀ = 1728)
    (h4 : j₀ = 1728 → W.c₄ ≠ 0) (core_arithmetic_eq_lem_23628 : j₀ = 0 → W.c₆ ≠ 0) (h_le_hyp_9886 : w.valuation L 6 = 1)
    (h_step_hyp_38906 : w.valuation L (jInv W - j₀) < 1) (L' : Type) [Field L'] [NumberField L']
    [Algebra L L'] (v : L') (h_val_hyp_28 : j₀ = 1728 → v ^ 4 = algebraMap L L' W.c₄)
    (h_val_hyp_294 : j₀ = 0 → v ^ 6 = algebraMap L L' W.c₆) :
    ∃ (w' : HeightOneSpectrum (𝓞 L')) (e : ℕ) (t₀ : L') (C : VariableChange L'),
      0 < e ∧ (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) ∧
      w'.valuation L' t₀ < 1 ∧ C • W.baseChange L' = abelianHeightsDef_358 j₀ t₀ := by
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L') w.asIdeal
  let w' : HeightOneSpectrum (𝓞 L') :=
    ⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q.1⟩
  have : w'.asIdeal.LiesOver w.asIdeal := Q.2.2
  have he : 0 < w.asIdeal.ramificationIdx' w'.asIdeal :=
    Nat.pos_of_ne_zero
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)
  have zmodDef_48 : ∀ x : L, w'.valuation L' (algebraMap L L' x) =
      w.valuation L x ^ w.asIdeal.ramificationIdx' w'.asIdeal :=
    fun x => (HeightOneSpectrum.valuation_liesOver L' w w' x).symm
  have h_eq_hyp_1426 : (W.baseChange L').c₄ = algebraMap L L' W.c₄ := map_c₄ _ _
  have h_step_hyp_53056 : (W.baseChange L').c₆ = algebraMap L L' W.c₆ := map_c₆ _ _
  refine ⟨w', w.asIdeal.ramificationIdx' w'.asIdeal, ?_⟩
  rcases prop_fld_236 with rfl | rfl
  · have hc : W.c₆ ≠ 0 := core_arithmetic_eq_lem_23628 rfl
    have core_arithmetic_eq_lem_15176 := h_val_hyp_294 rfl
    have abs_sum_le_lem_246 : v ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, map_eq_zero] at core_arithmetic_eq_lem_15176
      exact hc core_arithmetic_eq_lem_15176
    obtain ⟨C, hC⟩ := abelian_heights_eq_lem_2890 (W.baseChange L') v (by rw [core_arithmetic_eq_lem_15176, h_step_hyp_53056]) abs_sum_le_lem_246
    refine ⟨_, C, he, zmodDef_48, ?_, hC⟩
    apply abelian_heights_lt_lem_10 three_ne_zero
    rw [← map_pow, show ((W.baseChange L').c₄ / v ^ 4) ^ 3 =
      algebraMap L L' (W.c₄ ^ 3 / W.c₆ ^ 2) by rw [h_eq_hyp_1426, map_div₀, map_pow, map_pow, ← core_arithmetic_eq_lem_15176]; ring,
      zmodDef_48]
    exact pow_lt_one₀ zero_le (val_lt_of_prime_spectrum_lem_20 W w hΔ hc h_le_hyp_9886 (by simpa using h_step_hyp_38906)) he.ne'
  · have hc : W.c₄ ≠ 0 := h4 rfl
    have core_arithmetic_eq_lem_15176 := h_val_hyp_28 rfl
    have abs_sum_le_lem_246 : v ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, map_eq_zero] at core_arithmetic_eq_lem_15176
      exact hc core_arithmetic_eq_lem_15176
    obtain ⟨C, hC⟩ := abelian_heights_eq_lem_550 (W.baseChange L') v (by rw [core_arithmetic_eq_lem_15176, h_eq_hyp_1426]) abs_sum_le_lem_246
    refine ⟨_, C, he, zmodDef_48, ?_, hC⟩
    apply abelian_heights_lt_lem_10 two_ne_zero
    rw [← map_pow, show ((W.baseChange L').c₆ / v ^ 6) ^ 2 =
      algebraMap L L' (W.c₆ ^ 2 / W.c₄ ^ 3) by rw [h_step_hyp_53056, map_div₀, map_pow, map_pow, ← core_arithmetic_eq_lem_15176]; ring,
      zmodDef_48]
    exact pow_lt_one₀ zero_le (val_lt_of_prime_spectrum_lem_14 W w hΔ hc h_le_hyp_9886 (by simpa using h_step_hyp_38906)) he.ne'

end WittSubspaceWeightNs6

open Classical in
theorem abelian_heights_eq_lem_1050 : IsAbelianHeightsEqPred874 := by
  intro h_step_hyp_44922 L _ _ W w j₀ p hΔ hp prop_fld_236 h4 core_arithmetic_eq_lem_23628 h_le_hyp_9886 _ h_step_hyp_38906
  obtain ⟨S, h_card_le_hyp_104, h_step_hyp_36290⟩ := card_eq_zero_of_prime_lem_2 h_step_hyp_44922 (L := L) j₀ p hp
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap L (AlgebraicClosure L) (if j₀ = 1728 then W.c₄ else W.c₆))
    (n := if j₀ = 1728 then 4 else 6) (by split_ifs <;> norm_num)
  let K := IntermediateField.adjoin L
    ((insert v (S.biUnion absDef_282) : Finset (AlgebraicClosure L)) : Set (AlgebraicClosure L))
  have : FiniteDimensional L K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField K := NumberField.of_module_finite L K
  have hdesc := val_lt_lem_66 (abelianHeightsDef_358 j₀ (0 : L)) K S p h_step_hyp_36290 fun P hP x hx =>
    IntermediateField.subset_adjoin L _
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨P, hP, hx⟩)))
  rw [abelian_heights_eq_lem_2752] at hdesc
  obtain ⟨s, hscard, h_mem_hyp_3290⟩ := hdesc
  have h_step_hyp_7498 : v ∈ K := IntermediateField.subset_adjoin L _ (by simp)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ n (c : L), v ^ n = algebraMap L (AlgebraicClosure L) c →
      (⟨v, h_step_hyp_7498⟩ : K) ^ n = algebraMap L K c := fun n c h => by
    apply Subtype.ext
    simpa using h
  obtain ⟨w', e, t₀, C, he, zmodDef_48, ht, hC⟩ := abelian_heights_exists_of_prime_spectrum_val_lem W w j₀ hΔ prop_fld_236 h4 core_arithmetic_eq_lem_23628 h_le_hyp_9886 h_step_hyp_38906 K
    ⟨v, h_step_hyp_7498⟩ (fun h => witt_subspace_prop_of_mvpoly_poly_lem_138 4 _ (by simpa [h] using core_arithmetic_eq_lem_15176))
    (fun h => witt_subspace_prop_of_mvpoly_poly_lem_138 6 _ (by simpa [h] using core_arithmetic_eq_lem_15176))
  exact ⟨K, inferInstance, inferInstance, inferInstance, w', e, t₀, C, s, he, zmodDef_48, ht, hC,
    hscard.trans h_card_le_hyp_104, by convert h_mem_hyp_3290⟩

end Corollaries
