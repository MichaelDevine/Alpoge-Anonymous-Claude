import Proofs.AbelianHeights.AbelianHeightsNs16AbelianHeightsNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.AbelianHeightsNs16
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem core_arithmetic_prop_lem_28 (m0 : MatrixLinearNs14) (abelian_heights_eq_lem_2914 : LinearRecurrenceNs110) (val_fld_1812 : MatrixLinearNs2616) (val_fld_4138 : IsFinrankExistsPred158) (val_fld_3294 : CardStruct136) (f1 : PolynomialRingsNs1186) {de : ℕ} (hde : 2 ≤ de)
    {K : Type} [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) {σ σ' : K →+* AlgebraicNumbers} (hσ : σ ≠ σ') {a b c e : AlgebraicNumbers}
    (coeff_ne_zero_of_val_lem : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0)) {X' : Finset K}
    (rel : ∀ x ∈ X', a * σ x * σ' x + b * σ x + c * σ' x + e = 0) {T₀ : Finset (Option K)} (hc : 2 * de < T₀.card)
    (h₀ : ∀ x ∈ T₀, x ∈ X'.image some ∧ IsAbsExistsPred156 f x ∈ X'.image some) :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (f' : AbelianHeightsNs180 K' de) (T' : Finset (Option K')),
      2 * finrank ℚ K' ≤ finrank ℚ K ∧ T'.card = T₀.card ∧
      ∀ η : ℝ, 0 ≤ η → (∀ x ∈ T₀, logHeightDef_4 f x ≤ η * size f) → ∀ x ∈ T', logHeightDef_4 f' x ≤ η * size f' := by
  obtain ⟨C₃, -, abelian_heights_eq_lem_2914⟩ := abelian_heights_eq_lem_2914 de hde
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have ne : ∀ (g : AbelianHeightsNs180 K de) v, v ≠ 0 → g.arithmeticAction v ≠ 0 := fun g => (m0 K de g).2.2.2.2.2.2.2.1
  obtain ⟨u, hu⟩ := f1 K AlgebraicNumbers σ σ' a b c e X' (by
    have := (card_le_card fun x (hx : x ∈ T₀) => (h₀ x hx).1).trans card_image_le
    omega) coeff_ne_zero_of_val_lem rel
  obtain ⟨g, -, g₂, g₃⟩ := val_fld_1812 de hde K f u
  let K' := σ.eqLocusField σ'
  have lift : ∀ y ∈ X'.image some, ∃ y' : Option K', y'.map K'.subtype = ArtinGaloisNs1088.matrix_linear_eq_lem_120 u y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    cases h : ArtinGaloisNs1088.matrix_linear_eq_lem_120 u (some x) with
    | none => exact ⟨none, rfl⟩
    | some t => exact ⟨some ⟨t, hu x hx t h⟩, rfl⟩
  choose! l hl using lift
  have h_card_eq_hyp_54 : (T₀.image l).card = T₀.card := card_image_of_injOn fun x hx y hy h =>
    ArtinGaloisNs1088.inj_eq_lem_198 u (by rw [← hl x (h₀ x hx).1, ← hl y (h₀ y hy).1, h])
  have comm : ∀ x, IsAbsExistsPred156 g (ArtinGaloisNs1088.matrix_linear_eq_lem_120 u x) = ArtinGaloisNs1088.matrix_linear_eq_lem_120 u (IsAbsExistsPred156 f x) := fun x => by
    obtain ⟨c, hc, h⟩ := ArtinGaloisNs1088.artin_galois_ne_zero_lem_280 (ArtinGaloisNs1088.abelian_heights_ne_zero_of_matrix_lem u (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 x))
    rw [IsAbsExistsPred156, IsAbsExistsPred156, ArtinGaloisNs1088.abelian_heights_eq_lem_858 u (ne f _ (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 x)), ArtinGaloisNs1088.matrix_linear_eq_lem_120, h, (m0 K de g).2.2.2.2.2.2.2.2,
      ArtinGaloisNs1088.abelian_heights_exists_lem_40 (pow_ne_zero _ hc), (g₃ _).1]
  obtain ⟨f', hf'⟩ := val_fld_3294 K' K K'.subtype de g (T₀.image l) (by omega) fun x' hx' => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    exact ⟨l (IsAbsExistsPred156 f x), by rw [hl x (h₀ x hx).1, hl _ (h₀ x hx).2, comm]⟩
  obtain ⟨-, k₂, k₃⟩ := val_fld_4138 de hde K' K K'.subtype f' g hf'
  refine ⟨K', inferInstance, inferInstance, f', T₀.image l, ?_, h_card_eq_hyp_54, fun η hη h x' hx' => ?_⟩
  · have a₁ := finrank_mul_finrank ℚ K' K
    have a₂ : finrank K' K ≠ 1 := fun h => hσ (RingHom.ext fun x => by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).1 h x
      have : x = c := by rw [← hc, Subfield.smul_def, smul_eq_mul, mul_one]
      rw [this]; exact c.2)
    have a₃ : finrank K' K ≠ 0 := fun h => by rw [h] at a₁; omega
    rw [← a₁, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    have a₁ := (k₃ _ (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 (l x))).1
    have a₂ : (fun j => K'.subtype (mvpolyPolyMatrixDef_112 (l x) j)) = mvpolyPolyMatrixDef_112 ((l x).map K'.subtype) := by
      cases l x <;> funext j <;> fin_cases j <;> simp [mvpolyPolyMatrixDef_112]
    rw [a₂, hl x (h₀ x hx).1, ArtinGaloisNs1088.matrix_linear_eq_lem_120, (abelian_heights_eq_lem_2914 K g _ (ArtinGaloisNs1088.abelian_heights_ne_zero_of_matrix_lem u (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 x))).2.2.2.2.2,
      (g₃ _).2 (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 x)] at a₁
    have a₃ : core_arithmetic_eq_lem_15176 f (mvpolyPolyMatrixDef_112 x) ≤ η * size f := h x hx
    rw [g₂] at k₂
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < finrank ℚ K)
    rw [abelian_heights_eq_lem_1628, ← a₁]
    nlinarith [mul_le_mul_of_nonneg_left a₃ (Nat.cast_nonneg (finrank ℚ K') : (0 : ℝ) ≤ _),
      mul_le_mul_of_nonneg_left k₂ hη]

private theorem abelian_heights_le_of_abs_lem {w s h C : ℝ} (abelianHeightsDef_260 : 1 ≤ w) (hs : 0 ≤ s) (hC : 1 ≤ C) (a : h ≤ w * (s / w ^ 1000)) :
    w ^ 413 * w ^ 9 * h ≤ 2 * C * s := by
  have polynomial_rings_lt_lem_158 : 0 < w := by linarith
  have a' : s / w ^ 1000 ≤ s / w ^ 423 := div_le_div_of_nonneg_left hs (pow_pos polynomial_rings_lt_lem_158 _) (pow_le_pow_right₀ abelianHeightsDef_260 (by norm_num))
  have a'' := (le_div_iff₀' (pow_pos polynomial_rings_lt_lem_158 _)).1 a'
  rw [← pow_add]
  refine (mul_le_mul_of_nonneg_left a (pow_pos polynomial_rings_lt_lem_158 _).le).trans ?_
  rw [← mul_assoc, ← pow_succ]
  exact a''.trans (le_mul_of_one_le_left hs (by linarith))

private theorem core_arithmetic_le_lem_6802 {W : ℕ} (h : 1024 ≤ W) : W ^ 413 ≤ W ^ 670 ∧ 1 ≤ W ^ 670 ∧ W ^ 670 * W * 6 ≤ W ^ 672 ∧
    W ≤ W ^ 672 ∧ W ^ 672 * 3 ≤ W ^ 673 :=
  ⟨Nat.pow_le_pow_right (by omega) (by norm_num), Nat.one_le_pow _ _ (by omega),
    by rw [pow_succ W 671, pow_succ W 670]; exact Nat.mul_le_mul_left _ (by omega), Nat.le_self_pow (by norm_num) _,
    by rw [pow_succ W 672]; exact Nat.mul_le_mul_left _ (by omega)⟩

private theorem count_2 (val_fld_5118 : CardStruct70) {de E A W B : ℕ} {K : Type} [Field K] (f : AbelianHeightsNs180 K de) (convexMeasureDef_456 : AbelianHeightsNs180 K E)
    (hde : 1 ≤ de) (hE : 1 ≤ E) (matrixLinearDef_622 : de ≤ W) (IsPolynomialRingsLePred180 : E ≤ A) (AB : A * W * 6 ≤ B) (T : Finset (Option K)) {X' : Finset K}
    (hX' : X' ⊆ ((T ∪ T.image (IsAbsExistsPred156 f)).filter fun y => IsAbsExistsPred156 convexMeasureDef_456 y ≠ none).eraseNone)
    (mvpoly_poly_coeff_le_lem_128 : ((T ∪ T.image (IsAbsExistsPred156 f)).filter fun y => IsAbsExistsPred156 convexMeasureDef_456 y ≠ none).eraseNone.card ≤ X'.card + A) :
    T.card ≤ (T.filter fun x => x ∈ X'.image some ∧ IsAbsExistsPred156 f x ∈ X'.image some).card + B := by
  set T₁ := T ∪ T.image (IsAbsExistsPred156 f) with hT₁
  set AbelianHeightsNs314 := T₁ \ X'.image some with h_step_hyp_16512
  have artinGaloisDef_92 : AbelianHeightsNs314.card ≤ 3 * A := by
    have a₁ : X'.image some ⊆ T₁ := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 (mem_eraseNone.1 (hX' hx))).1
    have a₂ := card_sdiff_add_card_eq_card a₁
    rw [card_image_of_injective _ (Option.some_injective K), ← h_step_hyp_16512] at a₂
    have a₃ := card_filter_add_card_filter_not (s := T₁) fun y => IsAbsExistsPred156 convexMeasureDef_456 y ≠ none
    have a₄ := val_fld_5118 K _ convexMeasureDef_456 none (T₁.filter fun y => ¬ IsAbsExistsPred156 convexMeasureDef_456 y ≠ none) hE fun y hy => not_not.1 (mem_filter.1 hy).2
    have a₅ := pred_card_le_card_erase (s := T₁.filter fun y => IsAbsExistsPred156 convexMeasureDef_456 y ≠ none) (a := none)
    rw [← card_eraseNone_eq_card_erase] at a₅
    omega
  have a₁ : T ⊆ (T.filter fun x => x ∈ X'.image some ∧ IsAbsExistsPred156 f x ∈ X'.image some) ∪
      (AbelianHeightsNs314 ∪ AbelianHeightsNs314.biUnion fun y => T.filter fun x => IsAbsExistsPred156 f x = y) := fun x hx => by
    by_cases h₁ : x ∈ X'.image some
    · by_cases h₂ : IsAbsExistsPred156 f x ∈ X'.image some
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h₁, h₂⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨_, mem_sdiff.2
          ⟨mem_union_right _ (mem_image_of_mem _ hx), h₂⟩, mem_filter.2 ⟨hx, rfl⟩⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨mem_union_left _ hx, h₁⟩))
  refine (card_le_card a₁).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans ?_) _))
  have a₂ := (card_biUnion_le_card_mul AbelianHeightsNs314 _ W fun y _ => (val_fld_5118 K de f y (T.filter fun x => IsAbsExistsPred156 f x = y) hde
    fun x hx => (mem_filter.1 hx).2).trans matrixLinearDef_622).trans (Nat.mul_le_mul_right _ artinGaloisDef_92)
  have a₃ : A ≤ A * W := Nat.le_mul_of_pos_right _ (by omega)
  rw [mul_assoc] at a₂
  omega

private theorem matrix_linear_prop_of_mvpoly_poly_lem_14 {t t₀ de W B B' : ℕ} (h₁ : t ≤ t₀ + B) (h₂ : t₀ ≤ 2 * de) (h₃ : de ≤ W) (h₄ : W ≤ B)
    (h₅ : B * 3 ≤ B') : t ≤ B' := by omega

theorem core_arithmetic_eq_lem_23218 : SchemesCurvesNs38 → MatrixLinearNs14 → LinearRecurrenceNs110 → MatrixLinearNs2616 → MatrixLinearNs228 → IsFinrankExistsPred158 → CardStruct136 → CardStruct70 → PolynomialRingsNs1186 → MatrixLinearNs1124 → IsFinrankCardExistsPred22 → IsFinrankCardExistsPred2 := by
  intro key m0 abelian_heights_eq_lem_2914 val_fld_1812 val_fld_5106 val_fld_4138 val_fld_3294 val_fld_5118 f1 f2 abelian_heights_eq_lem_1660 de C hde hC sup K _ _ f T i W σ σ' hW h₀ log_height_finrank_log_le_lem_8
  have desc := @core_arithmetic_prop_lem_28 m0 abelian_heights_eq_lem_2914 val_fld_1812 val_fld_4138 val_fld_3294 f1 de hde K _ _ f σ σ'
  obtain ⟨C₃, -, abelian_heights_eq_lem_2914⟩ := abelian_heights_eq_lem_2914 de hde
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have hs := (abelian_heights_eq_lem_1660 de hde K f ∅).1
  have i0 : i ≠ 0 := fun h => by rw [h, pow_zero] at hW; omega
  have matrixLinearDef_622 : de ≤ W := by rw [hW]; exact Nat.le_self_pow i0 de
  have CoreArithmeticNs1616 : 1024 ≤ W := by omega
  have CoreArithmeticNs3740 : finrank ℚ K ≤ W := by omega
  have h_le_hyp_3916 : 1 ≤ de := by omega
  have abelianHeightsDef_260 : (1 : ℝ) ≤ W := by exact_mod_cast (by omega : 1 ≤ W)
  have s0 : 0 ≤ size f := by linarith
  have s1 : size f ≤ 2 * C * size f := le_mul_of_one_le_left s0 (by linarith)
  have combinatoricsGraphDef_120 : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith)
  have s2 : C * matrix_linear_le_lem_4 f ≤ 2 * C * size f / finrank ℚ K * finrank ℚ K := by
    rw [combinatoricsGraphDef_120]; exact (mul_le_mul_of_nonneg_left log_height_finrank_log_le_lem_8 (by linarith)).trans (le_of_eq (by ring))
  have PolynomialRingsNs994 : 1 ≤ 2 * C * size f / finrank ℚ K := by rw [le_div_iff₀ (by linarith)]; linarith
  have ne : ∀ (g : AbelianHeightsNs180 K de) v, v ≠ 0 → g.arithmeticAction v ≠ 0 := fun g => (m0 K de g).2.2.2.2.2.2.2.1
  have tensorPower : ∀ n, ∃ j, de ^ j = W ^ n := fun n => ⟨i * n, by rw [pow_mul, ← hW]⟩
  intro matrix_linear_le_lem_2338 hσ mvpolyPolyDef_720
  obtain ⟨i₀, p₀⟩ := tensorPower 9
  obtain ⟨i₁, p₁⟩ := tensorPower 247
  obtain ⟨J, h_step_hyp_44194⟩ := tensorPower 413
  obtain ⟨P, coreArithmeticDef_430, coreArithmeticDef_482, e₀, e₁, coreArithmeticDef_222, tensor_liouville_eq_lem, coreArithmeticDef_782⟩ := f2 W CoreArithmeticNs1616
  obtain ⟨n₁, -, n₃, n₄, h_le_hyp_5288⟩ := core_arithmetic_le_lem_6802 CoreArithmeticNs1616
  obtain ⟨convexMeasureDef_456, matrix_eq_zero_lem_168⟩ := val_fld_5106 K de J f
  have small : ∀ y ∈ T ∪ T.image (IsAbsExistsPred156 f), logHeightDef_4 f y ≤ W * (size f / W ^ 1000) := by
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · exact (matrix_linear_le_lem_2338 y hy).trans (le_mul_of_one_le_left (div_nonneg s0 (pow_nonneg (Nat.cast_nonneg _) _)) abelianHeightsDef_260)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      rw [abelian_heights_eq_lem_1628, IsAbsExistsPred156, (abelian_heights_eq_lem_2914 K f _ (ne f _ (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 x))).2.2.2.2.2, (abelian_heights_eq_lem_2914 K f _ (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 x)).2.2.2.1]
      exact mul_le_mul (Nat.cast_le.2 matrixLinearDef_622) (matrix_linear_le_lem_2338 x hx) (abelian_heights_eq_lem_2914 K f _ (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 x)).2.1 (Nat.cast_nonneg _)
  have submoduleDef_50 : ∀ x ∈ ((T ∪ T.image (IsAbsExistsPred156 f)).filter fun y => IsAbsExistsPred156 convexMeasureDef_456 y ≠ none).eraseNone, f.arithmeticAction^[J] ![x, 1] 1 ≠ 0 ∧
      P.E * P.s₀ * core_arithmetic_eq_lem_15176 f ![x, 1] ≤ 2 * C * size f / finrank ℚ K * finrank ℚ K := fun x hx => by
    obtain ⟨h₁, h₂⟩ := mem_filter.1 (mem_eraseNone.1 hx)
    refine ⟨fun h => h₂ (by rw [IsAbsExistsPred156, matrix_eq_zero_lem_168, mvpolyPolyMatrixDef_112, IsAbelianHeightsExistsPred68, if_pos h]), ?_⟩
    rw [combinatoricsGraphDef_120, coreArithmeticDef_222, e₀, Nat.cast_pow, Nat.cast_pow]
    have a := small (some x) h₁
    rw [abelian_heights_eq_lem_1628, mvpolyPolyMatrixDef_112] at a
    exact abelian_heights_le_of_abs_lem abelianHeightsDef_260 s0 hC a
  obtain ⟨a, b, c, e, coeff_ne_zero_of_val_lem, X', hX', mvpoly_poly_coeff_le_lem_128, rel⟩ := key K σ σ' P _ _ _ (coreArithmeticDef_430.symm ▸ Nat.pow_le_pow_left CoreArithmeticNs3740 2) PolynomialRingsNs994
    (by rw [tensor_liouville_eq_lem, coreArithmeticDef_482, Nat.cast_pow]; exact mvpolyPolyDef_720)
    ((sup K f _ s2).2 P i₀ i₁ J _ (e₀.trans p₀.symm) (e₁.trans p₁.symm) (coreArithmeticDef_222.trans h_step_hyp_44194.symm) submoduleDef_50)
  have convexMeasureDef_830 := count_2 val_fld_5118 f convexMeasureDef_456 h_le_hyp_3916 (Nat.one_le_pow _ _ h_le_hyp_3916) matrixLinearDef_622 (h_step_hyp_44194.le.trans n₁) n₃ T hX'
    (mvpoly_poly_coeff_le_lem_128.trans (Nat.add_le_add_left coreArithmeticDef_782 _))
  by_cases hc : (T.filter fun x => x ∈ X'.image some ∧ IsAbsExistsPred156 f x ∈ X'.image some).card ≤ 2 * de
  · exact .inl (matrix_linear_prop_of_mvpoly_poly_lem_14 convexMeasureDef_830 hc matrixLinearDef_622 n₄ h_le_hyp_5288)
  obtain ⟨K', _, _, f', T', k₁, k₂, k₃⟩ := desc hσ coeff_ne_zero_of_val_lem rel (not_le.1 hc) fun x hx => (mem_filter.1 hx).2
  exact .inr ⟨K', inferInstance, inferInstance, f', T', k₁, by rw [k₂]; exact convexMeasureDef_830,
    fun η hη h => k₃ η hη fun x hx => h x (mem_filter.1 hx).1⟩

end MatrixLinearNs184.AbelianHeightsNs16
