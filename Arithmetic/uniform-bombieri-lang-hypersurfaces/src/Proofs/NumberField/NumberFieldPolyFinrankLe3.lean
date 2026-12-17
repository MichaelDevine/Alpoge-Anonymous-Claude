import Proofs.NumberField.NumberFieldPolyMatrixNeZero5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.AuxStruct23
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem aux_sym_188 (m0 : aux_sym_67) (aux_sym_9946 : aux_sym_7414) (aux_sym_3185 : aux_sym_9823) (aux_sym_6905 : numberFieldFinrankRingHomDef_44) (aux_sym_5558 : numberFieldRingHomFinsetDef_2) (f1 : aux_sym_5369) {de : ℕ} (hde : 2 ≤ de)
    {K : Type} [Field K] [NumberField K] (f : AuxNs2124 K de) {σ σ' : K →+* aux_sym_4014} (hσ : σ ≠ σ') {a b c e : aux_sym_4014}
    (aux_sym_8036 : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0)) {X' : Finset K}
    (rel : ∀ x ∈ X', a * σ x * σ' x + b * σ x + c * σ' x + e = 0) {T₀ : Finset (Option K)} (hc : 2 * de < T₀.card)
    (h₀ : ∀ x ∈ T₀, x ∈ X'.image some ∧ aux_sym_4418 f x ∈ X'.image some) :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (f' : AuxNs2124 K' de) (T' : Finset (Option K')),
      2 * finrank ℚ K' ≤ finrank ℚ K ∧ T'.card = T₀.card ∧
      ∀ η : ℝ, 0 ≤ η → (∀ x ∈ T₀, filterDef_7 f x ≤ η * size f) → ∀ x ∈ T', filterDef_7 f' x ≤ η * size f' := by
  obtain ⟨C₃, -, aux_sym_9946⟩ := aux_sym_9946 de hde
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have ne : ∀ (g : AuxNs2124 K de) v, v ≠ 0 → g.aux_sym_47 v ≠ 0 := fun g => (m0 K de g).2.2.2.2.2.2.2.1
  obtain ⟨u, hu⟩ := f1 K aux_sym_4014 σ σ' a b c e X' (by
    have := (card_le_card fun x (hx : x ∈ T₀) => (h₀ x hx).1).trans card_image_le
    omega) aux_sym_8036 rel
  obtain ⟨g, -, g₂, g₃⟩ := aux_sym_3185 de hde K f u
  let K' := σ.eqLocusField σ'
  have lift : ∀ y ∈ X'.image some, ∃ y' : Option K', y'.map K'.subtype = aux_sym_3628.aux_sym_192 u y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    cases h : aux_sym_3628.aux_sym_192 u (some x) with
    | none => exact ⟨none, rfl⟩
    | some t => exact ⟨some ⟨t, hu x hx t h⟩, rfl⟩
  choose! l hl using lift
  have h_step_35712 : (T₀.image l).card = T₀.card := card_image_of_injOn fun x hx y hy h =>
    aux_sym_3628.aux_injective_lem_151 u (by rw [← hl x (h₀ x hx).1, ← hl y (h₀ y hy).1, h])
  have comm : ∀ x, aux_sym_4418 g (aux_sym_3628.aux_sym_192 u x) = aux_sym_3628.aux_sym_192 u (aux_sym_4418 f x) := fun x => by
    obtain ⟨c, hc, h⟩ := aux_sym_3628.aux_lem_11091 (aux_sym_3628.aux_lem_16109 u (aux_sym_3628.aux_ne_zero_lem_1108 x))
    rw [aux_sym_4418, aux_sym_4418, aux_sym_3628.matrix_eq_lem_91 u (ne f _ (aux_sym_3628.aux_ne_zero_lem_1108 x)), aux_sym_3628.aux_sym_192, h, (m0 K de g).2.2.2.2.2.2.2.2,
      aux_sym_3628.aux_eq_lem_3555 (pow_ne_zero _ hc), (g₃ _).1]
  obtain ⟨f', hf'⟩ := aux_sym_5558 K' K K'.subtype de g (T₀.image l) (by omega) fun x' hx' => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    exact ⟨l (aux_sym_4418 f x), by rw [hl x (h₀ x hx).1, hl _ (h₀ x hx).2, comm]⟩
  obtain ⟨-, k₂, k₃⟩ := aux_sym_6905 de hde K' K K'.subtype f' g hf'
  refine ⟨K', inferInstance, inferInstance, f', T₀.image l, ?_, h_step_35712, fun η hη h x' hx' => ?_⟩
  · have a₁ := finrank_mul_finrank ℚ K' K
    have a₂ : finrank K' K ≠ 1 := fun h => hσ (RingHom.ext fun x => by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).1 h x
      have : x = c := by rw [← hc, Subfield.smul_def, smul_eq_mul, mul_one]
      rw [this]; exact c.2)
    have a₃ : finrank K' K ≠ 0 := fun h => by rw [h] at a₁; omega
    rw [← a₁, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    have a₁ := (k₃ _ (aux_sym_3628.aux_ne_zero_lem_1108 (l x))).1
    have a₂ : (fun j => K'.subtype (aux_sym_8458 (l x) j)) = aux_sym_8458 ((l x).map K'.subtype) := by
      cases l x <;> funext j <;> fin_cases j <;> simp [aux_sym_8458]
    rw [a₂, hl x (h₀ x hx).1, aux_sym_3628.aux_sym_192, (aux_sym_9946 K g _ (aux_sym_3628.aux_lem_16109 u (aux_sym_3628.aux_ne_zero_lem_1108 x))).2.2.2.2.2,
      (g₃ _).2 (aux_sym_3628.aux_ne_zero_lem_1108 x)] at a₁
    have a₃ : aux_sym_6589 f (aux_sym_8458 x) ≤ η * size f := h x hx
    rw [g₂] at k₂
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < finrank ℚ K)
    rw [eq_of_option_lem_40, ← a₁]
    nlinarith [mul_le_mul_of_nonneg_left a₃ (Nat.cast_nonneg (finrank ℚ K') : (0 : ℝ) ≤ _),
      mul_le_mul_of_nonneg_left k₂ hη]

private theorem aux_lem_358 {w s h C : ℝ} (aux_sym_3055 : 1 ≤ w) (hs : 0 ≤ s) (hC : 1 ≤ C) (a : h ≤ w * (s / w ^ 1000)) :
    w ^ 413 * w ^ 9 * h ≤ 2 * C * s := by
  have aux_sym_6643 : 0 < w := by linarith
  have a' : s / w ^ 1000 ≤ s / w ^ 423 := div_le_div_of_nonneg_left hs (pow_pos aux_sym_6643 _) (pow_le_pow_right₀ aux_sym_3055 (by norm_num))
  have a'' := (le_div_iff₀' (pow_pos aux_sym_6643 _)).1 a'
  rw [← pow_add]
  refine (mul_le_mul_of_nonneg_left a (pow_pos aux_sym_6643 _).le).trans ?_
  rw [← mul_assoc, ← pow_succ]
  exact a''.trans (le_mul_of_one_le_left hs (by linarith))

private theorem aux_sym_10951 {W : ℕ} (h : 1024 ≤ W) : W ^ 413 ≤ W ^ 670 ∧ 1 ≤ W ^ 670 ∧ W ^ 670 * W * 6 ≤ W ^ 672 ∧
    W ≤ W ^ 672 ∧ W ^ 672 * 3 ≤ W ^ 673 :=
  ⟨Nat.pow_le_pow_right (by omega) (by norm_num), Nat.one_le_pow _ _ (by omega),
    by rw [pow_succ W 671, pow_succ W 670]; exact Nat.mul_le_mul_left _ (by omega), Nat.le_self_pow (by norm_num) _,
    by rw [pow_succ W 672]; exact Nat.mul_le_mul_left _ (by omega)⟩

private theorem aux_decl_297 (aux_sym_8388 : finsetCardOptionDef) {de E A W B : ℕ} {K : Type} [Field K] (f : AuxNs2124 K de) (aux_sym_5761 : AuxNs2124 K E)
    (hde : 1 ≤ de) (hE : 1 ≤ E) (aux_sym_4404 : de ≤ W) (aux_sym_9478 : E ≤ A) (AB : A * W * 6 ≤ B) (T : Finset (Option K)) {X' : Finset K}
    (hX' : X' ⊆ ((T ∪ T.image (aux_sym_4418 f)).filter fun y => aux_sym_4418 aux_sym_5761 y ≠ none).eraseNone)
    (aux_sym_8599 : ((T ∪ T.image (aux_sym_4418 f)).filter fun y => aux_sym_4418 aux_sym_5761 y ≠ none).eraseNone.card ≤ X'.card + A) :
    T.card ≤ (T.filter fun x => x ∈ X'.image some ∧ aux_sym_4418 f x ∈ X'.image some).card + B := by
  set T₁ := T ∪ T.image (aux_sym_4418 f) with hT₁
  set aux_sym_5701 := T₁ \ X'.image some with h_step_14542
  have aux_sym_519 : aux_sym_5701.card ≤ 3 * A := by
    have a₁ : X'.image some ⊆ T₁ := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 (mem_eraseNone.1 (hX' hx))).1
    have a₂ := card_sdiff_add_card_eq_card a₁
    rw [card_image_of_injective _ (Option.some_injective K), ← h_step_14542] at a₂
    have a₃ := card_filter_add_card_filter_not (s := T₁) fun y => aux_sym_4418 aux_sym_5761 y ≠ none
    have a₄ := aux_sym_8388 K _ aux_sym_5761 none (T₁.filter fun y => ¬ aux_sym_4418 aux_sym_5761 y ≠ none) hE fun y hy => not_not.1 (mem_filter.1 hy).2
    have a₅ := pred_card_le_card_erase (s := T₁.filter fun y => aux_sym_4418 aux_sym_5761 y ≠ none) (a := none)
    rw [← card_eraseNone_eq_card_erase] at a₅
    omega
  have a₁ : T ⊆ (T.filter fun x => x ∈ X'.image some ∧ aux_sym_4418 f x ∈ X'.image some) ∪
      (aux_sym_5701 ∪ aux_sym_5701.biUnion fun y => T.filter fun x => aux_sym_4418 f x = y) := fun x hx => by
    by_cases h₁ : x ∈ X'.image some
    · by_cases h₂ : aux_sym_4418 f x ∈ X'.image some
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h₁, h₂⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨_, mem_sdiff.2
          ⟨mem_union_right _ (mem_image_of_mem _ hx), h₂⟩, mem_filter.2 ⟨hx, rfl⟩⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨mem_union_left _ hx, h₁⟩))
  refine (card_le_card a₁).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans ?_) _))
  have a₂ := (card_biUnion_le_card_mul aux_sym_5701 _ W fun y _ => (aux_sym_8388 K de f y (T.filter fun x => aux_sym_4418 f x = y) hde
    fun x hx => (mem_filter.1 hx).2).trans aux_sym_4404).trans (Nat.mul_le_mul_right _ aux_sym_519)
  have a₃ : A ≤ A * W := Nat.le_mul_of_pos_right _ (by omega)
  rw [mul_assoc] at a₂
  omega

private theorem aux_decl_348 {t t₀ de W B B' : ℕ} (h₁ : t ≤ t₀ + B) (h₂ : t₀ ≤ 2 * de) (h₃ : de ≤ W) (h₄ : W ≤ B)
    (h₅ : B * 3 ≤ B') : t ≤ B' := by omega

theorem aux_sym_9966 : AuxNs411 → aux_sym_67 → aux_sym_7414 → aux_sym_9823 → AuxNs693 → numberFieldFinrankRingHomDef_44 → numberFieldRingHomFinsetDef_2 → finsetCardOptionDef → aux_sym_5369 → aux_sym_4354 → numberFieldFinrankFinsetDef_32 → auxDef_2504 := by
  intro key m0 aux_sym_9946 aux_sym_3185 aux_sym_8362 aux_sym_6905 aux_sym_5558 aux_sym_8388 f1 f2 aux_sym_5754 de C hde hC sup K _ _ f T i W σ σ' hW h₀ aux_sym_2965
  have desc := @aux_sym_188 m0 aux_sym_9946 aux_sym_3185 aux_sym_6905 aux_sym_5558 f1 de hde K _ _ f σ σ'
  obtain ⟨C₃, -, aux_sym_9946⟩ := aux_sym_9946 de hde
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have hs := (aux_sym_5754 de hde K f ∅).1
  have i0 : i ≠ 0 := fun h => by rw [h, pow_zero] at hW; omega
  have aux_sym_4404 : de ≤ W := by rw [hW]; exact Nat.le_self_pow i0 de
  have aux_sym_4170 : 1024 ≤ W := by omega
  have aux_sym_10278 : finrank ℚ K ≤ W := by omega
  have h_step_14337 : 1 ≤ de := by omega
  have aux_sym_3055 : (1 : ℝ) ≤ W := by exact_mod_cast (by omega : 1 ≤ W)
  have s0 : 0 ≤ size f := by linarith
  have s1 : size f ≤ 2 * C * size f := le_mul_of_one_le_left s0 (by linarith)
  have aux_sym_1384 : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith)
  have s2 : C * aux_decl_53 f ≤ 2 * C * size f / finrank ℚ K * finrank ℚ K := by
    rw [aux_sym_1384]; exact (mul_le_mul_of_nonneg_left aux_sym_2965 (by linarith)).trans (le_of_eq (by ring))
  have aux_sym_4540 : 1 ≤ 2 * C * size f / finrank ℚ K := by rw [le_div_iff₀ (by linarith)]; linarith
  have ne : ∀ (g : AuxNs2124 K de) v, v ≠ 0 → g.aux_sym_47 v ≠ 0 := fun g => (m0 K de g).2.2.2.2.2.2.2.1
  have aux_sym_9569 : ∀ n, ∃ j, de ^ j = W ^ n := fun n => ⟨i * n, by rw [pow_mul, ← hW]⟩
  intro aux_sym_10448 hσ aux_sym_5344
  obtain ⟨i₀, p₀⟩ := aux_sym_9569 9
  obtain ⟨i₁, p₁⟩ := aux_sym_9569 247
  obtain ⟨J, h_step_39042⟩ := aux_sym_9569 413
  obtain ⟨P, aux_sym_1682, aux_sym_1855, e₀, e₁, aux_sym_801, aux_sym_2, aux_sym_2971⟩ := f2 W aux_sym_4170
  obtain ⟨n₁, -, n₃, n₄, h_step_18959⟩ := aux_sym_10951 aux_sym_4170
  obtain ⟨aux_sym_5761, aux_sym_5952⟩ := aux_sym_8362 K de J f
  have small : ∀ y ∈ T ∪ T.image (aux_sym_4418 f), filterDef_7 f y ≤ W * (size f / W ^ 1000) := by
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · exact (aux_sym_10448 y hy).trans (le_mul_of_one_le_left (div_nonneg s0 (pow_nonneg (Nat.cast_nonneg _) _)) aux_sym_3055)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      rw [eq_of_option_lem_40, aux_sym_4418, (aux_sym_9946 K f _ (ne f _ (aux_sym_3628.aux_ne_zero_lem_1108 x))).2.2.2.2.2, (aux_sym_9946 K f _ (aux_sym_3628.aux_ne_zero_lem_1108 x)).2.2.2.1]
      exact mul_le_mul (Nat.cast_le.2 aux_sym_4404) (aux_sym_10448 x hx) (aux_sym_9946 K f _ (aux_sym_3628.aux_ne_zero_lem_1108 x)).2.1 (Nat.cast_nonneg _)
  have aux_sym_1480 : ∀ x ∈ ((T ∪ T.image (aux_sym_4418 f)).filter fun y => aux_sym_4418 aux_sym_5761 y ≠ none).eraseNone, f.aux_sym_47^[J] ![x, 1] 1 ≠ 0 ∧
      P.E * P.s₀ * aux_sym_6589 f ![x, 1] ≤ 2 * C * size f / finrank ℚ K * finrank ℚ K := fun x hx => by
    obtain ⟨h₁, h₂⟩ := mem_filter.1 (mem_eraseNone.1 hx)
    refine ⟨fun h => h₂ (by rw [aux_sym_4418, aux_sym_5952, aux_sym_8458, auxDef_3596, if_pos h]), ?_⟩
    rw [aux_sym_1384, aux_sym_801, e₀, Nat.cast_pow, Nat.cast_pow]
    have a := small (some x) h₁
    rw [eq_of_option_lem_40, aux_sym_8458] at a
    exact aux_lem_358 aux_sym_3055 s0 hC a
  obtain ⟨a, b, c, e, aux_sym_8036, X', hX', aux_sym_8599, rel⟩ := key K σ σ' P _ _ _ (aux_sym_1682.symm ▸ Nat.pow_le_pow_left aux_sym_10278 2) aux_sym_4540
    (by rw [aux_sym_2, aux_sym_1855, Nat.cast_pow]; exact aux_sym_5344)
    ((sup K f _ s2).2 P i₀ i₁ J _ (e₀.trans p₀.symm) (e₁.trans p₁.symm) (aux_sym_801.trans h_step_39042.symm) aux_sym_1480)
  have aux_sym_10075 := aux_decl_297 aux_sym_8388 f aux_sym_5761 h_step_14337 (Nat.one_le_pow _ _ h_step_14337) aux_sym_4404 (h_step_39042.le.trans n₁) n₃ T hX'
    (aux_sym_8599.trans (Nat.add_le_add_left aux_sym_2971 _))
  by_cases hc : (T.filter fun x => x ∈ X'.image some ∧ aux_sym_4418 f x ∈ X'.image some).card ≤ 2 * de
  · exact .inl (aux_decl_348 aux_sym_10075 hc aux_sym_4404 n₄ h_step_18959)
  obtain ⟨K', _, _, f', T', k₁, k₂, k₃⟩ := desc hσ aux_sym_8036 rel (not_le.1 hc) fun x hx => (mem_filter.1 hx).2
  exact .inr ⟨K', inferInstance, inferInstance, f', T', k₁, by rw [k₂]; exact aux_sym_10075,
    fun η hη h => k₃ η hη fun x hx => h x (mem_filter.1 hx).1⟩

end AuxNs604.AuxStruct23
