import Proofs.WittSubspace.AbelianHeightsNs16ArtinGaloisNs46

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.AbelianHeightsNs16
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem card_ne_zero_lem_2 {L : Type} [Field L] {P : ConvexMeasureNs1122} {U : ℝ} [NumberField L] (A : SchemesCurvesNs40 L P U) (c : L) :
    ∃ T : Finset L, T.card ≤ P.E ∧ ∀ x, A.B₁.eval x ≠ 0 → A.B₀.eval x / A.B₁.eval x = c → x ∈ T := by
  refine ⟨(A.B₀ - C c * A.B₁).roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    ((natDegree_sub_le _ _).trans (max_le A.convexMeasureDef_172 ((natDegree_C_mul_le _ _).trans A.logDef_28)))), fun x hx h => ?_⟩
  rw [Multiset.mem_toFinset, mem_roots (A.prop_fld_266 c), IsRoot, eval_sub, eval_mul, eval_C, ← h, div_mul_cancel₀ _ hx, sub_self]

private theorem abelian_heights_le_of_abs_lem {a b m M G U E E' h h' : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) (hb : 1 ≤ b) (hM : 2 ≤ M) (hU : 0 ≤ U)
    (hG : 2 * m + 1 ≤ G) (h₁ : |E - h| ≤ U) (h₂ : |E' - h'| ≤ U) (h₃ : b * (M - 1) * h' ≤ a * M * h + G * U) :
    E' ≤ a / b * (M / (M - 1)) * E + 2 * G * U := by
  have MatrixLinearNs328 : 1 ≤ M - 1 := by linarith
  have d1 : 1 ≤ b * (M - 1) := by nlinarith
  have MatrixLinearNs1222 : 0 ≤ G * U := mul_nonneg (by linarith) hU
  have r : a / b * (M / (M - 1)) = a * M / (b * (M - 1)) := by field_simp
  have abelianHeightsDef_526 : 0 ≤ a * M / (b * (M - 1)) := by positivity
  have r2 : a * M / (b * (M - 1)) ≤ 2 * m := by
    rw [div_le_iff₀ (by linarith)]
    have : M ≤ 2 * (b * (M - 1)) := by nlinarith
    nlinarith
  have k : h' ≤ a * M / (b * (M - 1)) * h + G * U := by
    have : h' ≤ (a * M * h + G * U) / (b * (M - 1)) := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [add_div, ← div_mul_eq_mul_div] at this
    linarith [div_le_self MatrixLinearNs1222 d1]
  rw [r]
  have e₁ := (abs_le.1 h₁).1
  have e₂ := (abs_le.1 h₂).2
  nlinarith [mul_le_mul_of_nonneg_left (show h ≤ E + U by linarith) abelianHeightsDef_526, mul_le_mul_of_nonneg_right r2 hU,
    mul_le_mul_of_nonneg_right hG hU]

theorem abelian_heights_eq_lem_14 : CoeffNatDegStruct → CardStruct110 → ArtinGaloisNs674 → PolynomialRingsNs2338 → PolynomialRingsNs2174 → ArtinGaloisNs1898 → CoreArithmeticNs3744 := by
  intro val_fld_4142 val_fld_3802 c2 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 matrix_linear_prop_lem_1382 K L _ _ _ _ S CoreArithmeticNs1748 towerBound ⟨h_eq_hyp_1070, prod_prop_lem, core_arithmetic_eq_lem_15176⟩ ⟨c, _, hN⟩
  have matrix_linear_eq_lem_2540 := fun G : L[X][X] => val_fld_4142 L S.P.m S.P.m 0 0 G 0
  have submodule_abs_mem_lem_20 : ∀ (G : L[X][X]) (z : L × L), ev (swap G) z.swap = ev G z := fun G => (matrix_linear_eq_lem_2540 G).2.2.2.2.2.2.1
  have c' := (matrix_linear_eq_lem_2540 towerBound).2.2.2.2.2.2.2.2.2.1 _ c
  have hm := S.P.prop_fld_212
  have hM : 2 ≤ S.P.M := by have := S.P.hM; omega
  have hU : (0 : ℝ) ≤ S.U := le_trans (Nat.cast_nonneg _) S.hU
  have hs₀ : (1 : ℝ) ≤ S.P.s₀ := by
    exact_mod_cast Nat.pos_of_ne_zero fun h => by have := S.P.hm; simp [h] at this
  obtain ⟨F, hF, cover, hfac⟩ := (matrix_linear_prop_lem_1382 L S.P.m CoreArithmeticNs1748 h_eq_hyp_1070 prod_prop_lem).1
  have hN' : 2 * S.P.m * (S.P.E * (3 * S.P.m ^ 3 * S.P.M)) ≤ S.P.N := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    refine le_trans ?_ S.P.hN
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    have e₁ : 2 * S.P.m * (S.P.E * (3 * S.P.m ^ 3 * S.P.M)) = 6 * (S.P.m ^ 4 * S.P.M * S.P.E) := by ring
    have e₂ : 16 * S.P.m ^ 4 * S.P.M * S.P.E = 16 * (S.P.m ^ 4 * S.P.M * S.P.E) := by ring
    omega
  obtain ⟨O, hO, h_eq_hyp_6070⟩ : ∃ O ∈ F, S.P.E * (3 * S.P.m ^ 3 * S.P.M) <
      ((S.on towerBound).filter fun x => ev O (S.matrix_linear_le_lem_12 (S.t x)) = 0).card := by
    by_contra hn
    push Not at hn
    have a := card_biUnion_le_card_mul F _ _ hn
    have b : S.on towerBound ⊆ F.biUnion fun O => (S.on towerBound).filter fun x => ev O (S.matrix_linear_le_lem_12 (S.t x)) = 0 := fun x hx => by
      obtain ⟨O, hO, h⟩ := cover _ (core_arithmetic_eq_lem_15176 x (mem_filter.1 hx).1).2
      exact mem_biUnion.2 ⟨O, hO, mem_filter.2 ⟨hx, h⟩⟩
    have := (card_le_card b).trans (a.trans (Nat.mul_le_mul_right _ hF))
    omega
  set X₁ := (S.on towerBound).filter fun x => ev O (S.matrix_linear_le_lem_12 (S.t x)) = 0 with hX₁
  have mvpolyPolyProdDef_8 : ∀ x ∈ X₁, x ∈ S.X := fun x hx => (mem_filter.1 (mem_filter.1 hx).1).1
  choose fb hfb h_step_hyp_4414 using card_ne_zero_lem_2 S.A
  have inj : Function.Injective S.matrix_linear_le_lem_12 := fun a b h => S.s.injective (congrArg Prod.fst h)
  set Z := (X₁.image S.t).image S.matrix_linear_le_lem_12 with IsConvexMeasureExistsPred82
  have hZc : 3 * S.P.m ^ 3 * S.P.M < Z.card := by
    rw [IsConvexMeasureExistsPred82, card_image_of_injective _ inj]
    have := card_le_mul_card_image (f := S.t) X₁ S.P.E fun b _ => by
      rw [← card_image_of_injective _ S.s.injective]
      refine le_trans (card_le_card fun z hz => ?_) (hfb (S.s b))
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      have f := S.convex_measure_eq_zero_lem_160 x (mvpolyPolyProdDef_8 x (mem_filter.1 hx).1)
      exact h_step_hyp_4414 _ _ f.1 (by rw [← f.2.1, (mem_filter.1 hx).2])
    exact Nat.lt_of_mul_lt_mul_left (h_eq_hyp_6070.trans_le this)
  have ht : ∀ (A : SchemesCurvesNs40 L S.P S.U) (s : K →+* L), A.MatrixLinearNs364 s S.X S.t → ∀ x ∈ S.X, logHeight₁ (s (S.t x)) ≤ 2 * S.U := by
    intro A s f x hx
    obtain ⟨f₁, f₂, f₃⟩ := f x hx
    have a := (abs_le.1 (A.close (s (S.t x)))).1
    have b : A.hh (s (S.t x)) = S.P.E * A.hh (s x) := by rw [f₂, A.mul _ f₁]
    nlinarith [A.nonneg (s (S.t x))]
  have h_exists_hyp_214 : ∀ z ∈ Z, ∃ x ∈ X₁, z = S.matrix_linear_le_lem_12 (S.t x) := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact ⟨x, hx, rfl⟩
  have h_mem_hyp_336 : ∀ z ∈ Z, ev O z = 0 ∧ logHeight₁ z.1 ≤ 2 * S.U ∧ logHeight₁ z.2 ≤ 2 * S.U := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := h_exists_hyp_214 z hz
    exact ⟨(mem_filter.1 hx).2, ht _ _ S.convex_measure_eq_zero_lem_160 x (mvpolyPolyProdDef_8 x hx), ht _ _ S.fits' x (mvpolyPolyProdDef_8 x hx)⟩
  have abelian_heights_eq_lem_2914 : S.P.m ≤ S.P.m ^ 3 := Nat.le_self_pow three_ne_zero _
  have h_le_hyp_7724 : 3 * S.P.m ^ 3 ≤ 3 * S.P.m ^ 3 * S.P.M := Nat.le_mul_of_pos_right _ (by omega)
  have o : MatrixLinearNs232 S.P.m O := by
    refine (hfac O hO).2 Z (fun z hz => (h_mem_hyp_336 z hz).1) (fun z hz z' hz' h => ?_) (fun z hz z' hz' h => ?_) (by omega)
    · obtain ⟨x, -, rfl⟩ := h_exists_hyp_214 z hz
      obtain ⟨x', -, rfl⟩ := h_exists_hyp_214 z' hz'
      rw [S.s.injective h]
    · obtain ⟨x, -, rfl⟩ := h_exists_hyp_214 z hz
      obtain ⟨x', -, rfl⟩ := h_exists_hyp_214 z' hz'
      rw [S.s'.injective h]
  have o' := (matrix_linear_eq_lem_2540 O).2.2.2.2.2.2.2.2.2.1 _ o
  obtain ⟨H, hH, pull⟩ := polynomial_rings_prop_lem_1164 L S.P.m S.P.E O S.A.B₀ S.A.B₁ S.A'.B₀ S.A'.B₁ ⟨o.2.2.1, o.2.2.2.2⟩ S.A.convexMeasureDef_172 S.A.logDef_28
    S.A'.convexMeasureDef_172 S.A'.logDef_28
  have val_iff_lem_160 : towerBound ∣ H := by
    by_contra hn
    have := c2 L S.P.m _ _ towerBound H (X₁.image S.matrix_linear_le_lem_12) c hH hn fun z hz => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      have f := S.convex_measure_eq_zero_lem_160 x (mvpolyPolyProdDef_8 x hx)
      have f' := S.fits' x (mvpolyPolyProdDef_8 x hx)
      refine ⟨(mem_filter.1 (mem_filter.1 hx).1).2, (pull _ _ f.1 f'.1).2 ?_⟩
      rw [← f.2.1, ← f'.2.1]
      exact (mem_filter.1 hx).2
    rw [card_image_of_injective _ inj] at this
    have e : S.P.m ^ 2 * (S.P.m * S.P.E + S.P.m * S.P.E) = S.P.E * (2 * S.P.m ^ 3) := by ring
    have : S.P.E * (2 * S.P.m ^ 3) ≤ S.P.E * (3 * S.P.m ^ 3 * S.P.M) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨E₁, e₁, k₁⟩ := combinatoricsGraphDef_290 L S.P.m S.P.M S.U O Z o hM S.hU h_mem_hyp_336 hZc
  obtain ⟨E₂, e₂, k₂⟩ := combinatoricsGraphDef_290 L S.P.m S.P.M S.U (swap O) (Z.image Prod.swap) o' hM S.hU (fun z hz => by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
    exact ⟨(submodule_abs_mem_lem_20 O u).trans (h_mem_hyp_336 u hu).1, (h_mem_hyp_336 u hu).2.2, (h_mem_hyp_336 u hu).2.1⟩)
    (by rwa [card_image_of_injective _ Prod.swap_injective])
  rw [(matrix_linear_eq_lem_2540 O).2.2.2.2.2.2.2.1, (matrix_linear_eq_lem_2540 O).2.2.2.2.2.2.2.2.1] at k₂
  have a1 : (1 : ℝ) ≤ polyNatDegDef O := by exact_mod_cast o.2.1
  have am : (polyNatDegDef O : ℝ) ≤ S.P.m := by exact_mod_cast o.2.2.1
  have mvpoly_poly_eq_lem_1986 : (1 : ℝ) ≤ natDegDef_22 O := by exact_mod_cast o.2.2.2.1
  have mvpoly_poly_le_lem_86 : (natDegDef_22 O : ℝ) ≤ S.P.m := by exact_mod_cast o.2.2.2.2
  set IsFinrankSubmoduleExistsPred4 := (E₁.image Prod.fst ∪ E₂.image Prod.snd).biUnion fb ∪ S.A.B₁.roots.toFinset with hBX
  refine ⟨polyNatDegDef O / natDegDef_22 O, ?_, (div_le_self (by linarith) mvpoly_poly_eq_lem_1986).trans am,
    (IsFinrankSubmoduleExistsPred4.biUnion fun x => (matrix_linear_nonempty_lem_12 towerBound x).image fun y => (x, y)) ∪
      S.A'.B₁.roots.toFinset.biUnion fun y => (matrix_linear_nonempty_lem_12 (swap towerBound) y).image fun x => (x, y), ?_, fun z hz hE => ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ (by linarith)]; nlinarith
  · have r₁ := (Multiset.toFinset_card_le _).trans ((card_roots' S.A.B₁).trans S.A.logDef_28)
    have r₂ := (Multiset.toFinset_card_le _).trans ((card_roots' S.A'.B₁).trans S.A'.logDef_28)
    have r₃ : (E₁.image Prod.fst ∪ E₂.image Prod.snd).card ≤ 3 * S.P.m ^ 3 * S.P.M + 3 * S.P.m ^ 3 * S.P.M :=
      (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans e₁) (card_image_le.trans e₂))
    have r₄ : IsFinrankSubmoduleExistsPred4.card ≤ (3 * S.P.m ^ 3 * S.P.M + 3 * S.P.m ^ 3 * S.P.M) * S.P.E + S.P.E :=
      (card_union_le _ _).trans (Nat.add_le_add ((card_biUnion_le_card_mul _ _ _ fun a _ => hfb a).trans
        (Nat.mul_le_mul_right _ r₃)) r₁)
    refine (card_union_le _ _).trans ((Nat.add_le_add
      ((card_biUnion_le_card_mul _ _ S.P.m fun x _ => card_image_le.trans ((val_fld_3802 L _ _ x c).2.1.trans c.2.2.2.2)).trans
        (Nat.mul_le_mul_right _ r₄))
      ((card_biUnion_le_card_mul _ _ S.P.m fun y _ => card_image_le.trans ((val_fld_3802 L _ _ y c').2.1.trans c'.2.2.2.2)).trans
        (Nat.mul_le_mul_right _ r₂))).trans ?_)
    have : S.P.E * S.P.m ≤ S.P.E * S.P.m * (S.P.m ^ 3 * S.P.M) := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  · obtain ⟨x, y⟩ := z
    rw [mem_union, not_or] at hE
    have hx : x ∉ IsFinrankSubmoduleExistsPred4 := fun h => hE.1 (mem_biUnion.2 ⟨x, h, mem_image.2 ⟨y, ((val_fld_3802 L _ _ x c).2.2 y).2 hz, rfl⟩⟩)
    have hy : S.A'.B₁.eval y ≠ 0 := fun h => hE.2 (mem_biUnion.2 ⟨y, Multiset.mem_toFinset.2 ((mem_roots S.A'.val_fld_1588).2 h),
      mem_image.2 ⟨x, ((val_fld_3802 L _ _ y c').2.2 x).2 ((submodule_abs_mem_lem_20 towerBound (x, y)).trans hz), rfl⟩⟩)
    rw [hBX, mem_union, not_or] at hx
    have hx₁ : S.A.B₁.eval x ≠ 0 := fun h => hx.2 (Multiset.mem_toFinset.2 ((mem_roots S.A.val_fld_1588).2 h))
    have hx₂ : S.A.B₀.eval x / S.A.B₁.eval x ∉ E₁.image Prod.fst ∪ E₂.image Prod.snd := fun h =>
      hx.1 (mem_biUnion.2 ⟨_, h, h_step_hyp_4414 _ _ hx₁ rfl⟩)
    have on : ev O (S.A.B₀.eval x / S.A.B₁.eval x, S.A'.B₀.eval y / S.A'.B₁.eval y) = 0 := by
      refine (pull x y hx₁ hy).1 ?_
      obtain ⟨R, rfl⟩ := val_iff_lem_160
      unfold ev at hz ⊢
      rw [evalEval_mul, hz, zero_mul]
    have l₁ := k₁ _ on fun h => hx₂ (mem_union_left _ (mem_image.2 ⟨_, h, rfl⟩))
    have l₂ := k₂ _ ((submodule_abs_mem_lem_20 O _).trans on) fun h => hx₂ (mem_union_right _ (mem_image.2 ⟨_, h, rfl⟩))
    have q₁ := S.A.close (S.A.B₀.eval x / S.A.B₁.eval x)
    have q₂ := S.A'.close (S.A'.B₀.eval y / S.A'.B₁.eval y)
    rw [S.A.mul _ hx₁] at q₁
    rw [S.A'.mul _ hy] at q₂
    have hG : (2 : ℝ) * S.P.m + 1 ≤ S.P.PolynomialRingsNs2238 := by
      have a : S.P.m ≤ S.P.m ^ 4 := Nat.le_self_pow four_ne_zero _
      have b : 44 * S.P.m ^ 4 ≤ S.P.PolynomialRingsNs2238 := Nat.le_mul_of_pos_right _ (by positivity)
      exact_mod_cast (by omega : 2 * S.P.m + 1 ≤ S.P.PolynomialRingsNs2238)
    have h_le_hyp_10430 : (S.P.PolynomialRingsNs2238 : ℝ) = 44 * S.P.m ^ 4 * S.P.M ^ 2 := by unfold ConvexMeasureNs1122.PolynomialRingsNs2238; push_cast; ring
    have M2 : (2 : ℝ) ≤ S.P.M := by exact_mod_cast hM
    rw [← h_le_hyp_10430] at l₁ l₂
    refine ⟨abelian_heights_le_of_abs_lem (by linarith) am mvpoly_poly_eq_lem_1986 M2 hU hG q₁ q₂ l₁, ?_⟩
    rw [inv_div]
    exact abelian_heights_le_of_abs_lem (by linarith) mvpoly_poly_le_lem_86 a1 M2 hU hG q₂ q₁ l₂

end MatrixLinearNs184.AbelianHeightsNs16
