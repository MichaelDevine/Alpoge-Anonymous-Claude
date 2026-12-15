import Proofs.WittSubspace.AbelianHeightsNs16ArtinGaloisNs46

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.AbelianHeightsNs16
open Polynomial NumberField Finset Module
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem fin_place_abs_le_lem {α : Type} (p : α → Prop) (n : ℕ) (h : ∀ Z : Finset α, (∀ z ∈ Z, p z) → Z.card ≤ n) :
    ∃ Z : Finset α, Z.card ≤ n ∧ ∀ z, p z → z ∈ Z := by
  have hf : {z | p z}.Finite := by
    by_contra hi
    obtain ⟨Z, IsConvexMeasureExistsPred82, hc⟩ := Set.Infinite.exists_subset_card_eq hi (n + 1)
    have := h Z fun z hz => IsConvexMeasureExistsPred82 hz
    omega
  exact ⟨hf.toFinset, h _ fun z hz => hf.mem_toFinset.1 hz, fun z hz => hf.mem_toFinset.2 hz⟩

private theorem combinatorics_graph_subset_lem {L : Type} [Field L] {G H : L[X][X]} (h : G ∣ H) (x : L) (h0 : convex_measure_eq_lem_120 H x ≠ 0) :
    ((convex_measure_eq_lem_120 H x).Splits → (convex_measure_eq_lem_120 G x).Splits) ∧ matrix_linear_nonempty_lem_12 G x ⊆ matrix_linear_nonempty_lem_12 H x := by
  have hd : convex_measure_eq_lem_120 G x ∣ convex_measure_eq_lem_120 H x := Polynomial.map_dvd _ h
  refine ⟨fun hs => hs.of_dvd h0 hd, fun y hy => ?_⟩
  unfold matrix_linear_nonempty_lem_12 at hy ⊢
  exact Multiset.mem_toFinset.2 (Multiset.mem_of_le (roots.le_of_dvd h0 hd) (Multiset.mem_toFinset.1 hy))

theorem e2 : CoeffNatDegStruct → CardStruct110 → ArtinGaloisNs674 → ArtinGaloisNs1898 → ArtinGaloisNs714 → PolynomialRingsNs136 → EuclideanPlaneR2 := by
  intro val_fld_4142 val_fld_3802 c2 matrix_linear_prop_lem_1382 matrix_linear_prop_lem_1058 witt_subspace_eq_lem_3180 K L _ _ _ _ S CoreArithmeticNs1748 O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD
  obtain ⟨⟨⟨h_eq_hyp_1070, prod_prop_lem, -⟩, -⟩, ⟨c₁, d₁, n₁⟩, ⟨c₂, d₂, n₂⟩, ⟨-, -, X₁, hX₁, r₁⟩, ⟨-, -, X₂, hX₂, r₂⟩, -, -, coeff_ne_zero_of_val_lem⟩ := hD
  have matrix_linear_eq_lem_2540 := fun G : L[X][X] => val_fld_4142 L S.P.m S.P.m 0 0 G 0
  have submodule_abs_mem_lem_20 : ∀ (G : L[X][X]) (x y : L), ev (swap G) (y, x) = ev G (x, y) := fun G x y => (matrix_linear_eq_lem_2540 G).2.2.2.2.2.2.1 (x, y)
  have c₁' := (matrix_linear_eq_lem_2540 O₁).2.2.2.2.2.2.2.2.2.1 _ c₁
  have c₂' := (matrix_linear_eq_lem_2540 O₂).2.2.2.2.2.2.2.2.2.1 _ c₂
  have h_step_hyp_58878 : natDegDef_22 (swap O₂) = polyNatDegDef O₂ := (matrix_linear_eq_lem_2540 O₂).2.2.2.2.2.2.2.2.1
  have hm := S.P.prop_fld_212
  have hN : 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 ≤ S.P.N := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    refine le_trans ?_ S.P.hN
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    have : 8 * S.P.m ^ 2 * S.P.s₁ ^ 2 = 4 * (2 * S.P.m ^ 2 * S.P.s₁ ^ 2) := by ring
    omega
  obtain ⟨h_step_hyp_62092, g₁₁, h_step_hyp_10430⟩ := witt_subspace_eq_lem_3180 K L S τ₁ O₁ c₁ (hN.trans_lt n₁)
  obtain ⟨G₂₁, g₂₁, h_step_hyp_11262⟩ := witt_subspace_eq_lem_3180 K L S τ₂ O₁ c₁ (hN.trans_lt n₁)
  obtain ⟨G₁₂, g₁₂, h_step_hyp_31908⟩ := witt_subspace_eq_lem_3180 K L S τ₁ O₂ c₂ (hN.trans_lt n₂)
  obtain ⟨h_step_hyp_22044, g₂₂, h_step_hyp_40844⟩ := witt_subspace_eq_lem_3180 K L S τ₂ O₂ c₂ (hN.trans_lt n₂)
  obtain ⟨B₁, b₁, f₁⟩ := matrix_linear_prop_lem_1058 L S.P.m O₁ c₁
  obtain ⟨B₂, b₂, f₂⟩ := matrix_linear_prop_lem_1058 L S.P.m (swap O₂) c₂'
  obtain ⟨T₁, t₁, z₁⟩ := (matrix_linear_prop_lem_1382 L S.P.m CoreArithmeticNs1748 h_eq_hyp_1070 prod_prop_lem).2
  obtain ⟨T₂, t₂, z₂⟩ := (matrix_linear_prop_lem_1382 L S.P.m (swap CoreArithmeticNs1748) (by simpa using h_eq_hyp_1070) ((matrix_linear_eq_lem_2540 CoreArithmeticNs1748).2.2.2.1.1 prod_prop_lem)).2
  obtain ⟨I, hI, ideal_iff_lem_78⟩ := fin_place_abs_le_lem (fun z : L × L => ¬ Associated O₁ O₂ ∧ ev O₁ z = 0 ∧ ev O₂ z = 0)
    (S.P.m ^ 2 * (S.P.m + S.P.m)) fun Z IsConvexMeasureExistsPred82 => by
      rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
      · simp
      · exact c2 L S.P.m _ _ O₁ O₂ Z c₁ ⟨c₂.2.2.1, c₂.2.2.2.2⟩
          (fun h => (IsConvexMeasureExistsPred82 z hz).1 (c₁.1.associated_of_dvd c₂.1 h)) fun z hz => (IsConvexMeasureExistsPred82 z hz).2
  set Z := X₁ ∪ X₂ ∪ h_step_hyp_62092 ∪ G₂₁ ∪ G₁₂ ∪ h_step_hyp_22044 ∪ I with IsConvexMeasureExistsPred82
  set matrixDef_280 := Z.image Prod.snd ∪ B₂ ∪ T₂ with val_fld_1154
  have abelian_heights_eq_lem_2914 : S.P.m ≤ S.P.m ^ 3 := Nat.le_self_pow three_ne_zero _
  have h_card_le_hyp_406 : matrixDef_280.card ≤ S.P.coreArithmeticDef_1150 := by
    have u := fun a b : Finset (L × L) => card_union_le a b
    have a₁ := u X₁ X₂
    have a₂ := u (X₁ ∪ X₂) h_step_hyp_62092
    have a₃ := u (X₁ ∪ X₂ ∪ h_step_hyp_62092) G₂₁
    have a₄ := u (X₁ ∪ X₂ ∪ h_step_hyp_62092 ∪ G₂₁) G₁₂
    have a₅ := u (X₁ ∪ X₂ ∪ h_step_hyp_62092 ∪ G₂₁ ∪ G₁₂) h_step_hyp_22044
    have a₆ : Z.card ≤ _ := u (X₁ ∪ X₂ ∪ h_step_hyp_62092 ∪ G₂₁ ∪ G₁₂ ∪ h_step_hyp_22044) I
    have a₇ : (Z.image Prod.snd).card ≤ Z.card := card_image_le
    have a₈ := card_union_le (Z.image Prod.snd) B₂
    have a₉ : matrixDef_280.card ≤ _ := card_union_le (Z.image Prod.snd ∪ B₂) T₂
    have e₁ : S.P.coreArithmeticDef_1150 = 2 * (8 * S.P.m ^ 4 * S.P.M * S.P.E) + 4 * (2 * S.P.m ^ 2 * S.P.s₁ ^ 2) + 8 * S.P.m ^ 3 := by
      unfold ConvexMeasureNs1122.coreArithmeticDef_1150; ring
    have e₂ : S.P.m ^ 2 * (S.P.m + S.P.m) = 2 * S.P.m ^ 3 := by ring
    omega
  refine ⟨matrixDef_280.biUnion (matrix_linear_nonempty_lem_12 (swap O₁)) ∪ B₁ ∪ T₁, ?_, fun x hx n hd => ?_⟩
  · have a₁ := card_biUnion_le_card_mul matrixDef_280 (matrix_linear_nonempty_lem_12 (swap O₁)) S.P.m fun y _ => (val_fld_3802 L _ _ y c₁').2.1.trans c₁'.2.2.2.2
    have a₂ := card_union_le (matrixDef_280.biUnion (matrix_linear_nonempty_lem_12 (swap O₁))) B₁
    have a₃ := card_union_le (matrixDef_280.biUnion (matrix_linear_nonempty_lem_12 (swap O₁)) ∪ B₁) T₁
    have a₄ : matrixDef_280.card * S.P.m ≤ S.P.coreArithmeticDef_1150 * S.P.m := Nat.mul_le_mul_right _ h_card_le_hyp_406
    have a₅ : 8 * S.P.m ^ 3 ≤ S.P.coreArithmeticDef_1150 := Nat.le_add_left _ _
    have a₆ : S.P.coreArithmeticDef_1150 ≤ S.P.coreArithmeticDef_1150 * S.P.m := Nat.le_mul_of_pos_right _ (by omega)
    have e : 3 * S.P.m * S.P.coreArithmeticDef_1150 = 3 * (S.P.coreArithmeticDef_1150 * S.P.m) := by ring
    omega
  simp only [mem_union, not_or, mem_biUnion, not_exists, not_and] at hx
  obtain ⟨⟨hx₁, hx₂⟩, hx₃⟩ := hx
  obtain ⟨sp, -, dp, -⟩ := (witt_subspace_iff_lem_22 CoreArithmeticNs1748 (n + 1) x).1 hd
  obtain ⟨q₁, q₂⟩ := combinatorics_graph_subset_lem d₁ x (z₁ x hx₃)
  have h_le_hyp_1852 : ∀ y ∈ matrix_linear_nonempty_lem_12 O₁ x, ev O₁ (x, y) = 0 := fun y hy => ((val_fld_3802 L _ _ x c₁).2.2 y).1 hy
  have h_eq_hyp_4378 : ∀ y, ∀ x' ∈ matrix_linear_nonempty_lem_12 (swap O₂) y, ev O₂ (x', y) = 0 := fun y x' h => by
    rw [← submodule_abs_mem_lem_20]; exact ((val_fld_3802 L _ _ y c₂').2.2 x').1 h
  have off : ∀ y ∈ matrix_linear_nonempty_lem_12 O₁ x, (∀ x', (x', y) ∉ Z) ∧ y ∉ B₂ ∧ y ∉ T₂ := by
    intro y hy
    have : y ∉ matrixDef_280 := fun h => hx₁ y h (((val_fld_3802 L _ _ y c₁').2.2 x).2 (by rw [submodule_abs_mem_lem_20]; exact h_le_hyp_1852 y hy))
    simp only [val_fld_1154, mem_union, not_or] at this
    exact ⟨fun x' h => this.1.1 (mem_image.2 ⟨_, h, rfl⟩), this.1.2, this.2⟩
  have core_arithmetic_prop_lem_1306 : ∀ y ∈ matrix_linear_nonempty_lem_12 O₁ x, (matrix_linear_nonempty_lem_12 (swap O₂) y).card = polyNatDegDef O₂ ∧ ∀ x' ∈ matrix_linear_nonempty_lem_12 (swap O₂) y, IsMatrixLinearPropPred40 CoreArithmeticNs1748 n x' := by
    intro y hy
    obtain ⟨-, h_exists_hyp_290, -, h_diff_on_diff_hyp_42⟩ := (witt_subspace_iff_lem_22 CoreArithmeticNs1748 n y).1 (dp y (q₂ hy))
    obtain ⟨q₃, h_step_hyp_62198⟩ := combinatorics_graph_subset_lem (_root_.map_dvd swap d₂) y (z₂ y (off y hy).2.2)
    exact ⟨h_step_hyp_58878 ▸ f₂ y (off y hy).2.1 (q₃ h_exists_hyp_290), fun x' h => h_diff_on_diff_hyp_42 x' (h_step_hyp_62198 h)⟩
  have h_eq_hyp_2816 := f₁ x hx₂ (q₁ sp)
  refine ⟨⟨h_eq_hyp_2816, fun y hy => (core_arithmetic_prop_lem_1306 y hy).1⟩, ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy⟩ := card_pos.1 (show 0 < (matrix_linear_nonempty_lem_12 O₁ x).card by have := c₁.2.2.2.1; omega)
    by_cases h1 : polyNatDegDef O₂ = 1
    · obtain ⟨x', hx'⟩ := card_pos.1 (show 0 < (matrix_linear_nonempty_lem_12 (swap O₂) y).card by rw [(core_arithmetic_prop_lem_1306 y hy).1]; omega)
      refine ⟨x', ⟨y, hy, hx'⟩, ?_⟩
      rintro rfl
      exact (off y hy).1 x' (mem_union_right _ (ideal_iff_lem_78 _ ⟨fun h => coeff_ne_zero_of_val_lem ⟨h1, h⟩, h_le_hyp_1852 y hy, h_eq_hyp_4378 y x' hx'⟩))
    · obtain ⟨x', hx', h⟩ := exists_mem_ne (show 1 < (matrix_linear_nonempty_lem_12 (swap O₂) y).card by
        have := c₂.2.1; rw [(core_arithmetic_prop_lem_1306 y hy).1]; omega) x
      exact ⟨x', ⟨y, hy, hx'⟩, h⟩
  · have o := (off y hy).1
    simp only [IsConvexMeasureExistsPred82, mem_union, not_or] at o
    refine ⟨⟨r₁ _ (h_le_hyp_1852 y hy) (o x).1.1.1.1.1.1, fun a b =>
      ⟨h_step_hyp_10430 _ (h_le_hyp_1852 y hy) (o x).1.1.1.1.2 a b, h_step_hyp_11262 _ (h_le_hyp_1852 y hy) (o x).1.1.1.2 a b⟩⟩, fun x' hx' =>
      ⟨⟨r₂ _ (h_eq_hyp_4378 y x' hx') (o x').1.1.1.1.1.2, fun a b =>
        ⟨h_step_hyp_31908 _ (h_eq_hyp_4378 y x' hx') (o x').1.1.2 a b, h_step_hyp_40844 _ (h_eq_hyp_4378 y x' hx') (o x').1.2 a b⟩⟩, (core_arithmetic_prop_lem_1306 y hy).2 x' hx'⟩⟩

end MatrixLinearNs184.AbelianHeightsNs16
