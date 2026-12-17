import Proofs.NumberField.NumberFieldPlacePoly3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.AuxStruct23
open Polynomial NumberField Finset Module
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem finset_lem_2 {α : Type} (p : α → Prop) (n : ℕ) (h : ∀ Z : Finset α, (∀ z ∈ Z, p z) → Z.card ≤ n) :
    ∃ Z : Finset α, Z.card ≤ n ∧ ∀ z, p z → z ∈ Z := by
  have hf : {z | p z}.Finite := by
    by_contra hi
    obtain ⟨Z, aux_sym_5944, hc⟩ := Set.Infinite.exists_subset_card_eq hi (n + 1)
    have := h Z fun z hz => aux_sym_5944 hz
    omega
  exact ⟨hf.toFinset, h _ fun z hz => hf.mem_toFinset.1 hz, fun z hz => hf.mem_toFinset.2 hz⟩

private theorem subset_of_poly_lem {L : Type} [Field L] {G H : L[X][X]} (h : G ∣ H) (x : L) (h0 : aux_sym_347 H x ≠ 0) :
    ((aux_sym_347 H x).Splits → (aux_sym_347 G x).Splits) ∧ aux_sym_8060 G x ⊆ aux_sym_8060 H x := by
  have hd : aux_sym_347 G x ∣ aux_sym_347 H x := Polynomial.map_dvd _ h
  refine ⟨fun hs => hs.of_dvd h0 hd, fun y hy => ?_⟩
  unfold aux_sym_8060 at hy ⊢
  exact Multiset.mem_toFinset.2 (Multiset.mem_of_le (roots.le_of_dvd h0 hd) (Multiset.mem_toFinset.1 hy))

theorem e2 : polyFinrankSubmoduleDef → polyCardDef_3 → aux_sym_2246 → aux_sym_6541 → aux_sym_2359 → aux_sym_448 → AuxNs119 := by
  intro aux_sym_6912 aux_sym_6340 c2 aux_sym_6317 aux_sym_4986 aux_sym_9858 K L _ _ _ _ S aux_sym_4578 O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD
  obtain ⟨⟨⟨h_step_6216, aux_sym_903, -⟩, -⟩, ⟨c₁, d₁, n₁⟩, ⟨c₂, d₂, n₂⟩, ⟨-, -, X₁, hX₁, r₁⟩, ⟨-, -, X₂, hX₂, r₂⟩, -, -, aux_sym_8036⟩ := hD
  have aux_sym_2220 := fun G : L[X][X] => aux_sym_6912 L S.P.m S.P.m 0 0 G 0
  have aux_sym_5617 : ∀ (G : L[X][X]) (x y : L), ev (swap G) (y, x) = ev G (x, y) := fun G x y => (aux_sym_2220 G).2.2.2.2.2.2.1 (x, y)
  have c₁' := (aux_sym_2220 O₁).2.2.2.2.2.2.2.2.2.1 _ c₁
  have c₂' := (aux_sym_2220 O₂).2.2.2.2.2.2.2.2.2.1 _ c₂
  have h_step_52118 : polyDef_208 (swap O₂) = aux_decl_550 O₂ := (aux_sym_2220 O₂).2.2.2.2.2.2.2.2.1
  have hm := S.P.aux_sym_1236
  have hN : 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 ≤ S.P.N := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    refine le_trans ?_ S.P.hN
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    have : 8 * S.P.m ^ 2 * S.P.s₁ ^ 2 = 4 * (2 * S.P.m ^ 2 * S.P.s₁ ^ 2) := by ring
    omega
  obtain ⟨h_step_54969, g₁₁, h_step_9176⟩ := aux_sym_9858 K L S τ₁ O₁ c₁ (hN.trans_lt n₁)
  obtain ⟨G₂₁, g₂₁, h_step_9900⟩ := aux_sym_9858 K L S τ₂ O₁ c₁ (hN.trans_lt n₁)
  obtain ⟨G₁₂, g₁₂, h_step_28136⟩ := aux_sym_9858 K L S τ₁ O₂ c₂ (hN.trans_lt n₂)
  obtain ⟨h_step_19490, g₂₂, h_step_36075⟩ := aux_sym_9858 K L S τ₂ O₂ c₂ (hN.trans_lt n₂)
  obtain ⟨B₁, b₁, f₁⟩ := aux_sym_4986 L S.P.m O₁ c₁
  obtain ⟨B₂, b₂, f₂⟩ := aux_sym_4986 L S.P.m (swap O₂) c₂'
  obtain ⟨T₁, t₁, z₁⟩ := (aux_sym_6317 L S.P.m aux_sym_4578 h_step_6216 aux_sym_903).2
  obtain ⟨T₂, t₂, z₂⟩ := (aux_sym_6317 L S.P.m (swap aux_sym_4578) (by simpa using h_step_6216) ((aux_sym_2220 aux_sym_4578).2.2.2.1.1 aux_sym_903)).2
  obtain ⟨I, hI, aux_sym_6346⟩ := finset_lem_2 (fun z : L × L => ¬ Associated O₁ O₂ ∧ ev O₁ z = 0 ∧ ev O₂ z = 0)
    (S.P.m ^ 2 * (S.P.m + S.P.m)) fun Z aux_sym_5944 => by
      rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
      · simp
      · exact c2 L S.P.m _ _ O₁ O₂ Z c₁ ⟨c₂.2.2.1, c₂.2.2.2.2⟩
          (fun h => (aux_sym_5944 z hz).1 (c₁.1.associated_of_dvd c₂.1 h)) fun z hz => (aux_sym_5944 z hz).2
  set Z := X₁ ∪ X₂ ∪ h_step_54969 ∪ G₂₁ ∪ G₁₂ ∪ h_step_19490 ∪ I with aux_sym_5944
  set aux_sym_2822 := Z.image Prod.snd ∪ B₂ ∪ T₂ with aux_sym_2192
  have aux_sym_9946 : S.P.m ≤ S.P.m ^ 3 := Nat.le_self_pow three_ne_zero _
  have h_step_53546 : aux_sym_2822.card ≤ S.P.aux_sym_4386 := by
    have u := fun a b : Finset (L × L) => card_union_le a b
    have a₁ := u X₁ X₂
    have a₂ := u (X₁ ∪ X₂) h_step_54969
    have a₃ := u (X₁ ∪ X₂ ∪ h_step_54969) G₂₁
    have a₄ := u (X₁ ∪ X₂ ∪ h_step_54969 ∪ G₂₁) G₁₂
    have a₅ := u (X₁ ∪ X₂ ∪ h_step_54969 ∪ G₂₁ ∪ G₁₂) h_step_19490
    have a₆ : Z.card ≤ _ := u (X₁ ∪ X₂ ∪ h_step_54969 ∪ G₂₁ ∪ G₁₂ ∪ h_step_19490) I
    have a₇ : (Z.image Prod.snd).card ≤ Z.card := card_image_le
    have a₈ := card_union_le (Z.image Prod.snd) B₂
    have a₉ : aux_sym_2822.card ≤ _ := card_union_le (Z.image Prod.snd ∪ B₂) T₂
    have e₁ : S.P.aux_sym_4386 = 2 * (8 * S.P.m ^ 4 * S.P.M * S.P.E) + 4 * (2 * S.P.m ^ 2 * S.P.s₁ ^ 2) + 8 * S.P.m ^ 3 := by
      unfold aux_sym_5591.aux_sym_4386; ring
    have e₂ : S.P.m ^ 2 * (S.P.m + S.P.m) = 2 * S.P.m ^ 3 := by ring
    omega
  refine ⟨aux_sym_2822.biUnion (aux_sym_8060 (swap O₁)) ∪ B₁ ∪ T₁, ?_, fun x hx n hd => ?_⟩
  · have a₁ := card_biUnion_le_card_mul aux_sym_2822 (aux_sym_8060 (swap O₁)) S.P.m fun y _ => (aux_sym_6340 L _ _ y c₁').2.1.trans c₁'.2.2.2.2
    have a₂ := card_union_le (aux_sym_2822.biUnion (aux_sym_8060 (swap O₁))) B₁
    have a₃ := card_union_le (aux_sym_2822.biUnion (aux_sym_8060 (swap O₁)) ∪ B₁) T₁
    have a₄ : aux_sym_2822.card * S.P.m ≤ S.P.aux_sym_4386 * S.P.m := Nat.mul_le_mul_right _ h_step_53546
    have a₅ : 8 * S.P.m ^ 3 ≤ S.P.aux_sym_4386 := Nat.le_add_left _ _
    have a₆ : S.P.aux_sym_4386 ≤ S.P.aux_sym_4386 * S.P.m := Nat.le_mul_of_pos_right _ (by omega)
    have e : 3 * S.P.m * S.P.aux_sym_4386 = 3 * (S.P.aux_sym_4386 * S.P.m) := by ring
    omega
  simp only [mem_union, not_or, mem_biUnion, not_exists, not_and] at hx
  obtain ⟨⟨hx₁, hx₂⟩, hx₃⟩ := hx
  obtain ⟨sp, -, dp, -⟩ := (iff_of_poly_lem_7 aux_sym_4578 (n + 1) x).1 hd
  obtain ⟨q₁, q₂⟩ := subset_of_poly_lem d₁ x (z₁ x hx₃)
  have h_step_6862 : ∀ y ∈ aux_sym_8060 O₁ x, ev O₁ (x, y) = 0 := fun y hy => ((aux_sym_6340 L _ _ x c₁).2.2 y).1 hy
  have h_step_24966 : ∀ y, ∀ x' ∈ aux_sym_8060 (swap O₂) y, ev O₂ (x', y) = 0 := fun y x' h => by
    rw [← aux_sym_5617]; exact ((aux_sym_6340 L _ _ y c₂').2.2 x').1 h
  have off : ∀ y ∈ aux_sym_8060 O₁ x, (∀ x', (x', y) ∉ Z) ∧ y ∉ B₂ ∧ y ∉ T₂ := by
    intro y hy
    have : y ∉ aux_sym_2822 := fun h => hx₁ y h (((aux_sym_6340 L _ _ y c₁').2.2 x).2 (by rw [aux_sym_5617]; exact h_step_6862 y hy))
    simp only [aux_sym_2192, mem_union, not_or] at this
    exact ⟨fun x' h => this.1.1 (mem_image.2 ⟨_, h, rfl⟩), this.1.2, this.2⟩
  have aux_sym_3818 : ∀ y ∈ aux_sym_8060 O₁ x, (aux_sym_8060 (swap O₂) y).card = aux_decl_550 O₂ ∧ ∀ x' ∈ aux_sym_8060 (swap O₂) y, aux_decl_607 aux_sym_4578 n x' := by
    intro y hy
    obtain ⟨-, h_step_34343, -, h_step_44716⟩ := (iff_of_poly_lem_7 aux_sym_4578 n y).1 (dp y (q₂ hy))
    obtain ⟨q₃, h_step_55068⟩ := subset_of_poly_lem (_root_.map_dvd swap d₂) y (z₂ y (off y hy).2.2)
    exact ⟨h_step_52118 ▸ f₂ y (off y hy).2.1 (q₃ h_step_34343), fun x' h => h_step_44716 x' (h_step_55068 h)⟩
  have h_step_16208 := f₁ x hx₂ (q₁ sp)
  refine ⟨⟨h_step_16208, fun y hy => (aux_sym_3818 y hy).1⟩, ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy⟩ := card_pos.1 (show 0 < (aux_sym_8060 O₁ x).card by have := c₁.2.2.2.1; omega)
    by_cases h1 : aux_decl_550 O₂ = 1
    · obtain ⟨x', hx'⟩ := card_pos.1 (show 0 < (aux_sym_8060 (swap O₂) y).card by rw [(aux_sym_3818 y hy).1]; omega)
      refine ⟨x', ⟨y, hy, hx'⟩, ?_⟩
      rintro rfl
      exact (off y hy).1 x' (mem_union_right _ (aux_sym_6346 _ ⟨fun h => aux_sym_8036 ⟨h1, h⟩, h_step_6862 y hy, h_step_24966 y x' hx'⟩))
    · obtain ⟨x', hx', h⟩ := exists_mem_ne (show 1 < (aux_sym_8060 (swap O₂) y).card by
        have := c₂.2.1; rw [(aux_sym_3818 y hy).1]; omega) x
      exact ⟨x', ⟨y, hy, hx'⟩, h⟩
  · have o := (off y hy).1
    simp only [aux_sym_5944, mem_union, not_or] at o
    refine ⟨⟨r₁ _ (h_step_6862 y hy) (o x).1.1.1.1.1.1, fun a b =>
      ⟨h_step_9176 _ (h_step_6862 y hy) (o x).1.1.1.1.2 a b, h_step_9900 _ (h_step_6862 y hy) (o x).1.1.1.2 a b⟩⟩, fun x' hx' =>
      ⟨⟨r₂ _ (h_step_24966 y x' hx') (o x').1.1.1.1.1.2, fun a b =>
        ⟨h_step_28136 _ (h_step_24966 y x' hx') (o x').1.1.2 a b, h_step_36075 _ (h_step_24966 y x' hx') (o x').1.2 a b⟩⟩, (aux_sym_3818 y hy).2 x' hx'⟩⟩

end AuxNs604.AuxStruct23
