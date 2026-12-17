module
public import Proofs.NumberField.NumberFieldPlacePoly27
public import Proofs.NumberField.NumberFieldPlacePolyEqZero
public import Proofs.NumberField.NumberFieldPolyLogLe3
public import Proofs.NumberField.NumberFieldPlacePolyExists
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255

private lemma log_le_lem_509 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem finrank_log_ne_zero_of_number_field_lem (aux_sym_6661 : numberFieldRingHomDef_6) (h_step_34971 : numberFieldDef_128)
    (sum : numberFieldPlaceFinrankDef_14) {G : ℕ → ℕ} (fibre : auxDef_1089 G) {F : Type} [Field F] [NumberField F] {a b c : F}
    (hc : c ≠ 0) (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hN : ((2 * G (2 * 10 ^ 6) + 25 : ℕ) : ℕ∞) < (auxDef_13824 a b c).encard) :
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤
      ht c + 2400 + 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  obtain ⟨AuxStruct76, -, hH⟩ := aux_sym_6661
  set N₀ := 2 * G (2 * 10 ^ 6) + 20 with hN₀
  set S := {p ∈ auxDef_13824 a b c | p.1 ≠ 0 ∧ p.2 ≠ 0}
  have hS : (N₀ : ℕ∞) < S.encard := by
    by_contra hle
    replace hle := not_lt.mp hle
    have hsub : auxDef_13824 a b c ⊆ S ∪
        {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ (p.1 = 0 ∨ p.2 = 0)} := by
      intro p hp
      by_cases h : p.1 ≠ 0 ∧ p.2 ≠ 0
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp.1, by tauto⟩
    have : (auxDef_13824 a b c).encard ≤ ((2 * G (2 * 10 ^ 6) + 25 : ℕ) : ℕ∞) := by
      calc _ ≤ _ := Set.encard_le_encard hsub
        _ ≤ _ := Set.encard_union_le _ _
        _ ≤ (N₀ : ℕ∞) + 5 := add_le_add hle (aux_eq_zero_lem_83 a b)
        _ = _ := by rw [hN₀]; push_cast; ring
    exact absurd hN (not_lt.mpr this)
  have h_step_50788 : S.Nonempty := Set.encard_pos.mp (zero_le.trans_lt hS)
  have h_step_25907 : ∀ p ∈ S, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b := fun p hp => hp.1.1
  set W := (fun p : F × F => auxDef_8140 a b p.1) '' S
  have h_step_39649 : BddBelow W := ⟨0, by
    rintro _ ⟨p, hp, rfl⟩
    exact (hH F a b p.1 p.2 (h_step_25907 p hp) hdisc).1⟩
  obtain ⟨_, ⟨P₀, hP₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (h_step_50788.image _) (lt_add_one (sInf W))
  have hinf : ∀ p ∈ S, sInf W ≤ auxDef_8140 a b p.1 := fun p hp => csInf_le h_step_39649 ⟨p, hp, rfl⟩
  set u := P₀.1 / P₀.2
  have hu : u ≠ 0 := div_ne_zero hP₀.2.1 hP₀.2.2
  have h_step_6774 := (h_step_34971 F a b P₀.1 P₀.2 (h_step_25907 P₀ hP₀) hdisc).2
  have h_step_18584 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have hinj : Set.InjOn (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) S := by
    rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨mul_left_cancel₀ (pow_ne_zero _ hu) h.1, mul_left_cancel₀ (pow_ne_zero _ hu) h.2⟩
  have hT : ∀ p ∈ (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) '' S,
      p.2 ^ 2 = p.1 ^ 3 + u ^ 4 * a * p.1 + u ^ 6 * b ∧ ∀ w : FinitePlace F, w 6 = 1 → w c = 1 →
        w (u ^ 4 * a) ≤ 1 → w (u ^ 6 * b) ≤ 1 → w (4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2) = 1 →
          w p.1 ≤ 1 := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, fun w hw hw' ha hb hD => hp.1.2 w u hw hw' ha hb (by rw [← h_step_18584]; exact hD)⟩
    dsimp only
    linear_combination u ^ 6 * h_step_25907 p hp
  have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
  obtain ⟨_, ⟨p, hp, rfl⟩, h_step_49394⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 F
    (u ^ 4 * a) (u ^ 6 * b) c _ trivial hc (by rw [h_step_18584]; exact mul_ne_zero (pow_ne_zero _ hu) hdisc) hT
    (by rw [hinj.encard_image, hk]; exact hS)
  have hinv := (hH F a b p.1 p.2 (h_step_25907 p hp) hdisc).2.2.1 u hu
  rw [hinv, hk] at h_step_49394
  refine ⟨u, hu, ?_⟩
  set L := Real.log |(discr F : ℝ)|
  set E : ℝ := (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + L) with hE
  have h_step_4308 : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (by linarith [log_le_lem_509 F])
  rw [max_eq_right h_step_4308] at h_step_49394
  have h1 := hinf p hp
  have h_step_19554 : 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + L) = 400 * E := by rw [hE]; ring
  rw [h_step_19554]
  push_cast at h_step_49394
  linarith

private lemma aux_le_lem_11 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {x i : ℕ} (b j : ℕ) (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((aux_lem_6251 G hG).2.2.2.1 i j b b hij le_rfl)

private lemma aux_le_lem_6198 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (d : ℕ) :
    2400 + 400 * G (2 * 10 ^ 6 + d) ≤ G^[99] d := by
  obtain ⟨-, -, -, hmono, h_step_14142, h_step_256, -⟩ := aux_lem_6251 G hG
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] d := fun n hn => hn.trans (h_step_256 d)
  have hd : d ≤ G^[3] d := hmono 0 3 d d (by norm_num) le_rfl
  have h4 := (h_step_14142 3 d _ _ (hc (2 * 10 ^ 6) (by norm_num)) hd).1
  have h5 := (h_step_14142 4 d _ _ h4 h4).2.2.2.2.2
  have aux_sym_10106 := (h_step_14142 5 d _ _ (aux_le_lem_11 hG d 5 (hc 400 (by norm_num)) (by norm_num)) h5).2.1
  have h7 := (h_step_14142 6 d _ _ (aux_le_lem_11 hG d 6 (hc 2400 (by norm_num)) (by norm_num)) aux_sym_10106).1
  exact aux_le_lem_11 hG d 99 h7 (by norm_num)

private lemma aux_le_lem_9451 {G : ℕ → ℕ} (hG : aux_sym_8606 G) :
    max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) + (2400 + 400 * G (2 * 10 ^ 6 + 1) +
        2 * G (2 * 10 ^ 6 + 1) + 10))) + G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) +
          (2400 + 400 * G (2 * 10 ^ 6 + 1) + 2 * G (2 * 10 ^ 6 + 1) + 10))))) ≤ G^[99] 0 := by
  obtain ⟨-, -, -, -, h_step_14142, h_step_256, -⟩ := aux_lem_6251 G hG
  have up := fun {x i : ℕ} (j : ℕ) (hx : x ≤ G^[i] 0) (hij : i ≤ j) => aux_le_lem_11 hG 0 j hx hij
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] 0 := fun n hn => hn.trans (h_step_256 0)
  have aux_sym_8570 := (h_step_14142 3 0 _ _ (hc (2 * 10 ^ 6) (by norm_num)) (hc 0 (by norm_num))).2.2.2.2.2
  have aux_sym_3776 := (h_step_14142 3 0 _ _ (hc (2 * 10 ^ 6 + 1) (by norm_num)) (hc 0 (by norm_num))).2.2.2.2.2
  have aux_sym_3389 := (h_step_14142 5 0 _ _ (up 5 (hc 2400 (by norm_num)) (by norm_num))
    (h_step_14142 4 0 _ _ (up 4 (hc 400 (by norm_num)) (by norm_num)) aux_sym_3776).2.1).1
  have aux_sym_9368 := (h_step_14142 4 0 _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) aux_sym_3776).2.1
  have aux_sym_8407 := (h_step_14142 7 0 _ _ (h_step_14142 6 0 _ _ aux_sym_3389 (up 6 aux_sym_9368 (by norm_num))).1 (up 7 (hc 10 (by norm_num)) (by norm_num))).1
  have s1 := (h_step_14142 7 0 _ _ (up 7 (hc 1 (by norm_num)) (by norm_num)) (up 7 aux_sym_3389 (by norm_num))).1
  have s2 := (h_step_14142 8 0 _ _ s1 aux_sym_8407).1
  have hH := (h_step_14142 9 0 _ _ (up 9 (hc 100 (by norm_num)) (by norm_num)) s2).2.1
  have g1 := (h_step_14142 10 0 _ _ (up 10 (hc 1 (by norm_num)) (by norm_num)) hH).1
  have aux_sym_8122 := (h_step_14142 11 0 _ _ g1 g1).2.2.2.2.2
  have gg := (h_step_14142 12 0 _ _ aux_sym_8122 aux_sym_8122).1
  have aux_sym_5555 := (h_step_14142 4 0 _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) aux_sym_8570).2.1
  have h_step_11109 := (h_step_14142 5 0 _ _ aux_sym_5555 (up 5 (hc 20 (by norm_num)) (by norm_num))).1
  have h_step_14111 := (h_step_14142 5 0 _ _ aux_sym_5555 (up 5 (hc 25 (by norm_num)) (by norm_num))).1
  have tot := (h_step_14142 13 0 _ _ (up 13 h_step_11109 (by norm_num)) gg).1
  exact max_le (up 99 h_step_14111 (by norm_num)) (up 99 tot (by norm_num))

private lemma le_of_sum_lem_28 (aux_sym_6661 : numberFieldRingHomDef_6) (h_step_34971 : numberFieldDef_128)
    (sum : numberFieldPlaceFinrankDef_14) {G : ℕ → ℕ} (facts : intermediateFieldNumberFieldFinrankDef_5 G) (fibre : auxDef_1089 G) {a b : ℚ}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (auxDef_13824 a b 1).encard ≤ (max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) + (2400 + 400 * G (2 * 10 ^ 6 + 1) +
        2 * G (2 * 10 ^ 6 + 1) + 10))) + G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) +
          (2400 + 400 * G (2 * 10 ^ 6 + 1) + 2 * G (2 * 10 ^ 6 + 1) + 10))))) : ℕ) := by
  set X := G (2 * 10 ^ 6 + 1)
  set B₀ := 2400 + 400 * X
  set B₁ := B₀ + 2 * X + 10
  set aux_sym_5258 := 100 * (1 + B₀ + B₁)
  by_cases h_step_41736 : (auxDef_13824 a b 1).encard ≤ (2 * G (2 * 10 ^ 6) + 25 : ℕ)
  · exact h_step_41736.trans (by exact_mod_cast le_max_left _ _)
  have hd : finrank ℚ ℚ = 1 := finrank_self ℚ
  have hL : Real.log |(discr ℚ : ℝ)| = 0 := by rw [discr_rat]; simp
  have h1 : ht (1 : ℚ) = 0 := by simp [ht, logHeight₁_one]
  obtain ⟨u, hu, hab⟩ := finrank_log_ne_zero_of_number_field_lem aux_sym_6661 h_step_34971 sum fibre one_ne_zero hΔ (not_le.1 h_step_41736)
  rw [hd, hL, h1] at hab
  have hab' : ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ (B₀ : ℝ) := by
    have e : ((B₀ : ℕ) : ℝ) = 2400 + 400 * (G (2 * 10 ^ 6 + 1) : ℝ) := by simp only [B₀, X]; norm_cast
    rw [e]; linarith
  obtain ⟨AuxStruct76, -, hh⟩ := aux_sym_6661
  have h_step_40691 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have h_step_49070 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 ≠ 0 := by
    rw [h_step_40691]; exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have aux_sym_4717 : ∀ p ∈ auxDef_13824 a b 1, (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) +
      u ^ 6 * b ∧ auxDef_8140 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * p.1) = auxDef_8140 a b p.1 := by
    intro p hp
    have h_step_25907 : (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) + u ^ 6 * b := by
      linear_combination u ^ 6 * hp.1
    exact ⟨h_step_25907, (hh ℚ a b p.1 p.2 hp.1 hΔ).2.2.1 u hu⟩
  have hsplit : auxDef_13824 a b 1 ⊆ {p ∈ auxDef_13824 a b 1 | (B₁ : ℝ) < auxDef_8140 a b p.1} ∪
      {p ∈ auxDef_13824 a b 1 | auxDef_8140 a b p.1 ≤ B₁} := fun p hp =>
    (lt_or_ge (B₁ : ℝ) (auxDef_8140 a b p.1)).elim (fun h => Or.inl ⟨hp, h⟩) fun h => Or.inr ⟨hp, h⟩
  have hhi : {p ∈ auxDef_13824 a b 1 | (B₁ : ℝ) < auxDef_8140 a b p.1}.encard ≤
      (2 * G (2 * 10 ^ 6) + 20 : ℕ) := by
    by_contra hlt
    have hinj : Set.InjOn (fun p : ℚ × ℚ => (u ^ 2 * p.1, u ^ 3 * p.2))
        {p ∈ auxDef_13824 a b 1 | (B₁ : ℝ) < auxDef_8140 a b p.1} := by
      rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [mul_left_cancel₀ (pow_ne_zero 2 hu) h.1, mul_left_cancel₀ (pow_ne_zero 3 hu) h.2]
    have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
    obtain ⟨p, hpT, hp⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 ℚ
      (u ^ 4 * a) (u ^ 6 * b) 1 ((fun p : ℚ × ℚ => (u ^ 2 * p.1, u ^ 3 * p.2)) ''
        {p ∈ auxDef_13824 a b 1 | (B₁ : ℝ) < auxDef_8140 a b p.1}) trivial one_ne_zero h_step_49070 (by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨(aux_sym_4717 q hq.1).1, fun w aux_sym_10106 hc' ha hb hw => hq.1.2 w u aux_sym_10106 hc' ha hb ?_⟩
        rwa [← h_step_40691])
      (by rw [hinj.encard_image, hk]; exact not_le.1 hlt)
    obtain ⟨q, hq, rfl⟩ := hpT
    rw [hk, hd, hL, h1] at hp
    dsimp only at hp
    rw [(aux_sym_4717 q hq.1).2] at hp
    have h_step_54353 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    rw [max_eq_right (by positivity)] at hp
    have := hq.2
    simp only [B₁, B₀, X] at this hab'
    push_cast at this hab' hp
    linarith
  have hlo : {p ∈ auxDef_13824 a b 1 | auxDef_8140 a b p.1 ≤ B₁}.encard ≤ G (1 + aux_sym_5258) + G (1 + aux_sym_5258) := by
    have hN := (facts ℚ).2 aux_sym_5258
    rw [hd] at hN
    refine (aux_le_lem_8912 _ (fun x => x ^ 3 + a * x + b) {x : ℚ | ht x ≤ aux_sym_5258}
      (pow_ne_zero 2 hu) fun p hp => ⟨hp.1.1, ?_⟩).trans (add_le_add hN hN)
    obtain ⟨h_step_25907, hw⟩ := aux_sym_4717 p hp.1
    have h2 := (h_step_34971 ℚ _ _ _ _ h_step_25907 h_step_49070).1
    rw [hw] at h2
    have h3 := hp.2
    have h4 : 0 ≤ ht (u ^ 3 * p.2) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    show ht (u ^ 2 * p.1) ≤ (aux_sym_5258 : ℝ)
    simp only [aux_sym_5258]
    push_cast
    linarith
  calc (auxDef_13824 a b 1).encard
      ≤ {p ∈ auxDef_13824 a b 1 | (B₁ : ℝ) < auxDef_8140 a b p.1}.encard +
        {p ∈ auxDef_13824 a b 1 | auxDef_8140 a b p.1 ≤ B₁}.encard :=
        (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G (2 * 10 ^ 6) + 20 : ℕ) : ℕ∞) + (G (1 + aux_sym_5258) + G (1 + aux_sym_5258) : ℕ) := by
        gcongr
        exact_mod_cast hlo
    _ ≤ _ := by exact_mod_cast le_max_right _ _

theorem aux_lem_30373 : auxDef_13826 := by
  intro aux_sym_6661 h_step_34971 sum G G' hlift facts fibre
  have hG := hlift.1
  have h_step_16030 : 2 * G (2 * 10 ^ 6) + 25 ≤ G' 0 := by
    have := (aux_le_lem_6198 hG 0).trans (hlift.2 0)
    simp only [add_zero] at this
    omega
  refine ⟨fun a b hΔ h_step_23599 => ?_, fun F _ _ a b c hc hΔ hN => ?_⟩
  · have h_step_23918 : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
    refine (Set.encard_le_encard (prime_eq_lem                        h_step_23599)).trans
      ((le_of_sum_lem_28 aux_sym_6661 h_step_34971 sum                              facts fibre h_step_23918).trans ?_)
    exact_mod_cast (aux_le_lem_9451 hG).trans (hlift.2 0)
  · obtain ⟨u, hu, h⟩ := finrank_log_ne_zero_of_number_field_lem aux_sym_6661 h_step_34971 sum fibre hc hΔ
      (lt_of_le_of_lt (by exact_mod_cast h_step_16030) hN)
    refine ⟨u, hu, h.trans ?_⟩
    have hL := log_le_lem_509 F
    have hK : (2400 : ℝ) + 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) ≤ G' (finrank ℚ F) := by
      exact_mod_cast (aux_le_lem_6198 hG _).trans (hlift.2 _)
    have hX : (0 : ℝ) ≤ G (2 * 10 ^ 6 + finrank ℚ F) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)]

end AuxNs3019.Integral
