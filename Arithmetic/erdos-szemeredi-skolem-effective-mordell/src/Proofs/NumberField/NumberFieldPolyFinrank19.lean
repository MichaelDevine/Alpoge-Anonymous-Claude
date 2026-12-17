module
public import Proofs.NumberField.NumberFieldPlacePoly27
public import Proofs.NumberField.NumberFieldPlacePolyLe14
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255

def numberFieldFinrankLogDef_15 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (H : ℕ), c ≠ 0 →
  ht c ≤ H → Real.log |(discr F : ℝ)| ≤ H → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    (auxDef_13824 a b c).encard ≤ G (finrank ℚ F + H)

private lemma log_le_of_number_field_lem_11 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))

private lemma aux_le_lem_4101 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {x i : ℕ} (b j : ℕ) (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((aux_lem_6251 G hG).2.2.2.1 i j b b hij le_rfl)

private lemma aux_le_lem_1120 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (d H X B₀ B₁ aux_sym_5258 : ℕ) (hX : X = G (2 * 10 ^ 6 + d))
    (hB₀ : B₀ = H + 2400 + 400 * X * (1 + H)) (hB₁ : B₁ = B₀ + H + 2 * X * (1 + H) + 10)
    (h_step_53716 : aux_sym_5258 = 100 * (1 + B₀ + B₁)) :
    max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 + (G (d + aux_sym_5258) + G (d + aux_sym_5258))) ≤ G^[99] (d + H) := by
  subst hX hB₀ hB₁ h_step_53716
  obtain ⟨-, -, -, hmono, h_step_14142, h_step_256, -⟩ := aux_lem_6251 G hG
  set b := d + H
  have up : ∀ {x i : ℕ} (j : ℕ), x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun j hx hij =>
    aux_le_lem_4101 hG b j hx hij
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] b := fun n hn => hn.trans (h_step_256 b)
  have hd : d ≤ G^[3] b := hmono 0 3 d b (by norm_num) (by omega)
  have hH : H ≤ G^[3] b := hmono 0 3 H b (by norm_num) (by omega)
  have s1 := (h_step_14142 3 b _ _ (hc (2 * 10 ^ 6) (by norm_num)) hd).1
  have aux_sym_3776 := (h_step_14142 4 b _ _ s1 s1).2.2.2.2.2
  have h_step_21721 := (h_step_14142 3 b _ _ (hc 1 (by norm_num)) hH).1
  have h_step_39140 := (h_step_14142 5 b _ _ (up 5 (hc 400 (by norm_num)) (by norm_num)) aux_sym_3776).2.1
  have h_step_5644 := (h_step_14142 6 b _ _ h_step_39140 (up 6 h_step_21721 (by norm_num))).2.1
  have a1 := (h_step_14142 3 b _ _ hH (hc 2400 (by norm_num))).1
  have aux_sym_3389 := (h_step_14142 7 b _ _ (up 7 a1 (by norm_num)) h_step_5644).1
  have p2 := (h_step_14142 5 b _ _ (up 5 (hc 2 (by norm_num)) (by norm_num)) aux_sym_3776).2.1
  have h_step_28883 := (h_step_14142 6 b _ _ p2 (up 6 h_step_21721 (by norm_num))).2.1
  have c1 := (h_step_14142 8 b _ _ aux_sym_3389 (up 8 hH (by norm_num))).1
  have c2 := (h_step_14142 9 b _ _ c1 (up 9 h_step_28883 (by norm_num))).1
  have aux_sym_8407 := (h_step_14142 10 b _ _ c2 (up 10 (hc 10 (by norm_num)) (by norm_num))).1
  have e1 := (h_step_14142 8 b _ _ (up 8 (hc 1 (by norm_num)) (by norm_num)) aux_sym_3389).1
  have e2 := (h_step_14142 11 b _ _ (up 11 e1 (by norm_num)) aux_sym_8407).1
  have hb := (h_step_14142 12 b _ _ (up 12 (hc 100 (by norm_num)) (by norm_num)) e2).2.1
  have aux_sym_1602 := (h_step_14142 13 b _ _ (up 13 hd (by norm_num)) hb).1
  have gg := (h_step_14142 14 b _ _ aux_sym_1602 aux_sym_1602).2.2.2.2.2
  have h_step_45397 := (h_step_14142 15 b _ _ gg gg).1
  have aux_sym_8570 := (h_step_14142 3 b _ _ (hc (2 * 10 ^ 6) (by norm_num)) (hc (2 * 10 ^ 6) (by norm_num))).2.2.2.2.2
  have aux_sym_5555 := (h_step_14142 4 b _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) aux_sym_8570).2.1
  have h_step_11109 := (h_step_14142 5 b _ _ aux_sym_5555 (up 5 (hc 20 (by norm_num)) (by norm_num))).1
  have h_step_14111 := (h_step_14142 5 b _ _ aux_sym_5555 (up 5 (hc 25 (by norm_num)) (by norm_num))).1
  have tot := (h_step_14142 16 b _ _ (up 16 h_step_11109 (by norm_num)) h_step_45397).1
  exact max_le (up 99 h_step_14111 (by norm_num)) (up 99 tot (by norm_num))

private lemma finrank_le_of_number_field_log_lem (aux_sym_6661 : numberFieldRingHomDef_6) (h_step_34971 : numberFieldDef_128)
    (sum : numberFieldPlaceFinrankDef_14) {G : ℕ → ℕ} (facts : intermediateFieldNumberFieldFinrankDef_5 G) (fibre : auxDef_1089 G) {F : Type} [Field F]
    [NumberField F] {a b c : F} {H : ℕ} (hc : c ≠ 0) (h_step_39626 : ht c ≤ H) (h_step_12701 : Real.log |(discr F : ℝ)| ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {X B₀ B₁ aux_sym_5258 : ℕ} (hX : X = G (2 * 10 ^ 6 + finrank ℚ F))
    (hB₀ : B₀ = H + 2400 + 400 * X * (1 + H)) (hB₁ : B₁ = B₀ + H + 2 * X * (1 + H) + 10)
    (h_step_53716 : aux_sym_5258 = 100 * (1 + B₀ + B₁)) :
    (auxDef_13824 a b c).encard ≤ (max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (finrank ℚ F + aux_sym_5258) + G (finrank ℚ F + aux_sym_5258))) : ℕ) := by
  by_cases h_step_41736 : (auxDef_13824 a b c).encard ≤ (2 * G (2 * 10 ^ 6) + 25 : ℕ)
  · exact h_step_41736.trans (by exact_mod_cast le_max_left _ _)
  obtain ⟨u, hu, hab⟩ := finrank_log_ne_zero_of_number_field_lem aux_sym_6661 h_step_34971 sum fibre hc hΔ (not_le.1 h_step_41736)
  rw [← hX] at hab
  set L := Real.log |(discr F : ℝ)|
  have h_step_14704 : 0 ≤ L := log_le_of_number_field_lem_11 F
  have h_step_54353 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have h_step_8519 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have h_step_24291 : (X : ℝ) * (1 + L) ≤ X * (1 + H) := mul_le_mul_of_nonneg_left (by linarith) h_step_54353
  have h_step_3568 : (B₀ : ℝ) = H + 2400 + 400 * (X * (1 + H)) := by rw [hB₀]; push_cast; ring
  have h_step_48394 : (B₁ : ℝ) = B₀ + H + 2 * (X * (1 + H)) + 10 := by rw [hB₁]; push_cast; ring
  have h_step_5288 : (aux_sym_5258 : ℝ) = 100 * (1 + B₀ + B₁) := by rw [h_step_53716]; push_cast; ring
  have hab' : ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ (B₀ : ℝ) := by
    have e : 400 * (X : ℝ) * (1 + L) = 400 * (X * (1 + L)) := by ring
    rw [e] at hab
    linarith
  obtain ⟨AuxStruct76, -, hh⟩ := aux_sym_6661
  have h_step_40691 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have h_step_49070 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 ≠ 0 := by
    rw [h_step_40691]; exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have aux_sym_4717 : ∀ p ∈ auxDef_13824 a b c, (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) +
      u ^ 6 * b ∧ auxDef_8140 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * p.1) = auxDef_8140 a b p.1 := by
    intro p hp
    have h_step_25907 : (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) + u ^ 6 * b := by
      linear_combination u ^ 6 * hp.1
    exact ⟨h_step_25907, (hh F a b p.1 p.2 hp.1 hΔ).2.2.1 u hu⟩
  have hsplit : auxDef_13824 a b c ⊆ {p ∈ auxDef_13824 a b c | (B₁ : ℝ) < auxDef_8140 a b p.1} ∪
      {p ∈ auxDef_13824 a b c | auxDef_8140 a b p.1 ≤ B₁} := fun p hp =>
    (lt_or_ge (B₁ : ℝ) (auxDef_8140 a b p.1)).elim (fun h => Or.inl ⟨hp, h⟩) fun h => Or.inr ⟨hp, h⟩
  have hhi : {p ∈ auxDef_13824 a b c | (B₁ : ℝ) < auxDef_8140 a b p.1}.encard ≤
      (2 * G (2 * 10 ^ 6) + 20 : ℕ) := by
    by_contra hlt
    have hinj : Set.InjOn (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2))
        {p ∈ auxDef_13824 a b c | (B₁ : ℝ) < auxDef_8140 a b p.1} := by
      rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [mul_left_cancel₀ (pow_ne_zero 2 hu) h.1, mul_left_cancel₀ (pow_ne_zero 3 hu) h.2]
    have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
    obtain ⟨p, hpT, hp⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 F
      (u ^ 4 * a) (u ^ 6 * b) c ((fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) ''
        {p ∈ auxDef_13824 a b c | (B₁ : ℝ) < auxDef_8140 a b p.1}) trivial hc h_step_49070 (by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨(aux_sym_4717 q hq.1).1, fun w aux_sym_10106 hc' ha hb hw => hq.1.2 w u aux_sym_10106 hc' ha hb ?_⟩
        rwa [← h_step_40691])
      (by rw [hinj.encard_image, hk]; exact not_le.1 hlt)
    obtain ⟨q, hq, rfl⟩ := hpT
    rw [hk] at hp
    dsimp only at hp
    rw [(aux_sym_4717 q hq.1).2, ← hX, max_eq_right (by positivity)] at hp
    have := hq.2
    push_cast at hp
    have h_step_28943 : (0 : ℝ) ≤ B₀ := Nat.cast_nonneg _
    linarith
  have hlo : {p ∈ auxDef_13824 a b c | auxDef_8140 a b p.1 ≤ B₁}.encard ≤
      G (finrank ℚ F + aux_sym_5258) + G (finrank ℚ F + aux_sym_5258) := by
    have hN := (facts F).2 aux_sym_5258
    refine (aux_le_lem_8912 _ (fun x => x ^ 3 + a * x + b) {x : F | ht x ≤ aux_sym_5258}
      (pow_ne_zero 2 hu) fun p hp => ⟨hp.1.1, ?_⟩).trans (add_le_add hN hN)
    obtain ⟨h_step_25907, hw⟩ := aux_sym_4717 p hp.1
    have h2 := (h_step_34971 F _ _ _ _ h_step_25907 h_step_49070).1
    rw [hw] at h2
    have h3 := hp.2
    have h4 : 0 ≤ ht (u ^ 3 * p.2) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    show ht (u ^ 2 * p.1) ≤ (aux_sym_5258 : ℝ)
    linarith
  calc (auxDef_13824 a b c).encard
      ≤ {p ∈ auxDef_13824 a b c | (B₁ : ℝ) < auxDef_8140 a b p.1}.encard +
        {p ∈ auxDef_13824 a b c | auxDef_8140 a b p.1 ≤ B₁}.encard :=
        (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G (2 * 10 ^ 6) + 20 : ℕ) : ℕ∞) + (G (finrank ℚ F + aux_sym_5258) + G (finrank ℚ F + aux_sym_5258) : ℕ) := by
        gcongr
        exact_mod_cast hlo
    _ ≤ _ := by exact_mod_cast le_max_right _ _

theorem of_sum_lem_20 (aux_sym_6661 : numberFieldRingHomDef_6) (h_step_34971 : numberFieldDef_128) (sum : numberFieldPlaceFinrankDef_14)
    (G G' : ℕ → ℕ) (hL : Lift G G') (facts : intermediateFieldNumberFieldFinrankDef_5 G) (fibre : auxDef_1089 G) : numberFieldFinrankLogDef_15 G' := by
  intro F _ _ a b c H hc h_step_39626 h_step_12701 hΔ
  obtain ⟨X, hX⟩ : ∃ X, X = G (2 * 10 ^ 6 + finrank ℚ F) := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = H + 2400 + 400 * X * (1 + H) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = B₀ + H + 2 * X * (1 + H) + 10 := ⟨_, rfl⟩
  obtain ⟨aux_sym_5258, h_step_53716⟩ : ∃ aux_sym_5258, aux_sym_5258 = 100 * (1 + B₀ + B₁) := ⟨_, rfl⟩
  refine (finrank_le_of_number_field_log_lem aux_sym_6661 h_step_34971 sum facts fibre hc h_step_39626 h_step_12701 hΔ hX hB₀ hB₁ h_step_53716).trans ?_
  exact_mod_cast (aux_le_lem_1120 hL.1 _ H X B₀ B₁ aux_sym_5258 hX hB₀ hB₁ h_step_53716).trans (hL.2 _)

end AuxNs3019.Integral
