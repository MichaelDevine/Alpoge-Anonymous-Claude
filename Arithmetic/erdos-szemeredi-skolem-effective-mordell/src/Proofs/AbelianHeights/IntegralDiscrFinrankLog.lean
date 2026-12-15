module
public import Proofs.WittSubspace.IntegralPrimeNcardAbs
public import Proofs.WittSubspace.IntegralDiscrLogAbs
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Corollaries.Curves

def DiscrFinrankLogStruct4 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (H : ℕ), c ≠ 0 →
  ht c ≤ H → Real.log |(discr F : ℝ)| ≤ H → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    (absDef_568 a b c).encard ≤ G (finrank ℚ F + H)

private lemma discr_log_abs_le_lem_12 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))

private lemma abelian_heights_le_lem_478 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x i : ℕ} (b j : ℕ) (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((core_arithmetic_eq_lem_4820 G hG).2.2.2.1 i j b b hij le_rfl)

private lemma abelian_heights_le_lem_144 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (d H X B₀ B₁ CoreArithmeticNs2000 : ℕ) (hX : X = G (2 * 10 ^ 6 + d))
    (hB₀ : B₀ = H + 2400 + 400 * X * (1 + H)) (hB₁ : B₁ = B₀ + H + 2 * X * (1 + H) + 10)
    (h_step_hyp_60686 : CoreArithmeticNs2000 = 100 * (1 + B₀ + B₁)) :
    max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 + (G (d + CoreArithmeticNs2000) + G (d + CoreArithmeticNs2000))) ≤ G^[99] (d + H) := by
  subst hX hB₀ hB₁ h_step_hyp_60686
  obtain ⟨-, -, -, hmono, h_step_hyp_16020, h_eq_hyp_32, -⟩ := core_arithmetic_eq_lem_4820 G hG
  set b := d + H
  have up : ∀ {x i : ℕ} (j : ℕ), x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun j hx hij =>
    abelian_heights_le_lem_478 hG b j hx hij
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] b := fun n hn => hn.trans (h_eq_hyp_32 b)
  have hd : d ≤ G^[3] b := hmono 0 3 d b (by norm_num) (by omega)
  have hH : H ≤ G^[3] b := hmono 0 3 H b (by norm_num) (by omega)
  have s1 := (h_step_hyp_16020 3 b _ _ (hc (2 * 10 ^ 6) (by norm_num)) hd).1
  have mvpolyPolyDef_502 := (h_step_hyp_16020 4 b _ _ s1 s1).2.2.2.2.2
  have h_mem_hyp_1742 := (h_step_hyp_16020 3 b _ _ (hc 1 (by norm_num)) hH).1
  have h_eq_hyp_6824 := (h_step_hyp_16020 5 b _ _ (up 5 (hc 400 (by norm_num)) (by norm_num)) mvpolyPolyDef_502).2.1
  have h_eq_hyp_958 := (h_step_hyp_16020 6 b _ _ h_eq_hyp_6824 (up 6 h_mem_hyp_1742 (by norm_num))).2.1
  have a1 := (h_step_hyp_16020 3 b _ _ hH (hc 2400 (by norm_num))).1
  have matrix_linear_eq_lem_4104 := (h_step_hyp_16020 7 b _ _ (up 7 a1 (by norm_num)) h_eq_hyp_958).1
  have p2 := (h_step_hyp_16020 5 b _ _ (up 5 (hc 2 (by norm_num)) (by norm_num)) mvpolyPolyDef_502).2.1
  have h_eq_hyp_4988 := (h_step_hyp_16020 6 b _ _ p2 (up 6 h_mem_hyp_1742 (by norm_num))).2.1
  have c1 := (h_step_hyp_16020 8 b _ _ matrix_linear_eq_lem_4104 (up 8 hH (by norm_num))).1
  have c2 := (h_step_hyp_16020 9 b _ _ c1 (up 9 h_eq_hyp_4988 (by norm_num))).1
  have mvpoly_poly_eq_lem_1986 := (h_step_hyp_16020 10 b _ _ c2 (up 10 (hc 10 (by norm_num)) (by norm_num))).1
  have e1 := (h_step_hyp_16020 8 b _ _ (up 8 (hc 1 (by norm_num)) (by norm_num)) matrix_linear_eq_lem_4104).1
  have e2 := (h_step_hyp_16020 11 b _ _ (up 11 e1 (by norm_num)) mvpoly_poly_eq_lem_1986).1
  have hb := (h_step_hyp_16020 12 b _ _ (up 12 (hc 100 (by norm_num)) (by norm_num)) e2).2.1
  have polynomialRingsDef_188 := (h_step_hyp_16020 13 b _ _ (up 13 hd (by norm_num)) hb).1
  have gg := (h_step_hyp_16020 14 b _ _ polynomialRingsDef_188 polynomialRingsDef_188).2.2.2.2.2
  have h_eq_hyp_7884 := (h_step_hyp_16020 15 b _ _ gg gg).1
  have convexMeasureDef_680 := (h_step_hyp_16020 3 b _ _ (hc (2 * 10 ^ 6) (by norm_num)) (hc (2 * 10 ^ 6) (by norm_num))).2.2.2.2.2
  have linear_recurrence_eq_lem_500 := (h_step_hyp_16020 4 b _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) convexMeasureDef_680).2.1
  have h_eq_hyp_1970 := (h_step_hyp_16020 5 b _ _ linear_recurrence_eq_lem_500 (up 5 (hc 20 (by norm_num)) (by norm_num))).1
  have h_eq_hyp_2480 := (h_step_hyp_16020 5 b _ _ linear_recurrence_eq_lem_500 (up 5 (hc 25 (by norm_num)) (by norm_num))).1
  have tot := (h_step_hyp_16020 16 b _ _ (up 16 h_eq_hyp_1970 (by norm_num)) h_eq_hyp_7884).1
  exact max_le (up 99 h_eq_hyp_2480 (by norm_num)) (up 99 tot (by norm_num))

private lemma abelian_heights_prop_of_discr_finrank_lem (matrixDef_584 : IsWittSubspaceExistsPred60) (h_step_hyp_39602 : WittSubspaceStruct194)
    (sum : IsFinPlaceFinrankNcardExistsPred) {G : ℕ → ℕ} (facts : DiscrFinrankLogStruct6 G) (fibre : IsWittSubspaceEqPred96 G) {F : Type} [Field F]
    [NumberField F] {a b c : F} {H : ℕ} (hc : c ≠ 0) (h_le_hyp_11060 : ht c ≤ H) (h_step_hyp_14410 : Real.log |(discr F : ℝ)| ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {X B₀ B₁ CoreArithmeticNs2000 : ℕ} (hX : X = G (2 * 10 ^ 6 + finrank ℚ F))
    (hB₀ : B₀ = H + 2400 + 400 * X * (1 + H)) (hB₁ : B₁ = B₀ + H + 2 * X * (1 + H) + 10)
    (h_step_hyp_60686 : CoreArithmeticNs2000 = 100 * (1 + B₀ + B₁)) :
    (absDef_568 a b c).encard ≤ (max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (finrank ℚ F + CoreArithmeticNs2000) + G (finrank ℚ F + CoreArithmeticNs2000))) : ℕ) := by
  by_cases h_step_hyp_47216 : (absDef_568 a b c).encard ≤ (2 * G (2 * 10 ^ 6) + 25 : ℕ)
  · exact h_step_hyp_47216.trans (by exact_mod_cast le_max_left _ _)
  obtain ⟨u, hu, hab⟩ := discr_finrank_ne_zero_of_ncard_lem matrixDef_584 h_step_hyp_39602 sum fibre hc hΔ (not_le.1 h_step_hyp_47216)
  rw [← hX] at hab
  set L := Real.log |(discr F : ℝ)|
  have h_le_hyp_4022 : 0 ≤ L := discr_log_abs_le_lem_12 F
  have h_step_hyp_61424 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have h_ne_zero_hyp_280 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have h_step_hyp_27468 : (X : ℝ) * (1 + L) ≤ X * (1 + H) := mul_le_mul_of_nonneg_left (by linarith) h_step_hyp_61424
  have h_eq_hyp_580 : (B₀ : ℝ) = H + 2400 + 400 * (X * (1 + H)) := by rw [hB₀]; push_cast; ring
  have h_eq_hyp_8476 : (B₁ : ℝ) = B₀ + H + 2 * (X * (1 + H)) + 10 := by rw [hB₁]; push_cast; ring
  have h_eq_hyp_886 : (CoreArithmeticNs2000 : ℝ) = 100 * (1 + B₀ + B₁) := by rw [h_step_hyp_60686]; push_cast; ring
  have hab' : ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ (B₀ : ℝ) := by
    have e : 400 * (X : ℝ) * (1 + L) = 400 * (X * (1 + L)) := by ring
    rw [e] at hab
    linarith
  obtain ⟨CoreArithmeticNs812, -, hh⟩ := matrixDef_584
  have h_step_hyp_46106 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have h_step_hyp_55418 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 ≠ 0 := by
    rw [h_step_hyp_46106]; exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have matrix_linear_mem_of_ideal_lem_42 : ∀ p ∈ absDef_568 a b c, (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) +
      u ^ 6 * b ∧ logHeightFinrankDef_6 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * p.1) = logHeightFinrankDef_6 a b p.1 := by
    intro p hp
    have h_mem_hyp_2010 : (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) + u ^ 6 * b := by
      linear_combination u ^ 6 * hp.1
    exact ⟨h_mem_hyp_2010, (hh F a b p.1 p.2 hp.1 hΔ).2.2.1 u hu⟩
  have hsplit : absDef_568 a b c ⊆ {p ∈ absDef_568 a b c | (B₁ : ℝ) < logHeightFinrankDef_6 a b p.1} ∪
      {p ∈ absDef_568 a b c | logHeightFinrankDef_6 a b p.1 ≤ B₁} := fun p hp =>
    (lt_or_ge (B₁ : ℝ) (logHeightFinrankDef_6 a b p.1)).elim (fun h => Or.inl ⟨hp, h⟩) fun h => Or.inr ⟨hp, h⟩
  have hhi : {p ∈ absDef_568 a b c | (B₁ : ℝ) < logHeightFinrankDef_6 a b p.1}.encard ≤
      (2 * G (2 * 10 ^ 6) + 20 : ℕ) := by
    by_contra hlt
    have hinj : Set.InjOn (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2))
        {p ∈ absDef_568 a b c | (B₁ : ℝ) < logHeightFinrankDef_6 a b p.1} := by
      rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [mul_left_cancel₀ (pow_ne_zero 2 hu) h.1, mul_left_cancel₀ (pow_ne_zero 3 hu) h.2]
    have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
    obtain ⟨p, hpT, hp⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 F
      (u ^ 4 * a) (u ^ 6 * b) c ((fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) ''
        {p ∈ absDef_568 a b c | (B₁ : ℝ) < logHeightFinrankDef_6 a b p.1}) trivial hc h_step_hyp_55418 (by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨(matrix_linear_mem_of_ideal_lem_42 q hq.1).1, fun w core_arithmetic_eq_lem_23628 hc' ha hb hw => hq.1.2 w u core_arithmetic_eq_lem_23628 hc' ha hb ?_⟩
        rwa [← h_step_hyp_46106])
      (by rw [hinj.encard_image, hk]; exact not_le.1 hlt)
    obtain ⟨q, hq, rfl⟩ := hpT
    rw [hk] at hp
    dsimp only at hp
    rw [(matrix_linear_mem_of_ideal_lem_42 q hq.1).2, ← hX, max_eq_right (by positivity)] at hp
    have := hq.2
    push_cast at hp
    have h_le_hyp_8068 : (0 : ℝ) ≤ B₀ := Nat.cast_nonneg _
    linarith
  have hlo : {p ∈ absDef_568 a b c | logHeightFinrankDef_6 a b p.1 ≤ B₁}.encard ≤
      G (finrank ℚ F + CoreArithmeticNs2000) + G (finrank ℚ F + CoreArithmeticNs2000) := by
    have hN := (facts F).2 CoreArithmeticNs2000
    refine (ncard_le_lem_82 _ (fun x => x ^ 3 + a * x + b) {x : F | ht x ≤ CoreArithmeticNs2000}
      (pow_ne_zero 2 hu) fun p hp => ⟨hp.1.1, ?_⟩).trans (add_le_add hN hN)
    obtain ⟨h_mem_hyp_2010, hw⟩ := matrix_linear_mem_of_ideal_lem_42 p hp.1
    have h2 := (h_step_hyp_39602 F _ _ _ _ h_mem_hyp_2010 h_step_hyp_55418).1
    rw [hw] at h2
    have h3 := hp.2
    have h4 : 0 ≤ ht (u ^ 3 * p.2) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    show ht (u ^ 2 * p.1) ≤ (CoreArithmeticNs2000 : ℝ)
    linarith
  calc (absDef_568 a b c).encard
      ≤ {p ∈ absDef_568 a b c | (B₁ : ℝ) < logHeightFinrankDef_6 a b p.1}.encard +
        {p ∈ absDef_568 a b c | logHeightFinrankDef_6 a b p.1 ≤ B₁}.encard :=
        (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G (2 * 10 ^ 6) + 20 : ℕ) : ℕ∞) + (G (finrank ℚ F + CoreArithmeticNs2000) + G (finrank ℚ F + CoreArithmeticNs2000) : ℕ) := by
        gcongr
        exact_mod_cast hlo
    _ ≤ _ := by exact_mod_cast le_max_right _ _

theorem abelian_heights_prop_lem_258 (matrixDef_584 : IsWittSubspaceExistsPred60) (h_step_hyp_39602 : WittSubspaceStruct194) (sum : IsFinPlaceFinrankNcardExistsPred)
    (G G' : ℕ → ℕ) (hL : Lift G G') (facts : DiscrFinrankLogStruct6 G) (fibre : IsWittSubspaceEqPred96 G) : DiscrFinrankLogStruct4 G' := by
  intro F _ _ a b c H hc h_le_hyp_11060 h_step_hyp_14410 hΔ
  obtain ⟨X, hX⟩ : ∃ X, X = G (2 * 10 ^ 6 + finrank ℚ F) := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = H + 2400 + 400 * X * (1 + H) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = B₀ + H + 2 * X * (1 + H) + 10 := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs2000, h_step_hyp_60686⟩ : ∃ CoreArithmeticNs2000, CoreArithmeticNs2000 = 100 * (1 + B₀ + B₁) := ⟨_, rfl⟩
  refine (abelian_heights_prop_of_discr_finrank_lem matrixDef_584 h_step_hyp_39602 sum facts fibre hc h_le_hyp_11060 h_step_hyp_14410 hΔ hX hB₀ hB₁ h_step_hyp_60686).trans ?_
  exact_mod_cast (abelian_heights_le_lem_144 hL.1 _ H X B₀ B₁ CoreArithmeticNs2000 hX hB₀ hB₁ h_step_hyp_60686).trans (hL.2 _)

end Corollaries.Integral
