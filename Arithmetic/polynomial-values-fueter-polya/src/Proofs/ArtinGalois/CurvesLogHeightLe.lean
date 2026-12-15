module
public import Proofs.ArtinGalois.CurvesArtinGaloisEqPart3

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128

private theorem log_height_le_lem_50 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem artin_galois_le_lem_326 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ height_2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_50 _

private theorem artin_galois_prop_lem_2202 {k : Type} [Field k] {P : k[X][X]} {g g' : ℕ} (hg : g ≤ g') (h : DegreeLe P g) :
    DegreeLe P g' :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

private theorem artin_galois_prop_lem_2054 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K} {g g' : ℕ}
    {H H' : ℝ} {f : K} (hg : g ≤ g') (hH : H ≤ H') (h : CoreArithmeticNs42 F t y g H f) : CoreArithmeticNs42 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, he⟩ := h
  exact ⟨A, B, hB, artin_galois_prop_lem_2202 hg hA, h_step_hyp_16512.trans hg, fun i j => (h_step_hyp_20170 i j).trans hH,
    fun j => (h_mvpoly_poly_ne_zero_hyp j).trans hH, he⟩

private theorem artin_galois_le_lem_738 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : IsConvexMeasureExistsPred98 G) : IsConvexMeasureExistsPred98 G' := by
  intro F K _ _ _ _ P t y D g H hM hD hP0 hH
  have H0 : 0 ≤ H := (artin_galois_le_lem_326 P).trans hH
  have h_le_hyp_724 : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  obtain ⟨h1, h2⟩ := hP F K P t y D g H hM hD hP0 hH
  refine ⟨h1.trans (by exact_mod_cast h g), fun a b ha hb => ?_⟩
  obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := h2 a b ha hb
  refine ⟨fun f hf => artin_galois_prop_lem_2054 (h g) ?_ (r1 f hf), fun ha0 => ?_, fun h_eq_hyp_8248 => ?_⟩
  · exact mul_le_mul_of_nonneg_right h_le_hyp_724 (by linarith)
  · refine (Set.encard_le_encard fun O hO => ?_).trans ((r2 ha0).trans (by exact_mod_cast h g))
    rcases hO with hO | hO
    · exact Or.inl hO
    · refine Or.inr (lt_of_le_of_lt ?_ hO)
      exact mul_le_mul_of_nonneg_right h_le_hyp_724
        (by have := log_height_le_lem_50 (value_2 O t); have := log_height_le_lem_50 (value_2 O y); linarith)
  · refine (Set.encard_le_encard fun O hO => ?_).trans ((matrix_linear_le_lem_238 h_eq_hyp_8248).trans (by exact_mod_cast h g))
    simp only [Set.mem_ofPred_eq] at hO ⊢
    refine lt_of_le_of_lt ?_ hO
    exact mul_le_mul_of_nonneg_right h_le_hyp_724 (by have := log_height_le_lem_50 (value_2 O a); linarith)

private theorem artin_galois_prop_lem_260 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : NcardAbsStruct26 G) :
    NcardAbsStruct26 G' := by
  intro k K _ _ _ _ P t y n hC hM hD
  obtain ⟨h1, h2⟩ := hP k K P t y n hC hM hD
  refine ⟨fun hp => (h1 hp).trans ?_, h2.trans (h n)⟩
  gcongr
  exact_mod_cast h n

private theorem artin_galois_prop_lem_2406 {F : Type} [Field F] {w : AbsoluteValue F ℝ} {N N' : ℕ} {x : F} {B B' : ℝ} (hN : N ≤ N')
    (hB : B ≤ B') (hB0 : 0 ≤ B) (h : IsInfPlaceFinPlaceLePred w N x B) : IsInfPlaceFinPlaceLePred w N' x B' := by
  refine ⟨h.1.trans ?_, fun hw => (h.2 hw).trans hB⟩
  exact mul_le_mul (by exact_mod_cast hN) hB hB0 (Nat.cast_nonneg _)

private theorem artin_galois_le_lem_1248 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : CardStruct60 G) : CardStruct60 G' := by
  intro F K _ _ _ _ 𝓑 P y g H hS
  have H0 : 0 ≤ H := (artin_galois_le_lem_326 P).trans hS.height_le
  have h_le_hyp_724 : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  obtain ⟨Ξ, S, hcard, h_step_hyp_60028, hSc, h_eq_hyp_1326⟩ := hP F K 𝓑 P y g H hS
  refine ⟨Ξ, S, hcard.trans (h g), fun u hu => ⟨(h_step_hyp_60028 u hu).1, artin_galois_prop_lem_2054 (h g)
    (mul_le_mul_of_nonneg_right h_le_hyp_724 (by linarith)) (h_step_hyp_60028 u hu).2⟩,
    fun c hc => ⟨(hSc c hc).1, (hSc c hc).2.trans (mul_le_mul_of_nonneg_right h_le_hyp_724 (by linarith))⟩, ?_⟩
  intro O H' hPl core_arithmetic_eq_lem_15176 w
  obtain ⟨ha, hb⟩ := h_eq_hyp_1326 O H' hPl core_arithmetic_eq_lem_15176 w
  refine ⟨fun ν hν hc => ?_, hb⟩
  obtain ⟨u, hu, hu'⟩ := ha ν hν hc
  refine ⟨u, hu, fun a => artin_galois_prop_lem_2406 (h g) ?_ ?_ (hu' a)⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hν (h g)) (AbsoluteValue.nonneg _ _)
  · exact mul_nonneg (pow_nonneg (by linarith) _) (AbsoluteValue.nonneg _ _)

private theorem log_height_le_lem_98 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem artin_galois_le_lem_418 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ height_2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_98 _

private theorem artin_galois_prop_lem_152 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (hr : CoreArithmeticNs42 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : CoreArithmeticNs42 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_34548, hBc, he⟩ := hr
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_hyp_16512.trans hg,
    fun i j => (h_step_hyp_34548 i j).trans hH, fun j => (hBc j).trans hH, he⟩

private theorem artin_galois_le_lem_168 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : MvpolyPolyCardStruct4 G) : MvpolyPolyCardStruct4 G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g D₀ H q P z hS hPl hN hE v core_arithmetic_eq_lem_15176
  exact hP F K 𝓑 P₀ y g D₀ H q P z hS hPl hN hE v fun e he D h1 h2 => core_arithmetic_eq_lem_15176 e he D h1 (h2.trans (h _))

private theorem artin_galois_prop_lem_3000 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : CardCoeffStruct G) :
    CardCoeffStruct G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE e he D β
  have hH : 0 ≤ 1 + H := by linarith [hS.height_le, artin_galois_le_lem_418 P₀]
  exact (hP F K 𝓑 P₀ y g H q P z hS hPl hN hE e he D β).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) hH)

private theorem artin_galois_prop_lem_1606 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : CardStruct114 G) :
    CardStruct114 G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE
  have hH : 0 ≤ 1 + H := by linarith [hS.height_le, artin_galois_le_lem_418 P₀]
  obtain ⟨Γ, hc, hR, hV⟩ := hP F K 𝓑 P₀ y g H q P z hS hPl hN hE
  refine ⟨Γ, hc.trans (h g), fun f hf => artin_galois_prop_lem_152 (hR f hf) (h g)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) hH), ?_⟩
  intro M _ _ _ x k D L S hM hx hD hL hT e he β
  exact S.mono _ _ _ _ _ le_rfl (h _) (hV M x k D L S hM hx ((h _).trans hD) hL hT e he β)

private theorem log_height_le_lem_14 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem artin_galois_le_lem_1724 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ height_2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_14 _

private theorem artin_galois_eq_lem_890 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : IsArtinGaloisLePred40 G) : IsArtinGaloisLePred40 G' := by
  intro N Q err h_step_hyp_48964 F K _ _ _ _ P₀ t y D g g' H A M φ _ _ _ _ _ P q Φ 𝒰 S T hM hD IsPolyCoeffNatDegLePred6 hH hq hcard h_step_hyp_11990 h𝒰 hS hg'
    hQ hT
  obtain ⟨x, z, hx, hz, hu, h_step_hyp_60028⟩ := hP N Q err h_step_hyp_48964 F K P₀ t y D g g' H A M φ P q Φ 𝒰 S T hM hD IsPolyCoeffNatDegLePred6 hH hq hcard
    h_step_hyp_11990 h𝒰 hS ((h g).trans hg') hQ (lt_of_le_of_lt (by exact_mod_cast h (g + N g')) hT)
  refine ⟨x, z, hx, hz, hu, fun Ξ h_eq_hyp_688 h_step_hyp_15098 => ?_⟩
  have hS' := h_step_hyp_60028 Ξ h_eq_hyp_688 h_step_hyp_15098
  have hX : 0 ≤ 1 + H + ∑ i, (ht (value_2 (x i) t) + ht (value_2 (x i) y)) := by
    have h0 : 0 ≤ H := (artin_galois_le_lem_1724 P₀).trans hH
    have : 0 ≤ ∑ i, (ht (value_2 (x i) t) + ht (value_2 (x i) y)) :=
      Finset.sum_nonneg fun i _ => add_nonneg (log_height_le_lem_14 _) (log_height_le_lem_14 _)
    linarith
  have hle : (G g : ℝ) * (1 + H + ∑ i, (ht (value_2 (x i) t) + ht (value_2 (x i) y))) / (g' + 1) +
      max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) ≤
      (G' g : ℝ) * (1 + H + ∑ i, (ht (value_2 (x i) t) + ht (value_2 (x i) y))) / (g' + 1) +
      max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) := by
    gcongr
    exact_mod_cast h g
  exact fun a b ha hb hw => (hS' a b ha hb hw).trans hle

private theorem artin_galois_prop_lem_308 {G G' : ℕ → ℕ} (hpos : ∀ b, 0 < G b) (h : ∀ b, G b ≤ G' b)
    (hP : MatrixCardStruct2 G) : MatrixCardStruct2 G' := by
  intro F K _ _ _ _ 𝓑 y H B q M _ _ P j o a₀ a₁ x z hC hS ho hM hPl hE diff_det_eq_of_matrix_lem_6 h_sum_hyp_218 log_height_finrank_le_lem_62
  obtain ⟨P', t', y', hm, hd, hh⟩ := hP F K 𝓑 y H B q M P j o a₀ a₁ x z hC hS ho hM hPl hE diff_det_eq_of_matrix_lem_6 h_sum_hyp_218 log_height_finrank_le_lem_62
  refine ⟨P', t', y', hm, hd, ?_⟩
  by_cases hB : 0 ≤ 1 + B
  · exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) hB)
  · exfalso
    have h0 := artin_galois_le_lem_1724 P'
    have hg : (0 : ℝ) < G (genus F K) := by exact_mod_cast hpos _
    have : (G (genus F K) : ℝ) * (1 + B) < 0 := mul_neg_of_pos_of_neg hg (by linarith)
    linarith

private theorem artin_galois_prop_lem_1328 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : NcardStruct8 G) :
    NcardStruct8 G' := by
  intro F₀ F K _ _ _ _ _ _ _ P t y g hC hD hM
  obtain ⟨K₀, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, t₀, y₀, B, h1, h2, h3, hB, h5, core_arithmetic_eq_lem_23628⟩ := hP F₀ F K P t y g hC hD hM
  exact ⟨K₀, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, t₀, y₀, B, h1, h2, h3, hB.trans (by exact_mod_cast h g), h5, core_arithmetic_eq_lem_23628⟩

private theorem discr_log_abs_le_lem (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs h
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := Int.cast_le.mpr h1
  simpa [Int.cast_abs] using h2

private theorem artin_galois_prop_lem_2676 {N N' : ℕ → ℕ} {Q : ℕ → ℕ → Prop} {err err' : ℕ → ℕ → ℝ → ℝ}
    (hN : ∀ g, N g ≤ N' g) (h_sum_hyp_8 : ∀ g d L, 0 ≤ L → err g d L ≤ err' g d L) (hP : IsMvpolyPolyCardNeZeroPred2 N Q err) :
    IsMvpolyPolyCardNeZeroPred2 N' Q err' := by
  intro g Z σ ν _ _ _ _ _ ρ hcard hB F _ _ hQ z T hV hD
  have hD' : ConvexMeasureNs58 (N g) T := fun H hH IsPolyCoeffNatDegLePred6 => hD H hH (IsPolyCoeffNatDegLePred6.trans (hN g))
  obtain ⟨p, hp, hs⟩ := hP g Z σ ν ρ hcard hB F hQ z T hV hD'
  refine ⟨p, hp, fun a b ha hb => (hs a b ha hb).trans ?_⟩
  have := h_sum_hyp_8 g (finrank ℚ F) _ (discr_log_abs_le_lem F)
  linarith

private theorem artin_galois_le_lem_1822 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : IsWittSubspaceEqPred96 G) : IsWittSubspaceEqPred96 G' := by
  refine artin_galois_prop_lem_2676 h (fun g d L hL => ?_) hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (by linarith)

private theorem artin_galois_prop_lem_2608 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : IsWittSubspaceLePred134 G) :
    IsWittSubspaceLePred134 G' := by
  refine artin_galois_prop_lem_2676 h (fun g d L _ => ?_) hP
  have : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  linarith

private theorem artin_galois_prop_lem_1418 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : DiscrFinrankLogStruct6 G) :
    DiscrFinrankLogStruct6 G' := by
  intro F _ _
  obtain ⟨h1, h2⟩ := hP F
  refine ⟨fun T H hT hH hx => (h1 T H hT hH hx).trans ?_, fun H => (h2 H).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (by linarith)
  · exact_mod_cast h _

private theorem discr_log_abs_le_lem_16 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := NumberField.discr_ne_zero F
    exact_mod_cast Int.one_le_abs this
  linarith [Real.log_nonneg h]

private theorem artin_galois_prop_lem_2734 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : DiscrFinrankLogStruct32 G) :
    DiscrFinrankLogStruct32 G' := by
  intro F _ _ K _ _ hC hg h_mem_hyp_2430
  obtain ⟨P, t, y, hM, hD, hH⟩ := hP F K hC hg (lt_of_le_of_lt (by exact_mod_cast h _) h_mem_hyp_2430)
  refine ⟨P, t, y, hM, ⟨hD.1.trans (h _), fun i => (hD.2 i).trans (h _)⟩, hH.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (discr_log_abs_le_lem_16 F)

private theorem artin_galois_prop_lem_284 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : FinrankNcardStruct2 G) :
    FinrankNcardStruct2 G' := by
  intro F _ _ K _ _ hC hg
  exact (hP F K hC hg).trans (by exact_mod_cast h _)

private theorem artin_galois_prop_lem_1336 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : IsFinrankNcardAbsEqZeroPred G) :
    IsFinrankNcardAbsEqZeroPred G' := by
  intro n F _ _ K _ _ P t y h1 h2 h3 h4 h5
  exact (hP n F K P t y h1 h2 h3 h4 h5).trans (by exact_mod_cast h _)

public theorem artin_galois_eq_lem_8042 : IsArtinGaloisEqPred674 := by
  intro h_step_hyp_30772 h_step_hyp_30488 h_subset_hyp_122 h_step_hyp_45194 hKr h_le_hyp_9524 h_mem_hyp_2840 val_fld_656 h_step_hyp_4338 h_eq_hyp_4264 val_fld_256 hRE h_mem_hyp_3848 hSE h_ne_zero_hyp_1314 h_step_hyp_45416 h_step_hyp_22614 h_step_hyp_56334 hFE h_step_hyp_35208 hBN h_mem_hyp_3310 h_le_hyp_5934 h_mem_hyp_686
    hAB h_step_hyp_45572 h_le_hyp_8184 h_le_hyp_1532 h_step_hyp_36184 h_step_hyp_336 h_step_hyp_48220 h_step_hyp_21180 h_step_hyp_6494 h_log_le_hyp_870 h_step_hyp_14866 h_step_hyp_7892 h_step_hyp_23618 val_fld_6544 hNF h_step_hyp_44056 h_step_hyp_55246 h_step_hyp_59074 h_mem_hyp_3230 h_mem_hyp_4116 hNM coreArithmeticDef_2040 hKW hUS h_le_hyp_14798 h_le_hyp_9500 G G' matrix_eq_zero_lem_168
  obtain ⟨hG, h_le_hyp_9440⟩ := matrix_eq_zero_lem_168
  have h_step_hyp_29882 : MvpolyPolyCardStruct24 := h_step_hyp_45572 h_step_hyp_45194
  have h_step_hyp_39984 : CoeffStruct := h_le_hyp_8184 h_step_hyp_45194
  have h_step_hyp_38680 : ArtinGaloisStruct440 := h_step_hyp_336 h_subset_hyp_122
  have h_step_hyp_33170 : ArtinGaloisStruct368 matrix_linear_eq_lem_1754 := h_step_hyp_48220 hSE h_mem_hyp_3848
  obtain ⟨-, -, h_step_hyp_28888, h_step_hyp_48190, -, -, -, h_step_hyp_52564, h_step_hyp_5342, h_step_hyp_148, -⟩ := h_step_hyp_30772 G hG
  obtain ⟨-, -, h_step_hyp_14470, -, -, -, -, -, h_step_hyp_30648, h_step_hyp_32932, -⟩ := h_step_hyp_30772 (jump G) h_step_hyp_28888
  obtain ⟨-, -, -, h_step_hyp_39560, -, -, -, h_step_hyp_27446, h_step_hyp_51538, -, -⟩ := h_step_hyp_30772 (jump (jump G)) h_step_hyp_14470
  have h_step_hyp_20154 : Lift G G^[99 ^ 1] := by
    have h := h_step_hyp_52564 0 1 (by norm_num)
    rwa [pow_zero, Function.iterate_one] at h
  have PolynomialRingsNs2336 : Lift G^[99 ^ 1] G^[99 ^ 2] := h_step_hyp_52564 1 2 (by norm_num)
  have h_step_hyp_13020 : Lift G^[99 ^ 2] G^[99 ^ 3] := h_step_hyp_52564 2 3 (by norm_num)
  have witt_subspace_le_of_fin_place_ideal_lem_2 : ∀ b, G^[99 ^ 1] b ≤ G^[99 ^ 2] b := fun b => h_step_hyp_48190 _ _ b b (by norm_num) le_rfl
  have h_step_hyp_2152 : ∀ b, G^[99 ^ 1] b ≤ jump G b := fun b => h_step_hyp_5342 1 (by norm_num) b
  have h_step_hyp_49464 : ∀ b, G^[99 ^ 2] b ≤ jump G b := fun b => h_step_hyp_5342 2 (by norm_num) b
  have h_step_hyp_40402 : ∀ b, G^[99 ^ 3] b ≤ jump G b := fun b => h_step_hyp_5342 3 (by norm_num) b
  have h_le_hyp_1284 : ∀ b, G b ≤ jump G b := fun b => by
    have h := h_step_hyp_5342 0 (by norm_num) b
    rwa [pow_zero, Function.iterate_one] at h
  have h_step_hyp_34144 : CoreArithmeticNs78 1 G (jump G) := by
    have h := h_step_hyp_148 1 0
    rwa [Nat.add_zero, Function.iterate_one] at h
  have h_step_hyp_46622 : CoreArithmeticNs78 1 (jump G) (jump (jump G)) := by
    have h := h_step_hyp_32932 1 0
    rwa [Nat.add_zero, Function.iterate_one] at h
  have h_le_hyp_14586 : ∀ b, jump G b ≤ jump (jump G) b := fun b => by
    have h := h_step_hyp_30648 0 (by norm_num) b
    rwa [pow_zero, Function.iterate_one] at h
  have h_step_hyp_42292 : Lift (jump (jump G)) (jump (jump G))^[99 ^ 1] := by
    have h := h_step_hyp_27446 0 1 (by norm_num)
    rwa [pow_zero, Function.iterate_one] at h
  have h_step_hyp_7314 : Lift (jump (jump G))^[99 ^ 1] (jump (jump G))^[99 ^ 2] := h_step_hyp_27446 1 2 (by norm_num)
  have h_step_hyp_55784 : Lift (jump (jump G))^[99 ^ 2] (jump (jump G))^[99 ^ 3] := h_step_hyp_27446 2 3 (by norm_num)
  have h_step_hyp_54366 : ∀ b, jump (jump G) b ≤ (jump (jump G))^[99 ^ 1] b := fun b => by
    have h := h_step_hyp_39560 1 (99 ^ 1) b b (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have h_step_hyp_6680 : ∀ b, jump (jump G) b ≤ (jump (jump G))^[99 ^ 2] b := fun b => by
    have h := h_step_hyp_39560 1 (99 ^ 2) b b (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have matrix_linear_eq_lem_9940 : jump^[3] G = jump (jump (jump G)) := rfl
  have h_step_hyp_62932 : ∀ b, jump (jump (jump G)) b ≤ G' b := fun b => by
    have h := (h_step_hyp_148 3 2).2 b
    rw [matrix_linear_eq_lem_9940] at h
    exact h.trans (h_le_hyp_9440 b)
  have h_step_hyp_55830 : ∀ b, (jump (jump G))^[99 ^ 2] b ≤ G' b := fun b => (h_step_hyp_51538 2 (by norm_num) b).trans (h_step_hyp_62932 b)
  have h_step_hyp_57476 : ∀ b, (jump (jump G))^[99 ^ 3] b ≤ G' b := fun b => (h_step_hyp_51538 3 (by norm_num) b).trans (h_step_hyp_62932 b)
  have h_step_hyp_20168 : IsConvexMeasureExistsPred98 G^[99 ^ 1] := h_step_hyp_21180 h_subset_hyp_122 G _ h_step_hyp_20154
  have h_step_hyp_3944 : CardStruct112 G^[99 ^ 1] := h_le_hyp_1532 h_step_hyp_45194 G _ h_step_hyp_20154
  have h_step_hyp_10422 : ArtinGaloisStruct248 G^[99 ^ 1] := val_fld_6544 G _ h_step_hyp_20154
  have h_step_hyp_40946 : DiscrFinrankLogStruct6 G^[99 ^ 1] := h_step_hyp_14866 G _ h_step_hyp_20154
  have h_step_hyp_37450 : NcardAbsStruct26 G^[99 ^ 1] := h_step_hyp_7892 val_fld_256 G _ h_step_hyp_20154
  have h_step_hyp_42262 : NcardStruct8 G^[99 ^ 1] := h_step_hyp_23618 h_subset_hyp_122 val_fld_656 h_step_hyp_4338 h_eq_hyp_4264 G _ h_step_hyp_20154
  have h_step_hyp_46710 : MatrixCardStruct2 G^[99 ^ 1] := hNM h_subset_hyp_122 h_mem_hyp_3848 h_step_hyp_33170 G _ h_step_hyp_20154
  have h_step_hyp_33754 : CardStruct60 G^[99 ^ 2] := h_log_le_hyp_870 h_subset_hyp_122 h_mem_hyp_3848 _ _ PolynomialRingsNs2336 h_step_hyp_20168
  have CombinatoricsGraphNs1028 : CoreArithmeticStruct344 G^[99 ^ 2] := h_step_hyp_44056 h_subset_hyp_122 _ _ PolynomialRingsNs2336 h_step_hyp_20168
  have h_step_hyp_10902 : MvpolyPolyCardStruct4 G^[99 ^ 2] := hNF hKr hAB h_mem_hyp_3848 h_mem_hyp_3310 h_subset_hyp_122 _ _ PolynomialRingsNs2336 h_step_hyp_20168 h_step_hyp_10422
  have h_step_hyp_40626 : CardStruct114 G^[99 ^ 2] :=
    h_step_hyp_59074 h_ne_zero_hyp_1314 h_step_hyp_45416 h_step_hyp_38680 h_step_hyp_22614 h_step_hyp_56334 hFE h_step_hyp_35208 hBN h_mem_hyp_3310 h_step_hyp_45194 h_step_hyp_29882 h_step_hyp_39984 _ _ PolynomialRingsNs2336 h_step_hyp_20168 h_step_hyp_3944
  have h_step_hyp_47330 : IsArtinGaloisLePred40 G^[99 ^ 2] := h_mem_hyp_3230 h_subset_hyp_122 h_step_hyp_38680 h_step_hyp_30488 _ _ PolynomialRingsNs2336 h_step_hyp_20168
  have IsNcardAbsLePred14 : IsConvexMeasureExistsPred98 G^[99 ^ 2] := artin_galois_le_lem_738 witt_subspace_le_of_fin_place_ideal_lem_2 h_step_hyp_20168
  have h_step_hyp_7852 : CardCoeffStruct G^[99 ^ 3] := h_step_hyp_55246 h_subset_hyp_122 _ _ h_step_hyp_13020 IsNcardAbsLePred14 CombinatoricsGraphNs1028
  have h_step_hyp_56680 : MvpolyPolyCardStruct32 (jump G) := h_step_hyp_36184 h_step_hyp_30772 h_step_hyp_45194 h_step_hyp_29882 G _ h_step_hyp_34144
  have h_step_hyp_14314 : IsConvexMeasureExistsPred98 (jump G) := artin_galois_le_lem_738 h_step_hyp_2152 h_step_hyp_20168
  have h_step_hyp_26506 : CardStruct60 (jump G) := artin_galois_le_lem_1248 h_step_hyp_49464 h_step_hyp_33754
  have h_step_hyp_25572 : MvpolyPolyCardStruct4 (jump G) := artin_galois_le_lem_168 h_step_hyp_49464 h_step_hyp_10902
  have h_step_hyp_33806 : CardCoeffStruct (jump G) := artin_galois_prop_lem_3000 h_step_hyp_40402 h_step_hyp_7852
  have h_step_hyp_6664 : CardStruct114 (jump G) := artin_galois_prop_lem_1606 h_step_hyp_49464 h_step_hyp_40626
  have h_step_hyp_41284 : CardStruct72 (jump (jump G)) :=
    h_mem_hyp_4116 h_step_hyp_30772 h_subset_hyp_122 h_ne_zero_hyp_1314 h_step_hyp_38680 h_mem_hyp_3310 h_mem_hyp_3848 h_le_hyp_5934 h_mem_hyp_686 h_step_hyp_45194 h_step_hyp_29882 h_step_hyp_30488 _ _ h_step_hyp_46622 h_step_hyp_14314 h_step_hyp_26506 h_step_hyp_25572 h_step_hyp_33806 h_step_hyp_6664 h_step_hyp_56680
  have h_step_hyp_15974 : ArtinGaloisStruct280 (jump (jump G)) := h_step_hyp_6494 h_step_hyp_30772 hRE val_fld_256 h_mem_hyp_3848 _ _ h_step_hyp_46622 h_step_hyp_14314
  have h_step_hyp_60548 : IsConvexMeasureExistsPred98 (jump (jump G)) := artin_galois_le_lem_738 h_le_hyp_14586 h_step_hyp_14314
  have h_step_hyp_56008 : CardStruct60 (jump (jump G)) := artin_galois_le_lem_1248 h_le_hyp_14586 h_step_hyp_26506
  have h_step_hyp_27186 : IsArtinGaloisLePred40 (jump (jump G)) := artin_galois_eq_lem_890 (fun b => (h_step_hyp_49464 b).trans (h_le_hyp_14586 b)) h_step_hyp_47330
  have h_lt_hyp_2276 : ∀ b, 0 < G^[99 ^ 1] b := fun b => by
    have h1 : G b ≤ G^[99 ^ 1] b := by
      have h := h_step_hyp_48190 1 (99 ^ 1) b b (by norm_num) le_rfl
      rwa [Function.iterate_one] at h
    exact lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (hG.2 b)) h1
  have h_step_hyp_12390 : MatrixCardStruct2 (jump (jump G)) :=
    artin_galois_prop_lem_308 h_lt_hyp_2276 (fun b => (h_step_hyp_2152 b).trans (h_le_hyp_14586 b)) h_step_hyp_46710
  have coreArithmeticDef_1440 : IsDiscrFinrankLogLePred (jump (jump G))^[99 ^ 1] := hKW h_subset_hyp_122 h_mem_hyp_3848 h_ne_zero_hyp_1314 _ _ h_step_hyp_42292 h_step_hyp_60548 h_step_hyp_15974 h_step_hyp_27186 h_step_hyp_41284 h_step_hyp_12390
  have CoreArithmeticNs1734 : IsDiscrFinrankLogLePred8 (jump (jump G))^[99 ^ 1] := coreArithmeticDef_2040 h_subset_hyp_122 h_mem_hyp_3848 _ _ h_step_hyp_42292 h_step_hyp_60548 h_step_hyp_15974 h_step_hyp_56008 h_step_hyp_27186
  have h_le_hyp_11806 : ∀ b, G b ≤ (jump (jump G))^[99 ^ 1] b := fun b =>
    ((h_le_hyp_1284 b).trans (h_le_hyp_14586 b)).trans (h_step_hyp_54366 b)
  have h_step_hyp_41784 : ∀ b, G^[99 ^ 1] b ≤ (jump (jump G))^[99 ^ 1] b := fun b =>
    ((h_step_hyp_2152 b).trans (h_le_hyp_14586 b)).trans (h_step_hyp_54366 b)
  constructor
  · intro h_eq_hyp_2486
    have US := hUS h_le_hyp_9524 _ _ h_step_hyp_7314 CoreArithmeticNs1734 coreArithmeticDef_1440 (artin_galois_le_lem_1822 h_le_hyp_11806 h_eq_hyp_2486)
    exact artin_galois_prop_lem_2734 h_step_hyp_55830 US
  · intro h_step_hyp_21542
    have h_eq_hyp_1316 := h_le_hyp_14798 h_subset_hyp_122 h_le_hyp_9524 h_mem_hyp_2840 _ _ h_step_hyp_7314 (artin_galois_prop_lem_1418 h_step_hyp_41784 h_step_hyp_40946) (artin_galois_prop_lem_1328 h_step_hyp_41784 h_step_hyp_42262) CoreArithmeticNs1734 coreArithmeticDef_1440
      (artin_galois_prop_lem_2608 h_le_hyp_11806 h_step_hyp_21542)
    have h_step_hyp_52448 : ∀ b, G^[99 ^ 1] b ≤ (jump (jump G))^[99 ^ 2] b := fun b =>
      ((h_step_hyp_2152 b).trans (h_le_hyp_14586 b)).trans (h_step_hyp_6680 b)
    have TensorLiouvilleNs96 := h_le_hyp_9500 _ _ h_step_hyp_55784 (artin_galois_prop_lem_260 h_step_hyp_52448 h_step_hyp_37450) h_eq_hyp_1316
    exact ⟨artin_galois_prop_lem_284 h_step_hyp_55830 h_eq_hyp_1316, artin_galois_prop_lem_1336 h_step_hyp_57476 TensorLiouvilleNs96⟩

end Corollaries.Curves
