module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly59

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

private theorem aux_le_lem_3525 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_le_lem_986 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ aux_decl_136 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_le_lem_3525 _

private theorem of_poly_lem_206 {k : Type} [Field k] {P : k[X][X]} {g g' : ℕ} (hg : g ≤ g') (h : auxDef_682 P g) :
    auxDef_682 P g' :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

private theorem aux_lem_21971 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K} {g g' : ℕ}
    {H H' : ℝ} {f : K} (hg : g ≤ g') (hH : H ≤ H') (h : aux_sym_96 F t y g H f) : aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, he⟩ := h
  exact ⟨A, B, hB, of_poly_lem_206 hg hA, h_step_14542.trans hg, fun i j => (h_step_17840 i j).trans hH,
    fun j => (h_step_4549 j).trans hH, he⟩

private theorem aux_lem_7264 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : auxDef_8623 G) : auxDef_8623 G' := by
  intro F K _ _ _ _ P t y D g H hM hD hP0 hH
  have H0 : 0 ≤ H := (aux_le_lem_986 P).trans hH
  have h_step_2695 : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  obtain ⟨h1, h2⟩ := hP F K P t y D g H hM hD hP0 hH
  refine ⟨h1.trans (by exact_mod_cast h g), fun a b ha hb => ?_⟩
  obtain ⟨r1, r2, aux_sym_1252⟩ := h2 a b ha hb
  refine ⟨fun f hf => aux_lem_21971 (h g) ?_ (r1 f hf), fun ha0 => ?_, fun h_step_47264 => ?_⟩
  · exact mul_le_mul_of_nonneg_right h_step_2695 (by linarith)
  · refine (Set.encard_le_encard fun O hO => ?_).trans ((r2 ha0).trans (by exact_mod_cast h g))
    rcases hO with hO | hO
    · exact Or.inl hO
    · refine Or.inr (lt_of_le_of_lt ?_ hO)
      exact mul_le_mul_of_nonneg_right h_step_2695
        (by have := aux_le_lem_3525 (aux_sym_42 O t); have := aux_le_lem_3525 (aux_sym_42 O y); linarith)
  · refine (Set.encard_le_encard fun O hO => ?_).trans ((aux_sym_1252 h_step_47264).trans (by exact_mod_cast h g))
    simp only [Set.mem_ofPred_eq] at hO ⊢
    refine lt_of_le_of_lt ?_ hO
    exact mul_le_mul_of_nonneg_right h_step_2695 (by have := aux_le_lem_3525 (aux_sym_42 O a); linarith)

private theorem aux_lem_2909 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : polyDef_181 G) :
    polyDef_181 G' := by
  intro k K _ _ _ _ P t y n hC hM hD
  obtain ⟨h1, h2⟩ := hP k K P t y n hC hM hD
  refine ⟨fun hp => (h1 hp).trans ?_, h2.trans (h n)⟩
  gcongr
  exact_mod_cast h n

private theorem aux_lem_25806 {F : Type} [Field F] {w : AbsoluteValue F ℝ} {N N' : ℕ} {x : F} {B B' : ℝ} (hN : N ≤ N')
    (hB : B ≤ B') (hB0 : 0 ≤ B) (h : auxDef_4924 w N x B) : auxDef_4924 w N' x B' := by
  refine ⟨h.1.trans ?_, fun hw => (h.2 hw).trans hB⟩
  exact mul_le_mul (by exact_mod_cast hN) hB hB0 (Nat.cast_nonneg _)

private theorem aux_lem_11534 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : numberFieldPolyFinsetDef_6 G) : numberFieldPolyFinsetDef_6 G' := by
  intro F K _ _ _ _ 𝓑 P y g H hS
  have H0 : 0 ≤ H := (aux_le_lem_986 P).trans hS.height_le
  have h_step_2695 : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  obtain ⟨Ξ, S, hcard, h_step_53136, hSc, h_step_7688⟩ := hP F K 𝓑 P y g H hS
  refine ⟨Ξ, S, hcard.trans (h g), fun u hu => ⟨(h_step_53136 u hu).1, aux_lem_21971 (h g)
    (mul_le_mul_of_nonneg_right h_step_2695 (by linarith)) (h_step_53136 u hu).2⟩,
    fun c hc => ⟨(hSc c hc).1, (hSc c hc).2.trans (mul_le_mul_of_nonneg_right h_step_2695 (by linarith))⟩, ?_⟩
  intro O H' hPl aux_sym_6589 w
  obtain ⟨ha, hb⟩ := h_step_7688 O H' hPl aux_sym_6589 w
  refine ⟨fun ν hν hc => ?_, hb⟩
  obtain ⟨u, hu, hu'⟩ := ha ν hν hc
  refine ⟨u, hu, fun a => aux_lem_25806 (h g) ?_ ?_ (hu' a)⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hν (h g)) (AbsoluteValue.nonneg _ _)
  · exact mul_nonneg (pow_nonneg (by linarith) _) (AbsoluteValue.nonneg _ _)

private theorem le_of_number_field_lem_86 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem le_of_number_field_poly_lem {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ aux_decl_136 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_of_number_field_lem_86 _

private theorem of_number_field_lem_3 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (hr : aux_sym_96 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_30459, hBc, he⟩ := hr
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_14542.trans hg,
    fun i j => (h_step_30459 i j).trans hH, fun j => (hBc j).trans hH, he⟩

private theorem aux_lem_1728 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : numberFieldMvpolyPolyDef_4 G) : numberFieldMvpolyPolyDef_4 G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g D₀ H q P z hS hPl hN hE v aux_sym_6589
  exact hP F K 𝓑 P₀ y g D₀ H q P z hS hPl hN hE v fun e he D h1 h2 => aux_sym_6589 e he D h1 (h2.trans (h _))

private theorem aux_lem_32245 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : numberFieldPolyCardDef_3 G) :
    numberFieldPolyCardDef_3 G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE e he D β
  have hH : 0 ≤ 1 + H := by linarith [hS.height_le, le_of_number_field_poly_lem P₀]
  exact (hP F K 𝓑 P₀ y g H q P z hS hPl hN hE e he D β).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) hH)

private theorem aux_lem_16494 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : numberFieldPolyFinsetDef_9 G) :
    numberFieldPolyFinsetDef_9 G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE
  have hH : 0 ≤ 1 + H := by linarith [hS.height_le, le_of_number_field_poly_lem P₀]
  obtain ⟨Γ, hc, hR, hV⟩ := hP F K 𝓑 P₀ y g H q P z hS hPl hN hE
  refine ⟨Γ, hc.trans (h g), fun f hf => of_number_field_lem_3 (hR f hf) (h g)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) hH), ?_⟩
  intro M _ _ _ x k D L S hM hx hD hL hT e he β
  exact S.mono _ _ _ _ _ le_rfl (h _) (hV M x k D L S hM hx ((h _).trans hD) hL hT e he β)

private theorem le_of_number_field_lem_6 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem le_of_number_field_poly_lem_8 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ aux_decl_136 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_of_number_field_lem_6 _

private theorem aux_lem_3016 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : numberFieldDerivationPolyDef_3 G) : numberFieldDerivationPolyDef_3 G' := by
  intro N Q err h_step_43326 F K _ _ _ _ P₀ t y D g g' H A M φ _ _ _ _ _ P q Φ 𝒰 S T hM hD aux_sym_8921 hH hq hcard h_step_10557 h𝒰 hS hg'
    hQ hT
  obtain ⟨x, z, hx, hz, hu, h_step_53136⟩ := hP N Q err h_step_43326 F K P₀ t y D g g' H A M φ P q Φ 𝒰 S T hM hD aux_sym_8921 hH hq hcard
    h_step_10557 h𝒰 hS ((h g).trans hg') hQ (lt_of_le_of_lt (by exact_mod_cast h (g + N g')) hT)
  refine ⟨x, z, hx, hz, hu, fun Ξ h_step_4223 h_step_13328 => ?_⟩
  have hS' := h_step_53136 Ξ h_step_4223 h_step_13328
  have hX : 0 ≤ 1 + H + ∑ i, (ht (aux_sym_42 (x i) t) + ht (aux_sym_42 (x i) y)) := by
    have h0 : 0 ≤ H := (le_of_number_field_poly_lem_8 P₀).trans hH
    have : 0 ≤ ∑ i, (ht (aux_sym_42 (x i) t) + ht (aux_sym_42 (x i) y)) :=
      Finset.sum_nonneg fun i _ => add_nonneg (le_of_number_field_lem_6 _) (le_of_number_field_lem_6 _)
    linarith
  have hle : (G g : ℝ) * (1 + H + ∑ i, (ht (aux_sym_42 (x i) t) + ht (aux_sym_42 (x i) y))) / (g' + 1) +
      max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) ≤
      (G' g : ℝ) * (1 + H + ∑ i, (ht (aux_sym_42 (x i) t) + ht (aux_sym_42 (x i) y))) / (g' + 1) +
      max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) := by
    gcongr
    exact_mod_cast h g
  exact fun a b ha hb hw => (hS' a b ha hb hw).trans hle

private theorem aux_lem_3420 {G G' : ℕ → ℕ} (hpos : ∀ b, 0 < G b) (h : ∀ b, G b ≤ G' b)
    (hP : numberFieldPolyMatrixDef G) : numberFieldPolyMatrixDef G' := by
  intro F K _ _ _ _ 𝓑 y H B q M _ _ P j o a₀ a₁ x z hC hS ho hM hPl hE aux_sym_6395 h_step_35907 aux_sym_8683
  obtain ⟨P', t', y', hm, hd, hh⟩ := hP F K 𝓑 y H B q M P j o a₀ a₁ x z hC hS ho hM hPl hE aux_sym_6395 h_step_35907 aux_sym_8683
  refine ⟨P', t', y', hm, hd, ?_⟩
  by_cases hB : 0 ≤ 1 + B
  · exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) hB)
  · exfalso
    have h0 := le_of_number_field_poly_lem_8 P'
    have hg : (0 : ℝ) < G (aux_sym_2928 F K) := by exact_mod_cast hpos _
    have : (G (aux_sym_2928 F K) : ℝ) * (1 + B) < 0 := mul_neg_of_pos_of_neg hg (by linarith)
    linarith

private theorem aux_lem_13379 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : numberFieldAlgHomDef_21 G) :
    numberFieldAlgHomDef_21 G' := by
  intro F₀ F K _ _ _ _ _ _ _ P t y g hC hD hM
  obtain ⟨K₀, aux_sym_7635, aux_sym_4725, t₀, y₀, B, h1, h2, h3, hB, h5, aux_sym_10106⟩ := hP F₀ F K P t y g hC hD hM
  exact ⟨K₀, aux_sym_7635, aux_sym_4725, t₀, y₀, B, h1, h2, h3, hB.trans (by exact_mod_cast h g), h5, aux_sym_10106⟩

private theorem log_le_of_number_field_lem_5 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs h
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := Int.cast_le.mpr h1
  simpa [Int.cast_abs] using h2

private theorem aux_lem_28468 {N N' : ℕ → ℕ} {Q : ℕ → ℕ → Prop} {err err' : ℕ → ℕ → ℝ → ℝ}
    (hN : ∀ g, N g ≤ N' g) (h_step_1806 : ∀ g d L, 0 ≤ L → err g d L ≤ err' g d L) (hP : cardDef_46 N Q err) :
    cardDef_46 N' Q err' := by
  intro g Z σ ν _ _ _ _ _ ρ hcard hB F _ _ hQ z T hV hD
  have hD' : AuxNs235 (N g) T := fun H hH aux_sym_8921 => hD H hH (aux_sym_8921.trans (hN g))
  obtain ⟨p, hp, hs⟩ := hP g Z σ ν ρ hcard hB F hQ z T hV hD'
  refine ⟨p, hp, fun a b ha hb => (hs a b ha hb).trans ?_⟩
  have := h_step_1806 g (finrank ℚ F) _ (log_le_of_number_field_lem_5 F)
  linarith

private theorem aux_lem_16447 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : auxDef_1089 G) : auxDef_1089 G' := by
  refine aux_lem_28468 h (fun g d L hL => ?_) hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (by linarith)

private theorem aux_lem_27717 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : auxDef_8823 G) :
    auxDef_8823 G' := by
  refine aux_lem_28468 h (fun g d L _ => ?_) hP
  have : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  linarith

private theorem aux_lem_14669 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : intermediateFieldNumberFieldFinrankDef_5 G) :
    intermediateFieldNumberFieldFinrankDef_5 G' := by
  intro F _ _
  obtain ⟨h1, h2⟩ := hP F
  refine ⟨fun T H hT hH hx => (h1 T H hT hH hx).trans ?_, fun H => (h2 H).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (by linarith)
  · exact_mod_cast h _

private theorem log_le_lem_338 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := NumberField.discr_ne_zero F
    exact_mod_cast Int.one_le_abs this
  linarith [Real.log_nonneg h]

private theorem aux_lem_29000 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : numberFieldPolyFinrankDef_41 G) :
    numberFieldPolyFinrankDef_41 G' := by
  intro F _ _ K _ _ hC hg h_step_31441
  obtain ⟨P, t, y, hM, hD, hH⟩ := hP F K hC hg (lt_of_le_of_lt (by exact_mod_cast h _) h_step_31441)
  refine ⟨P, t, y, hM, ⟨hD.1.trans (h _), fun i => (hD.2 i).trans (h _)⟩, hH.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (log_le_lem_338 F)

private theorem aux_lem_3176 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : numberFieldFinrankDef_15 G) :
    numberFieldFinrankDef_15 G' := by
  intro F _ _ K _ _ hC hg
  exact (hP F K hC hg).trans (by exact_mod_cast h _)

private theorem aux_lem_13463 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : numberFieldPolyFinrankDef_11 G) :
    numberFieldPolyFinrankDef_11 G' := by
  intro n F _ _ K _ _ P t y h1 h2 h3 h4 h5
  exact (hP n F K P t y h1 h2 h3 h4 h5).trans (by exact_mod_cast h _)

public theorem aux_lem_25634 : auxDef_4075 := by
  intro h_step_27164 h_step_26909 h_step_22745 h_step_39906 hKr h_step_33883 h_step_36822 aux_sym_1388 h_step_3812 h_step_24194 aux_sym_812 hRE h_step_49295 hSE h_step_36498 h_step_40086 h_step_20001 h_step_49856 hFE h_step_31046 hBN h_step_43054 h_step_21301 h_step_8321
    hAB h_step_40227 h_step_29359 h_step_5656 h_step_31911 h_step_266 h_step_42658 h_step_18731 h_step_5674 h_step_41414 h_step_13111 h_step_6946 h_step_20927 aux_sym_10652 hNF h_step_38920 h_step_48923 h_step_52281 h_step_41714 h_step_52900 hNM aux_sym_7648 hKW hUS h_step_53664 h_step_33826 G G' aux_sym_5952
  obtain ⟨hG, h_step_33590⟩ := aux_sym_5952
  have h_step_26389 : mvpolyCardCoeffDef_3 := h_step_40227 h_step_39906
  have h_step_35283 : powerSeriesCoeffDef := h_step_29359 h_step_39906
  have h_step_34158 : numberFieldDerivationDef_4 := h_step_266 h_step_22745
  have h_step_29229 : aux_decl_755 aux_decl_521 := h_step_42658 hSE h_step_49295
  obtain ⟨-, -, h_step_25533, h_step_42636, -, -, -, h_step_46528, h_step_4698, h_step_110, -⟩ := h_step_27164 G hG
  obtain ⟨-, -, h_step_12760, -, -, -, -, -, h_step_27061, h_step_29026, -⟩ := h_step_27164 (aux_sym_1727 G) h_step_25533
  obtain ⟨-, -, -, h_step_34938, -, -, -, h_step_24272, h_step_45642, -, -⟩ := h_step_27164 (aux_sym_1727 (aux_sym_1727 G)) h_step_12760
  have h_step_17825 : Lift G G^[99 ^ 1] := by
    have h := h_step_46528 0 1 (by norm_num)
    rwa [pow_zero, Function.iterate_one] at h
  have aux_sym_11004 : Lift G^[99 ^ 1] G^[99 ^ 2] := h_step_46528 1 2 (by norm_num)
  have h_step_11482 : Lift G^[99 ^ 2] G^[99 ^ 3] := h_step_46528 2 3 (by norm_num)
  have aux_sym_4613 : ∀ b, G^[99 ^ 1] b ≤ G^[99 ^ 2] b := fun b => h_step_42636 _ _ b b (by norm_num) le_rfl
  have h_step_1854 : ∀ b, G^[99 ^ 1] b ≤ aux_sym_1727 G b := fun b => h_step_4698 1 (by norm_num) b
  have h_step_43788 : ∀ b, G^[99 ^ 2] b ≤ aux_sym_1727 G b := fun b => h_step_4698 2 (by norm_num) b
  have h_step_35661 : ∀ b, G^[99 ^ 3] b ≤ aux_sym_1727 G b := fun b => h_step_4698 3 (by norm_num) b
  have h_step_4693 : ∀ b, G b ≤ aux_sym_1727 G b := fun b => by
    have h := h_step_4698 0 (by norm_num) b
    rwa [pow_zero, Function.iterate_one] at h
  have h_step_30099 : AuxNs156 1 G (aux_sym_1727 G) := by
    have h := h_step_110 1 0
    rwa [Nat.add_zero, Function.iterate_one] at h
  have h_step_41193 : AuxNs156 1 (aux_sym_1727 G) (aux_sym_1727 (aux_sym_1727 G)) := by
    have h := h_step_29026 1 0
    rwa [Nat.add_zero, Function.iterate_one] at h
  have h_step_52780 : ∀ b, aux_sym_1727 G b ≤ aux_sym_1727 (aux_sym_1727 G) b := fun b => by
    have h := h_step_27061 0 (by norm_num) b
    rwa [pow_zero, Function.iterate_one] at h
  have h_step_37311 : Lift (aux_sym_1727 (aux_sym_1727 G)) (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 1] := by
    have h := h_step_24272 0 1 (by norm_num)
    rwa [pow_zero, Function.iterate_one] at h
  have h_step_6412 : Lift (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 1] (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 2] := h_step_24272 1 2 (by norm_num)
  have h_step_49410 : Lift (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 2] (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 3] := h_step_24272 2 3 (by norm_num)
  have h_step_48138 : ∀ b, aux_sym_1727 (aux_sym_1727 G) b ≤ (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 1] b := fun b => by
    have h := h_step_34938 1 (99 ^ 1) b b (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have h_step_5838 : ∀ b, aux_sym_1727 (aux_sym_1727 G) b ≤ (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 2] b := fun b => by
    have h := h_step_34938 1 (99 ^ 2) b b (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have aux_sym_7858 : aux_sym_1727^[3] G = aux_sym_1727 (aux_sym_1727 (aux_sym_1727 G)) := rfl
  have h_step_55709 : ∀ b, aux_sym_1727 (aux_sym_1727 (aux_sym_1727 G)) b ≤ G' b := fun b => by
    have h := (h_step_110 3 2).2 b
    rw [aux_sym_7858] at h
    exact h.trans (h_step_33590 b)
  have h_step_49453 : ∀ b, (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 2] b ≤ G' b := fun b => (h_step_45642 2 (by norm_num) b).trans (h_step_55709 b)
  have h_step_50871 : ∀ b, (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 3] b ≤ G' b := fun b => (h_step_45642 3 (by norm_num) b).trans (h_step_55709 b)
  have h_step_17838 : auxDef_8623 G^[99 ^ 1] := h_step_18731 h_step_22745 G _ h_step_17825
  have h_step_3467 : powerSeriesCardCoeffDef G^[99 ^ 1] := h_step_5656 h_step_39906 G _ h_step_17825
  have h_step_9166 : mvpolyPolyPowerSeriesDef G^[99 ^ 1] := aux_sym_10652 G _ h_step_17825
  have h_step_36161 : intermediateFieldNumberFieldFinrankDef_5 G^[99 ^ 1] := h_step_13111 G _ h_step_17825
  have h_step_33063 : polyDef_181 G^[99 ^ 1] := h_step_6946 aux_sym_812 G _ h_step_17825
  have h_step_37278 : numberFieldAlgHomDef_21 G^[99 ^ 1] := h_step_20927 h_step_22745 aux_sym_1388 h_step_3812 h_step_24194 G _ h_step_17825
  have h_step_41276 : numberFieldPolyMatrixDef G^[99 ^ 1] := hNM h_step_22745 h_step_49295 h_step_29229 G _ h_step_17825
  have h_step_29731 : numberFieldPolyFinsetDef_6 G^[99 ^ 2] := h_step_41414 h_step_22745 h_step_49295 _ _ aux_sym_11004 h_step_17838
  have aux_sym_10366 : numberFieldPolyDef_12 G^[99 ^ 2] := h_step_38920 h_step_22745 _ _ aux_sym_11004 h_step_17838
  have h_step_9573 : numberFieldMvpolyPolyDef_4 G^[99 ^ 2] := hNF hKr hAB h_step_49295 h_step_43054 h_step_22745 _ _ aux_sym_11004 h_step_17838 h_step_9166
  have h_step_35902 : numberFieldPolyFinsetDef_9 G^[99 ^ 2] :=
    h_step_52281 h_step_36498 h_step_40086 h_step_34158 h_step_20001 h_step_49856 hFE h_step_31046 hBN h_step_43054 h_step_39906 h_step_26389 h_step_35283 _ _ aux_sym_11004 h_step_17838 h_step_3467
  have h_step_41839 : numberFieldDerivationPolyDef_3 G^[99 ^ 2] := h_step_41714 h_step_22745 h_step_34158 h_step_26909 _ _ aux_sym_11004 h_step_17838
  have aux_sym_5127 : auxDef_8623 G^[99 ^ 2] := aux_lem_7264 aux_sym_4613 h_step_17838
  have h_step_6916 : numberFieldPolyCardDef_3 G^[99 ^ 3] := h_step_48923 h_step_22745 _ _ h_step_11482 aux_sym_5127 aux_sym_10366
  have h_step_50183 : mvpolyFinsetCardDef_5 (aux_sym_1727 G) := h_step_31911 h_step_27164 h_step_39906 h_step_26389 G _ h_step_30099
  have h_step_12613 : auxDef_8623 (aux_sym_1727 G) := aux_lem_7264 h_step_1854 h_step_17838
  have h_step_23443 : numberFieldPolyFinsetDef_6 (aux_sym_1727 G) := aux_lem_11534 h_step_43788 h_step_29731
  have h_step_22607 : numberFieldMvpolyPolyDef_4 (aux_sym_1727 G) := aux_lem_1728 h_step_43788 h_step_9573
  have h_step_29776 : numberFieldPolyCardDef_3 (aux_sym_1727 G) := aux_lem_32245 h_step_35661 h_step_6916
  have h_step_5821 : numberFieldPolyFinsetDef_9 (aux_sym_1727 G) := aux_lem_16494 h_step_43788 h_step_35902
  have h_step_36450 : numberFieldPolyMatrixDef_6 (aux_sym_1727 (aux_sym_1727 G)) :=
    h_step_52900 h_step_27164 h_step_22745 h_step_36498 h_step_34158 h_step_43054 h_step_49295 h_step_21301 h_step_8321 h_step_39906 h_step_26389 h_step_26909 _ _ h_step_41193 h_step_12613 h_step_23443 h_step_22607 h_step_29776 h_step_5821 h_step_50183
  have h_step_14095 : numberFieldPolyDef_5 (aux_sym_1727 (aux_sym_1727 G)) := h_step_5674 h_step_27164 hRE aux_sym_812 h_step_49295 _ _ h_step_41193 h_step_12613
  have h_step_53593 : auxDef_8623 (aux_sym_1727 (aux_sym_1727 G)) := aux_lem_7264 h_step_52780 h_step_12613
  have h_step_49595 : numberFieldPolyFinsetDef_6 (aux_sym_1727 (aux_sym_1727 G)) := aux_lem_11534 h_step_52780 h_step_23443
  have h_step_24042 : numberFieldDerivationPolyDef_3 (aux_sym_1727 (aux_sym_1727 G)) := aux_lem_3016 (fun b => (h_step_43788 b).trans (h_step_52780 b)) h_step_41839
  have h_step_55469 : ∀ b, 0 < G^[99 ^ 1] b := fun b => by
    have h1 : G b ≤ G^[99 ^ 1] b := by
      have h := h_step_42636 1 (99 ^ 1) b b (by norm_num) le_rfl
      rwa [Function.iterate_one] at h
    exact lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (hG.2 b)) h1
  have h_step_10925 : numberFieldPolyMatrixDef (aux_sym_1727 (aux_sym_1727 G)) :=
    aux_lem_3420 h_step_55469 (fun b => (h_step_1854 b).trans (h_step_52780 b)) h_step_41276
  have aux_sym_5477 : numberFieldPolyFinrankDef_2 (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 1] := hKW h_step_22745 h_step_49295 h_step_36498 _ _ h_step_37311 h_step_53593 h_step_14095 h_step_24042 h_step_36450 h_step_10925
  have aux_sym_4504 : numberFieldPolyFinrankDef_33 (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 1] := aux_sym_7648 h_step_22745 h_step_49295 _ _ h_step_37311 h_step_53593 h_step_14095 h_step_49595 h_step_24042
  have h_step_42405 : ∀ b, G b ≤ (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 1] b := fun b =>
    ((h_step_4693 b).trans (h_step_52780 b)).trans (h_step_48138 b)
  have h_step_36869 : ∀ b, G^[99 ^ 1] b ≤ (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 1] b := fun b =>
    ((h_step_1854 b).trans (h_step_52780 b)).trans (h_step_48138 b)
  constructor
  · intro h_step_14129
    have US := hUS h_step_33883 _ _ h_step_6412 aux_sym_4504 aux_sym_5477 (aux_lem_16447 h_step_42405 h_step_14129)
    exact aux_lem_29000 h_step_49453 US
  · intro h_step_19054
    have h_step_7632 := h_step_53664 h_step_22745 h_step_33883 h_step_36822 _ _ h_step_6412 (aux_lem_14669 h_step_36869 h_step_36161) (aux_lem_13379 h_step_36869 h_step_37278) aux_sym_4504 aux_sym_5477
      (aux_lem_27717 h_step_42405 h_step_19054)
    have h_step_46431 : ∀ b, G^[99 ^ 1] b ≤ (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 2] b := fun b =>
      ((h_step_1854 b).trans (h_step_52780 b)).trans (h_step_5838 b)
    have AuxStruct134 := h_step_33826 _ _ h_step_49410 (aux_lem_2909 h_step_46431 h_step_33063) h_step_7632
    exact ⟨aux_lem_3176 h_step_49453 h_step_7632, aux_lem_13463 h_step_50871 AuxStruct134⟩

end AuxNs3019.AuxNs6255
