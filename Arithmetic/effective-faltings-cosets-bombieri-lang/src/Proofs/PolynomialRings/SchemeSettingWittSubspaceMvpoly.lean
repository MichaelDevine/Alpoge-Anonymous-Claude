module

public import Proofs.CoreArithmetic.SchemeSettingCoreArithmeticEqPart9

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open NumberField Module Arithmetic2.V.EffectiveForm

private lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial σ ℤ}
    (h : Bounded2 g P) : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} (he : e ≤ e') {t : σ → F}
    (h : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 he hb, hz⟩

private lemma discr_log_abs_le_lem_16 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private lemma abelian_heights_le_lem_446 (P : AbcStatement.Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) : 0 ≤ P.IsPrimeSpectrumIdealNormIdealLtPred4 y := by
  unfold AbcStatement.Pair.IsPrimeSpectrumIdealNormIdealLtPred4
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private lemma mono_le_lem_84 (h : IsPolynomialRingsExistsPred194) : Monotone (sumDef_120 h) := by
  intro a b hab
  unfold sumDef_120
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hab))

private lemma polynomial_rings_prop_lem_398 {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b) (h : IsCardExistsPred110 G) :
    IsCardExistsPred110 G' := by
  intro g K ι _ _ _ a n Y w hcard hind hw htop
  obtain ⟨J, matrix_eq_zero_lem_168, A, hA, hj⟩ := h g K ι a n Y w hcard hind hw htop
  refine ⟨J, matrix_eq_zero_lem_168.trans (hG g), A, hA, fun j => ?_⟩
  obtain ⟨hs, hx, hρ, hinv⟩ := hj j
  exact ⟨hs.trans (hG g), fun i => abelian_heights_prop_lem_178 (hG g) (hx i),
    fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (hG g) (hρ i), witt_subspace_prop_of_mvpoly_poly_lem_190 (hG g) hinv⟩

private lemma polynomial_rings_prop_lem_1782 {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b)
    (h : BombieriLangWith G) : BombieriLangWith G' := by
  unfold BombieriLangWith at h ⊢
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_eq_hyp_6070 F _ _ _ x hx hxb
  rcases h g k θ V b hb n m T f hθ hg ht hw hf h_eq_hyp_6070 F x hx hxb with h1 | h1
  · exact Or.inl (abelian_heights_prop_lem_178 (hG g) h1)
  · refine Or.inr (h1.trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG _) (discr_log_abs_le_lem_16 F)

private lemma polynomial_rings_prop_lem_1890 {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b)
    (h : PolynomialRingsNs264.LangVojtaWith G) : PolynomialRingsNs264.LangVojtaWith G' := by
  unfold PolynomialRingsNs264.LangVojtaWith PolynomialRingsNs264.IsWittSubspacePropPred18 at h ⊢
  intro g P T m f hb hQ hind F _ _ y hy
  rcases h g P T m f hb hQ hind F y hy with h1 | h1
  · exact Or.inl (abelian_heights_prop_lem_178 (hG g) h1)
  · refine Or.inr (h1.trans (add_le_add ?_ ?_))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG g) (abelian_heights_le_lem_446 P y)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG _) (discr_log_abs_le_lem_16 F)

theorem polynomial_rings_eq_lem_6302 : IsCoreArithmeticEqPred1602 := by
  intro polynomial_rings_eq_lem_148 hcp mvpoly_poly_supp_mem_lem_114 h_step_hyp_15108 h_step_hyp_38612 h_step_hyp_6916 h_step_hyp_50480 h_step_hyp_18276 hsmooth h_step_hyp_23658 h_step_hyp_63328 h_sum_hyp_218 matrix_linear_mem_lem_1702 diff_deriv_eq_lem_12
    sumDef_264 hreg h_step_hyp_57056 h_eq_hyp_9320 hjc hwe h_step_hyp_18768 h_integral_hyp_28
  refine ⟨h_step_hyp_38612 polynomial_rings_eq_lem_148 (h_step_hyp_15108 h_step_hyp_63328), fun h => ?_⟩
  obtain ⟨h_step_hyp_1546, -, h_step_hyp_57104⟩ := hwe
  obtain ⟨-, -, h_step_hyp_58076, -, -, -, -, -, h_eq_hyp_1886, -, -⟩ := h_eq_hyp_9320 _ h_step_hyp_1546
  have h_finrank_le_hyp_36 : ∀ b, MatrixLinearNs768.coreArithmeticDef_2840 b ≤ PolynomialRingsNs264.coreArithmeticDef_2072 b := fun b => by
    have := h_eq_hyp_1886 0 (Nat.zero_le _) b
    rw [pow_zero, Function.iterate_one] at this
    exact this
  let G₀ : ℕ → ℕ := fun b => PolynomialRingsNs264.coreArithmeticDef_2072 b + sumDef_120 h b
  have h_step_hyp_55074 : CoreArithmeticNs3170 G₀ := ⟨fun a b hab => add_le_add (h_step_hyp_58076.1 hab) (mono_le_lem_84 h hab),
    fun b => (h_step_hyp_58076.2 b).trans (Nat.le_add_right _ _)⟩
  obtain ⟨-, -, -, h_step_hyp_28920, -, -, -, hlift, h_step_hyp_46212, -, -⟩ := h_eq_hyp_9320 G₀ h_step_hyp_55074
  have hle : ∀ j, 1 ≤ j → ∀ b, G₀ b ≤ G₀^[j] b := fun j hj b => by
    have := h_step_hyp_28920 1 j b b hj le_rfl
    rwa [Function.iterate_one] at this
  have h_le_hyp_358 : ∀ j, 1 ≤ j → PolynomialRingsNs10.CoreArithmeticNs134 G₀^[j] := fun j hj =>
    (h_step_hyp_57104 _ fun b => (h_finrank_le_hyp_36 b).trans ((Nat.le_add_right _ _).trans (hle j hj b))).core_arithmetic_eq_lem_13418.1
  have h_step_hyp_24540 : PolynomialRingsNs10.CoreArithmeticNs134 G₀ :=
    (h_step_hyp_57104 _ fun b => (h_finrank_le_hyp_36 b).trans (Nat.le_add_right _ _)).core_arithmetic_eq_lem_13418.1
  have h_step_hyp_57258 : Lift G₀ G₀^[99] := ⟨h_step_hyp_55074, fun _ => le_rfl⟩
  have h_step_hyp_56548 : Lift G₀^[99] G₀^[99 ^ 2] := by
    have := hlift 1 2 (by norm_num)
    rwa [pow_one] at this
  have h_step_hyp_18032 : Lift G₀^[99 ^ 2] G₀^[99 ^ 3] := hlift 2 3 (by norm_num)
  have hres : IsCardExistsPred110 G₀^[99 ^ 2] :=
    h_step_hyp_18276 h_sum_hyp_218 polynomial_rings_eq_lem_148 h _ _ h_step_hyp_56548 (fun b => (Nat.le_add_left _ _).trans (hle 99 (by norm_num) b))
      (h_le_hyp_358 99 (by norm_num)) (h_step_hyp_18768 _ _ h_step_hyp_57258 h_step_hyp_24540) (h_step_hyp_50480 _ _ h_step_hyp_57258)
      (h_step_hyp_6916 polynomial_rings_eq_lem_148 _ _ h_step_hyp_57258)
  have hlv : PolynomialRingsNs264.LangVojtaWith G₀^[99 ^ 2] :=
    polynomial_rings_prop_lem_1890 (fun b => (Nat.le_add_right _ _).trans (hle _ (by norm_num) b)) h_integral_hyp_28.2.2.1
  have hbl : BombieriLangWith G₀^[99 ^ 3] :=
    h_step_hyp_23658 matrix_linear_mem_lem_1702 diff_deriv_eq_lem_12 sumDef_264 hsmooth hreg h_step_hyp_57056 _ _ h_step_hyp_18032 (h_le_hyp_358 _ (by norm_num)) hres hlv
  have hcomp : Computable G₀ := Primrec.nat_add.to_comp.comp h_integral_hyp_28.1 (mvpoly_poly_supp_mem_lem_114 hcp h)
  exact ⟨hjc G₀ hcomp, polynomial_rings_prop_lem_398 (fun b => h_step_hyp_46212 2 (by norm_num) b) hres,
    polynomial_rings_prop_lem_1782 (fun b => h_step_hyp_46212 3 (by norm_num) b) hbl⟩

end Arithmetic2.V.SchemeSetting
