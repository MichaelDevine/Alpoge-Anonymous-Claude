module
public import Proofs.MatrixLinear.PolynomialRingsNs1850SumMem848
public import Proofs.WittSubspace.PolynomialRingsNs1850FinPlaceNe
public import Proofs.WittSubspace.PolynomialRingsNs1850FinPlaceEq
import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1850
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm GeneratedCotangent GeneratedCotangent.PolynomialRingsNs1850

private theorem fin_place_eq_lem_30 {F : Type} [Field F] [NumberField F] (θ : F) :
    (Function.mulSupport fun w : FinitePlace F => max 1 (w θ)).Finite := by
  by_cases h0 : θ = 0
  · simp [h0]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h0) fun w hw => ?_
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1, max_self])

private theorem witt_subspace_le_lem_978 (r g n : ℕ) (t : ℝ) :
    1 ≤ (((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 t ^ g) ^ n :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by have := r.cast_nonneg (α := ℝ); linarith) (one_le_pow₀ one_le_two))
    (one_le_pow₀ (le_max_left _ _)))

private theorem fin_place_log_height_le_of_inf_place_log_lem {F : Type} [Field F] [NumberField F] {r g n m : ℕ} (hr : r + 1 ≤ m)
    (hn : n ≤ m) (hg : g ≤ m) (θ : F) :
    ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) +
      ∑ᶠ w : FinitePlace F, Real.log (max 1 (w θ) ^ (g * n)) ≤
      2 * (m + 1) ^ 2 * (finrank ℚ F + logHeight₁ θ) := by
  have h_ne_zero_hyp_1368 : (0 : ℝ) < r + 1 := by positivity
  have hB0 : (0 : ℝ) < 2 ^ (g + 1) := by positivity
  have hc0 : 0 ≤ Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2 := by
    have h1 : 0 ≤ Real.log ((r : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have abs_eq_lem_1044 : Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2 ≤ 2 * m := by
    have h1 := Real.log_le_sub_one_of_pos h_ne_zero_hyp_1368
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have h3 : ((r : ℝ) + 1) ≤ m := by exact_mod_cast hr
    have h4 : (g : ℝ) ≤ m := by exact_mod_cast hg
    have h5 : (0 : ℝ) ≤ g := g.cast_nonneg
    nlinarith
  have h_log_le_hyp_1004 : ∀ w : InfinitePlace F,
      Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) =
        n * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) + (n * g) * Real.posLog (w θ) := by
    intro w
    have hw0 : 0 ≤ w θ := by rw [InfinitePlace.coe_apply]; exact w.1.nonneg θ
    have h1 : (0 : ℝ) < max 1 (w θ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [Real.log_pow, Real.log_mul (mul_pos h_ne_zero_hyp_1368 hB0).ne' (pow_pos h1 g).ne',
      Real.log_mul h_ne_zero_hyp_1368.ne' hB0.ne', Real.log_pow, Real.log_pow,
      ← Real.posLog_eq_log_max_one hw0]
    push_cast
    ring
  have hsum : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) =
      n * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) * finrank ℚ F +
        (n * g) * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w θ) := by
    simp_rw [h_log_le_hyp_1004]
    rw [← hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hsupp : Function.HasFiniteSupport fun w : FinitePlace F => Real.posLog (w θ) := by
    refine (fin_place_eq_lem_30 θ).subset fun w hw => ?_
    have hw0 : 0 ≤ w θ := by rw [FinitePlace.coe_apply]; exact w.1.nonneg θ
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h
    exact hw (by rw [Real.posLog_eq_log_max_one hw0, h, Real.log_one])
  have hB : ∑ᶠ w : FinitePlace F, Real.log (max 1 (w θ) ^ (g * n)) =
      ((g * n : ℕ) : ℝ) * ∑ᶠ w : FinitePlace F, Real.posLog (w θ) := by
    rw [mul_finsum' _ _ hsupp]
    refine finsum_congr fun w => ?_
    have hw0 : 0 ≤ w θ := by rw [FinitePlace.coe_apply]; exact w.1.nonneg θ
    rw [Real.log_pow, ← Real.posLog_eq_log_max_one hw0]
  have hH := NumberField.logHeight₁_eq θ
  have hA1 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w θ) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hB1 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w θ) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
  have hg' : (g : ℝ) ≤ m := by exact_mod_cast hg
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hg0 : (0 : ℝ) ≤ g := g.cast_nonneg
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hconst : (n : ℝ) * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) ≤ 2 * (m + 1) ^ 2 := by
    nlinarith
  have hng : (n : ℝ) * g ≤ 2 * (m + 1) ^ 2 := by nlinarith
  have hconst' := mul_le_mul_of_nonneg_right hconst core_arithmetic_exists_lem_828
  have h_eq_hyp_3378 := mul_le_mul_of_nonneg_right hng (add_nonneg hA1 hB1)
  rw [hA, hB, hH]
  push_cast
  nlinarith

theorem witt_subspace_prop_of_mvpoly_poly_lem_136 {G : ℕ → ℕ} (h_step_hyp_39358 : IsMvpolyPolyInfPlaceNeZeroPred4 G (wittSubspaceDef_390 G)) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {r : ℕ} {h_step_hyp_20042 : Type} [Fintype h_step_hyp_20042]
    {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} (ω : PolynomialRingsNs1216 ρ) (hD : LogCotangent.PolynomialRingsNs1504 g θ ρ ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_coeff_ne_hyp : z o = 1) (ho : ω.Λ o = ∅)
    (hz : ∀ i, aeval z (ρ i) = 0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x) (m : ℕ)
    (hm : ∀ i ∉ T, Bounded2 m (mvpoly_poly_fld_6 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (h_step_hyp_11416 : ι) (hxc : ∀ l, x (wittSubspaceDef_1026 l) = z l) (h_step_hyp_17298 : x h_step_hyp_11416 = algebraMap k F θ)
    (hcov : ∀ i, i = h_step_hyp_11416 ∨ ∃ l, i = wittSubspaceDef_1026 l) (v : T → ι → F)
    (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0)
    (core_arithmetic_eq_lem_15176 : ∀ s, ∀ i ∉ T, ∑ j, v s j * aeval x (pderiv j (mvpoly_poly_fld_6 i)) = 0)
    (h_step_hyp_43026 : ∀ s, Arithmetic2.AmpleCotangent.Tangent2 ρ z (fun l => v s (wittSubspaceDef_1026 l))) {n : ℕ} (ν : Fin n ≃ T)
    (I₀ : Fin n → Fin ω.g) (hI₀ : mvpolyPolyDef_1394 ω.mvpolyPolyDef_616 z o v wittSubspaceDef_1026 ν I₀ ≠ 0)
    (artin_galois_exists_of_submodule_matrix_lem : ¬ Exceptional (G (EffectiveForm.coreArithmeticDef_938 G m)) fun t : T => x t) :
    logHeight (mvpolyPolyDef_1394 ω.mvpolyPolyDef_616 z o v wittSubspaceDef_1026 ν) ≤
      1 / ((EffectiveForm.coreArithmeticDef_938 G m : ℝ) + 1) *
          (5 * m * ∑ l, logHeight₁ (z l) + logHeight₁ (algebraMap k F θ) + m ^ 2 * finrank ℚ F) +
        wittSubspaceDef_390 G (EffectiveForm.coreArithmeticDef_938 G m) (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) +
        2 * (m + 1) ^ 2 * (finrank ℚ F + logHeight₁ (algebraMap k F θ)) + ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z := by
  classical
  have hr : r + 1 ≤ m := hD.mvpolyPolyDef_616.artin_galois_le_lem_3206.trans hgm
  have hn : n ≤ m := by
    have h1 := Fintype.card_congr ν
    rw [Fintype.card_fin, Fintype.card_coe] at h1
    have h2 := T.card_le_univ
    omega
  choose a ha using fun w : InfinitePlace F =>
    matrix_linear_prop_lem_194 ω hD z o h_coeff_ne_hyp ho hz T x wittSubspaceDef_1026 v h_step_hyp_43026 ν I₀ hI₀ w.1
  choose b hb using fun w : FinitePlace F =>
    matrix_linear_prop_lem_194 ω hD z o h_coeff_ne_hyp ho hz T x wittSubspaceDef_1026 v h_step_hyp_43026 ν I₀ hI₀ w.1
  have hna : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w p q => FinitePlace.add_le w p q
  have hfin := fin_place_eq_lem_30 (algebraMap k F θ)
  have h_step_hyp_36616 := witt_subspace_prop_of_inf_place_fin_place_lem_34 (mvpolyPolyDef_1394 ω.mvpolyPolyDef_616 z o v wittSubspaceDef_1026 ν) I₀ hI₀
    (matrixDetDef_4 (absAbsDef_6 T x z) (absDef_472 T v wittSubspaceDef_1026 z)) (fun J t => absAbsDef_6 T x z (J t)) a b
    (fun w => (ha w).1) (fun w => (hb w).1) (fun w t => (hb w).2.1 t)
    (fun w : InfinitePlace F =>
      (((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w (algebraMap k F θ)) ^ g) ^ n)
    (fun w => witt_subspace_le_lem_978 r g n _) (fun w I => ((ha w).2.2.2 I).1)
    (fun w : FinitePlace F => max 1 (w (algebraMap k F θ)) ^ (g * n))
    (fun w => one_le_pow₀ (le_max_left _ _))
    (hfin.subset fun w hw => by
      simp only [Function.mem_mulSupport] at hw ⊢
      intro h; exact hw (by rw [h, one_pow]))
    (fun w I => ((hb w).2.2.2 I).2 (hna w))
  beta_reduce at h_step_hyp_36616
  have supp_coeff_le_of_mvpoly_poly_lem_80 := fin_place_ideal_norm_le_of_sum_lem ω z o h_coeff_ne_hyp ho
    (fun w : FinitePlace F => ∃ t, w (absAbsDef_6 T x z (b w t)) ≠ 1)
    (fun w hw => (hb w).2.2.1 (hna w) hw)
  have hsize : m + 3 ≤ EffectiveForm.coreArithmeticDef_938 G m := by
    unfold EffectiveForm.coreArithmeticDef_938
    have h1 : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    calc m + 3 ≤ 8 * (m + 1) ^ 3 := by omega
      _ ≤ 8 * (m + 1) ^ 3 * (EffectiveForm.coreArithmeticDef_2228 G m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h_card_hyp_162 : Fintype.card (T ⊕ PolynomialRingsStruct172 ι T r) ≤ EffectiveForm.coreArithmeticDef_938 G m := by
    rw [card_eq_lem_116 T r]
    have h1 : (r + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hr 2
    unfold EffectiveForm.coreArithmeticDef_938
    have h2 : (m + 1) ^ 2 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h3 : m + 2 * m ^ 2 ≤ 3 * (m + 1) ^ 2 := by nlinarith
    calc Fintype.card ι + 2 * (r + 1) ^ 2 ≤ 8 * (m + 1) ^ 3 := by omega
      _ ≤ 8 * (m + 1) ^ 3 * (EffectiveForm.coreArithmeticDef_2228 G m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  rcases h_step_hyp_39358 (EffectiveForm.coreArithmeticDef_938 G m) T (PolynomialRingsStruct172 ι T r) (mvpolyPolyAbsDef_44 T mvpoly_poly_fld_6 wittSubspaceDef_1026 z) h_card_hyp_162
      (fun i => (polynomial_rings_prop_of_mvpoly_poly_lem_918 T mvpoly_poly_fld_6 hm wittSubspaceDef_1026 z i).mono hsize) F (absAbsDef_6 T x z)
      (absDef_472 T v wittSubspaceDef_1026 z) (polynomial_rings_prop_of_mvpoly_poly_lem_562 T mvpoly_poly_fld_6 x hx wittSubspaceDef_1026 z hxc v hv1 core_arithmetic_eq_lem_15176) with hex | hfr
  · exact (artin_galois_exists_of_submodule_matrix_lem hex).elim
  have hF := hfr a b (fun w => (ha w).1) (fun w => (hb w).1)
  have hE := log_height_finrank_sum_le_lem_8 T x z wittSubspaceDef_1026 h_step_hyp_11416 hxc hcov hr
  rw [h_step_hyp_17298] at hE
  have h_exp_le_hyp_114 := mul_le_mul_of_nonneg_left hE
    (by positivity : (0 : ℝ) ≤ 1 / ((EffectiveForm.coreArithmeticDef_938 G m : ℝ) + 1))
  have hS := fin_place_log_height_le_of_inf_place_log_lem hr hn hgm (algebraMap k F θ)
  linarith

end Corollaries.LogCotangent.PolynomialRingsNs1850
