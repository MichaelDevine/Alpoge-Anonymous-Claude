import Proofs.WittSubspace.WittSubspaceNs198Ideal198Part2
import Proofs.MatrixLinear.AllDegreesFormNormLe1156Part2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module WittSubspaceNs198

section Lemmas
variable {F : Type} [Field F] [NumberField F]

private lemma inf_place_log_le_lem {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have hB : 0 ≤ B := by
    have h0 := h (InfinitePlace.mk φ)
    rw [InfinitePlace.apply] at h0
    exact (norm_nonneg _).trans h0
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun ψ => ?_
  rw [canonicalEmbedding.apply_at]
  have h1 := h (InfinitePlace.mk ψ)
  rwa [InfinitePlace.apply] at h1

private lemma log_exp_abs_le_lem_14 (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (Real.exp_pos _).le
  · calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp (Real.posLog x) := Real.exp_le_exp.mpr (le_max_right _ _)

private lemma inf_place_exp_le_of_ideal_norm_lem_4 {D ε : ℝ} (hD : 2 * logDef_62 F + 5 ≤ D) (hε : 0 < ε)
    (J : Ideal (𝓞 F)) (matrix_eq_zero_lem_168 : J ≠ ⊥) (Z : InfinitePlace F → ℝ) (IsConvexMeasureExistsPred82 : ∀ w, 0 ≤ Z w)
    (hsum : Real.log (Ideal.absNorm J) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) ≤
        2 * finrank ℚ F * D) :
    ∃ a ∈ J, a ≠ 0 ∧ ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp (4 * D) ∧ w (a : F) * Z w ≤ ε := by
  obtain ⟨-, h_log_le_hyp_354, -, val_fld_3162⟩ := witt_subspace_le_lem_780 hD
  have hμ : 0 < finrankExpDef_4 F := by
    unfold finrankExpDef_4
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    positivity
  obtain ⟨p, hp⟩ : ∃ p : InfinitePlace F → ℝ,
      p = fun w => Real.posLog (Real.exp (4 * D) * Z w / ε) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : InfinitePlace F → ℝ,
      N = fun w => Real.exp (4 * D - p w - Real.log (3 * finrankExpDef_4 F)) := ⟨_, rfl⟩
  have h_le_hyp_1950 : ∀ w, 0 < N w := fun w => by rw [hN]; exact Real.exp_pos _
  have h_step_hyp_5782 : ∀ w, 3 * finrankExpDef_4 F * N w = Real.exp (4 * D - p w) := by
    intro w
    rw [hN]
    dsimp only
    rw [Real.exp_sub (4 * D - p w), Real.exp_log (by positivity)]
    field_simp
  have hp0 : ∀ w, 0 ≤ p w := fun w => by rw [hp]; exact Real.posLog_nonneg
  have h_lt_hyp_1466 : (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 := by
    simpa [FractionalIdeal.coeIdeal_eq_zero] using matrix_eq_zero_lem_168
  have h_inf_place_finrank_eq_hyp : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have val_fld_802 : 5 ≤ D := by linarith
  have h4 : 4 * Real.exp (4 * D) ≤ Real.exp (7 * D) := by
    have he : Real.exp (7 * D) = Real.exp (3 * D) * Real.exp (4 * D) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : (4 : ℝ) ≤ Real.exp (3 * D) := by
      have := Real.add_one_le_exp (3 * D); linarith
    rw [he]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  have h_eq_hyp_6708 : ∀ w, p w ≤ Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) := by
    intro w
    rw [hp]
    have h_eq_hyp_1896 := IsConvexMeasureExistsPred82 w
    apply Real.posLog_le_posLog
    · have : 0 ≤ Real.exp (4 * D) * Z w / ε := by positivity
      linarith
    · rw [div_le_div_iff₀ hε (by positivity)]
      have := mul_le_mul_of_nonneg_right h4 (mul_nonneg h_eq_hyp_1896 hε.le)
      nlinarith
  have hnorm : ((FractionalIdeal.absNorm (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℚ) : ℝ) ≤
      ∏ w, N w ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm]
    have h_le_hyp_5224 : (0 : ℝ) < Ideal.absNorm J := by
      exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using matrix_eq_zero_lem_168)
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ w, N w ^ w.mult = Real.exp (∑ w : InfinitePlace F,
        (w.mult : ℝ) * (4 * D - p w - Real.log (3 * finrankExpDef_4 F))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [hN]
      dsimp only
      rw [← Real.exp_nat_mul]
    rw [mvpoly_poly_tot_deg_le_lem_206]
    push_cast
    have matrix_linear_eq_lem_5150 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (4 * D - p w - Real.log (3 * finrankExpDef_4 F)) =
        finrank ℚ F * (4 * D - Real.log (3 * finrankExpDef_4 F)) - ∑ w : InfinitePlace F,
          (w.mult : ℝ) * p w := by
      rw [← h_inf_place_finrank_eq_hyp, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * p w ≤ ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h_eq_hyp_6708 w) (Nat.cast_nonneg _)
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    have h_eq_hyp_322 : 0 ≤ (finrank ℚ F : ℝ) * (2 * D - Real.log (3 * finrankExpDef_4 F)) :=
      mul_nonneg core_arithmetic_exists_lem_828 (by linarith)
    calc (Ideal.absNorm J : ℝ) = Real.exp (Real.log (Ideal.absNorm J)) := (Real.exp_log h_le_hyp_5224).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [matrix_linear_eq_lem_5150]; nlinarith)
  obtain ⟨u, hu, h_step_hyp_48842⟩ :=
    core_arithmetic_eq_lem_23668 F (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) N h_lt_hyp_1466 h_le_hyp_1950 hnorm
  obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu
  have hwa : ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp (4 * D - p w) := fun w => by
    rw [← h_step_hyp_5782]; exact (h_step_hyp_48842 w).2
  refine ⟨a, ha, ?_, fun w => ⟨?_, ?_⟩⟩
  · intro h0
    have polynomial_rings_lt_lem_158 : InfinitePlace F := Classical.arbitrary _
    have h1 := (h_step_hyp_48842 polynomial_rings_lt_lem_158).1
    rw [h0] at h1
    simp only [map_zero] at h1
    have := mul_pos hμ (h_le_hyp_1950 polynomial_rings_lt_lem_158)
    linarith
  · exact (hwa w).trans (Real.exp_le_exp.mpr (by linarith [hp0 w]))
  · have hx' : p w = Real.posLog (Real.exp (4 * D) * Z w / ε) := by rw [hp]
    have h1 : w (a : F) * Z w ≤ Real.exp (4 * D - p w) * Z w :=
      mul_le_mul_of_nonneg_right (hwa w) (IsConvexMeasureExistsPred82 w)
    have h2 : Real.exp (4 * D - p w) * Z w =
        (Real.exp (4 * D) * Z w / ε) * ε * Real.exp (- p w) := by
      rw [sub_eq_add_neg, Real.exp_add]; field_simp
    have h3 : (Real.exp (4 * D) * Z w / ε) * ε * Real.exp (- p w) ≤
        Real.exp (p w) * ε * Real.exp (- p w) := by
      rw [hx']
      gcongr
      exact log_exp_abs_le_lem_14 _
    have h5 : Real.exp (p w) * ε * Real.exp (- p w) = ε := by
      rw [mul_comm (Real.exp (p w)), mul_assoc, ← Real.exp_add]; simp
    linarith

private lemma inf_place_ideal_finrank_le_lem : idealDef_198 (0 : F) = ⊤ := by
  refine (Ideal.eq_top_iff_one _).2 ?_
  rw [witt_subspace_iff_lem_14]
  intro i
  exact ⟨0, by simp⟩

private lemma finrank_exp_le_of_inf_place_lem_2 {R ε D : ℝ} (hR : 0 < R) (hε : 0 < ε) {g y : F}
    (h : ArtinGaloisNs1000 R ε D g y) (w : InfinitePlace F) :
    w (g - y) ≤ ε / R * Real.exp (finrank ℚ F * D) := by
  obtain ⟨-, hb⟩ := h
  have hN : 0 ≤ Real.log (Ideal.absNorm (idealDef_198 y)) := Real.log_natCast_nonneg _
  have h_abs_hyp_36 : (w.mult : ℝ) * Real.posLog (R * w (g - y) / ε) ≤
      ∑ v : InfinitePlace F, v.mult * Real.posLog (R * v (g - y) / ε) :=
    Finset.single_le_sum
      (f := fun v : InfinitePlace F => (v.mult : ℝ) * Real.posLog (R * v (g - y) / ε))
      (fun v _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ w)
  have matrix_linear_eq_lem_8968 : Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D := by
    have h1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h0 := Real.posLog_nonneg (x := R * w (g - y) / ε)
    nlinarith
  have hx0 : 0 ≤ w (g - y) := apply_nonneg w _
  rcases hx0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hq : 0 < R * w (g - y) / ε := by positivity
    have diff_on_diff_exists_lem_8 : Real.log (R * w (g - y) / ε) ≤ finrank ℚ F * D := by
      rw [Real.posLog_apply] at matrix_linear_eq_lem_8968
      exact le_trans (le_max_right _ _) matrix_linear_eq_lem_8968
    have matrix_linear_eq_lem_5150 : R * w (g - y) / ε ≤ Real.exp (finrank ℚ F * D) := by
      rw [← Real.exp_log hq]; exact Real.exp_le_exp.2 diff_on_diff_exists_lem_8
    rw [div_le_iff₀ hε] at matrix_linear_eq_lem_5150
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    nlinarith

private lemma inf_place_finrank_le_of_ideal_norm_lem_2 {R ε D : ℝ} (hR : 0 < R) (hε : 0 < ε) (t : Finset F) (y : F → F)
    (ht : ∀ u ∈ t.powerset, ArtinGaloisNs1000 R ε D (∑ g ∈ u, g) (∑ g ∈ u, y g))
    (V : InfinitePlace F → ℝ) (hV : ∀ w, V w = 0 ∨ ∃ g ∈ t, 0 ≤ V w ∧ V w ≤ w (g - y g)) :
    Real.log (Ideal.absNorm (t.inf fun g => idealDef_198 (y g))) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (R * V w / (2 * ε)) ≤ 2 * finrank ℚ F * D := by
  have hN : (0 : ℝ) < 2 ^ t.card := by positivity
  have h_ideal_norm_ideal_le_hyp_10 : (2 : ℝ) ^ t.card * Real.log (Ideal.absNorm (t.inf fun g => idealDef_198 (y g))) ≤
      2 * ∑ u ∈ t.powerset, Real.log (Ideal.absNorm (idealDef_198 (∑ g ∈ u, y g))) := by
    have hle := card_sum_prod_le_lem_12 t y 0
    simp only [zero_add] at hle
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
    simp only [map_pow, map_prod] at hdvd
    have mvpoly_poly_tot_deg_le_lem_206 : (∏ u ∈ t.powerset, Ideal.absNorm (idealDef_198 (∑ g ∈ u, y g)) ^ 2) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro u hu
      exact pow_ne_zero _ fun h => (ht u hu).1 (Ideal.absNorm_eq_zero_iff.1 h)
    have hpos := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero mvpoly_poly_tot_deg_le_lem_206 hdvd)
    have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero mvpoly_poly_tot_deg_le_lem_206) hdvd
    have h_ideal_norm_ideal_le_hyp_6 : ((Ideal.absNorm (t.inf fun g => idealDef_198 (y g)) ^ 2 ^ t.card : ℕ) : ℝ) ≤
        ((∏ u ∈ t.powerset, Ideal.absNorm (idealDef_198 (∑ g ∈ u, y g)) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hle'
    have diff_on_diff_exists_lem_8 := Real.log_le_log (by exact_mod_cast hpos) h_ideal_norm_ideal_le_hyp_6
    push_cast at diff_on_diff_exists_lem_8
    rw [Real.log_pow, Real.log_prod] at diff_on_diff_exists_lem_8
    · simp only [Real.log_pow] at diff_on_diff_exists_lem_8
      rw [Finset.mul_sum]
      push_cast at diff_on_diff_exists_lem_8
      exact diff_on_diff_exists_lem_8
    · intro u hu
      exact pow_ne_zero _ (by exact_mod_cast fun h => (ht u hu).1 (Ideal.absNorm_eq_zero_iff.1 h))
  have h_step_hyp_14294 : ∀ w : InfinitePlace F, (2 : ℝ) ^ t.card * Real.posLog (R * V w / (2 * ε)) ≤
      2 * ∑ u ∈ t.powerset, Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε) := by
    intro w
    rcases hV w with h0 | ⟨g, hg, hV0, h_step_hyp_8528⟩
    · rw [h0]
      simp only [mul_zero, zero_div, Real.posLog_zero]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun u _ => Real.posLog_nonneg)
    · have hc : 0 ≤ R / ε := by positivity
      have key := card_sum_le_of_inf_place_lem        t (fun h => h - y h) 0 w hc hg
      have h1 : Real.posLog (R * V w / (2 * ε)) ≤ Real.posLog (R / ε * w (g - y g) / 2) := by
        apply Real.posLog_le_posLog
        · have : 0 ≤ R * V w / (2 * ε) := by positivity
          linarith
        · rw [show R * V w / (2 * ε) = R / ε * V w / 2 by ring]
          gcongr
      have h2 : ∀ u ∈ t.powerset, Real.posLog (R / ε * w (0 + ∑ h ∈ u, (h - y h))) =
          Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε) := by
        intro u _
        rw [zero_add, Finset.sum_sub_distrib]
        ring_nf
      rw [Finset.sum_congr rfl h2] at key
      calc (2 : ℝ) ^ t.card * Real.posLog (R * V w / (2 * ε))
          ≤ 2 ^ t.card * Real.posLog (R / ε * w (g - y g) / 2) := by gcongr
        _ ≤ _ := key
  have h_eq_hyp_4688 : ∑ u ∈ t.powerset, (Real.log (Ideal.absNorm (idealDef_198 (∑ g ∈ u, y g))) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) *
        Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) ≤
      2 ^ t.card * (finrank ℚ F * D) := by
    calc _ ≤ ∑ u ∈ t.powerset, ((finrank ℚ F : ℝ) * D) :=
          Finset.sum_le_sum fun u hu => (ht u hu).2
      _ = _ := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring
  have h_eq_hyp_1326 : (2 : ℝ) ^ t.card * (Real.log (Ideal.absNorm (t.inf fun g => idealDef_198 (y g))) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (R * V w / (2 * ε))) ≤
      2 ^ t.card * (2 * finrank ℚ F * D) := by
    rw [mul_add, Finset.mul_sum]
    calc _ ≤ 2 * ∑ u ∈ t.powerset, Real.log (Ideal.absNorm (idealDef_198 (∑ g ∈ u, y g))) +
          ∑ w : InfinitePlace F, (w.mult : ℝ) *
            (2 * ∑ u ∈ t.powerset, Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) := by
          refine add_le_add h_ideal_norm_ideal_le_hyp_10 (Finset.sum_le_sum fun w _ => ?_)
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (h_step_hyp_14294 w) (by positivity)
      _ = 2 * ∑ u ∈ t.powerset, (Real.log (Ideal.absNorm (idealDef_198 (∑ g ∈ u, y g))) +
          ∑ w : InfinitePlace F, (w.mult : ℝ) *
            Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) := by
          rw [Finset.sum_add_distrib, mul_add]
          congr 1
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (2 ^ t.card * (finrank ℚ F * D)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h_eq_hyp_1326 hN

private lemma exp_sum_mem_of_finrank_lem {S : Set F} {D ε : ℝ} (hD : 2 * logDef_62 F + 5 ≤ D) (hε : 0 < ε)
    (prop_fld_734 : ε ≤ 1) (y : F → F) (hy : ∀ g ∈ S, ArtinGaloisNs1000 (Real.exp (7 * D)) ε D g (y g))
    (hB : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      ∃ z, ArtinGaloisNs1000 (Real.exp (7 * D)) ε D (∑ g ∈ t, g) z)
    (t : Finset F) (ht : (t : Set F) ⊆ S) (hc : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1) :
    ArtinGaloisNs1000 (Real.exp (7 * D)) ε D (∑ g ∈ t, g) (∑ g ∈ t, y g) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h5 : (5 : ℝ) ≤ D := by obtain ⟨h1, -, h2, -⟩ := witt_subspace_le_lem_780 hD; linarith
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ F := by positivity
    obtain ⟨z, hz⟩ := hB ∅ (by simp) (by simp; nlinarith)
    have h0 : ArtinGaloisNs1000 (Real.exp (7 * D)) ε D ((0 : F) + 0) z := by simpa using hz
    have := witt_subspace_eq_of_exp_lem hD hε prop_fld_734 hz hz h0
    have h_step_hyp_21172 : z = 0 := by simpa using this
    simpa [h_step_hyp_21172] using hz
  | insert a t ha ih =>
    have primeSpectrumIdealPrimeDef : (t : Set F) ⊆ S := fun x hx => ht (by simp [hx])
    have hct : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 := by
      refine le_trans ?_ hc
      exact_mod_cast Finset.card_le_card (Finset.subset_insert a t)
    obtain ⟨z, hz⟩ := hB (insert a t) ht hc
    rw [Finset.sum_insert ha] at hz ⊢
    have hz' := witt_subspace_eq_of_exp_lem hD hε prop_fld_734 (hy a (ht (by simp))) (ih primeSpectrumIdealPrimeDef hct) hz
    rw [Finset.sum_insert ha, ← hz']
    exact hz

end Lemmas

theorem witt_subspace_eq_lem_226 : FinrankLogSumStruct := by
  intro F _ _ S D ε hD hε prop_fld_734 hS
  classical
  obtain ⟨hdisc, hcov, hD1, val_fld_5152⟩ := witt_subspace_le_lem_780 hD
  set R := Real.exp (7 * D) with h_eq_hyp_7114
  have hR : 0 < R := Real.exp_pos _
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hB : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      ∃ z, ArtinGaloisNs1000 R ε D (∑ g ∈ t, g) z := fun t ht hc => witt_subspace_exists_lem_124 (hS t ht hc)
  have h_prod_hyp_2 : ∀ g ∈ S, ∃ z, ArtinGaloisNs1000 R ε D g z := by
    intro g hg
    obtain ⟨z, hz⟩ := hB {g} (by simpa using hg) (by simp; nlinarith)
    exact ⟨z, by simpa using hz⟩
  set y : F → F := fun g => if h : g ∈ S then Classical.choose (h_prod_hyp_2 g h) else 0 with h_step_hyp_12596
  have hy : ∀ g ∈ S, ArtinGaloisNs1000 R ε D g (y g) := by
    intro g hg
    simp only [h_step_hyp_12596, hg, ↓reduceDIte]
    exact Classical.choose_spec (h_prod_hyp_2 g hg)
  have hI : ∀ g, idealDef_198 (y g) ≠ ⊥ := by
    intro g
    by_cases hg : g ∈ S
    · exact (hy g hg).1
    · simp [h_step_hyp_12596, hg, inf_place_ideal_finrank_le_lem]
  have hsum := exp_sum_mem_of_finrank_lem hD hε prop_fld_734 y hy hB
  rcases S.eq_empty_or_nonempty with h_sum_hyp_216 | coeff_ne_zero_of_val_lem
  · refine ⟨1, one_ne_zero, inf_place_log_le_lem fun w => ?_, by simp [h_sum_hyp_216]⟩
    simpa using Real.one_le_exp (by linarith)
  have hbdd : ∀ w : InfinitePlace F, BddAbove ((fun g => w (g - y g)) '' S) := by
    intro w
    refine ⟨ε / R * Real.exp (finrank ℚ F * D), ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact finrank_exp_le_of_inf_place_lem_2 hR hε (hy g hg) w
  set Z : InfinitePlace F → ℝ := fun w => sSup ((fun g => w (g - y g)) '' S) with h_step_hyp_32496
  have h_mem_hyp_2048 : ∀ w, ∀ g ∈ S, w (g - y g) ≤ Z w :=
    fun w g hg => le_csSup (hbdd w) ⟨g, hg, rfl⟩
  have h_diff_hyp : ∀ w, 0 ≤ Z w := by
    intro w
    obtain ⟨g, hg⟩ := coeff_ne_zero_of_val_lem
    exact le_trans (by positivity) (h_mem_hyp_2048 w g hg)
  have h_step_hyp_46626 : ∀ w : InfinitePlace F, ∃ g ∈ S, Z w / 2 ≤ w (g - y g) := by
    intro w
    rcases (h_diff_hyp w).eq_or_lt with h0 | hpos
    · obtain ⟨g, hg⟩ := coeff_ne_zero_of_val_lem
      exact ⟨g, hg, by rw [← h0]; simp⟩
    · obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (coeff_ne_zero_of_val_lem.image _) (show Z w / 2 < Z w by linarith)
      exact ⟨g, hg, hlt.le⟩
  choose convexMeasureDef_860 h_step_hyp_1554 h_step_hyp_46626 using h_step_hyp_46626
  set k₀ : ℕ := ⌈3 * finrank ℚ F * D⌉₊ with hk₀
  have h_finrank_le_hyp_82 : (k₀ : ℝ) ≤ 3 * finrank ℚ F * D + 1 :=
    (Nat.ceil_lt_add_one (by nlinarith)).le
  have h_step_hyp_7028 : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      Real.log (Ideal.absNorm (t.inf fun g => idealDef_198 (y g))) ≤ 2 * finrank ℚ F * D := by
    intro t ht hc
    have := inf_place_finrank_le_of_ideal_norm_lem_2 hR hε t y
      (fun u hu => hsum u (fun x hx => ht (Finset.mem_powerset.1 hu hx))
        (le_trans (by exact_mod_cast Finset.card_le_card (Finset.mem_powerset.1 hu)) hc))
      (fun _ => 0) (fun _ => Or.inl rfl)
    simpa using this
  obtain ⟨t₀, h_step_hyp_36468, h_eq_hyp_8976, ht₀⟩ := card_le_of_ideal_norm_ideal_lem_2 S (fun g => idealDef_198 (y g)) hI
    (Real.exp (2 * finrank ℚ F * D)) k₀ (by
      have h_le_hyp_12744 : 0 < (finrank ℚ F : ℝ) * D := by nlinarith
      have hl : (2 : ℝ) / 3 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hk : 3 * (finrank ℚ F : ℝ) * D ≤ k₀ := Nat.le_ceil _
      calc Real.exp (2 * finrank ℚ F * D) < Real.exp (Real.log 2 * k₀) :=
            Real.exp_lt_exp.2 (by nlinarith)
        _ = 2 ^ k₀ := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]) (by
      intro t ht hc
      have hpos : 0 < (Ideal.absNorm (t.inf fun g => idealDef_198 (y g)) : ℝ) :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h =>
          witt_subspace_ne_of_ideal_lem_2 _ hI _ (Ideal.absNorm_eq_zero_iff.1 h))
      have := h_step_hyp_7028 t ht (by
        have : (t.card : ℝ) ≤ k₀ := by exact_mod_cast hc
        nlinarith)
      calc (Ideal.absNorm (t.inf fun g => idealDef_198 (y g)) : ℝ)
          = Real.exp (Real.log (Ideal.absNorm (t.inf fun g => idealDef_198 (y g)))) :=
            (Real.exp_log hpos).symm
        _ ≤ Real.exp (2 * finrank ℚ F * D) := Real.exp_le_exp.2 this)
  set t := t₀ ∪ Finset.univ.image convexMeasureDef_860 with h_step_hyp_45322
  have htS : (t : Set F) ⊆ S := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact h_step_hyp_36468 h
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h
      exact h_step_hyp_1554 w
  have h_card_hyp_10 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  have htc : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 := by
    have h1 : t.card ≤ t₀.card + (Finset.univ.image convexMeasureDef_860).card := Finset.card_union_le _ _
    have h2 : (Finset.univ.image convexMeasureDef_860).card ≤ Fintype.card (InfinitePlace F) :=
      Finset.card_image_le.trans (by simp)
    have : (t.card : ℝ) ≤ k₀ + finrank ℚ F := by
      exact_mod_cast h1.trans (add_le_add h_eq_hyp_8976 (h2.trans h_card_hyp_10))
    nlinarith
  have h_eq_hyp_8354 := inf_place_finrank_le_of_ideal_norm_lem_2 hR hε t y
    (fun u hu => hsum u (fun x hx => htS (Finset.mem_powerset.1 hu hx))
      (le_trans (by exact_mod_cast Finset.card_le_card (Finset.mem_powerset.1 hu)) htc))
    (fun w => Z w / 2) (fun w => Or.inr ⟨convexMeasureDef_860 w, by simp [h_step_hyp_45322], by linarith [h_diff_hyp w], h_step_hyp_46626 w⟩)
  set J := t.inf fun g => idealDef_198 (y g) with h_log_height_sum_hyp_2
  have matrix_eq_zero_lem_168 : J ≠ ⊥ := witt_subspace_ne_of_ideal_lem_2 _ hI _
  have h_le_hyp_12792 : ∀ g ∈ S, J ≤ idealDef_198 (y g) := fun g hg =>
    le_trans (Finset.inf_mono Finset.subset_union_left) (ht₀ g hg)
  obtain ⟨a, haJ, ha0, ha⟩ := inf_place_exp_le_of_ideal_norm_lem_4 hD hε J matrix_eq_zero_lem_168 Z h_diff_hyp (by
    convert h_eq_hyp_8354 using 4 with w
    rw [h_eq_hyp_7114]
    ring_nf)
  refine ⟨a, ha0, inf_place_log_le_lem fun w => (ha w).1, fun g hg => ?_⟩
  refine ⟨(a : F) * y g, (witt_subspace_iff_lem_14).1 (h_le_hyp_12792 g hg haJ), inf_place_log_le_lem fun w => ?_⟩
  have : (a : F) * g - (a : F) * y g = (a : F) * (g - y g) := by ring
  rw [this, map_mul]
  calc w (a : F) * w (g - y g) ≤ w (a : F) * Z w :=
        mul_le_mul_of_nonneg_left (h_mem_hyp_2048 w g hg) (by positivity)
    _ ≤ ε := (ha w).2

theorem witt_subspace_eq_lem_156 : FinrankLogSumStruct := witt_subspace_eq_lem_226

end Arithmetic2.AllDegreesForm
