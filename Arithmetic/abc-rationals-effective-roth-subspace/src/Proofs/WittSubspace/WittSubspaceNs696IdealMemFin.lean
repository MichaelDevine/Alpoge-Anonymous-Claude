import Proofs.WittSubspace.WittSubspaceNs696Kappa3
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2
open _root_.NumberField Arithmetic2

theorem ideal_mem_of_fin_place_lem_6 {F : Type} [Field F] [NumberField F] {ι : Type}
    (W : ι → 𝓞 F) (hW : ∀ g, W g ≠ 0) (x : 𝓞 F)
    (h : ∀ v : FinitePlace F, ∃ g, v (x : F) ≤ v (W g : F)) :
    x ∈ Ideal.span (Set.range W) := by
  by_contra hx
  have matrix_eq_zero_lem_168 : (Ideal.span (Set.range W)).colon {x} ≠ ⊤ := by
    intro matrix_eq_zero_lem_168
    apply hx
    have h1 : (1 : 𝓞 F) ∈ (Ideal.span (Set.range W)).colon {x} := matrix_eq_zero_lem_168 ▸ Submodule.mem_top
    simpa using Submodule.mem_colon_singleton.mp h1
  obtain ⟨P, h_step_hyp_2918, hJP⟩ := Ideal.exists_le_maximal _ matrix_eq_zero_lem_168
  have hP0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField h_step_hyp_2918 (RingOfIntegers.not_isField F)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨P, h_step_hyp_2918.isPrime, hP0⟩
  obtain ⟨g, hg⟩ := h (FinitePlace.mk v)
  have hle : v.intValuation x ≤ v.intValuation (W g) := by
    rw [FinitePlace.mk_apply, FinitePlace.mk_apply, RingOfIntegers.coe_eq_algebraMap,
      RingOfIntegers.coe_eq_algebraMap, FinitePlace.norm_embedding_int,
          FinitePlace.norm_embedding_int,
      NNReal.coe_le_coe] at hg
    exact (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le.mp hg
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v.intValuation (W g) = WithZero.exp (-(n : ℤ)) :=
    ⟨_, v.intValuation_if_neg (hW g)⟩
  have hdx : v.asIdeal ^ n ∣ Ideal.span {x} :=
    (v.intValuation_le_pow_iff_dvd x n).mp (hle.trans hn.le)
  have h_tot_deg_le_hyp_12 : v.asIdeal ^ n ∣ Ideal.span {W g} :=
    (v.intValuation_le_pow_iff_dvd (W g) n).mp hn.le
  have h_ideal_not_hyp : ¬ v.asIdeal ^ (n + 1) ∣ Ideal.span {W g} := by
    intro h'
    have h2 := (v.intValuation_le_pow_iff_dvd (W g) (n + 1)).mpr h'
    rw [hn, WithZero.exp_le_exp] at h2
    push_cast at h2
    omega
  obtain ⟨Q, hQ⟩ := h_tot_deg_le_hyp_12
  have hQP : ¬ Q ≤ P := by
    intro hQP
    apply h_ideal_not_hyp
    rw [hQ, pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hQP)
  obtain ⟨r, h_ne_zero_hyp_1326, h_poly_hyp_56⟩ := SetLike.not_le_iff_exists.mp hQP
  apply h_poly_hyp_56
  apply hJP
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  have hdvd : Ideal.span {W g} ∣ Ideal.span {r * x} := by
    rw [hQ, ← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {r})]
    exact mul_dvd_mul hdx (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        h_ne_zero_hyp_1326)))
  obtain ⟨c, hc⟩ := Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp hdvd
  rw [hc]
  exact Ideal.mul_mem_right c _ (Ideal.subset_span ⟨g, rfl⟩)

private theorem prime_spectrum_ideal_norm_ne_zero_of_inf_place_lem {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (y : F) :
    0 ≤ w y := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_nonneg _

private theorem inf_place_ideal_norm_ideal_le_lem_4 {F : Type} [Field F] [NumberField F] (a : 𝓞 F) (w : InfinitePlace
    F) :
    w (a : F) ≤ Real.exp (WittSubspaceNs70.logHeightFinrankDef_2 a) := by
  unfold WittSubspaceNs70.logHeightFinrankDef_2
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  refine le_trans ?_ (le_max_right _ _)
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _

private theorem witt_subspace_le_of_inf_place_exp_lem_14 {F : Type} [Field F] [NumberField F] (a : 𝓞 F) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp t) : WittSubspaceNs70.logHeightFinrankDef_2 a ≤ t := by
  have hh : house (a : F) ≤ Real.exp t := by
    unfold house
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  have h1 : (1 : ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  unfold WittSubspaceNs70.logHeightFinrankDef_2
  rw [← Real.log_exp t]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le h1 hh)

theorem witt_subspace_le_lem_1208 (hR : IsInfPlaceFinrankExpExistsPred8) (hN :
    IsInfPlaceFinrankLogNeZeroPred) : IsFinPlaceFinrankSumExistsPred := by
  intro d F _ _ hd ι _ _ V x hV hx hloc
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdm : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
    linarith
  have hS1 : 1 ≤ discrLogAbsDef_10 F d := by
    unfold discrLogAbsDef_10 kappa3
    have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
    have h_norm_lt_hyp_22 : (1 : ℝ) ≤ ((16 * (d + 1) ^ 2 : ℕ) : ℝ) := by
      have : 1 ≤ 16 * (d + 1) ^ 2 := by nlinarith
      exact_mod_cast this
    have := mul_le_mul h_norm_lt_hyp_22 (show (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| by linarith) zero_le_one
      (by positivity)
    linarith
  have h_step_hyp_2940 : ∀ a : 𝓞 F, 0 ≤ WittSubspaceNs70.logHeightFinrankDef_2 a := fun a => Real.log_nonneg (le_max_left _ _)
  have h_lt_hyp_1120 : 0 ≤ Arithmetic2.artinGaloisDef x := Real.log_nonneg (le_max_left _ _)
  obtain ⟨L, h_log_abs_hyp_20⟩ : ∃ L : ℝ, L = ∑ g, WittSubspaceNs70.logHeightFinrankDef_2 (V g) := ⟨_, rfl⟩
  have h_le_hyp_4022 : 0 ≤ L := h_log_abs_hyp_20 ▸ Finset.sum_nonneg fun g _ => h_step_hyp_2940 _
  obtain ⟨W, h_eq_hyp_5796⟩ : ∃ W : ι → 𝓞 F, ∀ g, W g = ∏ g' ∈ Finset.univ.erase g, V g' := ⟨_, fun _ =>
      rfl⟩
  have hW : ∀ g, W g ≠ 0 := fun g => by
    rw [h_eq_hyp_5796]
    exact Finset.prod_ne_zero_iff.mpr fun g' _ => hV g'
  have hVW : ∀ g, V g * W g = ∏ g', V g' := fun g => by
    rw [h_eq_hyp_5796]
    exact Finset.mul_prod_erase _ _ (Finset.mem_univ g)
  have h_step_hyp_44912 : ∀ g (w : InfinitePlace F),
      w (W g : F) ≤ Real.exp (∑ g' ∈ Finset.univ.erase g, WittSubspaceNs70.logHeightFinrankDef_2 (V g')) := by
    intro g w
    rw [h_eq_hyp_5796, RingOfIntegers.coe_eq_algebraMap, map_prod, map_prod, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun g' _ => prime_spectrum_ideal_norm_ne_zero_of_inf_place_lem _ _) fun g' _ => inf_place_ideal_norm_ideal_le_lem_4 (V g') w
  obtain ⟨B, hB⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (ideal_mem_of_fin_place_lem_6 W hW (x : 𝓞 F) fun v => by
      obtain ⟨g, hg⟩ := hloc v
      exact ⟨g, by rw [h_eq_hyp_5796]; exact hg⟩)
  obtain ⟨g₀⟩ : Nonempty ι := by
    by_contra coeff_ne_zero_of_val_lem
    rw [not_nonempty_iff] at coeff_ne_zero_of_val_lem
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hB
    exact hx (by exact_mod_cast hB.symm)
  have h_step_hyp_26672 : ∀ g, ∃ θ : 𝓞 F, ∀ w : InfinitePlace F,
      w ((B g : F) - (θ : F) * (V g : F)) ≤ Real.exp (discrLogAbsDef_10 F d + WittSubspaceNs70.logHeightFinrankDef_2 (V g)) := by
    intro g
    obtain ⟨β, hβ⟩ := hR d F hd ((B g : F) / (V g : F))
    refine ⟨β, fun w => ?_⟩
    have h_ne_zero_hyp_324 : (V g : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (hV g)
    have heq : (B g : F) - (β : F) * (V g : F) = (V g : F) * ((B g : F) / (V g : F) - (β : F)) := by
      field_simp <;> ring
    rw [heq, map_mul, Real.exp_add, mul_comm (Real.exp _)]
    exact mul_le_mul (inf_place_ideal_norm_ideal_le_lem_4 (V g) w) (hβ w) (prime_spectrum_ideal_norm_ne_zero_of_inf_place_lem _ _) (Real.exp_pos _).le
  choose θ hθ using h_step_hyp_26672
  obtain ⟨A, h_ne_zero_hyp_1368, h_ne_zero_hyp_666⟩ : ∃ A : ι → 𝓞 F,
      A g₀ = B g₀ + (∑ g' ∈ Finset.univ.erase g₀, θ g') * V g₀ ∧
      ∀ g, g ≠ g₀ → A g = B g - θ g * V g :=
    ⟨fun g => if g = g₀ then B g₀ + (∑ g' ∈ Finset.univ.erase g₀, θ g') * V g₀ else B g - θ g * V g,
      if_pos rfl, fun g hg => if_neg hg⟩
  have hsum : ∑ g, A g * W g = (x : 𝓞 F) := by
    rw [← hB, ← Finset.add_sum_erase _ _ (Finset.mem_univ g₀),
      ← Finset.add_sum_erase _ (fun g => B g * W g) (Finset.mem_univ g₀)]
    have h1 : ∑ g ∈ Finset.univ.erase g₀, A g * W g =
        ∑ g ∈ Finset.univ.erase g₀, (B g * W g - θ g * ∏ g', V g') :=
      Finset.sum_congr rfl fun g hg => by
        rw [h_ne_zero_hyp_666 g (Finset.ne_of_mem_erase hg), sub_mul, mul_assoc, hVW]
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, h_ne_zero_hyp_1368, add_mul, mul_assoc, hVW]
    ring
  have h_step_hyp_52054 : ∀ g, g ≠ g₀ → ∀ w : InfinitePlace F,
      w (A g : F) ≤ Real.exp (discrLogAbsDef_10 F d + WittSubspaceNs70.logHeightFinrankDef_2 (V g)) := by
    intro g hg w
    rw [h_ne_zero_hyp_666 g hg]
    simpa only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul] using hθ g w
  have h_step_hyp_23654 : ∀ w : InfinitePlace F, w (A g₀ : F) ≤ Real.exp (Arithmetic2.artinGaloisDef x + discrLogAbsDef_10 F d + L +
      (Fintype.card ι : ℝ) + ((d : ℝ) - 1) * L) := by
    intro w
    let ψ : 𝓞 F →+* ℂ := w.embedding.comp (algebraMap (𝓞 F) F)
    have hψ : ∀ a : 𝓞 F, w (a : F) = ‖ψ a‖ := fun a => (InfinitePlace.norm_embedding_eq w _).symm
    have hsplit : A g₀ * W g₀ = (x : 𝓞 F) - ∑ g ∈ Finset.univ.erase g₀, A g * W g := by
      rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ g₀)]
      ring
    have hnorm : ‖ψ (A g₀)‖ * ‖ψ (W g₀)‖ ≤
        Real.exp (Arithmetic2.artinGaloisDef x) + (Fintype.card ι : ℝ) * Real.exp (discrLogAbsDef_10 F d + L) := by
      rw [← norm_mul, ← map_mul, hsplit, map_sub, map_sum]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [map_intCast, Complex.norm_intCast]
        unfold Arithmetic2.artinGaloisDef
        rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
        exact le_max_right _ _
      · refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (Real.exp (discrLogAbsDef_10 F d + L)) fun g hg => ?_).trans ?_
        · rw [map_mul, norm_mul, ← hψ, ← hψ]
          calc w (A g : F) * w (W g : F) ≤ Real.exp (discrLogAbsDef_10 F d + WittSubspaceNs70.logHeightFinrankDef_2 (V g)) *
                Real.exp (∑ g' ∈ Finset.univ.erase g, WittSubspaceNs70.logHeightFinrankDef_2 (V g')) :=
                mul_le_mul (h_step_hyp_52054 g (Finset.ne_of_mem_erase hg) w) (h_step_hyp_44912 g w) (prime_spectrum_ideal_norm_ne_zero_of_inf_place_lem _ _)
                  (Real.exp_pos _).le
            _ = Real.exp (discrLogAbsDef_10 F d + L) := by
                rw [← Real.exp_add, add_assoc,
                  Finset.add_sum_erase _ (fun g' => WittSubspaceNs70.logHeightFinrankDef_2 (V g')) (Finset.mem_univ g), h_log_abs_hyp_20]
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _)
              (Real.exp_pos _).le
    have h_coeff_deg_lt_hyp : Real.exp (-(((d : ℝ) - 1) * L)) ≤ ‖ψ (W g₀)‖ := by
      have h_step_hyp_62304 : WittSubspaceNs70.logHeightFinrankDef_2 (W g₀) ≤ L := by
        refine (witt_subspace_le_of_inf_place_exp_lem_14 (W g₀) (Finset.sum_nonneg fun g _ => h_step_hyp_2940 _) (h_step_hyp_44912
            g₀)).trans ?_
        rw [h_log_abs_hyp_20]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun g _ _ => h_step_hyp_2940 _
      have hpos : 0 < w (W g₀ : F) := InfinitePlace.pos_iff.mpr
          (RingOfIntegers.coe_ne_zero_iff.mpr (hW g₀))
      have h1 := (hN d F hd (W g₀)).2 (hW g₀) w
      rw [← hψ, ← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr (le_trans (neg_le_neg (mul_le_mul_of_nonneg_left h_step_hyp_62304 hdm)) h1)
    have h_sum_hyp_50 : Real.exp (Arithmetic2.artinGaloisDef x) + (Fintype.card ι : ℝ) * Real.exp (discrLogAbsDef_10 F d + L) ≤
        Real.exp (Arithmetic2.artinGaloisDef x + discrLogAbsDef_10 F d + L + (Fintype.card ι : ℝ)) := by
      have e1 : Real.exp (Arithmetic2.artinGaloisDef x) ≤ Real.exp (Arithmetic2.artinGaloisDef x + discrLogAbsDef_10 F d +
          L) := Real.exp_le_exp.mpr (by linarith)
      have e2 : Real.exp (discrLogAbsDef_10 F d + L) ≤ Real.exp (Arithmetic2.artinGaloisDef x + discrLogAbsDef_10 F d + L) :=
        Real.exp_le_exp.mpr (by linarith)
      have matrix_linear_eq_lem_9940 : 1 + (Fintype.card ι : ℝ) ≤ Real.exp (Fintype.card ι : ℝ) := by
        linarith [Real.add_one_le_exp (Fintype.card ι : ℝ)]
      calc Real.exp (Arithmetic2.artinGaloisDef x) + (Fintype.card ι : ℝ) * Real.exp (discrLogAbsDef_10 F d + L)
          ≤ Real.exp (Arithmetic2.artinGaloisDef x + discrLogAbsDef_10 F d + L) + (Fintype.card ι : ℝ) * Real.exp (Arithmetic2.artinGaloisDef x +
              discrLogAbsDef_10 F d + L) :=
            add_le_add e1 (mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg _))
        _ = Real.exp (Arithmetic2.artinGaloisDef x + discrLogAbsDef_10 F d + L) * (1 + (Fintype.card ι : ℝ)) := by ring
        _ ≤ Real.exp (Arithmetic2.artinGaloisDef x + discrLogAbsDef_10 F d + L) * Real.exp (Fintype.card ι : ℝ) :=
            mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 (Real.exp_pos _).le
        _ = Real.exp (Arithmetic2.artinGaloisDef x + discrLogAbsDef_10 F d + L + (Fintype.card ι : ℝ)) := by rw [← Real.exp_add]
    have key : ‖ψ (A g₀)‖ * Real.exp (-(((d : ℝ) - 1) * L)) ≤
        Real.exp (Arithmetic2.artinGaloisDef x + discrLogAbsDef_10 F d + L + (Fintype.card ι : ℝ)) :=
      (mul_le_mul_of_nonneg_left h_coeff_deg_lt_hyp (norm_nonneg _)).trans (hnorm.trans h_sum_hyp_50)
    rw [hψ]
    calc ‖ψ (A g₀)‖ = ‖ψ (A g₀)‖ * Real.exp (-(((d : ℝ) - 1) * L)) * Real.exp (((d : ℝ) - 1) *
           L) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (Arithmetic2.artinGaloisDef x + discrLogAbsDef_10 F d + L + (Fintype.card ι : ℝ)) * Real.exp (((d : ℝ) - 1) *
          L) :=
          mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]
  have hn : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) * discrLogAbsDef_10 F d :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hS1
  have core_arithmetic_mem_lem_832 : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  refine ⟨A, ?_, fun g => ?_⟩
  · rw [← hsum]
    exact Finset.sum_congr rfl fun g _ => by rw [h_eq_hyp_5796]
  · by_cases hg : g = g₀
    · rw [hg]
      refine (witt_subspace_le_of_inf_place_exp_lem_14 (A g₀) (by nlinarith) h_step_hyp_23654).trans ?_
      rw [← h_log_abs_hyp_20]
      nlinarith
    · refine (witt_subspace_le_of_inf_place_exp_lem_14 (A g) (by linarith [h_step_hyp_2940 (V g)]) (h_step_hyp_52054 g hg)).trans ?_
      have h_subset_hyp_122 : WittSubspaceNs70.logHeightFinrankDef_2 (V g) ≤ L := h_log_abs_hyp_20 ▸ Finset.single_le_sum (fun g' _ => h_step_hyp_2940 (V
          g')) (Finset.mem_univ g)
      rw [← h_log_abs_hyp_20]
      nlinarith

end ExplicitBounds.WittSubspaceNs696
