import Proofs.WittSubspace.AllDegreesFormExpStruct34

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module

private theorem inf_place_le_lem_24 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (x : F) : w x ≤ house x := by
  rw [← w.norm_embedding_eq x]
  exact norm_embedding_le_house x w.embedding

private theorem artin_galois_le_of_inf_place_lem {F : Type} [Field F] [NumberField F] {x : F}
    {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  rw [house, canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h _

private theorem log_le_lem_1510 (F : Type) [Field F] [NumberField F] :
    0 ≤ discrFinrankLogDef_4 F := by
  unfold discrFinrankLogDef_4
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private theorem finrank_le_lem_222 (F : Type) [Field F] [NumberField F] :
    2 ≤ finrankExpDef_4 F := by
  unfold finrankExpDef_4
  have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h2 : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp (log_le_lem_1510 F)
  have h3 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ h1
  nlinarith

private theorem abs_le_lem_790 (hb : FinrankNcardAbsStruct2) (F : Type) [Field F] [NumberField F]
    {R : ℝ} (hR : 0 < R) : {x : 𝓞 F | house (x : F) ≤ R}.Finite := by
  by_contra h
  have hc := hb F R hR.le
  rw [Set.Infinite.ncard h, Nat.cast_zero] at hc
  have hμ := finrank_le_lem_222 F
  have : 0 < (R / (4 * finrankExpDef_4 F)) ^ finrank ℚ F := by positivity
  linarith

private theorem exp_le_lem_350 {a r R ε : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hε : 0 < ε)
    (h1 : a ≤ R) (h2 : a * r ≤ 2 * ε) :
    a ≤ 2 * R * Real.exp (-Real.posLog (R * r / ε)) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rcases le_or_gt (R * r / ε) 1 with h | h
  · rw [(Real.posLog_eq_zero_iff _).mpr (by rw [abs_of_nonneg (by positivity)]; exact h),
      Real.exp_zero]
    linarith
  · rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact h.le),
      Real.exp_log (by linarith), mul_div_assoc', div_le_iff₀ hε]
    nlinarith [mul_le_mul_of_nonneg_left h2 hR]

private theorem exp_lt_lem_24 {L D ε : ℝ} (hL : 0 ≤ L) (hD : 2 * L + 5 ≤ D)
    (hε : ε ≤ Real.exp (-9 * D)) : 8 * Real.exp (7 * D) * ε < Real.exp (-L) := by
  have h1 : Real.exp (10 + 7 * D + -9 * D) ≤ Real.exp (-L) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_add, Real.exp_add] at h1
  have h2 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp 10]
  have h3 : 0 < Real.exp (7 * D) * Real.exp (-9 * D) := by positivity
  have h4 : Real.exp (7 * D) * ε ≤ Real.exp (7 * D) * Real.exp (-9 * D) :=
    mul_le_mul_of_nonneg_left hε (Real.exp_pos _).le
  nlinarith

private theorem matrix_linear_lt_lem_260 {A μ L D : ℝ} (hA : 2 ≤ A) (hμ : 2 ≤ μ) (hL : 0 ≤ L)
    (hD : 2 * Real.log A + 2 * (Real.log (3 * μ) + L) + 5 ≤ D) :
    A ^ 2 * (1 + 8 * Real.exp (6 * D)) < Real.exp (7 * D) / 2 / (4 * μ) := by
  have h_ne_zero_hyp_1368 : 0 < A := by linarith
  have h3μ : 0 < 3 * μ := by linarith
  have h_step_hyp_39324 : A * A * (3 * μ * (3 * μ)) * Real.exp 5 ≤ Real.exp D := by
    have h := Real.exp_le_exp.mpr (show (Real.log A + Real.log A) +
      (Real.log (3 * μ) + Real.log (3 * μ)) + 5 ≤ D by linarith)
    simp only [Real.exp_add, Real.exp_log h_ne_zero_hyp_1368, Real.exp_log h3μ] at h
    linarith
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp 5]
  have hμA : 0 < μ * A ^ 2 := by positivity
  have s1 : A * A * (3 * μ * (3 * μ)) * 6 ≤ A * A * (3 * μ * (3 * μ)) * Real.exp 5 :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have s2 : 72 * μ * A ^ 2 < A * A * (3 * μ * (3 * μ)) * 6 := by
    nlinarith [mul_le_mul_of_nonneg_left hμ hμA.le]
  have h_step_hyp_25724 := Real.log_nonneg (show (1 : ℝ) ≤ A by linarith)
  have h_log_le_hyp_540 := Real.log_nonneg (show (1 : ℝ) ≤ 3 * μ by linarith)
  have hE : 1 ≤ Real.exp (6 * D) := Real.one_le_exp (by linarith)
  have witt_subspace_eq_lem_2272 : A ^ 2 * (1 + 8 * Real.exp (6 * D)) * (2 * (4 * μ)) ≤
      72 * μ * A ^ 2 * Real.exp (6 * D) := by
    nlinarith [mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 8 * μ * A ^ 2)]
  have witt_subspace_eq_lem_3180 : 72 * μ * A ^ 2 * Real.exp (6 * D) < Real.exp D * Real.exp (6 * D) :=
    mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
  rw [div_div, lt_div_iff₀ (by positivity), show 7 * D = D + 6 * D by ring, Real.exp_add]
  linarith

section Dual
variable {F : Type} [Field F] [NumberField F]

private theorem witt_subspace_prop_lem_510 {ι : Type} (b : ι → 𝓞 F) (x : 𝓞 F) {z : F}
    (hz : IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) z) : IsWittSubspaceExistsPred106 b ((x : F) * z) := fun i => by
  obtain ⟨m, hm⟩ := hz (x * b i)
  exact ⟨m, by rw [← hm]; congr 1; simp only [id]; push_cast; ring⟩

private theorem matrix_linear_prop_lem_2092 {ι : Type} {b : ι → 𝓞 F} {x y : F} (hx : IsWittSubspaceExistsPred106 b x)
    (hy : IsWittSubspaceExistsPred106 b y) : IsWittSubspaceExistsPred106 b (x + y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩

private theorem matrix_linear_prop_lem_1506 {ι : Type} {b : ι → 𝓞 F} {x y : F} (hx : IsWittSubspaceExistsPred106 b x)
    (hy : IsWittSubspaceExistsPred106 b y) : IsWittSubspaceExistsPred106 b (x - y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

end Dual

private theorem exp_abs_le_of_finrank_lem_2 (hb : FinrankNcardAbsStruct2) (hi : InfPlaceIdealNormIdealStruct24) (hn : CardNcardAbsStruct)
    (hm : IdealExpStruct) {F : Type} [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (T : Finset F) (hT : ∀ l, IsWittSubspaceExistsPred106 b l → ∃ t ∈ T, IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) (l - t))
    (t : F) {D ε : ℝ} (hε : 0 < ε)
    (h_step_hyp_47216 : 8 * Real.exp (7 * D) * ε < Real.exp (-discrFinrankLogDef_4 F))
    (h_step_hyp_23802 : ¬ IsMvpolyPolyInfPlaceIffPred t (Real.exp (7 * D)) ε D) :
    (({s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) / 2 ∧
      IsFinrankExistsPred82 b ((s : F) * t) ε}.ncard : ℕ) : ℝ) ≤
      T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by
  have h_step_hyp_14068 : 0 < Real.exp (7 * D) := Real.exp_pos _
  have h1 := hn F b T t (Real.exp (7 * D) / 2) ε hT
  rw [show 2 * (Real.exp (7 * D) / 2) = Real.exp (7 * D) by ring] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  obtain ⟨y, I, hI, hmem, h_step_hyp_45128⟩ :=
    hm F t (Real.exp (7 * D)) (2 * ε) h_step_hyp_14068.le (by positivity) (by linarith)
  set ρ : InfinitePlace F → ℝ := fun w =>
    2 * Real.exp (7 * D) * Real.exp (-Real.posLog (Real.exp (7 * D) * w (t - y) / ε)) with hρ
  have h_lt_hyp_894 : ∀ w, 0 ≤ ρ w := fun w => by positivity
  have h_le_hyp_1860 : ∀ w, ρ w ≤ 2 * Real.exp (7 * D) := fun w =>
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr Real.posLog_nonneg))
  have hsub : {s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) ∧ ∃ η,
      IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * t - η) ≤ 2 * ε} ⊆
      {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w} := by
    rintro s ⟨hs, hη⟩
    obtain ⟨h_step_hyp_59778, hst⟩ := h_step_hyp_45128 s hs hη
    refine ⟨h_step_hyp_59778, fun w => exp_le_lem_350 (by positivity) h_step_hyp_14068.le hε
      ((inf_place_le_lem_24 w _).trans hs) ?_⟩
    rw [← map_mul]
    exact (inf_place_le_lem_24 w _).trans hst
  have hfin : {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.Finite :=
    (abs_le_lem_790 hb F (R := 2 * Real.exp (7 * D)) (by positivity)).subset fun s hs =>
      artin_galois_le_of_inf_place_lem fun w => (hs.2 w).trans (h_le_hyp_1860 w)
  have hN : (0 : ℝ) < Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have h_ideal_norm_ideal_lt_hyp : (finrank ℚ F : ℝ) * D < Real.log (Ideal.absNorm I) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (Real.exp (7 * D) * w (t - y) / ε) := by
    by_contra hle
    exact h_step_hyp_23802 ⟨y, I, hI, hmem, not_lt.mp hle⟩
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ w, ρ w ^ w.mult = (2 * Real.exp (7 * D)) ^ finrank ℚ F *
      Real.exp (-∑ w : InfinitePlace F,
        w.mult * Real.posLog (Real.exp (7 * D) * w (t - y) / ε)) := by
    rw [hρ, Finset.prod_congr rfl (fun w _ => mul_pow _ _ _), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Finset.prod_congr rfl (fun w _ => (Real.exp_nat_mul _ _).symm), ← Real.exp_sum,
      ← Finset.sum_neg_distrib]
    simp only [mul_neg]
  have h_eq_hyp_322 : (∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ) ≤
      (2 * Real.exp (6 * D)) ^ finrank ℚ F := by
    have e1 : (2 * Real.exp (6 * D)) ^ finrank ℚ F = (2 * Real.exp (7 * D)) ^ finrank ℚ F *
        Real.exp (-((finrank ℚ F : ℝ) * D)) := by
      rw [show -((finrank ℚ F : ℝ) * D) = (finrank ℚ F : ℝ) * (-D) by ring, Real.exp_nat_mul,
        ← mul_pow, mul_assoc, ← Real.exp_add]
      ring_nf
    rw [mvpoly_poly_tot_deg_le_lem_206, div_le_iff₀ hN, e1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_log hN, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have core_arithmetic_exists_lem_828 : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have h_step_hyp_61424 : 0 ≤ (∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ) :=
    div_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (h_lt_hyp_894 w) _) (Nat.cast_nonneg _)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹) ≤
      2 * Real.exp (6 * D) := by
    calc _ ≤ ((2 * Real.exp (6 * D)) ^ finrank ℚ F) ^ ((finrank ℚ F : ℝ)⁻¹) :=
          Real.rpow_le_rpow h_step_hyp_61424 h_eq_hyp_322 (by positivity)
      _ = _ := Real.pow_rpow_inv_natCast (by positivity) core_arithmetic_exists_lem_828
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)).trans
    ((hi F I ρ hI h_lt_hyp_894).trans (pow_le_pow_left₀ (by positivity) ?_ _))
  linarith

theorem witt_subspace_eq_lem_3396 : IsWittSubspaceEqPred400 := by
  intro hb hc hi hn hm F _ _ b G D ε hG hbG hD hε h_le_hyp_4326
  classical
  obtain ⟨T, h_mem_hyp_1064, h_le_hyp_12414, hT⟩ := hc F b G hbG
  have hL := log_le_lem_1510 F
  have hμ := finrank_le_lem_222 F
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have core_arithmetic_exists_lem_828 : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have hA : 2 ≤ 2 * (finrank ℚ F : ℝ) * G := by nlinarith
  have h_log_le_hyp_1004 := Real.log_nonneg (show (1 : ℝ) ≤ 2 * finrank ℚ F * G by linarith)
  have h_log_le_hyp_354 := Real.log_nonneg (show (1 : ℝ) ≤ 3 * finrankExpDef_4 F by linarith)
  unfold logDef_62 at hD
  have h_step_hyp_47216 : 8 * Real.exp (7 * D) * ε < Real.exp (-discrFinrankLogDef_4 F) :=
    exp_lt_lem_24 hL (by linarith) h_le_hyp_4326
  set schemes_curves_prop_lem_1272 := T.filter (fun t => ¬ IsMvpolyPolyInfPlaceIffPred t (Real.exp (7 * D)) ε D) with h_step_hyp_23802
  have hex : ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) / 2 ∧
      ∀ t ∈ schemes_curves_prop_lem_1272, ¬ IsFinrankExistsPred82 b ((s : F) * t) ε := by
    by_contra hcon
    push Not at hcon
    have hfin := abs_le_lem_790 hb F (R := Real.exp (7 * D) / 2) (by positivity)
    set S : F → Set (𝓞 F) := fun t =>
      {s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) / 2 ∧ IsFinrankExistsPred82 b ((s : F) * t) ε} with hS
    have h_step_hyp_7138 : hfin.toFinset ⊆ schemes_curves_prop_lem_1272.biUnion (fun t => hfin.toFinset.filter (· ∈ S t)) := by
      intro s hs
      obtain ⟨t, ht, hst⟩ := hcon s (hfin.mem_toFinset.mp hs)
      exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hs, hfin.mem_toFinset.mp hs, hst⟩⟩
    have h_step_hyp_35856 : ∀ t ∈ schemes_curves_prop_lem_1272, ((hfin.toFinset.filter (· ∈ S t)).card : ℝ) ≤
        T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by
      intro t ht
      have heq : ((hfin.toFinset.filter (· ∈ S t) : Finset (𝓞 F)) : Set (𝓞 F)) = S t := by
        ext s
        rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      rw [← Set.ncard_coe_finset, heq]
      exact exp_abs_le_of_finrank_lem_2 hb hi hn hm b T hT t hε h_step_hyp_47216 (Finset.mem_filter.mp ht).2
    have hball := hb F (Real.exp (7 * D) / 2) (by positivity)
    rw [Set.ncard_eq_toFinset_card _ hfin] at hball
    have mvpoly_poly_ideal_exists_lem_42 : (hfin.toFinset.card : ℝ) ≤
        schemes_curves_prop_lem_1272.card * (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) := by
      calc (hfin.toFinset.card : ℝ)
          ≤ ((schemes_curves_prop_lem_1272.biUnion (fun t => hfin.toFinset.filter (· ∈ S t))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card h_step_hyp_7138
        _ ≤ ∑ t ∈ schemes_curves_prop_lem_1272, ((hfin.toFinset.filter (· ∈ S t)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ schemes_curves_prop_lem_1272, (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) :=
            Finset.sum_le_sum h_step_hyp_35856
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h_card_le_hyp_226 : (schemes_curves_prop_lem_1272.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_filter_le _ _
    have hY : (0 : ℝ) ≤ (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by positivity
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : (schemes_curves_prop_lem_1272.card : ℝ) * (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) ≤
        ((2 * finrank ℚ F * G) ^ 2 * (1 + 8 * Real.exp (6 * D))) ^ finrank ℚ F := by
      calc _ ≤ (2 * (finrank ℚ F : ℝ) * G) ^ finrank ℚ F *
            ((2 * finrank ℚ F * G) ^ finrank ℚ F * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) :=
            mul_le_mul (h_card_le_hyp_226.trans h_mem_hyp_1064) (mul_le_mul_of_nonneg_right h_mem_hyp_1064 hY)
              (by positivity) (by positivity)
        _ = _ := by
            have e : ∀ (a y : ℝ) (n : ℕ), a ^ n * (a ^ n * y ^ n) = (a ^ 2 * y) ^ n := by
              intro a y n
              rw [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul]
              ring
            exact e _ _ _
    have hlt := pow_lt_pow_left₀ (matrix_linear_lt_lem_260 hA hμ hL hD) (by positivity) core_arithmetic_exists_lem_828
    linarith
  obtain ⟨s, hs, h_step_hyp_28170⟩ := hex
  refine ⟨s, hs.trans (by linarith [Real.exp_pos (7 * D)]), fun g hg h_step_hyp_47996 => ?_⟩
  obtain ⟨t, htT, hgt⟩ := hT g hg
  have hnt : IsFinrankExistsPred82 b ((s : F) * t) ε := by
    obtain ⟨h, hh, h_step_hyp_8682⟩ := h_step_hyp_47996
    refine ⟨h - (s : F) * (g - t), matrix_linear_prop_lem_1506 hh (witt_subspace_prop_lem_510 b s hgt), ?_⟩
    rw [show (s : F) * t - (h - (s : F) * (g - t)) = (s : F) * g - h by ring]
    exact h_step_hyp_8682
  have hden : IsMvpolyPolyInfPlaceIffPred t (Real.exp (7 * D)) ε D := by
    by_contra hno
    exact h_step_hyp_28170 t (Finset.mem_filter.mpr ⟨htT, hno⟩) hnt
  obtain ⟨y, I, hI, hmem, hsum⟩ := hden
  refine ⟨y + (g - t), I, hI, fun x => ?_, ?_⟩
  · rw [hmem x]
    constructor
    · intro h
      rw [mul_add]
      exact matrix_linear_prop_lem_2092 h (witt_subspace_prop_lem_510 id x hgt)
    · intro h
      have h' := matrix_linear_prop_lem_1506 h (witt_subspace_prop_lem_510 id x hgt)
      rwa [mul_add, add_sub_cancel_right] at h'
  · rw [show g - (y + (g - t)) = t - y by ring]
    exact hsum

end Arithmetic2.AllDegreesForm
