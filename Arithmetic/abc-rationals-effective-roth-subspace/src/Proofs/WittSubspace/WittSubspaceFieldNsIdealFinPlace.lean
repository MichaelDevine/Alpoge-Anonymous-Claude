import Proofs.WittSubspace.WittSubspaceNs696TypesIdealDvdFin
import Proofs.WittSubspace.WittSubspaceFieldNsFieldInfPlaceMatrix

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField Arithmetic2

def idealFinPlaceDef_4 {F : Type} [Field F] [NumberField F] {N q : ℕ} (r : ℕ) (T : Finset (FinitePlace F))
    (IsArtinGaloisExistsPred252 : FinitePlace F → Fin q) (a : FinitePlace F → Fin N → ℕ) (g : Fin q × Fin N) :
             Ideal (𝓞 F) :=
  ∏ v ∈ T.filter (fun v => IsArtinGaloisExistsPred252 v = g.1), v.maximalIdeal.asIdeal ^ (a v g.2 / r)

theorem witt_subspace_le_lem_428 {c m r : ℕ} (a : ℕ) (hc : 0 < c) (hr : r = c * (m + 1)) :
    (1 - 1 / (c : ℝ)) * a - r ≤ ((r - m : ℕ) : ℝ) * (a / r : ℕ) := by
  have hm : m + 1 ≤ r := hr ▸ Nat.le_mul_of_pos_left _ hc
  have h₁ : (a : ℝ) ≤ r * (a / r : ℕ) + r := by
    exact_mod_cast (Nat.div_add_mod a r).symm.trans_le
        (Nat.add_le_add_left (Nat.mod_lt a (by omega)).le _)
  have h₂ : (m : ℝ) * (a / r : ℕ) ≤ 1 / c * a := by
    rw [one_div_mul_eq_div, le_div_iff₀' (by exact_mod_cast hc), ← mul_assoc]
    exact_mod_cast (Nat.mul_le_mul_right _ (hr ▸ Nat.mul_le_mul_left c m.le_succ)).trans
        (Nat.mul_div_le a r)
  rw [Nat.cast_sub (by omega)]
  linarith

theorem abs_sum_prod_le_lem_4 {F ι : Type} [Field F] [NumberField F] (s : Finset ι) (x : ι → 𝓞 F) :
    WittSubspaceNs70.logHeightFinrankDef_2 (∏ i ∈ s, x i) ≤ ∑ i ∈ s, WittSubspaceNs70.logHeightFinrankDef_2 (x i) := by
  refine (log_le_of_norm_lem _ (∏ i ∈ s, max 1 (house (x i : F)))
    (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ =>
        le_max_left _ _)
    fun φ => ?_).trans_eq (Real.log_prod fun _ _ => by positivity)
  simp only [RingOfIntegers.coe_eq_algebraMap, map_prod, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (norm_embedding_le_house _ φ).trans (le_max_right _ _)

theorem witt_subspace_le_lem_718 (N q d t : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    6 * N * (d + 2) * coreArithmeticDef_2922 N q t + 1 ≤ coreArithmeticDef_2932 N q d t ∧ 3 + 6 * N * prod_eq_lem_196 N q t * d ≤ coreArithmeticDef_2932 N q d t := by
  have hr : 0 < prod_eq_lem_196 N q t := by unfold prod_eq_lem_196; positivity
  have hl : 1 ≤ kappa9 N q t := by
    show 0 < _
    unfold kappa9
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by unfold kappa8; omega))
        (by omega)
  have h4 : 2 ≤ coreArithmeticDef_166 N q t := hN.trans (Nat.le_mul_of_pos_left N hq)
  have hgs : coreArithmeticDef_1526 N q t = kappa9 N q t * N * prod_eq_lem_196 N q t := rfl
  have hw : coreArithmeticDef_1526 N q t * coreArithmeticDef_166 N q t * (8 * d * N + 8) + 4 * N + 4 ≤ coreArithmeticDef_2932 N q d t := by
    unfold coreArithmeticDef_2932; omega
  constructor
  · have hG : 2 * coreArithmeticDef_2922 N q t ≤ coreArithmeticDef_1526 N q t :=
      calc _ ≤ N * (prod_eq_lem_196 N q t * kappa9 N q t) := Nat.mul_le_mul hN
            (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
        _ = _ := by rw [hgs]; ring
    have : 6 * N * (d + 2) * coreArithmeticDef_2922 N q t ≤ coreArithmeticDef_1526 N q t * coreArithmeticDef_166 N q t * (8 * d * N + 8) :=
      calc _ = 2 * coreArithmeticDef_2922 N q t * (3 * N * (d + 2)) := by ring
        _ ≤ coreArithmeticDef_1526 N q t * (2 * (8 * d * N + 8)) := Nat.mul_le_mul hG (by nlinarith)
        _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)).trans_eq (mul_assoc _ _ _).symm
    omega
  · have hA : 6 * N * prod_eq_lem_196 N q t * d ≤ N * prod_eq_lem_196 N q t * (8 * d * N) := by
      have h0 : 6 * (N * prod_eq_lem_196 N q t * d) ≤ (8 * N) * (N * prod_eq_lem_196 N q t * d) :=
          Nat.mul_le_mul_right _ (by omega)
      calc 6 * N * prod_eq_lem_196 N q t * d = 6 * (N * prod_eq_lem_196 N q t * d) := by ring
        _ ≤ (8 * N) * (N * prod_eq_lem_196 N q t * d) := h0
        _ = N * prod_eq_lem_196 N q t * (8 * d * N) := by ring
    have hB : 1 ≤ N * prod_eq_lem_196 N q t := Nat.mul_pos (by omega) hr
    have hln : 1 ≤ kappa9 N q t * coreArithmeticDef_166 N q t := Nat.mul_pos hl (by omega)
    have : 3 + 6 * N * prod_eq_lem_196 N q t * d ≤ coreArithmeticDef_1526 N q t * coreArithmeticDef_166 N q t * (8 * d * N + 8) := by
      calc 3 + 6 * N * prod_eq_lem_196 N q t * d ≤ N * prod_eq_lem_196 N q t * (8 * d * N) + N * prod_eq_lem_196 N q t * 8 := by omega
        _ = N * prod_eq_lem_196 N q t * (8 * d * N + 8) := by ring
        _ ≤ (kappa9 N q t * coreArithmeticDef_166 N q t) * (N * prod_eq_lem_196 N q t * (8 * d * N + 8)) :=
            Nat.le_mul_of_pos_left _ hln
        _ = coreArithmeticDef_1526 N q t * coreArithmeticDef_166 N q t * (8 * d * N + 8) := by rw [hgs]; ring
    omega

theorem witt_subspace_eq_lem_1764 (h_step_hyp_43102 : IsFinPlaceFinrankSumExistsPred) : IsFinPlaceFinrankLinIndepExistsPred2 kappa26 := by
  classical
  intro N q d t u hN F _ _ hd B _hB T IsArtinGaloisExistsPred252 y _hy a J h_step_hyp_28046 h_step_hyp_4084 h_step_hyp_42902 h_step_hyp_30152 zmodDef_48 h_step_hyp_35598 matrix_eq_zero_lem_168 h_card_hyp_30
  replace h_card_hyp_30 := PLift.up h_card_hyp_30
  have hN1 : 1 ≤ N := by omega
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have h_le_hyp_11796 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have card : Fintype.card (Fin q × Fin N) = coreArithmeticDef_166 N q t := by simp [coreArithmeticDef_166]
  obtain ⟨v₀⟩ := fin_place_finrank_ne_zero_lem (F := F)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact (IsArtinGaloisExistsPred252 v₀).elim0)
  have h_eq_zero_hyp_4 : ∀ v : FinitePlace F, (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlg : ∀ v : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := fun v =>
    Real.log_nonneg (h_eq_zero_hyp_4 v).le
  have h_step_hyp_43338 : ∀ g, (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g) : ℝ) =
      ∏ v ∈ T.filter (fun v => IsArtinGaloisExistsPred252 v = g.1), (Ideal.absNorm v.maximalIdeal.asIdeal :
          ℝ) ^ (a v g.2 / prod_eq_lem_196 N q t) := by
    intro g
    simp only [idealFinPlaceDef_4, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  have h_step_hyp_40252 : ∀ g, (0 : ℝ) < Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g) := by
    intro g
    rw [h_step_hyp_43338]
    exact Finset.prod_pos fun v _ => pow_pos (by linarith [h_eq_zero_hyp_4 v]) _
  have h_step_hyp_19248 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g) := by
    intro g
    have h : 0 < Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g) := by exact_mod_cast h_step_hyp_40252 g
    exact_mod_cast h
  have h_ne_zero_hyp_1200 : ∀ g, idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g ≠ ⊥ := by
    intro g h
    have h1 := h_step_hyp_40252 g
    rw [h, Ideal.absNorm_bot] at h1
    simp at h1
  have h_log_le_hyp_1198 : ∀ g, Real.log (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g)) =
      ∑ v ∈ T.filter (fun v => IsArtinGaloisExistsPred252 v = g.1),
      ((a v g.2 / prod_eq_lem_196 N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro g
    rw [h_step_hyp_43338, Real.log_prod (fun v _ => (pow_pos (by linarith [h_eq_zero_hyp_4 v]) _).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have h_sum_mem_hyp_140 : ∑ g, Real.log (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g)) = ∑ v ∈ T,
      ((∑ i, a v i / prod_eq_lem_196 N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    simp_rw [h_log_le_hyp_1198, Nat.cast_sum, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right, Finset.sum_comm (s := T)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_fiberwise T IsArtinGaloisExistsPred252 fun v =>
      ((a v i / prod_eq_lem_196 N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
  have h_sum_hyp_20 : ∑ g, Real.log (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g)) ≤ 6 * (d : ℝ) * N * J :=
    h_sum_mem_hyp_140.trans_le (le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Finset.sum_le_sum fun i _ => Nat.div_le_self _ _)) (hlg v)) h_step_hyp_30152)
  have h_log_hyp_360 : ∀ g, Real.log (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g)) ≤
      6 * (d : ℝ) * N * J := fun g =>
    (Finset.single_le_sum (fun g' _ => Real.log_nonneg (h_step_hyp_19248 g')) (Finset.mem_univ g)).trans h_sum_hyp_20
  have hdisc : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have h_le_hyp_852 : 1 ≤ matrixMatrixDef_218 B := le_max_left _ _
  have h_le_hyp_3720 : 0 ≤ Real.log (matrixMatrixDef_218 B) := Real.log_nonneg h_le_hyp_852
  have hH : finPlaceDiscrLogDef_2 B = 1 + Real.log |(discr F : ℝ)| + Real.log (matrixMatrixDef_218 B) := rfl
  have h_le_hyp_1782 : 1 ≤ finPlaceDiscrLogDef_2 B := by rw [hH]; linarith
  have hS0 : 0 ≤ discrLogAbsDef_10 F d := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_eq_hyp_1224 : discrLogAbsDef_10 F d ≤ kappa3 d * finPlaceDiscrLogDef_2 B :=
    mul_le_mul_of_nonneg_left (by rw [hH]; linarith) (Nat.cast_nonneg _)
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) matrix_eq_zero_lem_168
  have h_le_hyp_2026 : ∀ X Y : ℕ, X ≤ 2 + coreArithmeticDef_166 N q t * d + (d + 2) * coreArithmeticDef_1526 N q t * coreArithmeticDef_166 N q t +
      coreArithmeticDef_1526 N q t * coreArithmeticDef_166 N q t * d + coreArithmeticDef_166 N q t + prod_eq_lem_196 N q t * coreArithmeticDef_166 N q t * d + prod_eq_lem_196 N q t * d →
      Y ≤ N + 1 → kappa3 d * X + Y ≤ kappa26 N q d t u := by
    intro X Y hX hY
    unfold kappa26
    have := Nat.mul_le_mul_left (kappa3 d) hX
    omega
  have h_step_hyp_30148 : ∀ X Y : ℕ, kappa3 d * X + Y ≤ kappa26 N q d t u →
      (X : ℝ) * discrLogAbsDef_10 F d + Y * finPlaceDiscrLogDef_2 B ≤ (kappa26 N q d t u : ℝ) * finPlaceDiscrLogDef_2 B := by
    intro X Y h
    have h1 : ((kappa3 d * X + Y : ℕ) : ℝ) * finPlaceDiscrLogDef_2 B ≤ (kappa26 N q d t u : ℝ) * finPlaceDiscrLogDef_2 B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
    have h2 : (X : ℝ) * discrLogAbsDef_10 F d ≤ X * (kappa3 d * finPlaceDiscrLogDef_2 B) :=
        mul_le_mul_of_nonneg_left h_eq_hyp_1224 (Nat.cast_nonneg _)
    push_cast at h1
    linarith
  have h_disjoint_hyp_10 : discrLogAbsDef_10 F d ≤ J := by
    have h := h_step_hyp_30148 1 0 (h_le_hyp_2026 1 0 (by omega) (by omega))
    push_cast at h
    linarith

  have hsg : ∀ g, ∃ x ∈ idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g, x ≠ 0 ∧ ∀ w : InfinitePlace F,
      w (x : F) ≤ Real.exp (discrLogAbsDef_10 F d) * (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g) :
          ℝ) ^ ((1 : ℝ) / d) :=
    fun g => witt_subspace_le_lem_694 d F hd (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g) (h_ne_zero_hyp_1200 g)
  choose sumDef_606 h_eq_hyp_4496 h_ne_zero_hyp_446 h_step_hyp_55894 using hsg
  have h_exists_hyp_404 : ∀ g, ∃ m : Ideal (𝓞 F), Ideal.span {sumDef_606 g} = idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g * m :=
      fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g)).mpr
        (h_eq_hyp_4496 g))
  choose m hm using h_exists_hyp_404
  have mvpoly_poly_tot_deg_exists_lem_32 : ∀ g, m g ≠ ⊥ := by
    intro g h
    have h1 := hm g
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
    exact h_ne_zero_hyp_446 g h1
  have h_eq_hyp_1912 : ∀ g, 0 < Ideal.absNorm (m g) := fun g =>
    Nat.pos_of_ne_zero fun h => mvpoly_poly_tot_deg_exists_lem_32 g (Ideal.absNorm_eq_zero_iff.mp h)
  have h_step_hyp_57732 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (m g) := fun g => by exact_mod_cast h_eq_hyp_1912 g
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : ℤ, M = ∏ g, (Ideal.absNorm (m g) : ℤ) := ⟨_, rfl⟩
  have h_lt_hyp_924 : 0 < M := by
    rw [h_step_hyp_22732]
    exact Finset.prod_pos fun g _ => by exact_mod_cast h_eq_hyp_1912 g
  have h_ideal_dvd_hyp_4 : ∀ g, m g ∣ Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (m g)).mpr
        (by simpa using Ideal.absNorm_mem (m g)))
  have hmM : ∀ g, m g ∣ Ideal.span {(M : 𝓞 F)} := fun g =>
    (h_ideal_dvd_hyp_4 g).trans (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
      (Int.cast_dvd_cast _ _ (by rw [h_step_hyp_22732]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g))))
  have hnorm : ∀ g, |(Algebra.norm ℤ (sumDef_606 g) : ℝ)| =
      (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g) : ℝ) * Ideal.absNorm (m g) := by
    intro g
    have h1 := congrArg Ideal.absNorm (hm g)
    rw [Ideal.absNorm_span_singleton, map_mul] at h1
    have h2 : ((Algebra.norm ℤ (sumDef_606 g)).natAbs : ℝ) = |(Algebra.norm ℤ (sumDef_606 g) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  have h_step_hyp_22282 : ∀ g, WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) ≤ discrLogAbsDef_10 F d + Real.log
      (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g)) / d := by
    intro g
    have hR1 : 1 ≤ Real.exp (discrLogAbsDef_10 F d) * (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g) :
        ℝ) ^ ((1 : ℝ) / d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hS0)
          (Real.one_le_rpow (h_step_hyp_19248 g) (by positivity))
    refine (log_le_of_norm_lem (sumDef_606 g) _ hR1 fun φ => ?_).trans (le_of_eq ?_)
    · rw [← InfinitePlace.apply]
      exact h_step_hyp_55894 g (InfinitePlace.mk φ)
    · rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (h_step_hyp_40252 g) _).ne', Real.log_exp,
        Real.log_rpow (h_step_hyp_40252 g)]
      ring
  have h_step_hyp_9438 : ∀ g, WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) ≤ discrLogAbsDef_10 F d + 6 * N * J := by
    intro g
    have h1 := h_step_hyp_22282 g
    have h2 : Real.log (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g)) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h_log_hyp_360 g]
    linarith
  have h_sum_hyp_132 : ∑ g, WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) ≤ coreArithmeticDef_166 N q t * discrLogAbsDef_10 F d + 6 * N * J := by
    have h1 : (∑ g, Real.log (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g))) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h_sum_hyp_20]
    calc ∑ g, WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) ≤ ∑ g, (discrLogAbsDef_10 F d + Real.log
          (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g)) / d) :=
          Finset.sum_le_sum fun g _ => h_step_hyp_22282 g
      _ = coreArithmeticDef_166 N q t * discrLogAbsDef_10 F d + (∑ g, Real.log
          (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g))) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card, Finset.sum_div,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  have h_log_le_hyp_546 : ∀ g, Real.log (Ideal.absNorm (m g)) ≤ d * discrLogAbsDef_10 F d := by
    intro g
    have h1 := (witt_subspace_le_lem_650 d F hd (sumDef_606 g)).1
    have hpos : 0 < |(Algebra.norm ℤ (sumDef_606 g) : ℝ)| := by
      rw [hnorm]
      exact mul_pos (h_step_hyp_40252 g) (by linarith [h_step_hyp_57732 g])
    have h2 : Real.log |(Algebra.norm ℤ (sumDef_606 g) : ℝ)| ≤ Arithmetic2.artinGaloisDef (Algebra.norm ℤ (sumDef_606 g)) :=
      Real.log_le_log hpos (le_max_right _ _)
    rw [hnorm, Real.log_mul (h_step_hyp_40252 g).ne' (by linarith [h_step_hyp_57732 g])] at h2
    have h3 := mul_le_mul_of_nonneg_left (h_step_hyp_22282 g) (by positivity : (0 : ℝ) ≤ d)
    have h4 : (d : ℝ) * (discrLogAbsDef_10 F d + Real.log (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g)) / d) =
        d * discrLogAbsDef_10 F d + Real.log (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g)) := by
      field_simp
    linarith
  have h_le_hyp_3986 : Real.log (M : ℝ) ≤ coreArithmeticDef_166 N q t * d * discrLogAbsDef_10 F d := by
    have e : Real.log (M : ℝ) = ∑ g, Real.log (Ideal.absNorm (m g)) := by
      rw [h_step_hyp_22732, Int.cast_prod, Real.log_prod]
      · simp
      · intro g _
        exact_mod_cast (h_eq_hyp_1912 g).ne'
    rw [e]
    calc ∑ g, Real.log (Ideal.absNorm (m g)) ≤ ∑ _g : Fin q × Fin N, (d : ℝ) * discrLogAbsDef_10 F d :=
          Finset.sum_le_sum fun g _ => h_log_le_hyp_546 g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]; ring
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℤ) ≤ M := by omega
    exact_mod_cast this
  have h_step_hyp_53524 : Arithmetic2.artinGaloisDef M = Real.log M := by
    unfold Arithmetic2.artinGaloisDef
    rw [abs_of_pos (by linarith), max_eq_right hM1]

  have hrel : ∀ (g : Fin q) (i : Fin N) (b : Fin (N - 1)), ∃ z : 𝓞 F,
      (M : 𝓞 F) ^ prod_eq_lem_196 N q t * ∑ j, B g i j * y b j = sumDef_606 (g, i) ^ prod_eq_lem_196 N q t * z := by
    intro g i b
    have h_step_hyp_53834 : idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a (g, i) ^ prod_eq_lem_196 N q t ∣ Ideal.span
        {∑ j, B g i j * y b j} := by
      unfold idealFinPlaceDef_4
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      apply Finset.prod_dvd_of_coprime
      · intro v _ v' _ h_eq_hyp_9068
        exact (Ideal.isCoprime_of_isMaximal fun h =>
          h_eq_hyp_9068 ((FinitePlace.maximalIdeal_inj v v').mp
                  (IsDedekindDomain.HeightOneSpectrum.ext h))).pow
      · intro v core_arithmetic_eq_lem_15176
        obtain ⟨h_step_hyp_43026, h_step_hyp_11082⟩ := Finset.mem_filter.mp core_arithmetic_eq_lem_15176
        apply ideal_dvd_of_fin_place_ideal_norm_lem
        have hf : IsArtinGaloisExistsPred252 v = g := h_step_hyp_11082
        have h1 := zmodDef_48 v h_step_hyp_43026 i b
        rw [hf] at h1
        have h_step_hyp_41258 : finPlaceMatrixSumDef B g i (fun j => ((y b j : 𝓞 F) : F)) =
            ((∑ j, B g i j * y b j : 𝓞 F) : F) := by
          simp only [finPlaceMatrixSumDef, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
        rw [h_step_hyp_41258] at h1
        have polynomial_rings_eq_lem_5740 : a v i / prod_eq_lem_196 N q t * prod_eq_lem_196 N q t ≤ a v i := Nat.div_mul_le_self _ _
        exact h1.trans (inv_anti₀ (pow_pos (by linarith [h_eq_zero_hyp_4 v]) _)
            (pow_le_pow_right₀ (h_eq_zero_hyp_4 v).le polynomial_rings_eq_lem_5740))
    have h_step_hyp_40926 : m (g, i) ^ prod_eq_lem_196 N q t ∣ Ideal.span {(M : 𝓞 F) ^ prod_eq_lem_196 N q t} := by
      rw [← Ideal.span_singleton_pow]
      exact pow_dvd_pow_of_dvd (hmM (g, i)) _
    have log_height_le_lem_26 : Ideal.span {sumDef_606 (g, i) ^ prod_eq_lem_196 N q t} ∣
        Ideal.span {(M : 𝓞 F) ^ prod_eq_lem_196 N q t * ∑ j, B g i j * y b j} := by
      rw [← Ideal.span_singleton_pow, hm (g, i), mul_pow, ← Ideal.span_singleton_mul_span_singleton,
        mul_comm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a (g, i) ^ _)]
      exact mul_dvd_mul h_step_hyp_40926 h_step_hyp_53834
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp log_height_le_lem_26
  choose polynomialRingsDef_766 h_step_hyp_19990 using hrel
  have hW : ∀ v : FinitePlace F, ∃ f, v (((M ^ coreArithmeticDef_1526 N q t : ℤ) : 𝓞 F) : F) ≤
      v ((∏ f' ∈ Finset.univ.erase f, ∏ i, sumDef_606 (f', i) ^ coreArithmeticDef_2922 N q t : 𝓞 F) : F) := by
    intro v
    refine ⟨IsArtinGaloisExistsPred252 v, ?_⟩
    rw [← Finset.prod_product' (f := fun f' i => sumDef_606 (f', i) ^ coreArithmeticDef_2922 N q t)]
    generalize hs : Finset.univ.erase (IsArtinGaloisExistsPred252 v) ×ˢ (Finset.univ : Finset (Fin N)) = s
    have hnot : ¬ (∏ g ∈ s, idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g ^ coreArithmeticDef_2922 N q t) ≤ v.maximalIdeal.asIdeal := by
      intro hle
      obtain ⟨g, hg, hle'⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp hle
      have core_arithmetic_eq_lem_15176 := witt_subspace_mem_of_fin_place_ideal_lem v _ _ (Ideal.IsPrime.le_of_pow_le hle')
      exact (Finset.mem_erase.mp (Finset.mem_product.mp (hs ▸ hg)).1).1
          (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2.symm
    obtain ⟨z, h_mem_hyp_1992, h_step_hyp_8818⟩ := SetLike.not_le_iff_exists.mp hnot
    apply witt_subspace_le_of_fin_place_ideal_lem v z _ _ h_step_hyp_8818
    have e1 : ∀ g, Ideal.span {sumDef_606 g ^ coreArithmeticDef_2922 N q t} =
        idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g ^ coreArithmeticDef_2922 N q t * m g ^ coreArithmeticDef_2922 N q t := by
      intro g
      rw [← Ideal.span_singleton_pow, hm g, mul_pow]
    have log_height_le_lem_26 : Ideal.span {∏ g ∈ s, sumDef_606 g ^ coreArithmeticDef_2922 N q t} ∣
        (∏ g ∈ s, idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g ^ coreArithmeticDef_2922 N q t) * Ideal.span
            {((M ^ coreArithmeticDef_1526 N q t : ℤ) : 𝓞 F)} := by
      rw [← Ideal.prod_span_singleton]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib]
      apply mul_dvd_mul_left
      calc ∏ g ∈ s, m g ^ coreArithmeticDef_2922 N q t ∣ ∏ g ∈ s,
            Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} ^ coreArithmeticDef_1526 N q t :=
            Finset.prod_dvd_prod_of_dvd _ _ fun g _ =>
              (pow_dvd_pow_of_dvd (h_ideal_dvd_hyp_4 g) _).trans (pow_dvd_pow _ (abs_le_lem_216 q t hN1))
        _ ∣ ∏ g, Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} ^ coreArithmeticDef_1526 N q t :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
        _ = Ideal.span {((M ^ coreArithmeticDef_1526 N q t : ℤ) : 𝓞 F)} := by
            rw [Finset.prod_pow, Ideal.prod_span_singleton, Ideal.span_singleton_pow, h_step_hyp_22732]
            push_cast
            rfl
    exact Ideal.dvd_iff_le.mp log_height_le_lem_26 (Ideal.mul_mem_mul h_mem_hyp_1992 (Ideal.mem_span_singleton_self _))
  obtain ⟨A, h_sum_hyp_230, h_eq_hyp_5770⟩ := h_step_hyp_43102 d F hd (Fin q) (fun f => ∏ i, sumDef_606 (f, i) ^ coreArithmeticDef_2922 N q t)
      (M ^ coreArithmeticDef_1526 N q t)
    (fun f => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h_ne_zero_hyp_446 _))
        (pow_ne_zero _ h_lt_hyp_924.ne') hW
  have h_le_hyp_10434 : ∀ g, 0 ≤ WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) := fun g => log_norm_le_lem_6 (sumDef_606 g)
  have hwb := witt_subspace_le_lem_718 N q d t hN hq core_arithmetic_eq_lem_3242
  have h_le_hyp_4220 : Arithmetic2.artinGaloisDef M ≤ (kappa26 N q d t u : ℝ) * finPlaceDiscrLogDef_2 B := by
    have h := h_step_hyp_30148 (coreArithmeticDef_166 N q t * d) 0 (h_le_hyp_2026 _ 0 (by omega) (by omega))
    push_cast at h
    rw [h_step_hyp_53524]
    linarith
  have h_step_hyp_37934 : ∀ g, WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) ≤ (8 * (d : ℝ) * N + 8) * J := by
    intro g
    have h1 := h_step_hyp_9438 g
    have h2 : (N : ℝ) * J ≤ d * (N * J) := le_mul_of_one_le_left
        (mul_nonneg (by positivity) h_lt_hyp_1466) hdR
    have h3 : 0 ≤ (N : ℝ) * J := mul_nonneg (by positivity) h_lt_hyp_1466
    linarith
  have h_step_hyp_8754 : ∀ g, WittSubspaceNs70.logHeightFinrankDef_2 (A g) ≤ coreArithmeticDef_2932 N q d t * J := by
    intro g
    have h1 := h_eq_hyp_5770 g
    have hV : ∑ f, WittSubspaceNs70.logHeightFinrankDef_2 (∏ i, sumDef_606 (f, i) ^ coreArithmeticDef_2922 N q t) ≤
        coreArithmeticDef_1526 N q t * (coreArithmeticDef_166 N q t * discrLogAbsDef_10 F d) + coreArithmeticDef_2922 N q t * (6 * N * J) :=
      calc _ ≤ ∑ f, ∑ i, (coreArithmeticDef_2922 N q t : ℝ) * WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 (f, i)) := Finset.sum_le_sum fun f _ =>
            (abs_sum_prod_le_lem_4 _ _).trans (Finset.sum_le_sum fun i _ => witt_subspace_le_lem_388 _ _)
        _ = coreArithmeticDef_2922 N q t * ∑ g', WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g') := by rw [Finset.mul_sum, Fintype.sum_prod_type]
        _ ≤ coreArithmeticDef_2922 N q t * (coreArithmeticDef_166 N q t * discrLogAbsDef_10 F d) + coreArithmeticDef_2922 N q t * (6 * N * J) :=
            (mul_le_mul_of_nonneg_left h_sum_hyp_132 (Nat.cast_nonneg _)).trans_eq (mul_add _ _ _)
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (abs_le_lem_216 q t hN1))
            (by positivity)) le_rfl
    have h_step_hyp_43328 := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ).2 (show q ≤ coreArithmeticDef_166 N q t from Nat.le_mul_of_pos_right q hN1)) hS0
    have hx : Arithmetic2.artinGaloisDef (M ^ coreArithmeticDef_1526 N q t) ≤ coreArithmeticDef_1526 N q t * (coreArithmeticDef_166 N q t * d * discrLogAbsDef_10 F d) := by
      have h_le_hyp_13224 : (1 : ℝ) ≤ ((M ^ coreArithmeticDef_1526 N q t : ℤ) : ℝ) := by push_cast; exact one_le_pow₀ hM1
      unfold Arithmetic2.artinGaloisDef
      rw [abs_of_pos (by linarith), max_eq_right h_le_hyp_13224]
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left h_le_hyp_3986 (Nat.cast_nonneg _)
    simp only [Fintype.card_fin] at h1
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
    have h4 := h_step_hyp_30148 ((d + 2) * coreArithmeticDef_1526 N q t * coreArithmeticDef_166 N q t + coreArithmeticDef_1526 N q t * coreArithmeticDef_166 N q t * d + coreArithmeticDef_166 N q
        t + 1) 0
      (h_le_hyp_2026 _ 0 (by omega) (by omega))
    push_cast at h4
    have h5 : ((6 * N * (d + 2) * coreArithmeticDef_2922 N q t + 1 : ℕ) : ℝ) * J ≤ coreArithmeticDef_2932 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.1) h_lt_hyp_1466
    push_cast at h5
    linarith
  have h_step_hyp_40006 : ∀ g i b, WittSubspaceNs70.logHeightFinrankDef_2 (polynomialRingsDef_766 g i b) ≤ coreArithmeticDef_2932 N q d t * J := by
    intro g i b
    have hhy : ∀ b' j, house ((y b' j : 𝓞 F) : F) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
        fun b' j =>
      (le_max_right _ _).trans ((Real.log_le_iff_le_exp
          (lt_of_lt_of_le one_pos (le_max_left _ _))).mp (h_step_hyp_35598 b' j))
    have h_eq_hyp_6446 : ∀ j, house ((B g i j : 𝓞 F) : F) ≤ matrixMatrixDef_218 B := fun j => by
      unfold matrixMatrixDef_218
      refine le_max_of_le_right ?_
      refine le_ciSup_of_le (Set.finite_range fun f' : Fin q => ⨆ i' : Fin N, ⨆ j' : Fin N,
        house ((B f' i' j' : 𝓞 F) : F)).bddAbove g ?_
      refine le_ciSup_of_le (Set.finite_range fun i' : Fin N => ⨆ j' : Fin N,
        house ((B g i' j' : 𝓞 F) : F)).bddAbove i ?_
      exact le_ciSup (Set.finite_range fun j' : Fin N => house ((B g i j' : 𝓞 F) : F)).bddAbove j
    have h_step_hyp_1130 : house (((∑ j, B g i j * y b j : 𝓞 F)) : F) ≤
        N * (matrixMatrixDef_218 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := by
      simp only [map_sum, map_mul]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ j, house (algebraMap (𝓞 F) F (B g i j) * algebraMap (𝓞 F) F (y b j)) ≤
            ∑ _j : Fin N, matrixMatrixDef_218 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
            Finset.sum_le_sum fun j _ => (house_mul_le _ _).trans
              (mul_le_mul (h_eq_hyp_6446 j) (hhy b j) (house_nonneg _) (by linarith))
        _ = _ := by simp
    set c0 := Real.exp (-(((d : ℝ) - 1) * WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 (g, i)))) with hc0
    have h_lt_hyp_1930 : 0 < c0 := Real.exp_pos _
    have h_abs_hyp_8 := (witt_subspace_le_lem_650 d F hd (sumDef_606 (g, i))).2 (h_ne_zero_hyp_446 (g, i))
    set Q := (M : ℝ) ^ prod_eq_lem_196 N q t * (N * (matrixMatrixDef_218 B * Real.exp
        ((1 + 1 / (8 * (N : ℝ))) * J))) with hQ
    set E := Real.exp (prod_eq_lem_196 N q t * (((d : ℝ) - 1) * WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 (g, i)))) with hE
    have h_step_hyp_39136 : c0 ^ prod_eq_lem_196 N q t * E = 1 := by
      rw [hc0, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have h_step_hyp_9322 : 1 ≤ Q := by
      rw [hQ]
      have e1 : (1 : ℝ) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := Real.one_le_exp (by positivity)
      have e2 : (1 : ℝ) ≤ matrixMatrixDef_218 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
          one_le_mul_of_one_le_of_one_le h_le_hyp_852 e1
      have matrix_linear_eq_lem_9940 : (1 : ℝ) ≤ N * (matrixMatrixDef_218 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) e2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) matrix_linear_eq_lem_9940
    have val_fld_2826 : 1 ≤ E := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by linarith) (h_le_hyp_10434 (g, i))))
    have h_step_hyp_25648 : ∀ φ : F →+* ℂ, ‖φ ((polynomialRingsDef_766 g i b : 𝓞 F) : F)‖ ≤ Q * E := by
      intro φ
      have hw : c0 ≤ ‖φ ((sumDef_606 (g, i) : 𝓞 F) : F)‖ := by
        have h := h_abs_hyp_8 (InfinitePlace.mk φ)
        rw [InfinitePlace.apply] at h
        have hpos : 0 < ‖φ ((sumDef_606 (g, i) : 𝓞 F) : F)‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr
              ((RingOfIntegers.coe_ne_zero_iff).mpr (h_ne_zero_hyp_446 (g, i))))
        calc c0 ≤ Real.exp (Real.log ‖φ ((sumDef_606 (g, i) : 𝓞 F) : F)‖) := Real.exp_le_exp.mpr h
          _ = _ := Real.exp_log hpos
      have h_step_hyp_51576 : ((M : ℤ) : F) ^ prod_eq_lem_196 N q t * ((∑ j, B g i j * y b j : 𝓞 F) : F) =
          ((sumDef_606 (g, i) : 𝓞 F) : F) ^ prod_eq_lem_196 N q t * ((polynomialRingsDef_766 g i b : 𝓞 F) : F) := by
        have := congrArg (algebraMap (𝓞 F) F) (h_step_hyp_19990 g i b)
        simpa only [map_mul, map_pow, map_intCast] using this
      have hn := congrArg (fun z : F => ‖φ z‖) h_step_hyp_51576
      simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast] at hn
      have hL := norm_embedding_le_house (((∑ j, B g i j * y b j : 𝓞 F)) : F) φ
      have hce : c0 ^ prod_eq_lem_196 N q t ≤ ‖φ ((sumDef_606 (g, i) : 𝓞 F) : F)‖ ^ prod_eq_lem_196 N q t :=
        pow_le_pow_left₀ h_lt_hyp_1930.le hw _
      have h_abs_hyp_108 : |(M : ℝ)| = M := abs_of_pos (by linarith)
      rw [h_abs_hyp_108] at hn
      have h_step_hyp_18182 := norm_nonneg (φ ((polynomialRingsDef_766 g i b : 𝓞 F) : F))
      have hQ' : ‖φ ((polynomialRingsDef_766 g i b : 𝓞 F) : F)‖ * c0 ^ prod_eq_lem_196 N q t ≤ Q := by
        rw [hQ]
        calc ‖φ ((polynomialRingsDef_766 g i b : 𝓞 F) : F)‖ * c0 ^ prod_eq_lem_196 N q t ≤
              ‖φ ((polynomialRingsDef_766 g i b : 𝓞 F) : F)‖ * ‖φ ((sumDef_606 (g, i) : 𝓞 F) : F)‖ ^ prod_eq_lem_196 N q t :=
              mul_le_mul_of_nonneg_left hce h_step_hyp_18182
          _ = (M : ℝ) ^ prod_eq_lem_196 N q t * ‖φ (((∑ j, B g i j * y b j : 𝓞 F)) : F)‖ := by rw [hn]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans h_step_hyp_1130) (pow_nonneg (by linarith) _)
      calc ‖φ ((polynomialRingsDef_766 g i b : 𝓞 F) : F)‖ = ‖φ ((polynomialRingsDef_766 g i b : 𝓞 F) : F)‖ * (c0 ^ prod_eq_lem_196 N q t * E) := by
            rw [h_step_hyp_39136, mul_one]
        _ = (‖φ ((polynomialRingsDef_766 g i b : 𝓞 F) : F)‖ * c0 ^ prod_eq_lem_196 N q t) * E := by ring
        _ ≤ Q * E := mul_le_mul_of_nonneg_right hQ' (by linarith)
    have diff_on_diff_exists_lem_8 := log_le_of_norm_lem (polynomialRingsDef_766 g i b) (Q * E)
        (one_le_mul_of_one_le_of_one_le h_step_hyp_9322 val_fld_2826) h_step_hyp_25648
    have h_log_hyp_6 : Real.log (Q * E) = prod_eq_lem_196 N q t * Real.log M + (Real.log N + (Real.log (matrixMatrixDef_218 B) +
        (1 + 1 / (8 * (N : ℝ))) * J)) + prod_eq_lem_196 N q t * (((d : ℝ) - 1) * WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 (g, i))) := by
      have hMr : (0 : ℝ) < (M : ℝ) ^ prod_eq_lem_196 N q t := pow_pos (by linarith) _
      have hBe : (0 : ℝ) < matrixMatrixDef_218 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
          mul_pos (by linarith) (Real.exp_pos _)
      have h_exp_lt_hyp : (0 : ℝ) < N * (matrixMatrixDef_218 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
          mul_pos (by linarith) hBe
      rw [hQ, hE, Real.log_mul (mul_pos hMr h_exp_lt_hyp).ne' (Real.exp_pos _).ne',
          Real.log_mul hMr.ne' h_exp_lt_hyp.ne',
        Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) hBe.ne',
            Real.log_mul (ne_of_gt (by linarith)) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
    rw [h_log_hyp_6] at diff_on_diff_exists_lem_8
    have linear_recurrence_eq_lem_486 : (prod_eq_lem_196 N q t : ℝ) * Real.log M ≤ prod_eq_lem_196 N q t * (coreArithmeticDef_166 N q t * d * discrLogAbsDef_10 F d) :=
      mul_le_mul_of_nonneg_left h_le_hyp_3986 (Nat.cast_nonneg _)
    have linear_recurrence_eq_lem_500 : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have linear_recurrence_eq_lem_320 : Real.log (matrixMatrixDef_218 B) ≤ finPlaceDiscrLogDef_2 B := by rw [hH]; linarith
    have linear_recurrence_eq_lem_844 : (1 / (8 * (N : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h_eq_hyp_248 := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_844 h_lt_hyp_1466
    have linear_recurrence_eq_lem_372 : (1 + 1 / (8 * (N : ℝ))) * J ≤ 2 * J := by linarith
    have core_arithmetic_le_of_matrix_zmod_lem : ((d : ℝ) - 1) * WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 (g, i)) ≤ d * (discrLogAbsDef_10 F d + 6 * N * J) :=
      mul_le_mul (by linarith) (h_step_hyp_9438 (g, i)) (h_le_hyp_10434 (g, i)) (by positivity)
    have core_arithmetic_eq_lem_21820 := mul_le_mul_of_nonneg_left core_arithmetic_le_of_matrix_zmod_lem (Nat.cast_nonneg (prod_eq_lem_196 N q t))
    have core_arithmetic_eq_lem_17608 : (N : ℝ) ≤ N * finPlaceDiscrLogDef_2 B := le_mul_of_one_le_right (by positivity) h_le_hyp_1782
    have h4 := h_step_hyp_30148 (prod_eq_lem_196 N q t * coreArithmeticDef_166 N q t * d + prod_eq_lem_196 N q t * d) (N + 1)
        (h_le_hyp_2026 _ _ (by omega) (by omega))
    push_cast at h4
    have h5 : ((3 + 6 * N * prod_eq_lem_196 N q t * d : ℕ) : ℝ) * J ≤ coreArithmeticDef_2932 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.2) h_lt_hyp_1466
    push_cast at h5
    linarith

  have h_eq_hyp_1620 : (kappa9 N q t : ℝ) * finPlaceIdealNormIdealDef_10 T a - kappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) -
      6 * d * N * kappa8 N q * J ≤ ∑ g, (coreArithmeticDef_2922 N q t : ℝ) * Real.log |(Algebra.norm ℤ (sumDef_606 g) : ℝ)| := by
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hl : (0 : ℝ) ≤ kappa9 N q t := Nat.cast_nonneg _
    have hT : Real.log (finPlaceIdealNormIdealDef_4 T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Real.log_prod fun v _ => (one_pos.trans (h_eq_zero_hyp_4 v)).ne'
    have h1 : (1 - 1 / (48 * N * (t + 1))) * idealNormIdealLogDef T a - N * prod_eq_lem_196 N q t * Real.log (finPlaceIdealNormIdealDef_4 T) ≤
        ((prod_eq_lem_196 N q t - coreArithmeticDef_1244 N q t : ℕ) : ℝ) * ∑ g,
            Real.log (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g)) := by
      rw [h_sum_mem_hyp_140, hT, idealNormIdealLogDef, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← sub_mul, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
          Finset.mul_sum]
      refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ =>
        witt_subspace_le_lem_428 (c := 48 * N * (t + 1)) (a v i) (by positivity)
            (by unfold prod_eq_lem_196; ring))) (hlg v)
      simp [Finset.sum_sub_distrib]
    have h2 : finPlaceIdealNormIdealDef_10 T a ≤ idealNormIdealLogDef T a := Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) (hlg v)
    have h3 : 1 / (48 * N * (t + 1)) * idealNormIdealLogDef T a ≤ d * J / (8 * (t + 1)) :=
      (mul_le_mul_of_nonneg_left h_step_hyp_30152 (by positivity)).trans_eq (by field_simp; ring)
    have h4 : N * prod_eq_lem_196 N q t * Real.log (finPlaceIdealNormIdealDef_4 T) ≤ d * J / (8 * (t + 1)) := by
      have h := h_card_hyp_30.down
      simp only [coreArithmeticDef_1408, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
      rw [le_div_iff₀ (by positivity)]
      linarith only [h, le_mul_of_one_le_left h_lt_hyp_1466 hdR]
    have h5 : ∑ g, Real.log (Ideal.absNorm (idealFinPlaceDef_4 (prod_eq_lem_196 N q t) T IsArtinGaloisExistsPred252 a g)) ≤
        ∑ g, Real.log |(Algebra.norm ℤ (sumDef_606 g) : ℝ)| := Finset.sum_le_sum fun g _ => by
      rw [hnorm]
      exact Real.log_le_log (h_step_hyp_40252 g) (le_mul_of_one_le_right (h_step_hyp_40252 g).le (h_step_hyp_57732 g))
    calc _ ≤ kappa9 N q t * (finPlaceIdealNormIdealDef_10 T a - 2 * (d * J / (8 * (t + 1)))) :=
          (sub_le_self _ (by positivity)).trans_eq (by field_simp; ring)
      _ ≤ kappa9 N q t * (((prod_eq_lem_196 N q t - coreArithmeticDef_1244 N q t : ℕ) : ℝ) * ∑ g,
          Real.log |(Algebra.norm ℤ (sumDef_606 g) : ℝ)|) :=
          mul_le_mul_of_nonneg_left (le_trans (by linarith only [h2, h3, h4])
            (h1.trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)))) hl
      _ = _ := by rw [← Finset.mul_sum, coreArithmeticDef_2922, Nat.cast_mul]; ring
  refine ⟨sumDef_606, fun x => polynomialRingsDef_766 x.1 x.2.1 x.2.2, A, M, ?_⟩
  exact
    { val_fld_6148 := h_lt_hyp_924.ne'
      prop_fld_1724 := h_le_hyp_4220
      core_arithmetic_ne_zero_lem_16 := h_ne_zero_hyp_446
      prop_fld_1492 := fun g i b => h_step_hyp_19990 g i b
      sum_prod_mem_fld := by
        have h := h_sum_hyp_230
        push_cast at h
        exact h
      prop_fld_1522 := h_step_hyp_37934
      prop_fld_346 := fun x => h_step_hyp_40006 x.1 x.2.1 x.2.2
      prop_fld_1764 := h_step_hyp_8754
      wittSubspaceDef_534 := h_eq_hyp_1620 }

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
