import Proofs.WittSubspace.WittSubspaceNs612DescentMvpolyPolyIdealPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612
open PlacedTensorLiouville NumberField Module Arithmetic2.V Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70

private def infPlaceDef_42 {F : Type} [Field F] [NumberField F] (g : InfinitePlace F → ℝ) :
    mixedEmbedding.mixedSpace F :=
  (fun w => g w.1, fun w => (g w.1 : ℂ))

private lemma abs_eq_of_inf_place_lem {F : Type} [Field F] [NumberField F] (g : InfinitePlace F → ℝ)
    (w : InfinitePlace F) : mixedEmbedding.normAtPlace w (infPlaceDef_42 g) = |g w| := by
  rcases w.isReal_or_isComplex with hw | hw
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw]
    simp [infPlaceDef_42, Real.norm_eq_abs]
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hw]
    simp [infPlaceDef_42]

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_470 (hI : InfPlaceIdealNormIdealStruct10) {F : Type} [Field F] [NumberField F]
    (g : InfinitePlace F → ℝ) :
    ∃ u : 𝓞 F, ∀ w : InfinitePlace F,
      w (u : F) ≤ |g w| + finrankExpDef_4 F ∧ |g w| - finrankExpDef_4 F ≤ w (u : F) := by
  obtain ⟨u, hu, h_eq_hyp_3334⟩ := hI F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos) (by simp)
      (infPlaceDef_42 g)
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  refine ⟨a, fun w => ?_⟩
  have h := h_eq_hyp_3334 w
  rw [mul_one] at h
  have hE : mixedEmbedding.normAtPlace w (mixedEmbedding F (algebraMap (𝓞 F) F a)) = w (a : F) :=
    mixedEmbedding.normAtPlace_apply w _
  have hP := abs_eq_of_inf_place_lem g w
  have h1 := mixedEmbedding.normAtPlace_add_le w (infPlaceDef_42 g)
    (-(infPlaceDef_42 g - mixedEmbedding F (algebraMap (𝓞 F) F a)))
  have h2 := mixedEmbedding.normAtPlace_add_le w (mixedEmbedding F (algebraMap (𝓞 F) F a))
    (infPlaceDef_42 g - mixedEmbedding F (algebraMap (𝓞 F) F a))
  rw [mixedEmbedding.normAtPlace_neg, ← sub_eq_add_neg, sub_sub_cancel] at h1
  rw [add_sub_cancel] at h2
  change _ = w (algebraMap (𝓞 F) F a) at hE
  constructor <;> linarith

private lemma witt_subspace_le_of_inf_place_lem_14 {F : Type} [Field F] [NumberField F] {x : F} {B : ℝ}
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun τ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private lemma finrank_log_le_lem_34 {F : Type} [Field F] [NumberField F] (n : ℕ) :
    Real.log (1 + (n + 1) * finrankExpDef_4 F) ≤ (n + 2) * finrankLogDef_14 F := by
  have hL : 0 ≤ discrFinrankLogDef_4 F := by
    unfold discrFinrankLogDef_4
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_diff_hyp_84 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hμ : 2 ≤ finrankExpDef_4 F := by
    unfold finrankExpDef_4
    have := Real.one_le_exp hL
    nlinarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmono : Real.log (1 + (n + 1) * finrankExpDef_4 F) ≤ Real.log (finrankExpDef_4 F * (n + 3 / 2)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hsplit : Real.log (finrankExpDef_4 F * (n + 3 / 2))
      = Real.log 2 + 2 * Real.log (finrank ℚ F) + discrFinrankLogDef_4 F + Real.log (n + 3 / 2) := by
    unfold finrankExpDef_4
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
    push_cast
    ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h3 : Real.log (n + 3 / 2) ≤ n + 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n + 3 / 2)
    linarith
  unfold finrankLogDef_14
  have mvpoly_poly_tot_deg_le_lem_206 : 0 ≤ Real.log (finrank ℚ F) * discrFinrankLogDef_4 F := mul_nonneg h_diff_hyp_84 hL
  nlinarith

theorem witt_subspace_eq_lem_3306 : IsWittSubspaceEqPred912 := by
  classical
  intro hI F _ _ φ _ x
  by_cases hφ : IsEmpty φ
  · exact ⟨0, fun f => isEmptyElim f, fun _ f => isEmptyElim f⟩
  rw [not_isEmpty_iff] at hφ
  set μ := finrankExpDef_4 F
  set n : ℕ := Fintype.card φ
  have hμ : 0 ≤ μ := by unfold μ finrankExpDef_4; positivity
  have hn1 : 1 ≤ n := Fintype.card_pos
  set T : ℝ := 1 + n * μ
  have hT : 0 ≤ T := by positivity
  have hmax : ∀ w : InfinitePlace F, ∃ c, ∀ f, w (x f) ≤ w (x c) := fun w => by
    obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun f => w (x f)) Finset.univ_nonempty
    exact ⟨c, fun f => hc f (Finset.mem_univ f)⟩
  choose c hc using hmax
  have h_step_hyp_47996 : ∀ f : φ, ∃ u : 𝓞 F, ∀ w : InfinitePlace F,
      w (u : F) ≤ |if c w = f then T else 0| + μ ∧ |if c w = f then T else 0| - μ ≤ w (u : F) :=
    fun f => polynomial_rings_prop_of_mvpoly_poly_lem_470 hI (fun w => if c w = f then T else 0)
  choose y hy using h_step_hyp_47996
  refine ⟨y, fun f => ?_, fun w f => ?_⟩
  · have hle : ∀ w : InfinitePlace F, w (y f : F) ≤ 1 + (n + 1) * μ := fun w => by
      have := (hy f w).1
      split_ifs at this <;> simp [abs_of_nonneg hT] at this <;> nlinarith
    exact (Real.log_le_log (lt_max_of_lt_left one_pos)
      (max_le (by nlinarith) (witt_subspace_le_of_inf_place_lem_14 hle))).trans (finrank_log_le_lem_34 n)
  · set M := w (x (c w))
    have hM : 0 ≤ M := AbsoluteValue.nonneg _ _
    have h_eq_hyp_6070 : T - μ ≤ w (y (c w) : F) := by
      have := (hy (c w) w).2
      simpa [abs_of_nonneg hT] using this
    have h_step_hyp_47216 : ∀ f' ∈ Finset.univ.erase (c w), w ((y f' : F) * x f') ≤ μ * M := fun f' hf' => by
      have coeff_ne_zero_of_val_lem : c w ≠ f' := fun h => (Finset.ne_of_mem_erase hf') h.symm
      have := (hy f' w).1
      simp only [coeff_ne_zero_of_val_lem, ↓reduceIte, abs_zero, zero_add] at this
      rw [map_mul]
      exact mul_le_mul this (hc w f') (AbsoluteValue.nonneg _ _) hμ
    have hsum : w (∑ f' ∈ Finset.univ.erase (c w), (y f' : F) * x f') ≤
        ((n : ℝ) - 1) * (μ * M) := by
      refine (AbsoluteValue.sum_le _ _ _).trans ((Finset.sum_le_sum h_step_hyp_47216).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ,
        Nat.cast_sub hn1, Nat.cast_one]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c w))]
    have h_eq_hyp_6180 := AbsoluteValue.add_le w.1
        ((y (c w) : F) * x (c w) + ∑ f' ∈ Finset.univ.erase (c w), (y f' : F) * x f')
      (-∑ f' ∈ Finset.univ.erase (c w), (y f' : F) * x f')
    rw [add_neg_cancel_right, AbsoluteValue.map_neg, map_mul] at h_eq_hyp_6180
    change w (y (c w) : F) * M ≤ w _ + w _ at h_eq_hyp_6180
    have := hc w f
    nlinarith
