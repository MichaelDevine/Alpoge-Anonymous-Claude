module
public import Proofs.WittSubspace.WittSubspaceNs1084MvpolyPoly1186

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs1084
open NumberField Height Real Module IsDedekindDomain

namespace WittSubspaceNs686

variable {F : Type} [Field F] [NumberField F]

theorem ideal_norm_ideal_le_of_fin_place_lem_56 (w : FinitePlace F) (r : 𝓞 F) (h : r ∈ w.maximalIdeal.asIdeal) :
    w (r : F) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  have h1 : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : NNReal) :=
    HeightOneSpectrum.one_lt_absNorm_nnreal _
  have core_arithmetic_eq_lem_15176 : w.maximalIdeal.valuation F (r : F) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
    rw [show (r : F) = algebraMap (𝓞 F) F r from rfl, HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_le_pow_iff_mem _ r 1).mpr (by rwa [pow_one])
  have he : WithZeroMulInt.toNNReal (ne_zero_of_lt h1) (WithZero.exp (-((1 : ℕ) : ℤ))) =
      (Ideal.absNorm w.maximalIdeal.asIdeal : NNReal)⁻¹ := by
    rw [← zpow_neg_one]; exact NNReal.eq_iff.mpr rfl
  rw [← FinitePlace.norm_embedding_eq w, FinitePlace.norm_embedding']
  have hm := (WithZeroMulInt.toNNReal_strictMono h1).monotone core_arithmetic_eq_lem_15176
  rw [he] at hm
  exact_mod_cast hm

theorem finrank_coeff_nat_deg_eq_zero_lem_2 (w : FinitePlace F) (R : ℕ) : w (R : F) ≤ 1 := by
  induction R with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))

theorem witt_subspace_le_of_fin_place_lem_96 (w : FinitePlace F) {R : ℕ} (hR : 0 < R) (h : w (R : F) < 1) :
    logNorm w ≤ -log (w (R : F)) := by
  have e : (R : F) = algebraMap (𝓞 F) F (R : 𝓞 F) := (map_natCast _ R).symm
  have hmem : (R : 𝓞 F) ∈ w.maximalIdeal.asIdeal := by
    rw [← FinitePlace.norm_embedding_eq w, e] at h
    exact (FinitePlace.norm_lt_one_iff_mem F w.maximalIdeal _).mp h
  have hle := ideal_norm_ideal_le_of_fin_place_lem_56 w _ hmem
  rw [show ((R : 𝓞 F) : F) = (R : F) from e.symm] at hle
  have hpos : 0 < w (R : F) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hR.ne')
  have hl := Real.log_le_log hpos hle
  rw [Real.log_inv] at hl
  unfold logNorm
  linarith

theorem fin_place_ne_zero_lem_14 {ν : Type} [Finite ν] (f : ν → ℝ) (j : ν) (hj : 0 < f j) : 0 < ⨆ i, f i :=
  lt_of_lt_of_le hj (le_ciSup (Set.finite_range f).bddAbove j)

theorem witt_subspace_eq_of_fin_place_lem_68 {ν : Type} [Finite ν] (z : ν → F) (w : FinitePlace F) (j : ν) (hj : z j ≠ 0)
    (h : ∀ i, z i ≠ 0 → w (z i) = 1) : ⨆ i, w (z i) = 1 := by
  have : Nonempty ν := ⟨j⟩
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    by_cases hi : z i = 0
    · simp [hi]
    · exact (h i hi).le
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove j (h j hj).ge

theorem inf_place_sum_mem_of_fin_place_log_height_lem {ν : Type} [Fintype ν] (z : ν → F) (hz : z ≠ 0) (T : Finset (FinitePlace F))
    (hT : ∀ w, w ∉ T → ⨆ i, w (z i) = 1) :
    logHeight z = ∑ v : InfinitePlace F, (v.mult : ℝ) * log (⨆ i, v (z i)) +
      ∑ w ∈ T, log (⨆ i, w (z i)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  have hinf : ∀ v : InfinitePlace F, 0 < ⨆ i, v (z i) := fun v =>
    fin_place_ne_zero_lem_14 _ j (InfinitePlace.pos_iff.mpr hj)
  have hfin : ∀ w : FinitePlace F, 0 < ⨆ i, w (z i) := fun w =>
    fin_place_ne_zero_lem_14 _ j (FinitePlace.pos_iff.mpr hj)
  rw [show logHeight z = log (mulHeight z) from rfl, NumberField.mulHeight_eq hz,
    finprod_eq_prod_of_mulSupport_subset _ (s := T) (fun w hw => by
      by_contra h
      exact hw (hT w h))]
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hinf v) _).ne'
      (Finset.prod_pos fun w _ => hfin w).ne',
    Real.log_prod (fun v _ => (pow_pos (hinf v) _).ne'), Real.log_prod (fun w _ => (hfin w).ne')]
  simp only [Real.log_pow]

theorem finrank_sum_mem_of_fin_place_lem (R : ℕ) (hR : 0 < R) (T : Finset (FinitePlace F))
    (hT : ∀ w, w ∉ T → w (R : F) = 1) : ∑ w ∈ T, -log (w (R : F)) = finrank ℚ F * log R := by
  have h_step_hyp_14068 : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hp := finprod_eq_prod_of_mulSupport_subset (fun w : FinitePlace F => w (R : F)) (s := T)
    (fun w hw => by
      by_contra h
      exact hw (hT w h))
  rw [FinitePlace.prod_eq_inv_abs_norm h_step_hyp_14068] at hp
  have hn : Algebra.norm ℚ (R : F) = (R : ℚ) ^ finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F) R, Algebra.norm_algebraMap]
  rw [hn, abs_of_nonneg (by positivity)] at hp
  rw [Finset.sum_neg_distrib, ← Real.log_prod (fun w _ => (FinitePlace.pos_iff.mpr h_step_hyp_14068).ne'), ← hp]
  push_cast
  rw [Real.log_inv, Real.log_pow]
  ring

end WittSubspaceNs686

open WittSubspaceNs686 in
theorem witt_subspace_eq_lem_2602 : CombinatoricsGraphNs824 := by
  intro F B ι κ μ _ _ _ _ _ _ m k R y x J U schemes_curves_prop_lem_1272 IsArtinGaloisLePred110 h_fin_place_finite_hyp_6 hR hy hx matrix_eq_zero_lem_168 hU h_step_hyp_23802 hL
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hx
  have : Nonempty κ := ⟨i₀⟩
  have h_step_hyp_14068 : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have h_step_hyp_38272 : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hfin : ∀ z : F, {w : FinitePlace F | z ≠ 0 ∧ w z ≠ 1}.Finite := fun z => by
    by_cases hz : z = 0
    · simp [hz]
    · exact (FinitePlace.hasFiniteMulSupport hz).subset fun w hw => hw.2
  set S : Set (FinitePlace F) := {w | schemes_curves_prop_lem_1272 w} ∪ {w | (R : F) ≠ 0 ∧ w (R : F) ≠ 1} ∪
    (⋃ i, {w | y i ≠ 0 ∧ w (y i) ≠ 1}) ∪ (⋃ b, {w | x b ≠ 0 ∧ w (x b) ≠ 1}) ∪
    (⋃ a, {w | J a ≠ 0 ∧ w (J a) ≠ 1}) ∪ ⋃ a, ⋃ i, {w | U a i ≠ 0 ∧ w (U a i) ≠ 1} with hS
  have h_finite_hyp_88 : S.Finite :=
    ((((h_step_hyp_23802.union (hfin _)).union (Set.finite_iUnion fun i => hfin _)).union
      (Set.finite_iUnion fun b => hfin _)).union (Set.finite_iUnion fun a => hfin _)).union
      (Set.finite_iUnion fun a => Set.finite_iUnion fun i => hfin _)
  set T := h_finite_hyp_88.toFinset with h_step_hyp_60652
  have hT : ∀ w, w ∉ T → ¬ schemes_curves_prop_lem_1272 w ∧ w (R : F) = 1 ∧ (∀ i, y i ≠ 0 → w (y i) = 1) ∧
      (∀ b, x b ≠ 0 → w (x b) = 1) ∧ (∀ a, w (J a) = 1) ∧ ∀ a i, w (U a i) = 1 := by
    intro w hw
    simp only [h_step_hyp_60652, Set.Finite.mem_toFinset, hS, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion,
      not_or, not_exists, not_and, not_not] at hw
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, core_arithmetic_eq_lem_23628⟩ := hw
    exact ⟨h1, h2 h_step_hyp_14068, h3, h4, fun a => h5 a (matrix_eq_zero_lem_168 a), fun a i => core_arithmetic_eq_lem_23628 a i (hU a i)⟩
  have hy' := inf_place_sum_mem_of_fin_place_log_height_lem y hy T fun w hw => witt_subspace_eq_of_fin_place_lem_68 y w i₀ hi₀ (hT w hw).2.2.1
  have hx' := inf_place_sum_mem_of_fin_place_log_height_lem x hx T fun w hw => witt_subspace_eq_of_fin_place_lem_68 x w b₀ hb₀ (hT w hw).2.2.2.1
  have hinf : ∀ v : InfinitePlace F, log (⨆ i, v (y i)) ≤
      log R + k * log (⨆ b, v (x b)) + ∑ l, log (v (J (IsArtinGaloisLePred110 l v))) := by
    intro v
    have hX : 0 < ⨆ b, v (x b) := fin_place_ne_zero_lem_14 _ b₀ (InfinitePlace.pos_iff.mpr hb₀)
    have hY : 0 < ⨆ i, v (y i) := fin_place_ne_zero_lem_14 _ i₀ (InfinitePlace.pos_iff.mpr hi₀)
    have h_lt_hyp_794 : ∀ l, 0 < v (J (IsArtinGaloisLePred110 l v)) := fun l => InfinitePlace.pos_iff.mpr (matrix_eq_zero_lem_168 _)
    have hle : ⨆ i, v (y i) ≤ R * (⨆ b, v (x b)) ^ k * ∏ l, v (J (IsArtinGaloisLePred110 l v)) :=
      ciSup_le fun i => hL.infinite v i
    calc log (⨆ i, v (y i)) ≤ log (R * (⨆ b, v (x b)) ^ k * ∏ l, v (J (IsArtinGaloisLePred110 l v))) :=
          Real.log_le_log hY hle
      _ = _ := by
        rw [Real.log_mul (mul_pos h_step_hyp_38272 (pow_pos hX k)).ne' (Finset.prod_pos fun l _ => h_lt_hyp_794 l).ne',
          Real.log_mul h_step_hyp_38272.ne' (pow_pos hX k).ne', Real.log_pow, Real.log_prod (fun l _ => (h_lt_hyp_794 l).ne')]
  have h_step_hyp_51056 : ∀ w : FinitePlace F, log (⨆ i, w (y i)) ≤
      -log (w (R : F)) + k * log (⨆ b, w (x b)) + ∑ l, log (w (J (h_fin_place_finite_hyp_6 l w))) := by
    intro w
    have hX : 0 < ⨆ b, w (x b) := fin_place_ne_zero_lem_14 _ b₀ (FinitePlace.pos_iff.mpr hb₀)
    have hY : 0 < ⨆ i, w (y i) := fin_place_ne_zero_lem_14 _ i₀ (FinitePlace.pos_iff.mpr hi₀)
    have h_lt_hyp_1398 : ∀ l, 0 < w (J (h_fin_place_finite_hyp_6 l w)) := fun l => FinitePlace.pos_iff.mpr (matrix_eq_zero_lem_168 _)
    have h_weighted_homog_hyp_12 : 0 < w (R : F) := FinitePlace.pos_iff.mpr h_step_hyp_14068
    have hle : ⨆ i, w (y i) ≤ (⨆ b, w (x b)) ^ k * (∏ l, w (J (h_fin_place_finite_hyp_6 l w))) / w (R : F) :=
      ciSup_le fun i => (le_div_iff₀' h_weighted_homog_hyp_12).2 (hL.finite w i)
    calc log (⨆ i, w (y i)) ≤ log ((⨆ b, w (x b)) ^ k * (∏ l, w (J (h_fin_place_finite_hyp_6 l w))) / w (R : F)) :=
          Real.log_le_log hY hle
      _ = _ := by
        rw [Real.log_div (mul_pos (pow_pos hX k) (Finset.prod_pos fun l _ => h_lt_hyp_1398 l)).ne' h_weighted_homog_hyp_12.ne',
          Real.log_mul (pow_pos hX k).ne' (Finset.prod_pos fun l _ => h_lt_hyp_1398 l).ne', Real.log_pow,
          Real.log_prod (fun l _ => (h_lt_hyp_1398 l).ne')]
        ring
  have hframe : ∀ l, ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v (J (IsArtinGaloisLePred110 l v))) +
      ∑ w ∈ T, log (w (J (h_fin_place_finite_hyp_6 l w))) - ∑ w ∈ T, (if schemes_curves_prop_lem_1272 w then logNorm w else 0) -
      ∑ w ∈ T, -log (w (R : F)) ≤ infPlaceFinPlaceDef_4 J U (IsArtinGaloisLePred110 l) (h_fin_place_finite_hyp_6 l) := by
    intro l
    unfold infPlaceFinPlaceDef_4
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h
      apply hw
      obtain ⟨-, -, -, -, h5, core_arithmetic_eq_lem_23628⟩ := hT w h
      simp [h5, core_arithmetic_eq_lem_23628])]
    refine le_trans ?_ (add_le_add le_rfl (Finset.sum_le_sum
      (f := fun w => log (w (J (h_fin_place_finite_hyp_6 l w))) - (if schemes_curves_prop_lem_1272 w then logNorm w else 0) - -log (w (R : F)))
      fun w _ => ?_))
    · simp only [Finset.sum_sub_distrib]
      linarith
    · have hN : 0 ≤ logNorm w := Real.log_natCast_nonneg _
      have hR1 := finrank_coeff_nat_deg_eq_zero_lem_2 w R
      have h_weighted_homog_hyp_12 : 0 < w (R : F) := FinitePlace.pos_iff.mpr h_step_hyp_14068
      have diff_on_diff_exists_lem_8 : 0 ≤ -log (w (R : F)) := by
        have := Real.log_nonpos h_weighted_homog_hyp_12.le hR1
        linarith
      have key : (∃ i, w (U (h_fin_place_finite_hyp_6 l w) i) ≠ 1) → ¬ schemes_curves_prop_lem_1272 w → logNorm w ≤ -log (w (R : F)) := by
        intro ⟨i, hi⟩ hb
        have coeff_ne_zero_of_val_lem : w (R : F) ≠ 1 := fun he => hi (hL.unit w he hb l i)
        exact witt_subspace_le_of_fin_place_lem_96 w hR (lt_of_le_of_ne hR1 coeff_ne_zero_of_val_lem)
      have hN' : logNorm w = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := rfl
      split_ifs <;> first | linarith | linarith [key (by assumption) (by assumption)]
  have h_sum_hyp_66 : ∑ᶠ (w) (_ : schemes_curves_prop_lem_1272 w), logNorm w = ∑ w ∈ T, (if schemes_curves_prop_lem_1272 w then logNorm w else 0) := by
    rw [show (∑ᶠ (w) (_ : schemes_curves_prop_lem_1272 w), logNorm w) = ∑ᶠ (w) (_ : w ∈ {w | schemes_curves_prop_lem_1272 w}), logNorm w from rfl,
      finsum_mem_eq_finite_toFinset_sum _ h_step_hyp_23802, ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun w => ?_) fun _ _ => rfl
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨by simp [h_step_hyp_60652, hS, h], h⟩
    · exact fun h => h.2
  have hP := finrank_sum_mem_of_fin_place_lem R hR T fun w hw => (hT w hw).2.1
  have h_step_hyp_6248 : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_sum_hyp_252 : ∑ v : InfinitePlace F, (v.mult : ℝ) * log (⨆ i, v (y i)) ≤
      finrank ℚ F * log R + k * ∑ v : InfinitePlace F, (v.mult : ℝ) * log (⨆ b, v (x b)) +
      ∑ l, ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v (J (IsArtinGaloisLePred110 l v))) := by
    calc ∑ v : InfinitePlace F, (v.mult : ℝ) * log (⨆ i, v (y i)) ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (log R + k * log (⨆ b, v (x b)) +
          ∑ l, log (v (J (IsArtinGaloisLePred110 l v)))) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [← Finset.sum_mul, h_step_hyp_6248]
        congr 1
        · congr 1
          exact Finset.sum_congr rfl fun v _ => by ring
        · exact Finset.sum_comm
  have h_sum_mem_hyp_58 : ∑ w ∈ T, log (⨆ i, w (y i)) ≤ ∑ w ∈ T, -log (w (R : F)) +
      k * ∑ w ∈ T, log (⨆ b, w (x b)) + ∑ l, ∑ w ∈ T, log (w (J (h_fin_place_finite_hyp_6 l w))) := by
    calc ∑ w ∈ T, log (⨆ i, w (y i)) ≤ ∑ w ∈ T, (-log (w (R : F)) + k * log (⨆ b, w (x b)) +
          ∑ l, log (w (J (h_fin_place_finite_hyp_6 l w)))) := Finset.sum_le_sum fun w _ => h_step_hyp_51056 w
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_comm (s := T)]
  have hF := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hframe l
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hF
  rw [hy', hx', h_sum_hyp_66]
  rw [hP] at hF h_sum_mem_hyp_58
  nlinarith [h_sum_hyp_252, h_sum_mem_hyp_58, hF]

end Arithmetic2.V.WittSubspaceNs1084
