import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.ConvexMeasureNs86Deriv2
import Proofs.ConvexMeasure.ConvexMeasureNs86ConvexMeasureMem
import Proofs.WittSubspace.ConvexMeasureNs86IdealSubmoduleEq
import Proofs.WittSubspace.ConvexMeasureNs86ExpLe610
import Proofs.ConvexMeasure.ConvexMeasureNs86Zmod6
import Proofs.WittSubspace.ConvexMeasureNs86WittSubspaceEq
import Proofs.ConvexMeasure.ConvexMeasureNs86IntegrableContExp

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma exp_norm_le_lem_68 {E : Type*} [Norm E] (f : E → ℂ) (C c C' c' : ℝ) (hC : C ≤ C')
    (hc : c' ≤ c) (h0 : ∀ z, ‖f z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    ∀ z, ‖f z‖ ≤ C' * Real.exp (-c' * ‖z‖ ^ 2) := by
  intro z
  have val_fld_5594 : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans (h0 z))
  calc ‖f z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2) := h0 z
    _ ≤ C * Real.exp (-c' * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
          nlinarith [mul_nonneg (sub_nonneg.2 hc) (sq_nonneg ‖z‖)])) val_fld_5594
    _ ≤ C' * Real.exp (-c' * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le

private lemma witt_subspace_prop_of_norm_lem_2 {ι : Type*} (f u : ι → ℂ) (B : ℝ) (hf : Summable f)
    (hu : ∀ i, ‖u i‖ ≤ B) : Summable fun i ↦ f i * u i := by
  refine Summable.of_norm_bounded ((summable_norm_iff.2 hf).mul_right B) (fun i ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)

open scoped Classical in
private lemma ideal_norm_ideal_discr_eq_lem_12 (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (n : ℕ) (hn : n ≠ 0) (hnorm : FractionalIdeal.absNorm M = (n : ℚ) * FractionalIdeal.absNorm Λ)
    (X F : ℂ) :
    ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)⁻¹ *
        ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * X * F) =
      X / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * F * (n : ℂ)⁻¹ := by
  have val_fld_4070 : ((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast (mt FractionalIdeal.absNorm_eq_zero_iff.1 hΛ)
  have hc0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have core_arithmetic_exists_lem_828 : ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (abs_pos.2 ?_))
    exact_mod_cast discr_ne_zero K
  have h_le_hyp_11598 : (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.2 (pow_ne_zero _ (by norm_num))
  have hcov := mixedEmbedding.covolume_idealLattice (K := K) (Units.mk0 M hM)
  rw [Units.val_mk0, hnorm] at hcov
  rw [hcov]
  push_cast at h_le_hyp_11598 ⊢
  field_simp

theorem inf_place_ideal_norm_ideal_eq_lem (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (h_le_hyp_2354 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) :
    matrixLinearDef_20 (Λ : Set K) w A y =
      (-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        matrixLinearDef_20 (matrix_linear_eq_lem_88 (M : Set K))
          (infPlaceCardSumDef (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ (y v)⁻¹) := by
  classical
  have h_step_hyp_44948 : ∀ (S : Set K) (u : K → ℂ) (y' : InfinitePlace K → ℝ),
      matrixLinearDef_20 S u A y' = ∑' a : S, u a * ConvexMeasureNs86.matrix_linear_dvd_of_ideal_prime_lem K A y' (mixedEmbedding K a) := by
    intro S u y'
    unfold matrixLinearDef_20
    refine tsum_congr fun a ↦ ?_
    rw [ConvexMeasureNs86.inf_place_sum_prod_mem_lem, mul_assoc]
  rw [h_step_hyp_44948, h_step_hyp_44948]
  set h_step_hyp_61094 : AddSubgroup K := (Λ : Submodule (𝓞 K) K).toAddSubgroup with h_step_hyp_58986
  set MatrixLinearNs1060 : AddSubgroup K := (M : Submodule (𝓞 K) K).toAddSubgroup with h_step_hyp_13306
  obtain ⟨hfin, hnorm⟩ := ConvexMeasureNs86.ideal_norm_ideal_submodule_eq_lem Λ M hΛ hM h_le_hyp_2354
  set F : ℝ := (∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) * ∏ v ∈ A, (y v.1)⁻¹ with h_step_hyp_33128
  set κ : ℂ := (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * (-I) ^ A.card * (F : ℂ) with hκ
  set g := ConvexMeasureNs86.matrix_linear_dvd_of_ideal_prime_lem K A y with hg
  set g' := ConvexMeasureNs86.matrix_linear_dvd_of_ideal_prime_lem K A (fun v ↦ (y v)⁻¹) with hg'
  have hy' : ∀ v, 0 < (y v)⁻¹ := fun v ↦ inv_pos.2 (hy v)
  have hF : ∀ b, ConvexMeasureNs86.integralDef K g b = κ * g' b := fun b ↦ ConvexMeasureNs86.inf_place_card_prod_mem_lem A y hy b
  obtain ⟨C1, c1, hc1, h1⟩ := ConvexMeasureNs86.exp_norm_le_of_inf_place_lem A y hy
  obtain ⟨ArtinGaloisNs674, c2, norm_le_lem_26, h2⟩ := ConvexMeasureNs86.exp_norm_le_of_inf_place_lem A (fun v ↦ (y v)⁻¹) hy'
  have h2' : ∀ z, ‖ConvexMeasureNs86.integralDef K g z‖ ≤ (‖κ‖ * ArtinGaloisNs674) * Real.exp (-c2 * ‖z‖ ^ 2) := by
    intro z
    rw [hF, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 z) (norm_nonneg _)
  have hc : 0 < min c1 c2 := lt_min hc1 norm_le_lem_26
  have hgd := exp_norm_le_lem_68 g C1 c1 (max C1 (‖κ‖ * ArtinGaloisNs674)) (min c1 c2) (le_max_left _ _)
    (min_le_left _ _) h1
  have h_norm_eq_hyp_2 := exp_norm_le_lem_68 (ConvexMeasureNs86.integralDef K g) (‖κ‖ * ArtinGaloisNs674) c2 (max C1 (‖κ‖ * ArtinGaloisNs674)) (min c1 c2)
    (le_max_right _ _) (min_le_right _ _) h2'
  have P := fun (N : FractionalIdeal (𝓞 K)⁰ K) (hN : N ≠ 0) (r : K) ↦
    ConvexMeasureNs86.convex_measure_eq_of_ideal_cont_lem N hN g (ConvexMeasureNs86.cont_prop_of_inf_place_lem_2 A y) _ _ hc hgd h_norm_eq_hyp_2 r
  let matrix_linear_eq_lem_10958 : h_step_hyp_61094 ≃ (Λ : Set K) := Equiv.subtypeEquivRight (fun x ↦ Iff.rfl)
  let core_arithmetic_le_lem_5014 : MatrixLinearNs1060 ≃ (M : Set K) := Equiv.subtypeEquivRight (fun x ↦ Iff.rfl)
  have h_sum_mem_hyp_46 : Summable fun m : (Λ : Set K) ↦ g (mixedEmbedding K m) * w m :=
    witt_subspace_prop_of_norm_lem_2 _ _ B (by simpa using (P Λ hΛ 0).1) (fun i ↦ hw _)
  have hs : Summable fun a : h_step_hyp_61094 ↦ w a * g (mixedEmbedding K a) := by
    have := (matrix_linear_eq_lem_10958.summable_iff).2 h_sum_mem_hyp_46
    refine this.congr fun a ↦ ?_
    simp only [Function.comp_apply]
    rw [mul_comm]
    rfl
  have hL : ∑' a : (Λ : Set K), w a * g (mixedEmbedding K a) =
      ∑' a : h_step_hyp_61094, w a * g (mixedEmbedding K a) :=
    (matrix_linear_eq_lem_10958.tsum_eq (fun a : (Λ : Set K) ↦ w a * g (mixedEmbedding K a))).symm
  have h_le_hyp_10422 : MatrixLinearNs1060 ≤ h_step_hyp_61094 := fun x hx ↦ h_le_hyp_2354 hx
  have hC := ConvexMeasureNs86.convex_measure_prop_of_sum_lem_26 h_step_hyp_61094 MatrixLinearNs1060 h_le_hyp_10422 hfin (fun a ↦ w a * g (mixedEmbedding K a)) hs
  rw [hL, hC]
  set polynomial_rings_iff_lem_290 : ℂ := ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)
    with h_step_hyp_60770
  have hinner : ∀ r : h_step_hyp_61094 ⧸ MatrixLinearNs1060.addSubgroupOf h_step_hyp_61094,
      ∑' m : MatrixLinearNs1060, w (((Quotient.out r : h_step_hyp_61094) : K) + m) *
          g (mixedEmbedding K (((Quotient.out r : h_step_hyp_61094) : K) + m)) =
        ∑' b : matrix_linear_eq_lem_88 (M : Set K), w ((Quotient.out r : h_step_hyp_61094) : K) * polynomial_rings_iff_lem_290⁻¹ *
          (ConvexMeasureNs86.integralDef K g (mixedEmbedding K b) *
            exp (((2 * Real.pi *
              ((Algebra.trace ℚ K (((Quotient.out r : h_step_hyp_61094) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) := by
    intro r
    have hr : ((Quotient.out r : h_step_hyp_61094) : K) ∈ Λ := (Quotient.out r).2
    calc _ = ∑' m : MatrixLinearNs1060, w ((Quotient.out r : h_step_hyp_61094) : K) *
            g (mixedEmbedding K (((Quotient.out r : h_step_hyp_61094) : K) + m)) :=
          tsum_congr fun m ↦ by rw [hper _ hr _ m.2]
      _ = w ((Quotient.out r : h_step_hyp_61094) : K) *
            ∑' m : (M : Set K), g (mixedEmbedding K (((Quotient.out r : h_step_hyp_61094) : K) + m)) := by
          rw [tsum_mul_left]
          congr 1
      _ = _ := by
          rw [(P M hM _).2.2, ← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun b ↦ by ring
  refine (finsum_congr hinner).trans ?_
  let _ : Fintype (h_step_hyp_61094 ⧸ MatrixLinearNs1060.addSubgroupOf h_step_hyp_61094) := Fintype.ofFinite _
  have finrank_le_lem_260 : ∀ r ∈ (Finset.univ : Finset (h_step_hyp_61094 ⧸ MatrixLinearNs1060.addSubgroupOf h_step_hyp_61094)),
      Summable fun b : matrix_linear_eq_lem_88 (M : Set K) ↦ w ((Quotient.out r : h_step_hyp_61094) : K) * polynomial_rings_iff_lem_290⁻¹ *
          (ConvexMeasureNs86.integralDef K g (mixedEmbedding K b) *
            exp (((2 * Real.pi *
              ((Algebra.trace ℚ K (((Quotient.out r : h_step_hyp_61094) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) := by
    intro r _
    refine (witt_subspace_prop_of_norm_lem_2 (fun b : matrix_linear_eq_lem_88 (M : Set K) ↦ ConvexMeasureNs86.integralDef K g (mixedEmbedding K b))
      (fun b : matrix_linear_eq_lem_88 (M : Set K) ↦ exp (((2 * Real.pi *
        ((Algebra.trace ℚ K (((Quotient.out r : h_step_hyp_61094) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) 1
      (P M hM 0).2.1 (fun b ↦ (Complex.norm_exp_ofReal_mul_I _).le)).mul_left _
  rw [finsum_eq_sum_of_fintype, ← Summable.tsum_finsetSum finrank_le_lem_260]
  have key : polynomial_rings_iff_lem_290⁻¹ * κ = (-I) ^ A.card /
      (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * (F : ℂ) *
      ((Nat.card (h_step_hyp_61094 ⧸ MatrixLinearNs1060.addSubgroupOf h_step_hyp_61094) : ℕ) : ℂ)⁻¹ := by
    rw [h_step_hyp_60770, hκ]
    exact ideal_norm_ideal_discr_eq_lem_12 Λ M hΛ hM _ Nat.card_pos.ne' hnorm _ _
  have hE : ∀ t : ℚ, exp (2 * Real.pi * I * (t : ℂ)) = exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I) := by
    intro t
    congr 1
    push_cast
    ring
  rw [← tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  unfold infPlaceCardSumDef
  rw [finsum_eq_sum_of_fintype]
  simp only [hF, hE, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  linear_combination (w ((Quotient.out r : h_step_hyp_61094) : K) * g' (mixedEmbedding K b) *
    exp (((2 * Real.pi * ((Algebra.trace ℚ K (((Quotient.out r : h_step_hyp_61094) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) *
      I)) * key

end ZetaLSeriesNs44

end Deduction
