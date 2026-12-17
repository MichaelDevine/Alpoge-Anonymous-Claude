import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.Measure.MeasureIntegralNumberField15
import Proofs.Measure.MeasureComplexFinsetMem
import Proofs.Measure.MeasureNumberFieldPlace15
import Proofs.Measure.MeasureNumberFieldPlaceLe5
import Proofs.Measure.MeasureIntegrableIntegral76
import Proofs.Measure.MeasureNumberFieldPlaceEq8
import Proofs.Measure.MeasureIntegrableIntegral90

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma norm_exp_le_of_complex_lem_31 {E : Type*} [Norm E] (f : E → ℂ) (C c C' c' : ℝ) (hC : C ≤ C')
    (hc : c' ≤ c) (h0 : ∀ z, ‖f z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    ∀ z, ‖f z‖ ≤ C' * Real.exp (-c' * ‖z‖ ^ 2) := by
  intro z
  have aux_sym_9176 : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans (h0 z))
  calc ‖f z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2) := h0 z
    _ ≤ C * Real.exp (-c' * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
          nlinarith [mul_nonneg (sub_nonneg.2 hc) (sq_nonneg ‖z‖)])) aux_sym_9176
    _ ≤ C' * Real.exp (-c' * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le

private lemma of_complex_norm_lem_5 {ι : Type*} (f u : ι → ℂ) (B : ℝ) (hf : Summable f)
    (hu : ∀ i, ‖u i‖ ≤ B) : Summable fun i ↦ f i * u i := by
  refine Summable.of_norm_bounded ((summable_norm_iff.2 hf).mul_right B) (fun i ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)

open scoped Classical in
private lemma complex_sqrt_lem_2 (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (n : ℕ) (hn : n ≠ 0) (hnorm : FractionalIdeal.absNorm M = (n : ℚ) * FractionalIdeal.absNorm Λ)
    (X F : ℂ) :
    ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)⁻¹ *
        ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * X * F) =
      X / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * F * (n : ℂ)⁻¹ := by
  have aux_sym_6804 : ((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast (mt FractionalIdeal.absNorm_eq_zero_iff.1 hΛ)
  have hc0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have aux_sym_6653 : ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (abs_pos.2 ?_))
    exact_mod_cast discr_ne_zero K
  have h_step_41701 : (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.2 (pow_ne_zero _ (by norm_num))
  have hcov := mixedEmbedding.covolume_idealLattice (K := K) (Units.mk0 M hM)
  rw [Units.val_mk0, hnorm] at hcov
  rw [hcov]
  push_cast at h_step_41701 ⊢
  field_simp

theorem place_submodule_mem_of_norm_lem (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (h_step_8671 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) :
    aux_sym_153 (Λ : Set K) w A y =
      (-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        aux_sym_153 (aux_decl_175 (M : Set K))
          (aux_sym_2490 (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ (y v)⁻¹) := by
  classical
  have h_step_39682 : ∀ (S : Set K) (u : K → ℂ) (y' : InfinitePlace K → ℝ),
      aux_sym_153 S u A y' = ∑' a : S, u a * aux_sym_318.aux_sym_3533 K A y' (mixedEmbedding K a) := by
    intro S u y'
    unfold aux_sym_153
    refine tsum_congr fun a ↦ ?_
    rw [aux_sym_318.place_complex_eq_of_finset_lem_2, mul_assoc]
  rw [h_step_39682, h_step_39682]
  set h_step_54056 : AddSubgroup K := (Λ : Submodule (𝓞 K) K).toAddSubgroup with h_step_52205
  set AuxNs2769 : AddSubgroup K := (M : Submodule (𝓞 K) K).toAddSubgroup with h_step_11737
  obtain ⟨hfin, hnorm⟩ := aux_sym_318.submodule_card_eq_lem Λ M hΛ hM h_step_8671
  set F : ℝ := (∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) * ∏ v ∈ A, (y v.1)⁻¹ with h_step_29193
  set κ : ℂ := (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * (-I) ^ A.card * (F : ℂ) with hκ
  set g := aux_sym_318.aux_sym_3533 K A y with hg
  set g' := aux_sym_318.aux_sym_3533 K A (fun v ↦ (y v)⁻¹) with hg'
  have hy' : ∀ v, 0 < (y v)⁻¹ := fun v ↦ inv_pos.2 (hy v)
  have hF : ∀ b, aux_sym_318.integralComplexExpDef K g b = κ * g' b := fun b ↦ aux_sym_318.aux_sym_10955 A y hy b
  obtain ⟨C1, c1, hc1, h1⟩ := aux_sym_318.norm_exp_le_of_place_lem_2 A y hy
  obtain ⟨aux_sym_2246, c2, aux_sym_514, h2⟩ := aux_sym_318.norm_exp_le_of_place_lem_2 A (fun v ↦ (y v)⁻¹) hy'
  have h2' : ∀ z, ‖aux_sym_318.integralComplexExpDef K g z‖ ≤ (‖κ‖ * aux_sym_2246) * Real.exp (-c2 * ‖z‖ ^ 2) := by
    intro z
    rw [hF, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 z) (norm_nonneg _)
  have hc : 0 < min c1 c2 := lt_min hc1 aux_sym_514
  have hgd := norm_exp_le_of_complex_lem_31 g C1 c1 (max C1 (‖κ‖ * aux_sym_2246)) (min c1 c2) (le_max_left _ _)
    (min_le_left _ _) h1
  have h_step_6755 := norm_exp_le_of_complex_lem_31 (aux_sym_318.integralComplexExpDef K g) (‖κ‖ * aux_sym_2246) c2 (max C1 (‖κ‖ * aux_sym_2246)) (min c1 c2)
    (le_max_right _ _) (min_le_right _ _) h2'
  have P := fun (N : FractionalIdeal (𝓞 K)⁰ K) (hN : N ≠ 0) (r : K) ↦
    aux_sym_318.trace_complex_of_continuous_lem N hN g (aux_sym_318.continuous_of_place_finset_lem_3 A y) _ _ hc hgd h_step_6755 r
  let aux_sym_8615 : h_step_54056 ≃ (Λ : Set K) := Equiv.subtypeEquivRight (fun x ↦ Iff.rfl)
  let aux_sym_8077 : AuxNs2769 ≃ (M : Set K) := Equiv.subtypeEquivRight (fun x ↦ Iff.rfl)
  have h_step_15662 : Summable fun m : (Λ : Set K) ↦ g (mixedEmbedding K m) * w m :=
    of_complex_norm_lem_5 _ _ B (by simpa using (P Λ hΛ 0).1) (fun i ↦ hw _)
  have hs : Summable fun a : h_step_54056 ↦ w a * g (mixedEmbedding K a) := by
    have := (aux_sym_8615.summable_iff).2 h_step_15662
    refine this.congr fun a ↦ ?_
    simp only [Function.comp_apply]
    rw [mul_comm]
    rfl
  have hL : ∑' a : (Λ : Set K), w a * g (mixedEmbedding K a) =
      ∑' a : h_step_54056, w a * g (mixedEmbedding K a) :=
    (aux_sym_8615.tsum_eq (fun a : (Λ : Set K) ↦ w a * g (mixedEmbedding K a))).symm
  have h_step_37132 : AuxNs2769 ≤ h_step_54056 := fun x hx ↦ h_step_8671 hx
  have hC := aux_sym_318.sum_eq_of_complex_lem_28 h_step_54056 AuxNs2769 h_step_37132 hfin (fun a ↦ w a * g (mixedEmbedding K a)) hs
  rw [hL, hC]
  set aux_sym_5928 : ℂ := ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)
    with h_step_53777
  have hinner : ∀ r : h_step_54056 ⧸ AuxNs2769.addSubgroupOf h_step_54056,
      ∑' m : AuxNs2769, w (((Quotient.out r : h_step_54056) : K) + m) *
          g (mixedEmbedding K (((Quotient.out r : h_step_54056) : K) + m)) =
        ∑' b : aux_decl_175 (M : Set K), w ((Quotient.out r : h_step_54056) : K) * aux_sym_5928⁻¹ *
          (aux_sym_318.integralComplexExpDef K g (mixedEmbedding K b) *
            exp (((2 * Real.pi *
              ((Algebra.trace ℚ K (((Quotient.out r : h_step_54056) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) := by
    intro r
    have hr : ((Quotient.out r : h_step_54056) : K) ∈ Λ := (Quotient.out r).2
    calc _ = ∑' m : AuxNs2769, w ((Quotient.out r : h_step_54056) : K) *
            g (mixedEmbedding K (((Quotient.out r : h_step_54056) : K) + m)) :=
          tsum_congr fun m ↦ by rw [hper _ hr _ m.2]
      _ = w ((Quotient.out r : h_step_54056) : K) *
            ∑' m : (M : Set K), g (mixedEmbedding K (((Quotient.out r : h_step_54056) : K) + m)) := by
          rw [tsum_mul_left]
          congr 1
      _ = _ := by
          rw [(P M hM _).2.2, ← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun b ↦ by ring
  refine (finsum_congr hinner).trans ?_
  let _ : Fintype (h_step_54056 ⧸ AuxNs2769.addSubgroupOf h_step_54056) := Fintype.ofFinite _
  have aux_sym_8090 : ∀ r ∈ (Finset.univ : Finset (h_step_54056 ⧸ AuxNs2769.addSubgroupOf h_step_54056)),
      Summable fun b : aux_decl_175 (M : Set K) ↦ w ((Quotient.out r : h_step_54056) : K) * aux_sym_5928⁻¹ *
          (aux_sym_318.integralComplexExpDef K g (mixedEmbedding K b) *
            exp (((2 * Real.pi *
              ((Algebra.trace ℚ K (((Quotient.out r : h_step_54056) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) := by
    intro r _
    refine (of_complex_norm_lem_5 (fun b : aux_decl_175 (M : Set K) ↦ aux_sym_318.integralComplexExpDef K g (mixedEmbedding K b))
      (fun b : aux_decl_175 (M : Set K) ↦ exp (((2 * Real.pi *
        ((Algebra.trace ℚ K (((Quotient.out r : h_step_54056) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) 1
      (P M hM 0).2.1 (fun b ↦ (Complex.norm_exp_ofReal_mul_I _).le)).mul_left _
  rw [finsum_eq_sum_of_fintype, ← Summable.tsum_finsetSum aux_sym_8090]
  have key : aux_sym_5928⁻¹ * κ = (-I) ^ A.card /
      (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * (F : ℂ) *
      ((Nat.card (h_step_54056 ⧸ AuxNs2769.addSubgroupOf h_step_54056) : ℕ) : ℂ)⁻¹ := by
    rw [h_step_53777, hκ]
    exact complex_sqrt_lem_2 Λ M hΛ hM _ Nat.card_pos.ne' hnorm _ _
  have hE : ∀ t : ℚ, exp (2 * Real.pi * I * (t : ℂ)) = exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I) := by
    intro t
    congr 1
    push_cast
    ring
  rw [← tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  unfold aux_sym_2490
  rw [finsum_eq_sum_of_fintype]
  simp only [hF, hE, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  linear_combination (w ((Quotient.out r : h_step_54056) : K) * g' (mixedEmbedding K b) *
    exp (((2 * Real.pi * ((Algebra.trace ℚ K (((Quotient.out r : h_step_54056) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) *
      I)) * key

end aux_sym_9369

end AuxNs288
