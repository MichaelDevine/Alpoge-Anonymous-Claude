module
public import Proofs.WittSubspace.WittSubspaceNs60Specialize
public import Proofs.WittSubspace.WittSubspaceNs298ExpLeInf

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60.WittSubspaceNs234
open NumberField Module AbcStatement Height
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Arithmetic2.V.WittSubspaceNs60.WittSubspaceNs312 Arithmetic2.V.WittSubspaceNs60.WittSubspaceNs298

variable {F : Type} [Field F] [NumberField F]

theorem exp_sum_le_of_inf_place_lem {φ : Type} [Fintype φ] (v : InfinitePlace F) (t : φ → F) (f₀ : φ) (c : ℝ)
    (h0 : Real.exp c ≤ v (t f₀)) (h1 : ∀ f ≠ f₀, v (t f) ≤ Real.exp c / (2 * Fintype.card φ)) :
    Real.exp c / 2 ≤ v (∑ f, t f) := by
  classical
  have : Nonempty φ := ⟨f₀⟩
  have hcard : (0 : ℝ) < Fintype.card φ := by exact_mod_cast Fintype.card_pos
  set R := ∑ f ∈ Finset.univ.erase f₀, t f with hR
  have hsplit : ∑ f, t f = t f₀ + R := (Finset.add_sum_erase _ _ (Finset.mem_univ f₀)).symm
  have h_eq_hyp_6180 : v (t f₀) ≤ v (∑ f, t f) + v R := by
    have e : t f₀ = ∑ f, t f + -R := by rw [hsplit]; ring
    calc v (t f₀) = v.1 (∑ f, t f + -R) := by rw [InfinitePlace.coe_apply, ← e]
      _ ≤ v.1 (∑ f, t f) + v.1 (-R) := v.1.add_le _ _
      _ = v (∑ f, t f) + v R := by rw [AbsoluteValue.map_neg]; rfl
  have h_step_hyp_35234 : v R ≤ Real.exp c / 2 := by
    calc v R = v.1 (∑ f ∈ Finset.univ.erase f₀, t f) := rfl
      _ ≤ ∑ f ∈ Finset.univ.erase f₀, v.1 (t f) := v.1.sum_le _ _
      _ ≤ ∑ f ∈ Finset.univ.erase f₀, Real.exp c / (2 * Fintype.card φ) :=
          Finset.sum_le_sum fun f hf => h1 f (Finset.ne_of_mem_erase hf)
      _ ≤ ∑ f : φ, Real.exp c / (2 * Fintype.card φ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
      _ = Real.exp c / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  linarith

theorem witt_subspace_prop_of_inf_place_fin_place_lem_2 {ζ φ : Type} [Fintype ζ] [Fintype φ] (A : ℕ) (z : φ → ζ → F)
    (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ)
    (hzb : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) (hβ : ∀ f, β f ≠ 0) (Θ E : F) (hΘ : Θ ≠ 0)
    (hE : E ≠ 0) (n' : φ → 𝓞 F) (hn' : ∀ f, n' f ≠ 0) (m : φ → Option ζ → 𝓞 F)
    (hm0 : ∀ f, m f none = n' f) (hm : ∀ f i, (m f (some i) : F) = n' f * z f i)
    (L₀ : 𝓞 F) (L : φ → 𝓞 F) (h_lt_hyp_1648 : (L₀ : F) = E * Θ) (hL : ∀ f, (L f : F) = E * n' f ^ A / β f)
    (sumDef_606 : Ideal (𝓞 F))
    (h_step_hyp_24928 : Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ L)) *
      Ideal.absNorm sumDef_606 = Ideal.absNorm (Ideal.span {L₀})) :
    ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) + infPlaceFinPlaceDef_2 β a b
      - A * ∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      Real.log (Ideal.absNorm sumDef_606) := by
  classical
  have h_step_hyp_23760 : ∀ f, (n' f : F) ≠ 0 := fun f h => hn' f (by exact_mod_cast h)
  have h_ne_zero_hyp_890 : L₀ ≠ 0 := fun h => mul_ne_zero hE hΘ (by rw [← h_lt_hyp_1648, h]; simp)
  obtain ⟨S1, hS1⟩ := fin_place_eq_lem_22 β hβ
  obtain ⟨CoreArithmeticNs2740, hS2⟩ := fin_place_eq_lem_22 (fun f => (n' f : F)) h_step_hyp_23760
  obtain ⟨MatrixLinearNs2454, val_fld_3972⟩ := fin_place_eq_lem_22 (fun _ : Unit => Θ) (fun _ => hΘ)
  obtain ⟨PolynomialRingsNs136, val_fld_1558⟩ := fin_place_eq_lem_22 (fun _ : Unit => E) (fun _ => hE)
  set S := S1 ∪ CoreArithmeticNs2740 ∪ MatrixLinearNs2454 ∪ PolynomialRingsNs136 with hS
  have h_step_hyp_6392 : ∀ w ∉ S, ∀ f, w (β f) = 1 := fun w hw => hS1 w (by simp [hS] at hw; tauto)
  have hSn : ∀ w ∉ S, ∀ f, w (n' f : F) = 1 := fun w hw => hS2 w (by simp [hS] at hw; tauto)
  have h_step_hyp_24688 : ∀ w ∉ S, w Θ = 1 := fun w hw => val_fld_3972 w (by simp [hS] at hw; tauto) ()
  have hSE : ∀ w ∉ S, w E = 1 := fun w hw => val_fld_1558 w (by simp [hS] at hw; tauto) ()
  have h_step_hyp_39108 : ∀ w ∉ S, w (L₀ : F) = 1 := fun w hw => by rw [h_lt_hyp_1648, map_mul, hSE w hw, h_step_hyp_24688 w hw, one_mul]
  have h_step_hyp_30912 : ∀ w : FinitePlace F, 0 < w Θ := fun w => FinitePlace.pos_iff.mpr hΘ
  have pE : ∀ w : FinitePlace F, 0 < w E := fun w => FinitePlace.pos_iff.mpr hE
  have pβ : ∀ (w : FinitePlace F) f, 0 < w (β f) := fun w f => FinitePlace.pos_iff.mpr (hβ f)
  have suppCoeffSumDef_2 : ∀ (w : FinitePlace F) f, 0 < w (n' f : F) := fun w f => FinitePlace.pos_iff.mpr (h_step_hyp_23760 f)
  set x : Option φ → 𝓞 F := fun o => Option.elim o L₀ L with hx
  have hgg := ideal_norm_ideal_mem_of_fin_place_lem_2 x none h_ne_zero_hyp_890 S h_step_hyp_39108
  have h_eq_hyp_7084 := ideal_norm_ideal_mem_of_fin_place_lem_2 (fun _ : Unit => L₀) () h_ne_zero_hyp_890 S h_step_hyp_39108
  rw [Set.range_const] at h_eq_hyp_7084
  simp only [ciSup_const] at h_eq_hyp_7084
  have hmn : ∀ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) =
      - ∑ w ∈ S, Real.log (⨆ j, w (m f j : F)) := fun f =>
    ideal_norm_ideal_mem_of_fin_place_lem_2 (m f) none (by rw [hm0]; exact hn' f) S (fun w hw => by rw [hm0]; exact hSn w hw f)
  have h_ideal_norm_ideal_hyp_18 : Ideal.absNorm (Ideal.span (Set.range x)) ≠ 0 := by
    intro h; rw [h, zero_mul] at h_step_hyp_24928
    have : Ideal.span {L₀} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    exact this (Ideal.absNorm_eq_zero_iff.mp h_step_hyp_24928.symm)
  have h_ideal_norm_ideal_ne_zero_hyp_12 : Ideal.absNorm sumDef_606 ≠ 0 := by
    intro h; rw [h, mul_zero] at h_step_hyp_24928
    have : Ideal.span {L₀} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    exact this (Ideal.absNorm_eq_zero_iff.mp h_step_hyp_24928.symm)
  have diff_on_diff_exists_lem_8 : Real.log (Ideal.absNorm sumDef_606) =
      Real.log (Ideal.absNorm (Ideal.span {L₀})) - Real.log (Ideal.absNorm (Ideal.span (Set.range x))) := by
    rw [← h_step_hyp_24928]; push_cast
    rw [Real.log_mul (by exact_mod_cast h_ideal_norm_ideal_hyp_18) (by exact_mod_cast h_ideal_norm_ideal_ne_zero_hyp_12)]; ring
  have contDef_4 : ∀ (w : FinitePlace F) f, 0 < w (L f : F) := fun w f => by
    rw [hL]
    exact FinitePlace.pos_iff.mpr (div_ne_zero (mul_ne_zero hE (pow_ne_zero _ (h_step_hyp_23760 f))) (hβ f))
  have h_step_hyp_46934 : ∀ w : FinitePlace F, w (L (b w) : F) ≤ ⨆ o, w (x o : F) := fun w =>
    le_ciSup (f := fun o => w (x o : F)) (Set.finite_range fun o => w (x o : F)).bddAbove (some (b w))
  have core_arithmetic_exists_lem_630 : ∀ w : FinitePlace F, Real.log (w (L (b w) : F)) - Real.log (w (L₀ : F)) =
      A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ) := fun w => by
    rw [hL, h_lt_hyp_1648, map_div₀, map_mul, map_mul, map_pow,
      Real.log_div (mul_pos (pE w) (pow_pos (suppCoeffSumDef_2 w _) _)).ne' (pβ w _).ne',
      Real.log_mul (pE w).ne' (pow_pos (suppCoeffSumDef_2 w _) _).ne', Real.log_mul (pE w).ne' (h_step_hyp_30912 w).ne', Real.log_pow]
    ring
  have h_step_hyp_19556 : ∀ w : FinitePlace F, (⨆ j, w (m (b w) j : F)) = w (n' (b w) : F) := fun w => by
    apply le_antisymm
    · apply ciSup_le
      intro j
      cases j with
      | none => rw [hm0]
      | some i => rw [hm, map_mul]; exact mul_le_of_le_one_right (suppCoeffSumDef_2 w _).le (hzb w i)
    · have h := le_ciSup (f := fun j => w (m (b w) j : F))
        (Set.finite_range fun j => w (m (b w) j : F)).bddAbove none
      simpa [hm0] using h
  have h_step_hyp_54488 : ∀ (w : FinitePlace F) f, Real.log (⨆ j, w (m f j : F)) ≤ 0 := fun w f =>
    Real.log_nonpos ((apply_nonneg w _).trans (le_ciSup (f := fun j => w (m f j : F))
        (Set.finite_range fun j => w (m f j : F)).bddAbove none))
      (ciSup_le fun j => fin_place_ideal_le_lem w (m f j))
  have hn_ge : ∀ w : FinitePlace F, ∑ f, Real.log (⨆ j, w (m f j : F)) ≤ Real.log (w (n' (b w) : F)) :=
    fun w => by
      rw [← h_step_hyp_19556 w]
      have h := Finset.single_le_sum (f := fun f => -Real.log (⨆ j, w (m f j : F)))
        (fun f _ => neg_nonneg.mpr (h_step_hyp_54488 w f)) (Finset.mem_univ (b w))
      simp only [Finset.sum_neg_distrib] at h
      linarith
  have h_eq_hyp_5222 := inf_place_log_eq_zero_of_fin_place_lem_6 hΘ S h_step_hyp_24688
  have horder : infPlaceFinPlaceDef_2 β a b =
      -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ w ∈ S, Real.log (w (β (b w)))) := by
    unfold infPlaceFinPlaceDef_2
    congr 2
    apply finsum_eq_sum_of_support_subset
    intro w hw
    rw [Finset.mem_coe]
    by_contra h
    exact (Function.mem_support.mp hw) (by rw [h_step_hyp_6392 w h (b w), Real.log_one])
  have h_eq_hyp_1326 : ∑ w ∈ S, (A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ)) ≤
      Real.log (Ideal.absNorm sumDef_606) := by
    rw [diff_on_diff_exists_lem_8, hgg, h_eq_hyp_7084]
    have h1 : ∀ w ∈ S, A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ) ≤
        Real.log (⨆ o, w (x o : F)) - Real.log (w (L₀ : F)) := fun w _ => by
      rw [← core_arithmetic_exists_lem_630 w]
      have h := Real.log_le_log (contDef_4 w (b w)) (h_step_hyp_46934 w)
      linarith
    calc _ ≤ ∑ w ∈ S, (Real.log (⨆ o, w (x o : F)) - Real.log (w (L₀ : F))) := Finset.sum_le_sum h1
      _ = _ := by rw [Finset.sum_sub_distrib]; ring
  have hnS : -(∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f))))) ≤
      ∑ w ∈ S, Real.log (w (n' (b w) : F)) := by
    simp only [hmn]
    rw [Finset.sum_neg_distrib, neg_neg, Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => hn_ge w
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have e1 : ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) + ∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) := by
    rw [← Finset.sum_add_distrib]; congr 1; ext v; ring
  have e2 : ∑ w ∈ S, (A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ)) =
      A * ∑ w ∈ S, Real.log (w (n' (b w) : F)) - ∑ w ∈ S, Real.log (w (β (b w))) -
        ∑ w ∈ S, Real.log (w Θ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [horder]
  nlinarith [h_eq_hyp_1326, e1, e2, h_eq_hyp_5222, mul_le_mul_of_nonneg_left hnS hA]

end Arithmetic2.V.WittSubspaceNs60.WittSubspaceNs234
