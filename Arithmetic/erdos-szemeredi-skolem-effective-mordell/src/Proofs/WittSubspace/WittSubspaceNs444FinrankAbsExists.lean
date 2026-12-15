module
public import Proofs.WittSubspace.WittSubspaceIntegersNsIntegersLogLe1324

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60.WittSubspaceNs444
open PlacedTensorLiouville NumberField Module Arithmetic2.V.WittSubspaceNs60.WittSubspaceIntegersNs
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

theorem finrank_abs_exists_lem {F : Type} [Field F] [NumberField F] {x : 𝓞 F} (hx : x ≠ 0) : (x : F) ≠ 0 := by
  first
  | exact_mod_cast hx
  | simpa using hx

theorem core_arithmetic_exists_lem_1188 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (finrank_lt_lem_48 : WittSubspaceNs124) {F : Type} [Field F] [NumberField F] (D : 𝓞 F)
    (hD : D ≠ 0) : ∃ ζ : 𝓞 F, ζ ≠ 0 ∧ logHeightFinrankDef_2 (ζ * D) ≤ logHeightFinrankDef_2 D + 2 * finrank ℚ F * discrLogAbsDef_6 F ∧
      finrank ℚ F * (logHeightFinrankDef_2 D - 2 * finrank ℚ F * discrLogAbsDef_6 F) ≤ artinGaloisDef (Algebra.norm ℤ (ζ * D)) := by
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with h_abs_hyp_130
  have h_step_hyp_6248 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [h_abs_hyp_130, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  let t : InfinitePlace F → ℝ := fun w => logHeightFinrankDef_2 D - Real.log (w (D : F))
  have hsum : Real.log (Ideal.absNorm (⊤ : Ideal (𝓞 F))) ≤ ∑ w : InfinitePlace F, w.mult * t w := by
    rw [Ideal.absNorm_top]
    simp only [Nat.cast_one, Real.log_one, t, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_hyp_6248, ← log_abs_eq_lem_14 witt_subspace_eq_of_mvpoly_poly_lem_350 D hD]
    have := finrank_le_lem_26 witt_subspace_eq_of_mvpoly_poly_lem_350 D
    linarith
  obtain ⟨ζ, -, prop_fld_972, hζ⟩ := finrank_lt_lem_48 F ⊤ top_ne_bot t hsum
  have h_le_hyp_15032 : 1 ≤ discrLogAbsDef_6 F := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).1
  have hd : 0 ≤ d := by positivity
  have hD' : (D : F) ≠ 0 := finrank_abs_exists_lem hD
  have hζ' : (ζ : F) ≠ 0 := finrank_abs_exists_lem prop_fld_972
  have diff_on_diff_exists_lem_8 : ∀ w : InfinitePlace F, Real.log (w ((ζ * D : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (D : F)) := by
    intro w
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * (D : F) by push_cast; rfl, map_mul,
      Real.log_mul (InfinitePlace.pos_iff.mpr hζ').ne' (InfinitePlace.pos_iff.mpr hD').ne']
  have hbounds : ∀ w : InfinitePlace F, logHeightFinrankDef_2 D - 2 * d * discrLogAbsDef_6 F ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ logHeightFinrankDef_2 D + 2 * d * discrLogAbsDef_6 F := by
    intro w
    have h := abs_le.mp (hζ w)
    rw [diff_on_diff_exists_lem_8]
    simp only [t] at h
    constructor <;> linarith [h.1, h.2]
  have h_step_hyp_47382 : ζ * D ≠ 0 := mul_ne_zero prop_fld_972 hD
  refine ⟨ζ, prop_fld_972, ?_, ?_⟩
  · have hL : 0 ≤ logHeightFinrankDef_2 D + 2 * d * discrLogAbsDef_6 F := by
      have := log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 D
      positivity
    refine (inf_place_exp_le_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _ hL).mpr fun w => ?_
    have hpos : 0 < w ((ζ * D : 𝓞 F) : F) := InfinitePlace.pos_iff.mpr (finrank_abs_exists_lem h_step_hyp_47382)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (hbounds w).2
  · rw [log_abs_eq_lem_14 witt_subspace_eq_of_mvpoly_poly_lem_350 _ h_step_hyp_47382]
    calc d * (logHeightFinrankDef_2 D - 2 * d * discrLogAbsDef_6 F) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (logHeightFinrankDef_2 D - 2 * d * discrLogAbsDef_6 F) := by
          rw [← Finset.sum_mul, h_step_hyp_6248]
      _ ≤ _ := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hbounds w).1 (by positivity)

theorem log_le_lem_866 (X : ℝ) (hX : 0 ≤ X) :
    ∃ w : ℕ, 1 ≤ w ∧ X ≤ Real.log w ∧ Real.log w ≤ X + 1 := by
  refine ⟨⌈Real.exp X⌉₊, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp hX
    exact_mod_cast (this.trans (Nat.le_ceil _))
  · rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _))]
    exact Nat.le_ceil _
  · have hpos : (0 : ℝ) < ⌈Real.exp X⌉₊ := lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _)
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add]
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos X).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : 1 ≤ Real.exp X := Real.one_le_exp hX
    nlinarith

theorem witt_subspace_le_of_log_abs_lem (A W r : ℝ) (d : ℕ) (hA : 0 ≤ A) (hW : 0 ≤ W) (hr : 0 < r) :
    ∃ G : ℕ → ℕ, ∀ j, A + W * d * ∑ i ∈ Finset.range j, (G i : ℝ) ≤ r / 4 * G j := by
  set B : ℕ := ⌈4 * A / r⌉₊
  set Q : ℕ := ⌈1 + 4 * W * d / r⌉₊
  refine ⟨fun j => B * Q ^ j, fun j => ?_⟩
  have hB : 4 * A / r ≤ B := Nat.le_ceil _
  have hQ : 1 + 4 * W * d / r ≤ Q := Nat.le_ceil _
  have hB' : A ≤ r / 4 * B := by
    rw [div_le_iff₀ hr] at hB
    linarith
  have hQ' : W * d ≤ r / 4 * ((Q : ℝ) - 1) := by
    have : 4 * W * d / r ≤ (Q : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hr] at this
    linarith
  have h_eq_hyp_9550 : (∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) = (Q : ℝ) ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := Finset.sum_nonneg fun i _ => by positivity
  push_cast
  rw [← Finset.mul_sum]
  have h_le_hyp_10496 : (0 : ℝ) ≤ B := by positivity
  calc A + W * d * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i)
      ≤ r / 4 * B + r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) := by
        gcongr
    _ = r / 4 * (B * (Q : ℝ) ^ j) := by
        rw [show r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) =
          r / 4 * B * ((∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1)) by ring, h_eq_hyp_9550]
        ring

end Arithmetic2.V.WittSubspaceNs60.WittSubspaceNs444
