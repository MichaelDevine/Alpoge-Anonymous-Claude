module
public import Proofs.WittSubspace.WittSubspaceNs1034PolynomialRingsNs2130

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

private lemma inf_place_finrank_eq_of_sum_lem_10 (F : Type) [Field F] [NumberField F] :
    ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem witt_subspace_eq_lem_1348 : IsWittSubspaceEqPred862 := by
  intro hL hP d
  refine ⟨2 * d ^ 2 + 2 * d, fun F _ _ hd D T hD h_step_hyp_27566 => ?_⟩
  obtain ⟨h_le_hyp_15032, hx⟩ := hL F
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have h_step_hyp_6248 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by rw [inf_place_finrank_eq_of_sum_lem_10, hd]
  have hD0 : 0 ≤ logHeightFinrankDef_2 D := (hx D D).2.2.2.1
  have hT : 0 ≤ T := hD0.trans h_step_hyp_27566
  have h_le_hyp_7018 : artinGaloisDef (Algebra.norm ℤ D) ≤ d * logHeightFinrankDef_2 D := by
    have := (hx D D).2.2.2.2.2.2.1
    rwa [hd] at this
  have h_eq_hyp_5872 := (hx D D).2.2.2.2.2.2.2.1 hD
  have h_step_hyp_60940 : (d : ℝ) * logHeightFinrankDef_2 D ≤ d * T := mul_le_mul_of_nonneg_left h_step_hyp_27566 (by linarith)
  obtain ⟨ζ, -, hζ, h_step_hyp_11184⟩ := hP F ⊤ (by simp) (fun w => T - Real.log (w (D : F))) (by
    rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_hyp_6248, ← h_eq_hyp_5872]
    linarith)
  rw [hd] at h_step_hyp_11184
  set E : ℝ := 2 * d * discrLogAbsDef_6 F with hE
  have h_ne_zero_hyp_210 : (ζ : F) ≠ 0 := by exact_mod_cast hζ
  have hDF : (D : F) ≠ 0 := by exact_mod_cast hD
  have hw : ∀ w : InfinitePlace F, T - E ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ T + E := by
    intro w
    have h := abs_le.mp (h_step_hyp_11184 w)
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * D by push_cast; rfl, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr h_ne_zero_hyp_210).ne'
      (InfinitePlace.pos_iff.mpr hDF).ne']
    constructor <;> linarith [h.1, h.2]
  have h_step_hyp_47382 : ζ * D ≠ 0 := mul_ne_zero hζ hD
  have h_step_hyp_13338 : logHeightFinrankDef_2 (ζ * D) ≤ T + E := by
    refine ((hx (ζ * D) 0).2.2.2.2.2.2.2.2.1 (T + E) (by positivity)).mpr fun w => ?_
    have hpos : 0 < w ((ζ * D : 𝓞 F) : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast h_step_hyp_47382)
    exact (Real.log_le_iff_le_exp hpos).mp (hw w).2
  have h_step_hyp_27230 : d * (T - E) ≤ artinGaloisDef (Algebra.norm ℤ (ζ * D)) := by
    rw [(hx (ζ * D) 0).2.2.2.2.2.2.2.1 h_step_hyp_47382, ← h_step_hyp_6248, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w).1 (Nat.cast_nonneg _)
  have h_le_hyp_12000 : logHeightFinrankDef_2 ζ ≤ logHeightFinrankDef_2 (ζ * D) + ((d : ℝ) - 1) * logHeightFinrankDef_2 D := by
    have := (hx ζ D).2.2.2.2.1 hD
    rwa [hd] at this
  have h_le_hyp_12744 : ((d : ℝ) - 1) * logHeightFinrankDef_2 D ≤ ((d : ℝ) - 1) * T := mul_le_mul_of_nonneg_left h_step_hyp_27566 (by linarith)
  have hsq : 0 ≤ (d : ℝ) ^ 2 * discrLogAbsDef_6 F := by positivity
  have hdl : 0 ≤ (d : ℝ) * discrLogAbsDef_6 F := by positivity
  refine ⟨ζ, hζ, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
