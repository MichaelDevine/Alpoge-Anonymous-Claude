module
public import Proofs.WittVector.WittNumberFieldMvpoly10

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

private lemma place_finrank_eq_of_number_field_lem_7 (F : Type) [Field F] [NumberField F] :
    ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem aux_lem_12856 : auxDef_7505 := by
  intro hL hP d
  refine ⟨2 * d ^ 2 + 2 * d, fun F _ _ hd D T hD h_step_24382 => ?_⟩
  obtain ⟨h_step_54600, hx⟩ := hL F
  have aux_sym_1538 : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have h_step_5457 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by rw [place_finrank_eq_of_number_field_lem_7, hd]
  have hD0 : 0 ≤ aux_sym_2211 D := (hx D D).2.2.2.1
  have hT : 0 ≤ T := hD0.trans h_step_24382
  have h_step_25156 : aux_sym_17 (Algebra.norm ℤ D) ≤ d * aux_sym_2211 D := by
    have := (hx D D).2.2.2.2.2.2.1
    rwa [hd] at this
  have h_step_33768 := (hx D D).2.2.2.2.2.2.2.1 hD
  have h_step_53920 : (d : ℝ) * aux_sym_2211 D ≤ d * T := mul_le_mul_of_nonneg_left h_step_24382 (by linarith)
  obtain ⟨ζ, -, hζ, h_step_9825⟩ := hP F ⊤ (by simp) (fun w => T - Real.log (w (D : F))) (by
    rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_5457, ← h_step_33768]
    linarith)
  rw [hd] at h_step_9825
  set E : ℝ := 2 * d * aux_sym_7133 F with hE
  have h_step_6134 : (ζ : F) ≠ 0 := by exact_mod_cast hζ
  have hDF : (D : F) ≠ 0 := by exact_mod_cast hD
  have hw : ∀ w : InfinitePlace F, T - E ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ T + E := by
    intro w
    have h := abs_le.mp (h_step_9825 w)
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * D by push_cast; rfl, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr h_step_6134).ne'
      (InfinitePlace.pos_iff.mpr hDF).ne']
    constructor <;> linarith [h.1, h.2]
  have h_step_41879 : ζ * D ≠ 0 := mul_ne_zero hζ hD
  have h_step_11764 : aux_sym_2211 (ζ * D) ≤ T + E := by
    refine ((hx (ζ * D) 0).2.2.2.2.2.2.2.2.1 (T + E) (by positivity)).mpr fun w => ?_
    have hpos : 0 < w ((ζ * D : 𝓞 F) : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast h_step_41879)
    exact (Real.log_le_iff_le_exp hpos).mp (hw w).2
  have h_step_24081 : d * (T - E) ≤ aux_sym_17 (Algebra.norm ℤ (ζ * D)) := by
    rw [(hx (ζ * D) 0).2.2.2.2.2.2.2.1 h_step_41879, ← h_step_5457, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w).1 (Nat.cast_nonneg _)
  have h_step_43111 : aux_sym_2211 ζ ≤ aux_sym_2211 (ζ * D) + ((d : ℝ) - 1) * aux_sym_2211 D := by
    have := (hx ζ D).2.2.2.2.1 hD
    rwa [hd] at this
  have h_step_45764 : ((d : ℝ) - 1) * aux_sym_2211 D ≤ ((d : ℝ) - 1) * T := mul_le_mul_of_nonneg_left h_step_24382 (by linarith)
  have hsq : 0 ≤ (d : ℝ) ^ 2 * aux_sym_7133 F := by positivity
  have hdl : 0 ≤ (d : ℝ) * aux_sym_7133 F := by positivity
  refine ⟨ζ, hζ, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
