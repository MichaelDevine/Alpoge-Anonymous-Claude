module

public import Proofs.WittSubspace.WittSubspaceNs50WittSubspaceNs184

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
open Arithmetic2.V.WittSubspaceNs60 NumberField Module AbcStatement
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

private lemma log_le_lem_1218 (n : ℤ) (hn : n ≠ 0) : artinGaloisDef n = Real.log (n.natAbs : ℝ) := by
  unfold artinGaloisDef
  have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
  rw [Nat.cast_natAbs, Int.cast_abs] at h1 ⊢
  rw [max_eq_right h1]

private lemma abs_ne_zero_lem_222 {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)

private lemma inf_place_finrank_eq_of_sum_lem_10 (F : Type) [Field F] [NumberField F] :
    ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem witt_subspace_eq_lem_2978 : IsWittSubspaceEqPred810 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 finrank_lt_lem_48 d φ _
  refine ⟨2 * d ^ 2 + 2 * d + 1, ?_⟩
  intro F _ _ hd L₀ L H h_lt_hyp_1648 h_le_hyp_12488 h_step_hyp_9914
  obtain ⟨hD1, hx⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 F
  have h_lt_hyp_842 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hH : 1 ≤ H := hD1.trans h_le_hyp_12488
  set gg := Ideal.span (insert L₀ (Set.range L))
  have hle : Ideal.span {L₀} ≤ gg := Ideal.span_mono (by simp)
  obtain ⟨sumDef_606, h_step_hyp_24928⟩ := Ideal.dvd_iff_le.mpr hle
  have h_ideal_hyp_50 : Ideal.span {L₀} ≠ ⊥ := by simpa using h_lt_hyp_1648
  have h_ne_hyp_458 : sumDef_606 ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at h_step_hyp_24928; exact h_ideal_hyp_50 h_step_hyp_24928
  have h_ne_hyp_212 : gg ≠ ⊥ := by intro h; rw [h, Ideal.bot_mul] at h_step_hyp_24928; exact h_ideal_hyp_50 h_step_hyp_24928
  have core_arithmetic_le_lem_1142 : Algebra.norm ℤ L₀ ≠ 0 := by simpa using h_lt_hyp_1648
  have hsplit : artinGaloisDef (Algebra.norm ℤ L₀) = Real.log (Ideal.absNorm gg) + Real.log (Ideal.absNorm sumDef_606) := by
    rw [log_le_lem_1218 _ core_arithmetic_le_lem_1142, ← Ideal.absNorm_span_singleton, h_step_hyp_24928, map_mul, Nat.cast_mul,
      Real.log_mul (by linarith [abs_ne_zero_lem_222 h_ne_hyp_212]) (by linarith [abs_ne_zero_lem_222 h_ne_hyp_458])]
  have h_ideal_norm_ideal_hyp_18 : 0 ≤ Real.log (Ideal.absNorm gg) := Real.log_nonneg (abs_ne_zero_lem_222 h_ne_hyp_212)
  have h_ideal_norm_ideal_ne_zero_hyp_12 : 0 ≤ Real.log (Ideal.absNorm sumDef_606) := Real.log_nonneg (abs_ne_zero_lem_222 h_ne_hyp_458)
  have h_step_hyp_45442 : artinGaloisDef (Algebra.norm ℤ L₀) ≤ d * H := by
    have := (hx L₀ L₀).2.2.2.2.2.2.1
    rw [hd] at this
    nlinarith
  set t : InfinitePlace F → ℝ := fun _ => Real.log (Ideal.absNorm sumDef_606) / d
  have h_sum_hyp_270 : ∑ w : InfinitePlace F, (w.mult : ℝ) * t w = Real.log (Ideal.absNorm sumDef_606) := by
    simp only [t, ← Finset.sum_mul, inf_place_finrank_eq_of_sum_lem_10, hd]
    field_simp
  obtain ⟨U, h_step_hyp_15026, h_le_hyp_6554, hUt⟩ := finrank_lt_lem_48 F sumDef_606 h_ne_hyp_458 t h_sum_hyp_270.ge
  rw [hd] at hUt
  have h_step_hyp_11214 : ∀ w, t w ≤ H := fun w => by
    simp only [t]
    rw [div_le_iff₀ h_lt_hyp_842]
    linarith
  have h_ne_zero_hyp_1504 : (U : F) ≠ 0 := by exact_mod_cast h_le_hyp_6554
  have h_le_hyp_12830 : logHeightFinrankDef_2 U ≤ (2 * d + 1) * H := by
    rw [(hx U U).2.2.2.2.2.2.2.2.1 _ (by positivity)]
    intro w
    rw [← Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr h_ne_zero_hyp_1504)]
    have := (abs_le.mp (hUt w)).2
    nlinarith [h_step_hyp_11214 w]
  have h_step_hyp_36638 : artinGaloisDef (Algebra.norm ℤ U) = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) :=
    (hx U U).2.2.2.2.2.2.2.1 h_le_hyp_6554
  have h_step_hyp_62170 : artinGaloisDef (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm sumDef_606) + 2 * d ^ 2 * discrLogAbsDef_6 F := by
    rw [h_step_hyp_36638, ← h_sum_hyp_270]
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w + 2 * d * discrLogAbsDef_6 F) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hUt w)).2])
        (by positivity)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, inf_place_finrank_eq_of_sum_lem_10, hd] at this
    nlinarith
  have h_log_hyp_72 : Real.log (Ideal.absNorm sumDef_606) ≤ artinGaloisDef (Algebra.norm ℤ U) + 2 * d ^ 2 * discrLogAbsDef_6 F := by
    rw [h_step_hyp_36638, ← h_sum_hyp_270]
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - 2 * d * discrLogAbsDef_6 F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hUt w)).1])
        (by positivity)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, inf_place_finrank_eq_of_sum_lem_10, hd] at this
    nlinarith
  have hUle : Ideal.span {U} ≤ sumDef_606 := (Ideal.span_singleton_le_iff_mem sumDef_606).mpr h_step_hyp_15026
  obtain ⟨mm, hmm⟩ := Ideal.dvd_iff_le.mpr hUle
  have h_ideal_hyp_6 : Ideal.span {U} ≠ ⊥ := by simpa using h_le_hyp_6554
  have h_ne_hyp_110 : mm ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hmm; exact h_ideal_hyp_6 hmm
  have h_ne_zero_hyp_902 : Algebra.norm ℤ U ≠ 0 := by simpa using h_le_hyp_6554
  have h_log_hyp_248 : Real.log (Ideal.absNorm mm) ≤ 2 * d ^ 2 * discrLogAbsDef_6 F := by
    have h_step_hyp_28626 : artinGaloisDef (Algebra.norm ℤ U) = Real.log (Ideal.absNorm sumDef_606) + Real.log (Ideal.absNorm mm) := by
      rw [log_le_lem_1218 _ h_ne_zero_hyp_902, ← Ideal.absNorm_span_singleton, hmm, map_mul, Nat.cast_mul,
        Real.log_mul (by linarith [abs_ne_zero_lem_222 h_ne_hyp_458]) (by linarith [abs_ne_zero_lem_222 h_ne_hyp_110])]
    linarith
  set M : 𝓞 F := ((Ideal.absNorm mm : ℤ) : 𝓞 F)
  have h_mem_hyp_1550 : M ∈ mm := by simp only [M, Int.cast_natCast]; exact Ideal.absNorm_mem mm
  have prop_fld_1538 : M ≠ 0 := by
    simp only [M, Int.cast_natCast, ne_eq, Nat.cast_eq_zero]
    exact Ideal.absNorm_eq_zero_iff.not.mpr h_ne_hyp_110
  have h_step_hyp_36258 : logHeightFinrankDef_2 M = Real.log (Ideal.absNorm mm) := by
    rw [(hx M M).2.2.2.2.2.2.2.2.2, log_le_lem_1218 _ (by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr h_ne_hyp_110)]
    simp
  have hmul : M * L₀ ∈ Ideal.span {U} * gg := by
    have heq : mm * Ideal.span {L₀} = Ideal.span {U} * gg := by rw [h_step_hyp_24928, hmm]; ring
    rw [← heq]
    exact Ideal.mul_mem_mul h_mem_hyp_1550 (Ideal.mem_span_singleton_self L₀)
  obtain ⟨x, h_step_hyp_28648, hUx⟩ := Ideal.mem_span_singleton_mul.mp hmul
  have h_le_hyp_11648 : 0 ≤ discrLogAbsDef_6 F := by linarith
  refine ⟨U, M, x, h_le_hyp_6554, prop_fld_1538, ?_, ?_, h_step_hyp_28648, hUx.symm, ?_⟩
  · nlinarith
  · rw [h_step_hyp_36258]; nlinarith
  · rw [hsplit]; nlinarith

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
