import Proofs.NumberField.NumberFieldPlaceMvpoly139

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681
open NumberField Module aux_sym_349
open scoped nonZeroDivisors

namespace AuxNs2223

variable (F : Type) [Field F] [NumberField F]

abbrev auxDef_3074 : FractionalIdeal (𝓞 F)⁰ F :=
  (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)

lemma aux_ne_zero_lem_117 : auxDef_3074 F ≠ 0 := by
  rw [auxDef_3074, ne_eq, FractionalIdeal.coeIdeal_eq_zero]
  exact differentIdeal_ne_bot

lemma aux_eq_lem_9833 : ((FractionalIdeal.absNorm (auxDef_3074 F) : ℚ) : ℝ) = |(discr F :
    ℝ)| := by
  rw [auxDef_3074, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)]
  simp [Nat.cast_natAbs]

lemma aux_le_lem_9731 : 0 ≤ numberFieldFinrankLogDef_102 F := by
  unfold numberFieldFinrankLogDef_102
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have h := discr_ne_zero F
  have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  exact this

lemma finrank_exp_eq_lem_4 : Real.exp (numberFieldFinrankLogDef_102 F) ^ finrank ℚ F = |(discr F : ℝ)| := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have hD : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  rw [← Real.exp_nat_mul, numberFieldFinrankLogDef_102, mul_div_cancel₀ _ hd.ne', Real.exp_log hD]

lemma place_exp_eq_lem : ∏ w : InfinitePlace F, Real.exp (numberFieldFinrankLogDef_102 F) ^ w.mult = |(discr F : ℝ)| := by
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, finrank_exp_eq_lem_4]

lemma mem_of_trace_lem {x : F} (hx : ∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) :
    x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨y, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
  obtain ⟨m, hm⟩ := hx y
  exact ⟨m, by rw [Algebra.traceForm_apply, hm]; simp⟩

lemma aux_mem_lem_157 {u x : F} (hu : u ∈ auxDef_3074 F)
    (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    u * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have h := FractionalIdeal.mul_mem_mul hu hx
  rwa [auxDef_3074, coeIdeal_differentIdeal ℤ ℚ F (𝓞 F),
    inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h

lemma le_of_place_lem_37 {x : F} {r : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ r) : house x ≤ r := by
  rw [house, canonicalEmbedding.norm_le_iff]
  intro φ
  exact h (InfinitePlace.mk φ)

lemma log_lem_12 {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) :
    Real.log 6 + 2 * L + 2 * R ≤ 3 * (1 + L + R) := by
  have aux_sym_10106 : Real.log 6 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp 1
    calc (6 : ℝ) ≤ (1 + 1) ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [mul_nonneg hL hR]

end AuxNs2223

open AuxNs2223 in
theorem aux_lem_14939 : AuxNs2223 := by
  intro hB F _ _
  set N : InfinitePlace F → ℝ := fun _ => Real.exp (numberFieldFinrankLogDef_102 F)
  obtain ⟨u, hu, hw⟩ := hB F (auxDef_3074 F) N (aux_ne_zero_lem_117 F) (fun _ => Real.exp_pos _)
    (by rw [aux_eq_lem_9833, place_exp_eq_lem])
  obtain ⟨δ, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr finrank_pos
  have hR := aux_le_lem_9731 F
  have hμ : 0 < finrankExpDef F * Real.exp (numberFieldFinrankLogDef_102 F) := by
    unfold finrankExpDef; positivity
  refine ⟨δ, ?_, ?_, fun x hx => ?_⟩
  · rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have := (hw w).1
    simp only [N, map_zero] at this
    linarith
  · have hh : house ((δ : 𝓞 F) : F) ≤ 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * numberFieldFinrankLogDef_102 F) := by
      apply le_of_place_lem_37 F fun w => (hw w).2.trans (le_of_eq ?_)
      simp only [N, finrankExpDef]
      rw [show 2 * numberFieldFinrankLogDef_102 F = numberFieldFinrankLogDef_102 F + numberFieldFinrankLogDef_102 F by ring, Real.exp_add]
      ring
    have h1 : (1 : ℝ) ≤ 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * numberFieldFinrankLogDef_102 F) := by
      have := Real.one_le_exp (by linarith : 0 ≤ 2 * numberFieldFinrankLogDef_102 F)
      nlinarith
    calc aux_sym_2211 δ ≤ Real.log (6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * numberFieldFinrankLogDef_102 F)) :=
          Real.log_le_log (by positivity) (max_le h1 hh)
      _ = Real.log 6 + 2 * Real.log (finrank ℚ F) + 2 * numberFieldFinrankLogDef_102 F := by
          rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_exp]
          push_cast; ring
      _ ≤ 3 * aux_sym_7889 F := log_lem_12 (Real.log_nonneg hd) hR
  · exact (FractionalIdeal.mem_one_iff _).mp (aux_mem_lem_157 F hu (mem_of_trace_lem F hx))
