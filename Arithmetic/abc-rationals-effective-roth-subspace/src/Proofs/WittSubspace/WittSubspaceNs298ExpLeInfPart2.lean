import Proofs.WittSubspace.WittSubspaceNs60LogLe1324

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60.WittSubspaceNs298
open NumberField Module AbcStatement Height

variable {F : Type} [Field F] [NumberField F]

theorem exp_le_of_inf_place_lem_6 (v : InfinitePlace F) (x : 𝓞 F) :
    v (x : F) ≤ Real.exp (WittSubspaceNs70.logHeightFinrankDef_2 x) :=
  (ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.inf_place_exp_le_lem_8 x (ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.log_height_ne_zero_lem_4 x)).mp le_rfl v

theorem witt_subspace_le_lem_828 (x : 𝓞 F) : 0 ≤ WittSubspaceNs70.logHeightFinrankDef_2 x :=
  ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.log_height_ne_zero_lem_4 x

theorem witt_subspace_le_of_inf_place_exp_lem_10 (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp L) : WittSubspaceNs70.logHeightFinrankDef_2 x ≤ L :=
  (ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.inf_place_exp_le_lem_8 x hL).mpr h

theorem inf_place_log_prop_of_sum_lem_2 {x : 𝓞 F} (hx : x ≠ 0) :
    Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) = ∑ v : InfinitePlace F, v.mult * Real.log (v (x : F)) :=
  ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.inf_place_log_prop_of_sum_lem_2 x hx

theorem finrank_le_lem_26 (x : 𝓞 F) :
    Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) ≤ finrank ℚ F * WittSubspaceNs70.logHeightFinrankDef_2 x :=
  ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.finrank_le_lem_26 x

theorem combinatorics_graph_eq_lem_2140 (n : ℤ) : WittSubspaceNs70.logHeightFinrankDef_2 (n : 𝓞 F) = Arithmetic2.artinGaloisDef n :=
  ExplicitBounds.WittSubspaceComplexNs.combinatorics_graph_eq_lem_2140 n

omit [NumberField F] in
theorem exp_le_of_inf_place_log_lem_2 {v : InfinitePlace F} {u : F} (hu : u ≠ 0) {t δ : ℝ}
    (h : |Real.log (v u) - t| ≤ δ) : Real.exp (t - δ) ≤ v u ∧ v u ≤ Real.exp (t + δ) := by
  have hp : 0 < v u := InfinitePlace.pos_iff.mpr hu
  have h' := abs_le.mp h
  constructor
  · calc Real.exp (t - δ) ≤ Real.exp (Real.log (v u)) := Real.exp_le_exp.mpr (by linarith)
      _ = v u := Real.exp_log hp
  · calc v u = Real.exp (Real.log (v u)) := (Real.exp_log hp).symm
      _ ≤ Real.exp (t + δ) := Real.exp_le_exp.mpr (by linarith)

theorem ideal_norm_ideal_log_eq_lem_6 {x : 𝓞 F} (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x})) = Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) := by
  have hs : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hN : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  rw [Ideal.absNorm_span_singleton] at hN ⊢
  have h0 : Algebra.norm ℤ x ≠ 0 := fun h => hN (by rw [h]; rfl)
  have hc : (((Algebra.norm ℤ x).natAbs : ℕ) : ℝ) = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  unfold Arithmetic2.artinGaloisDef
  rw [hc, max_eq_right h1]

theorem ideal_norm_ideal_eq_lem_8 (hCD : ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.FinrankLogSumStruct2) {ζ : Type}
    [Fintype ζ] (z : ζ → F) :
    ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧
      Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) ∧
      ∀ n ∈ I, ∃ m : Option ζ → 𝓞 F, m none = n ∧ (∀ i, (m (some i) : F) = n * z i) ∧
        Ideal.absNorm (Ideal.span (Set.range m)) * Ideal.absNorm I =
          Ideal.absNorm (Ideal.span {n}) := by
  classical
  obtain ⟨D, y, hD0, h_log_abs_le_hyp_6, hy⟩ := hCD F ζ z
  set Do : 𝓞 F := ((D : ℤ) : 𝓞 F) with h_step_hyp_48892
  have hDF : ((Do : 𝓞 F) : F) = (D : F) := by simp [h_step_hyp_48892]
  have h_ne_zero_hyp_1730 : (D : F) ≠ 0 := by exact_mod_cast hD0.ne'
  have h_ne_zero_hyp_1678 : Do ≠ 0 := fun h => h_ne_zero_hyp_1730 (by rw [← hDF, h]; simp)
  let c : Option ζ → 𝓞 F := fun o => Option.elim o Do y
  set 𝔠 := Ideal.span (Set.range c) with h_step_hyp_984
  have hle : Ideal.span {Do} ≤ 𝔠 :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨none, rfl⟩)
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr hle
  have hs0 : Ideal.span {Do} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI0 : I ≠ ⊥ := by rintro rfl; exact hs0 (by rw [hI, Ideal.mul_bot])
  have h_ideal_norm_ideal_ne_zero_hyp_10 : Ideal.absNorm 𝔠 ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; intro h; exact hs0 (by rw [hI, h, Ideal.bot_mul])
  have h_le_hyp_7744 : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have h_exp_le_hyp_28 : Ideal.absNorm I ≤ Ideal.absNorm (Ideal.span {Do}) := by
    rw [hI, map_mul]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h_ideal_norm_ideal_ne_zero_hyp_10)
  refine ⟨I, hI0, ?_, ?_⟩
  · have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD0
    have combinatorics_graph_ne_zero_lem_98 : Arithmetic2.artinGaloisDef (D : ℤ) = Real.log D := by
      unfold Arithmetic2.artinGaloisDef
      rw [max_eq_right (by rw [Int.cast_natCast, abs_of_nonneg (by positivity)]; exact hD1)]
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    have h1 : Real.log (Ideal.absNorm I) ≤ Real.log (Ideal.absNorm (Ideal.span {Do})) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h_le_hyp_7744) (by exact_mod_cast h_exp_le_hyp_28)
    rw [ideal_norm_ideal_log_eq_lem_6                   h_ne_zero_hyp_1678] at h1
    have h2 := finrank_le_lem_26 Do
    rw [h_step_hyp_48892, combinatorics_graph_eq_lem_2140, combinatorics_graph_ne_zero_lem_98] at h2
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    calc Real.log (Ideal.absNorm I) ≤ finrank ℚ F * Real.log D := h1.trans h2
      _ ≤ finrank ℚ F * (finrank ℚ F * ∑ i, ht (z i)) := mul_le_mul_of_nonneg_left h_log_abs_le_hyp_6 core_arithmetic_exists_lem_828
      _ = (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) := by ring
  · intro n hn
    have hmem : ∀ i, Do ∣ n * y i := fun i => by
      have : n * y i ∈ Ideal.span {Do} := by
        rw [hI, mul_comm]; exact Ideal.mul_mem_mul hn (Ideal.subset_span ⟨some i, rfl⟩)
      exact Ideal.mem_span_singleton.mp this
    choose e he using hmem
    let m : Option ζ → 𝓞 F := fun o => Option.elim o n e
    refine ⟨m, rfl, fun i => ?_, ?_⟩
    · have h1 : (n : F) * (y i : F) = (Do : F) * (e i : F) := by exact_mod_cast he i
      rw [(hy i).1, hDF] at h1
      apply mul_left_cancel₀ h_ne_zero_hyp_1730
      change (D : F) * (e i : F) = (D : F) * ((n : F) * z i)
      rw [← h1]; ring
    · have h_mem_hyp_2074 : Ideal.span {Do} * Ideal.span (Set.range m) =
          Ideal.span {n} * Ideal.span (Set.range c) := by
        have hc : ∀ o, Do * m o = n * c o := fun o => by
          cases o with
          | none => exact mul_comm _ _
          | some i => exact (he i).symm
        rw [Ideal.span_mul_span, Ideal.span_mul_span]
        congr 1
        ext r
        simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_range]
        constructor
        · rintro ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩; exact ⟨n, rfl, c j, ⟨j, rfl⟩, (hc j).symm⟩
        · rintro ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩; exact ⟨Do, rfl, m j, ⟨j, rfl⟩, hc j⟩
      have h2 := congrArg Ideal.absNorm h_mem_hyp_2074
      rw [map_mul, map_mul, hI, map_mul] at h2
      rw [← h_step_hyp_984] at h2
      have h3 : Ideal.absNorm 𝔠 * (Ideal.absNorm (Ideal.span (Set.range m)) * Ideal.absNorm I) =
          Ideal.absNorm 𝔠 * Ideal.absNorm (Ideal.span {n}) := by
        rw [mul_comm (Ideal.absNorm 𝔠) (Ideal.absNorm (Ideal.span {n})), ← h2]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h_ideal_norm_ideal_ne_zero_hyp_10) h3

theorem ideal_norm_ideal_sum_exists_lem {φ : Type} [Fintype φ] (L₀ : 𝓞 F) (L : φ → 𝓞 F) (h₀ : L₀ ≠ 0) :
    ∃ sumDef_606 : Ideal (𝓞 F), sumDef_606 ≠ ⊥ ∧
      Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ L)) *
          Ideal.absNorm sumDef_606
        = Ideal.absNorm (Ideal.span {L₀}) ∧
      ∀ U ∈ sumDef_606, U ≠ 0 → ∃ (M : ℕ) (g : φ → 𝓞 F) (μ : 𝓞 F), 0 < M ∧
        M * Ideal.absNorm sumDef_606 = Ideal.absNorm (Ideal.span {U}) ∧
        (M : 𝓞 F) * L₀ = U * (∑ f, g f * L f + μ * L₀) := by
  classical
  set x : Option φ → 𝓞 F := fun o => Option.elim o L₀ L with hx
  set gg := Ideal.span (Set.range x) with hgg
  have hle : Ideal.span {L₀} ≤ gg :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨none, rfl⟩)
  obtain ⟨sumDef_606, h_step_hyp_24928⟩ := Ideal.dvd_iff_le.mpr hle
  have hs0 : Ideal.span {L₀} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  refine ⟨sumDef_606, fun h => hs0 (by rw [h_step_hyp_24928, h, Ideal.mul_bot]), by rw [h_step_hyp_24928, map_mul],
    fun U hU h_le_hyp_6554 => ?_⟩
  obtain ⟨mm, hmm⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hU)
  have h_ne_zero_hyp_1588 : Ideal.span {U} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_ne_hyp_134 : mm ≠ ⊥ := fun h => h_ne_zero_hyp_1588 (by rw [hmm, h, Ideal.mul_bot])
  have h_mem_hyp_1550 : ((Ideal.absNorm mm : ℕ) : 𝓞 F) ∈ mm := Ideal.absNorm_mem mm
  have hmem : ((Ideal.absNorm mm : ℕ) : 𝓞 F) * L₀ ∈ Ideal.span {U} * gg := by
    have : Ideal.span {U} * gg = mm * Ideal.span {L₀} := by rw [hmm, h_step_hyp_24928]; ring
    rw [this]; exact Ideal.mul_mem_mul h_mem_hyp_1550 (Ideal.mem_span_singleton_self L₀)
  obtain ⟨submoduleDef_176, h_eq_hyp_7932, h_step_hyp_47978⟩ := Ideal.mem_span_singleton_mul.mp hmem
  obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 F)).mp h_eq_hyp_7932
  refine ⟨Ideal.absNorm mm, fun f => cc (some f), cc none,
    Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]), by rw [hmm, map_mul, mul_comm], ?_⟩
  rw [← h_step_hyp_47978, ← hcc, Fintype.sum_option]
  simp only [hx, Option.elim, smul_eq_mul]
  ring

end Arithmetic2.V.WittSubspaceNs60.WittSubspaceNs298
