import Proofs.NumberField.NumberFieldPlaceFinrankLe85

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309.NumberFieldPlaceNs9
open NumberField Module aux_sym_4157 Height

variable {F : Type} [Field F] [NumberField F]

theorem exp_le_of_place_lem_3 (v : InfinitePlace F) (x : 𝓞 F) :
    v (x : F) ≤ Real.exp (aux_sym_349.aux_sym_2211 x) :=
  (aux_sym_4781.aux_sym_5681.aux_sym_309.place_exp_iff_lem x (aux_sym_4781.aux_sym_5681.aux_sym_309.aux_le_lem_8466 x)).mp le_rfl v

theorem aux_le_lem_6492 (x : 𝓞 F) : 0 ≤ aux_sym_349.aux_sym_2211 x :=
  aux_sym_4781.aux_sym_5681.aux_sym_309.aux_le_lem_8466 x

theorem le_of_place_exp_lem_6 (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp L) : aux_sym_349.aux_sym_2211 x ≤ L :=
  (aux_sym_4781.aux_sym_5681.aux_sym_309.place_exp_iff_lem x hL).mpr h

theorem place_norm_eq_lem_7 {x : 𝓞 F} (hx : x ≠ 0) :
    aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) = ∑ v : InfinitePlace F, v.mult * Real.log (v (x : F)) :=
  aux_sym_4781.aux_sym_5681.aux_sym_309.place_norm_eq_lem_7 x hx

theorem finrank_norm_le_lem (x : 𝓞 F) :
    aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) ≤ finrank ℚ F * aux_sym_349.aux_sym_2211 x :=
  aux_sym_4781.aux_sym_5681.aux_sym_309.finrank_norm_le_lem x

theorem aux_sym_3995 (n : ℤ) : aux_sym_349.aux_sym_2211 (n : 𝓞 F) = aux_sym_5167.aux_sym_17 n :=
  aux_sym_4781.AuxNs3872.aux_sym_3995 n

omit [NumberField F] in
theorem exp_le_of_place_log_lem_2 {v : InfinitePlace F} {u : F} (hu : u ≠ 0) {t δ : ℝ}
    (h : |Real.log (v u) - t| ≤ δ) : Real.exp (t - δ) ≤ v u ∧ v u ≤ Real.exp (t + δ) := by
  have hp : 0 < v u := InfinitePlace.pos_iff.mpr hu
  have h' := abs_le.mp h
  constructor
  · calc Real.exp (t - δ) ≤ Real.exp (Real.log (v u)) := Real.exp_le_exp.mpr (by linarith)
      _ = v u := Real.exp_log hp
  · calc v u = Real.exp (Real.log (v u)) := (Real.exp_log hp).symm
      _ ≤ Real.exp (t + δ) := Real.exp_le_exp.mpr (by linarith)

theorem ideal_norm_eq_lem_2 {x : 𝓞 F} (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x})) = aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) := by
  have hs : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hN : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  rw [Ideal.absNorm_span_singleton] at hN ⊢
  have h0 : Algebra.norm ℤ x ≠ 0 := fun h => hN (by rw [h]; rfl)
  have hc : (((Algebra.norm ℤ x).natAbs : ℕ) : ℝ) = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  unfold aux_sym_5167.aux_sym_17
  rw [hc, max_eq_right h1]

theorem finrank_ideal_le_lem_6 (hCD : aux_sym_4781.aux_sym_5681.aux_sym_309.numberFieldFinrankLogDef_115) {ζ : Type}
    [Fintype ζ] (z : ζ → F) :
    ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧
      Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) ∧
      ∀ n ∈ I, ∃ m : Option ζ → 𝓞 F, m none = n ∧ (∀ i, (m (some i) : F) = n * z i) ∧
        Ideal.absNorm (Ideal.span (Set.range m)) * Ideal.absNorm I =
          Ideal.absNorm (Ideal.span {n}) := by
  classical
  obtain ⟨D, y, hD0, h_step_23090, hy⟩ := hCD F ζ z
  set Do : 𝓞 F := ((D : ℤ) : 𝓞 F) with h_step_43265
  have hDF : ((Do : 𝓞 F) : F) = (D : F) := by simp [h_step_43265]
  have h_step_46632 : (D : F) ≠ 0 := by exact_mod_cast hD0.ne'
  have h_step_45615 : Do ≠ 0 := fun h => h_step_46632 (by rw [← hDF, h]; simp)
  let c : Option ζ → 𝓞 F := fun o => Option.elim o Do y
  set 𝔠 := Ideal.span (Set.range c) with h_step_815
  have hle : Ideal.span {Do} ≤ 𝔠 :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨none, rfl⟩)
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr hle
  have hs0 : Ideal.span {Do} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI0 : I ≠ ⊥ := by rintro rfl; exact hs0 (by rw [hI, Ideal.mul_bot])
  have h_step_39008 : Ideal.absNorm 𝔠 ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; intro h; exact hs0 (by rw [hI, h, Ideal.bot_mul])
  have h_step_27710 : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have h_step_15713 : Ideal.absNorm I ≤ Ideal.absNorm (Ideal.span {Do}) := by
    rw [hI, map_mul]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h_step_39008)
  refine ⟨I, hI0, ?_, ?_⟩
  · have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD0
    have aux_sym_2101 : aux_sym_5167.aux_sym_17 (D : ℤ) = Real.log D := by
      unfold aux_sym_5167.aux_sym_17
      rw [max_eq_right (by rw [Int.cast_natCast, abs_of_nonneg (by positivity)]; exact hD1)]
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    have h1 : Real.log (Ideal.absNorm I) ≤ Real.log (Ideal.absNorm (Ideal.span {Do})) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h_step_27710) (by exact_mod_cast h_step_15713)
    rw [ideal_norm_eq_lem_2                   h_step_45615] at h1
    have h2 := finrank_norm_le_lem Do
    rw [h_step_43265, aux_sym_3995, aux_sym_2101] at h2
    have aux_sym_6653 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    calc Real.log (Ideal.absNorm I) ≤ finrank ℚ F * Real.log D := h1.trans h2
      _ ≤ finrank ℚ F * (finrank ℚ F * ∑ i, ht (z i)) := mul_le_mul_of_nonneg_left h_step_23090 aux_sym_6653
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
      apply mul_left_cancel₀ h_step_46632
      change (D : F) * (e i : F) = (D : F) * ((n : F) * z i)
      rw [← h1]; ring
    · have h_step_26873 : Ideal.span {Do} * Ideal.span (Set.range m) =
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
      have h2 := congrArg Ideal.absNorm h_step_26873
      rw [map_mul, map_mul, hI, map_mul] at h2
      rw [← h_step_815] at h2
      have h3 : Ideal.absNorm 𝔠 * (Ideal.absNorm (Ideal.span (Set.range m)) * Ideal.absNorm I) =
          Ideal.absNorm 𝔠 * Ideal.absNorm (Ideal.span {n}) := by
        rw [mul_comm (Ideal.absNorm 𝔠) (Ideal.absNorm (Ideal.span {n})), ← h2]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h_step_39008) h3

theorem ideal_option_ne_zero_lem {φ : Type} [Fintype φ] (L₀ : 𝓞 F) (L : φ → 𝓞 F) (h₀ : L₀ ≠ 0) :
    ∃ aux_sym_10153 : Ideal (𝓞 F), aux_sym_10153 ≠ ⊥ ∧
      Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ L)) *
          Ideal.absNorm aux_sym_10153
        = Ideal.absNorm (Ideal.span {L₀}) ∧
      ∀ U ∈ aux_sym_10153, U ≠ 0 → ∃ (M : ℕ) (g : φ → 𝓞 F) (μ : 𝓞 F), 0 < M ∧
        M * Ideal.absNorm aux_sym_10153 = Ideal.absNorm (Ideal.span {U}) ∧
        (M : 𝓞 F) * L₀ = U * (∑ f, g f * L f + μ * L₀) := by
  classical
  set x : Option φ → 𝓞 F := fun o => Option.elim o L₀ L with hx
  set gg := Ideal.span (Set.range x) with hgg
  have hle : Ideal.span {L₀} ≤ gg :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨none, rfl⟩)
  obtain ⟨aux_sym_10153, h_step_22072⟩ := Ideal.dvd_iff_le.mpr hle
  have hs0 : Ideal.span {L₀} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  refine ⟨aux_sym_10153, fun h => hs0 (by rw [h_step_22072, h, Ideal.mul_bot]), by rw [h_step_22072, map_mul],
    fun U hU h_step_23455 => ?_⟩
  obtain ⟨mm, hmm⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hU)
  have h_step_43434 : Ideal.span {U} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_step_16831 : mm ≠ ⊥ := fun h => h_step_43434 (by rw [hmm, h, Ideal.mul_bot])
  have h_step_19325 : ((Ideal.absNorm mm : ℕ) : 𝓞 F) ∈ mm := Ideal.absNorm_mem mm
  have hmem : ((Ideal.absNorm mm : ℕ) : 𝓞 F) * L₀ ∈ Ideal.span {U} * gg := by
    have : Ideal.span {U} * gg = mm * Ideal.span {L₀} := by rw [hmm, h_step_22072]; ring
    rw [this]; exact Ideal.mul_mem_mul h_step_19325 (Ideal.mem_span_singleton_self L₀)
  obtain ⟨aux_sym_5578, h_step_45611, h_step_42439⟩ := Ideal.mem_span_singleton_mul.mp hmem
  obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 F)).mp h_step_45611
  refine ⟨Ideal.absNorm mm, fun f => cc (some f), cc none,
    Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]), by rw [hmm, map_mul, mul_comm], ?_⟩
  rw [← h_step_42439, ← hcc, Fintype.sum_option]
  simp only [hx, Option.elim, smul_eq_mul]
  ring

end aux_sym_5167.V.aux_sym_309.NumberFieldPlaceNs9
