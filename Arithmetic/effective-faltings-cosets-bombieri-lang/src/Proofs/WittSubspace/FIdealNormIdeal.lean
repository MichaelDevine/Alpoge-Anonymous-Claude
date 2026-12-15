import Proofs.WittSubspace.FLogNorm
import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPoly

noncomputable section
namespace Arithmetic2.F
open NumberField Module Arithmetic2.WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

section PolynomialRingsNs304
variable {F : Type} [Field F] [NumberField F]

theorem ideal_norm_ideal_log_eq_lem_2 (x : 𝓞 F) : logNorm x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold logNorm
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem ideal_norm_ideal_prod_eq_lem {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) :
    Ideal.absNorm (Ideal.span {∏ j, u j ^ k j}) = ∏ j, Ideal.absNorm (Ideal.span {u j}) ^ k j := by
  rw [← Ideal.prod_span_singleton, map_prod]
  simp only [← Ideal.span_singleton_pow, map_pow]

theorem sum_prod_eq_lem_40 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    logNorm (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * logNorm (u j) := by
  have hn : ∀ j, (Ideal.absNorm (Ideal.span {u j}) : ℝ) ≠ 0 := fun j => by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hu j
  rw [ideal_norm_ideal_log_eq_lem_2, ideal_norm_ideal_prod_eq_lem]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (hn j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, ideal_norm_ideal_log_eq_lem_2]

theorem abs_sum_le_lem (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem sum_le_lem_516 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2)]
  have h2 := abs_sum_le_lem (r ^ 2)
  have h3 : 4 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h5 : 4 * r ^ 2 ≤ r ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ h3
  have core_arithmetic_eq_lem_23628 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem witt_subspace_le_lem_820 (hL : IsMvpolyPolyLePred26) : logHeightFinrankDef_2 (1 : 𝓞 F) ≤ 0 := by
  have h := ((hL F 0 0).2.2.2.2.2.2.2 1).1
  rw [Int.cast_one] at h
  rw [h]; simp [artinGaloisDef]

theorem abs_sum_prod_le_lem_6 (hL : IsMvpolyPolyLePred26) (x : 𝓞 F) (k : ℕ) : logHeightFinrankDef_2 (x ^ k) ≤ k * logHeightFinrankDef_2 x := by
  induction k with
  | zero => simpa using witt_subspace_le_lem_820 hL
  | succ k ih => rw [pow_succ]; push_cast; linarith [(hL F (x ^ k) x).1]

theorem sum_prod_le_lem_44 (hL : IsMvpolyPolyLePred26) {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    logHeightFinrankDef_2 (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * logHeightFinrankDef_2 (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_subspace_le_lem_820 hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [(hL F (u a ^ k a) (∏ j ∈ s, u j ^ k j)).1, abs_sum_prod_le_lem_6 hL (u a) (k a)]

theorem abelian_heights_ne_zero_lem_190 (hM : InfPlaceIdealNormIdealStruct2) (hL : IsMvpolyPolyLePred26) (U : Ideal (𝓞 F)) (hU : U ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = U * m ∧
      logHeightFinrankDef_2 u ≤ discrLogAbsDef_6 F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F ∧
      logNorm u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) ∧
      0 < Ideal.absNorm m ∧ Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * discrLogAbsDef_6 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_le_hyp_15032 : 0 ≤ discrLogAbsDef_6 F := by linarith [discr_abs_le_lem_18 F]
  have h_step_hyp_43338 : 0 < Ideal.absNorm U := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm U := Nat.cast_pos.2 h_step_hyp_43338
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm U := Nat.one_le_cast.2 h_step_hyp_43338
  let t : ℝ := (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / finrank ℚ F)
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm U := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨u, h_eq_hyp_4496, hu0, hw⟩ := hM F U hU (fun _ => t) (fun _ => ht) (by
    show (Ideal.absNorm U : ℝ) ≤ ∏ w : InfinitePlace F, t ^ w.mult
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd])
  have hh : house (u : F) ≤ Real.exp (discrLogAbsDef_6 F) * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (u : F)) φ = φ (u : F) := by simp
    rw [e1]
    have := hw (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  have hlh : logHeightFinrankDef_2 u ≤ discrLogAbsDef_6 F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F := by
    unfold logHeightFinrankDef_2
    calc Real.log (max 1 (house (u : F))) ≤ Real.log (Real.exp (discrLogAbsDef_6 F) * t) :=
          Real.log_le_log (by positivity)
            (max_le (one_le_mul_of_one_le_of_one_le (Real.one_le_exp h_le_hyp_15032) core_arithmetic_eq_lem_1284) hh)
      _ = discrLogAbsDef_6 F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F := by
          rw [Real.log_mul (Real.exp_pos _).ne' ht.ne', Real.log_exp, Real.log_rpow hN]
          ring
  have mvpoly_poly_submodule_exists_lem_6 : Ideal.span {u} ≤ U := (Ideal.span_singleton_le_iff_mem _).2 h_eq_hyp_4496
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 mvpoly_poly_submodule_exists_lem_6
  have combinatoricsGraphDef_132 : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact combinatoricsGraphDef_132 (by rw [hm, Ideal.mul_bot])
  have h_eq_hyp_1912 : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hsplit : logNorm u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) := by
    rw [ideal_norm_ideal_log_eq_lem_2, hm, map_mul, Nat.cast_mul, Real.log_mul hN.ne' (Nat.cast_pos.2 h_eq_hyp_1912).ne']
  refine ⟨u, m, hu0, hm, hlh, hsplit, h_eq_hyp_1912, ?_⟩
  have h1 := ((hL F u 0).2.2.2.2.2.1 hu0).2
  have h2 : (finrank ℚ F : ℝ) * logHeightFinrankDef_2 u ≤ finrank ℚ F * discrLogAbsDef_6 F + Real.log (Ideal.absNorm U : ℝ) := by
    calc (finrank ℚ F : ℝ) * logHeightFinrankDef_2 u
        ≤ (finrank ℚ F : ℝ) * (discrLogAbsDef_6 F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F) :=
          mul_le_mul_of_nonneg_left hlh hd.le
      _ = _ := by field_simp
  linarith

end PolynomialRingsNs304

theorem ArtinGaloisNs1546 : IsWittSubspaceEqPred1406 := by
  intro hS hM hL F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_le_hyp_15032 : 0 ≤ discrLogAbsDef_6 F := by linarith [discr_abs_le_lem_18 F]
  have hyb : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨U, hdvd, hineq⟩ := hS F r hr _ hyb
  have hex : ∀ j, 1 ≤ ex r j := fun j => (PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436.polynomial_rings_le_lem_380 (by omega) j).1
  have hU : ∀ j, U j ≠ ⊥ := by
    intro j hj
    apply hyb
    have h : U j ^ ex r j ∣ Ideal.span {y} :=
      (Finset.dvd_prod_of_mem (fun i => U i ^ ex r i) (Finset.mem_univ j)).trans hdvd
    rw [hj, ← Ideal.zero_eq_bot, zero_pow (by have := hex j; omega), zero_dvd_iff] at h
    rw [h, Ideal.zero_eq_bot]
  have h_lt_hyp_678 : ∀ j, 0 < Ideal.absNorm (U j) := fun j =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hU j)
  choose u m hu0 hum hlh h_log_ne_zero_hyp hm0 h_finrank_le_hyp_74 using fun j => abelian_heights_ne_zero_lem_190 hM hL (U j) (hU j)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ∏ j, ((Ideal.absNorm (m j) : ℕ) : ℤ) ^ ex r j := ⟨_, rfl⟩
  have h_mem_hyp_2074 : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * ∏ j, m j ^ ex r j := by
    rw [← Ideal.prod_span_singleton]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow, Finset.prod_mul_distrib]
  have hmem : (n : 𝓞 F) * y ∈ Ideal.span {∏ j, u j ^ ex r j} := by
    rw [h_mem_hyp_2074, mul_comm]
    apply Ideal.mul_mem_mul
    · rw [hn]
      push_cast
      exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
    · exact (Ideal.dvd_iff_le.1 hdvd) (Ideal.mem_span_singleton_self y)
  obtain ⟨y₂, hy₂⟩ := Ideal.mem_span_singleton'.1 hmem
  have h_step_hyp_49166 : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ logNorm y := by
    have hpos : 0 < Ideal.absNorm (Ideal.span {y}) :=
      Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) :=
      Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) = ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      rw [map_prod]; simp only [map_pow]; push_cast; rfl
    have hp : (0 : ℝ) < ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j :=
      Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (h_lt_hyp_678 j)) _
    rw [ideal_norm_ideal_log_eq_lem_2]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod (fun j _ => (pow_pos (Nat.cast_pos.2 (h_lt_hyp_678 j)) _).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log hp (by rw [← hc]; exact_mod_cast hle)
  refine ⟨u, n, y₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne')
  · have diff_on_diff_exists_lem_8 : Real.log |(n : ℝ)| = ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [hn]
      push_cast
      rw [abs_of_nonneg (by positivity),
        Real.log_prod (fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne'))]
      simp only [Real.log_pow]
    rw [diff_on_diff_exists_lem_8]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * discrLogAbsDef_6 F) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h_finrank_le_hyp_74 j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * discrLogAbsDef_6 F) := by push_cast; rw [Finset.sum_mul]
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * (finrank ℚ F * discrLogAbsDef_6 F) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast sum_le_lem_516 hr) (mul_nonneg hd.le h_le_hyp_15032)
      _ = _ := by push_cast; ring
  · rw [← hy₂, mul_comm]
  · intro k hk
    have hyh : logNorm y ≤ finrank ℚ F * logHeightFinrankDef_2 y := ((hL F y 0).2.2.2.2.2.1 hy).2
    refine (sum_prod_le_lem_44 hL Finset.univ u k).trans ?_
    have hj : ∀ j, (k j : ℝ) * logHeightFinrankDef_2 (u j) ≤
        (ex r j : ℝ) * (discrLogAbsDef_6 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) := by
      intro j
      have h_ne_zero_hyp_608 : 0 ≤ Real.log (Ideal.absNorm (U j) : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 (h_lt_hyp_678 j))
      calc (k j : ℝ) * logHeightFinrankDef_2 (u j)
          ≤ k j * (discrLogAbsDef_6 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left (hlh j) (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk j) (add_nonneg h_le_hyp_15032 (div_nonneg h_ne_zero_hyp_608 hd.le))
    have hq : logNorm y / finrank ℚ F ≤ logHeightFinrankDef_2 y := by rw [div_le_iff₀ hd]; linarith
    calc ∑ j, (k j : ℝ) * logHeightFinrankDef_2 (u j)
        ≤ ∑ j, (ex r j : ℝ) * (discrLogAbsDef_6 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = ((∑ j, ex r j : ℕ) : ℝ) * discrLogAbsDef_6 F +
            (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F := by
          push_cast
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * discrLogAbsDef_6 F + logNorm y / finrank ℚ F :=
          add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast sum_le_lem_516 hr) h_le_hyp_15032)
            (div_le_div_of_nonneg_right h_step_hyp_49166 hd.le)
      _ ≤ logHeightFinrankDef_2 y + (r : ℝ) ^ 4 * discrLogAbsDef_6 F := by push_cast; linarith
  · have hpr := sum_prod_eq_lem_40 u (fun j => ex r j - 1) hu0
    rw [hpr]
    rw [ideal_norm_ideal_log_eq_lem_2 y]
    refine hineq.trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Nat.cast_sub (hex j), Nat.cast_one]
    have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
    have he1 : (1 : ℝ) ≤ ex r j := Nat.one_le_cast.2 (hex j)
    exact mul_le_mul_of_nonneg_left (by rw [h_log_ne_zero_hyp j]; linarith) (by linarith)

end Arithmetic2.F
