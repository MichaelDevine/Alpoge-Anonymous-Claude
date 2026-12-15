module
public import Proofs.WittSubspace.CurveReductionWittSubspace912
public import Proofs.WittSubspace.CurveReductionFinPlaceIff

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d : ℕ} {Ω : Type}

theorem ArtinGaloisNs388.witt_subspace_prop_lem_1030 (V : ArtinGaloisNs388 hT s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R A : ℕ, ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o →
      ∃ U q : ℕ, (V.C o).WittSubspaceNs784 (V.lam o) (δ * V.J o) R A U q := by
  classical
  set n : ℕ := 8 * s.σ.g - 8 with h_step_hyp_57984
  have h_le_hyp_11468 : (8 : ℝ) ≤ n := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 8 ≤ n)
  have hn : (0 : ℝ) < n := by linarith
  have hnN : 8 ≤ n := by exact_mod_cast h_le_hyp_11468
  let x : Fin s.β.r × Fin s.β.r → V.PolynomialRingsNs28 := fun p =>
    ⟨_, V.core_arithmetic_mem_lem_138 p.2⟩ - ⟨_, V.core_arithmetic_mem_lem_138 p.1⟩
  obtain ⟨C₁, h_le_hyp_3296, hC₁⟩ := PolynomialRingsNs822.witt_subspace_exists_lem_6 x
  let μ := {p : Fin s.β.r × Fin s.β.r // p.1 ≠ p.2}
  obtain ⟨D, h_step_hyp_33764⟩ : ∃ D : ℝ, D = δ / (192 * n) := ⟨_, rfl⟩
  have hD : 0 < D := by rw [h_step_hyp_33764]; positivity
  obtain ⟨K, h_step_hyp_22068⟩ : ∃ K : ℝ, K = 2 * Fintype.card μ * (d * C₁) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [h_step_hyp_22068]; positivity
  obtain ⟨R, h_step_hyp_48382⟩ : ∃ R : ℕ, R = ⌈K / D⌉₊ + 1 := ⟨_, rfl⟩
  have hR : (0 : ℝ) < R := by rw [h_step_hyp_48382]; positivity
  have h_le_hyp_3118 : K ≤ R * D := by
    have h1 : K / D < R := by
      rw [h_step_hyp_48382]; push_cast; linarith [Nat.le_ceil (K / D)]
    rw [div_lt_iff₀ hD] at h1
    linarith
  obtain ⟨M, h_step_hyp_46418⟩ : ∃ M : ℝ, M = max V.MatrixLinearNs2798 0 := ⟨_, rfl⟩
  obtain ⟨A, h_step_hyp_56000⟩ : ∃ A : ℕ, A = ⌈16 * n * M / δ⌉₊ := ⟨_, rfl⟩
  refine ⟨R, A, D / (d + 2), by positivity, fun o hsize => ?_⟩
  have hJ1 : 1 ≤ V.J o := V.matrix_linear_le_lem_14 o
  have val_fld_4140 := V.log_le_lem_366 o
  generalize h_step_hyp_5574 : V.J o = J at *
  have h_le_hyp_4602 : 1 ≤ D / (d + 2) * J := (V.X o).polynomial_rings_le_lem_1932.trans hsize
  have hd : (0 : ℝ) < d := by
    have := finrank_le_lem_48 (F := (V.X o).F)
    rwa [(V.X o).finrank_eq] at this
  let y : μ → (V.X o).F := fun m => (V.C o).a m.1.2 - (V.C o).a m.1.1
  have hy0 : ∀ m, y m ≠ 0 := fun m => sub_ne_zero.mpr ((V.C o).injective.ne (Ne.symm m.2))
  have hyh : ∀ m, Height.logHeight₁ (y m) ≤ d * C₁ * J := by
    intro m
    have h := hC₁ m.1 o
    rw [h_step_hyp_5574, max_eq_right hJ1] at h
    change Height.logHeight₁ (y m) / (Module.finrank ℚ (V.X o).F : ℝ) ≤ C₁ * J at h
    rw [(V.X o).finrank_eq, div_le_iff₀ hd] at h
    linarith
  set S' := (V.X o).S.image FinitePlace.mk with h_step_hyp_10804
  obtain ⟨U, h_le_hyp_6554, -, hUS, h_step_hyp_55646, h_log_hyp_66⟩ :=
    hT.val_fld_2396 (V.X o).F μ y S' (d * C₁) J R 1 (by exact_mod_cast hR) one_pos hy0 hyh
  have hsum : ∑ w ∈ S', Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ d * (D / (d + 2)) * J := by
    refine (Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _).trans ?_
    simp only [FinitePlace.maximalIdeal_mk]
    have hdisc : 0 ≤ Real.log |(discr (V.X o).F : ℝ)| := by
      apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero (V.X o).F)
    have log_height_finrank_log_le_lem_8 := hsize
    simp only [SchemesCurvesNs262.size, conductorSize, (V.X o).finrank_eq] at log_height_finrank_log_le_lem_8
    have hS : (∑ l ∈ (V.X o).S, Real.log (Ideal.absNorm l.asIdeal)) / d ≤ D / (d + 2) * J := by
      linarith
    rw [div_le_iff₀ hd] at hS
    linarith
  have h_log_le_hyp_1198 : Real.log U ≤ δ * J / (64 * n) := by
    have h1 : 2 * Fintype.card μ * (d * C₁) * J / R ≤ D * J := by
      rw [div_le_iff₀ hR]
      nlinarith
    have h2 : d * (D / (d + 2)) * J ≤ D * J := by
      have : d * (D / (d + 2)) ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have h3 : Real.log 3 ≤ D * J := by
      have h_eq_hyp_9622 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have : 2 * (D / (d + 2)) ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have h4 : δ * J / (64 * n) = 3 * (D * J) := by
      rw [h_step_hyp_33764]; field_simp; ring
    simp only [Nat.cast_one, Real.log_one] at h_log_hyp_66
    linarith
  have h_diff_on_diff_eventually_hyp : 4 * ((4 * n : ℕ) : ℝ) * Real.log 2 ≤ δ * J := by
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h_sum_hyp_236 : 2 ≤ D * J := by
      have : 2 * (D / (d + 2)) ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have h_finrank_le_hyp_34 : δ * J = 192 * n * (D * J) := by
      rw [h_step_hyp_33764]; field_simp
    push_cast
    rw [h_finrank_le_hyp_34]
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  obtain ⟨q, norm_le_lem_540, h_exp_hyp_136, h_le_hyp_4208, -⟩ := hT.val_fld_6266.2 (4 * n) δ J (by omega) h_diff_on_diff_eventually_hyp
  have h_log_hyp_70 : δ * J / (16 * n) ≤ Real.log q := by
    have := Real.log_le_log (Real.exp_pos _) h_exp_hyp_136
    rw [Real.log_exp] at this
    convert this using 2
    push_cast; ring
  refine ⟨U, q, ?_⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace (V.X o).F))
  refine
    { core_arithmetic_le_lem_5134 := ?_
      prime_zmod_le_lem_6 := norm_le_lem_540
      small := fun l hl => ?_
      abs_le_lem_2164 := fun w i j hij => ?_
      pow_le := ?_
      exp_le_lem_62 := fun i => ?_
      wittSubspaceDef_534 := ?_ }
  · have h := (h_step_hyp_55646 v).1
    rw [InfinitePlace.map_natCast] at h
    have : 1 < U := by exact_mod_cast h
    omega
  · obtain ⟨h1, h2⟩ := hUS _ (Finset.mem_image_of_mem _ hl)
    exact ⟨h1, fun i j hij => h2 ⟨(i, j), hij⟩⟩
  · have h := (h_step_hyp_55646 w).2 ⟨(i, j), hij⟩
    rwa [InfinitePlace.map_natCast] at h
  · have h : 2 * (4 * n) = 8 * (8 * s.σ.g - 8) := by omega
    rw [← h]
    exact h_le_hyp_4208
  · have hl := V.tendsto_eventually_lem_46 o i
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [← Real.exp_log hl, ← Real.exp_log (pow_pos polynomial_rings_eq_lem_1442 A), Real.log_pow, Real.exp_le_exp]
    have h1 : Real.log (V.lam o i) ≤ M * J :=
      (le_abs_self _).trans ((val_fld_4140 i).trans
        (mul_le_mul_of_nonneg_right (h_step_hyp_46418 ▸ le_max_left _ _) (by linarith)))
    have h2 : 16 * n * M / δ ≤ A := h_step_hyp_56000 ▸ Nat.le_ceil _
    have h3 : 0 ≤ δ * J / (16 * n) := by positivity
    have h4 : M * J = 16 * n * M / δ * (δ * J / (16 * n)) := by
      field_simp
    have prop_fld_1538 : 0 ≤ M := h_step_hyp_46418 ▸ le_max_right _ _
    calc Real.log (V.lam o i) ≤ M * J := h1
      _ = 16 * n * M / δ * (δ * J / (16 * n)) := h4
      _ ≤ A * Real.log q := mul_le_mul h2 h_log_hyp_70 h3 (by positivity)
  · have h : δ * J / (32 * n) = δ * J / (16 * n) - 2 * (δ * J / (64 * n)) := by
      field_simp; ring
    linarith

theorem witt_subspace_eq_of_log_inj_lem (hT : CoreArithmeticStruct80) {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) {u : F} (hu0 : u ≠ 0)
    (hu : w u < 1) {a : ι → F} (ha : Function.Injective a) {R : ℕ}
    (h : ∀ i j, i ≠ j → |Real.log (w (a j - a i))| ≤ R * |Real.log (w u)|) :
    ∃ m n : ι → ι → Fin (R + 1), IsAbsNePred26 w u a (fun i j => m i j) fun i j => n i j := by
  have hs : 0 < w u := w.pos hu0
  have key : ∀ i j, ∃ e : ℤ, |e| ≤ R ∧ (i ≠ j →
      w u ≤ w (a j - a i) * w u ^ (-e) ∧ w (a j - a i) * w u ^ (-e) ≤ 1) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨0, by simp, fun h => (h hij).elim⟩
    · have hx : 0 < w (a j - a i) := w.pos (sub_ne_zero.mpr (ha.ne (Ne.symm hij)))
      obtain ⟨e, he, h1, h2⟩ := hT.val_fld_1506 (w u) (w (a j - a i)) R hs hu hx (h i j hij)
      exact ⟨e, he, fun _ => ⟨h1, h2⟩⟩
  choose e he hsplit using key
  have hb : ∀ i j, -(R : ℤ) ≤ e i j ∧ e i j ≤ R := fun i j => abs_le.mp (he i j)
  refine ⟨fun i j => ⟨(-e i j).toNat, by have := hb i j; omega⟩,
    fun i j => ⟨(e i j).toNat, by have := hb i j; omega⟩, fun i j hij => ?_⟩
  obtain ⟨h1, h2⟩ := hsplit i j hij
  have hx : 0 < w (a j - a i) := w.pos (sub_ne_zero.mpr (ha.ne (Ne.symm hij)))
  have hw : w (wittSubspaceDef_912 (a j - a i) u (-e i j).toNat (e i j).toNat) =
      w (a j - a i) * w u ^ (-e i j) := by
    simp only [wittSubspaceDef_912, map_div₀, map_mul, map_pow]
    rw [mul_div_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hs.ne']
    congr 2
    omega
  refine ⟨hw ▸ h2, ?_⟩
  rw [map_div₀, hw, div_le_one (by positivity)]
  exact h1

end Arithmetic2.CurveReduction
