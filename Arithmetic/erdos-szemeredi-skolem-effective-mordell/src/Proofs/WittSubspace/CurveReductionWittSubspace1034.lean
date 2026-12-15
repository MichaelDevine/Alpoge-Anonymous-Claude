module
public import Proofs.CoreArithmetic.CurveReductionCombinatoricsGraphNs782
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3170CoreArithmeticLe
public import Proofs.WittSubspace.CurveReductionWittSubspace1030

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {G : ℕ → ℕ} {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d b : ℕ} {Ω : Type}

private theorem witt_subspace_prop_lem_1034 (V : ArtinGaloisNs388 hT s d Ω) {δ M : ℝ} {C R A : ℕ} (hδ : 0 < δ)
    (hC : ∀ o (i j : Fin s.β.r), (coreArithmeticDef_1356 (V.X o).F (V.J o)).size ((V.C o).a j - (V.C o).a i) ≤ C)
    (hM : V.MatrixLinearNs2798 ≤ M) (h_step_hyp_14068 : 0 < R)
    (h_le_hyp_3118 : 2 * ((s.β.r * s.β.r : ℕ) : ℝ) * (d * C) * (192 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) ≤ R * δ)
    (hA : 16 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * M / δ ≤ A) (o : Ω)
    (hsize : (V.X o).size ≤ δ / (192 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) / (d + 2) * V.J o) :
    ∃ U q : ℕ, (V.C o).WittSubspaceNs784 (V.lam o) (δ * V.J o) R A U q := by
  classical
  set n : ℕ := 8 * s.σ.g - 8 with h_step_hyp_57984
  have h_le_hyp_11468 : (8 : ℝ) ≤ n := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 8 ≤ n)
  have hn : (0 : ℝ) < n := by linarith
  have hnN : 8 ≤ n := by exact_mod_cast h_le_hyp_11468
  let μ := {p : Fin s.β.r × Fin s.β.r // p.1 ≠ p.2}
  obtain ⟨D, h_step_hyp_33764⟩ : ∃ D : ℝ, D = δ / (192 * n) := ⟨_, rfl⟩
  have hD : 0 < D := by rw [h_step_hyp_33764]; positivity
  rw [← h_step_hyp_33764] at hsize
  obtain ⟨K, h_step_hyp_22068⟩ : ∃ K : ℝ, K = 2 * Fintype.card μ * (d * C) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [h_step_hyp_22068]; positivity
  have hR : (0 : ℝ) < R := by exact_mod_cast h_step_hyp_14068
  have h_le_hyp_3118 : K ≤ R * D := by
    have hμ : (Fintype.card μ : ℝ) ≤ ((s.β.r * s.β.r : ℕ) : ℝ) := by
      exact_mod_cast (Fintype.card_subtype_le _).trans (by simp)
    rw [h_step_hyp_22068, h_step_hyp_33764, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc 2 * (Fintype.card μ : ℝ) * (d * C) * (192 * n)
        ≤ 2 * ((s.β.r * s.β.r : ℕ) : ℝ) * (d * C) * (192 * n) := by gcongr
      _ ≤ R * δ := h_le_hyp_3118
  have hJ1 : 1 ≤ V.J o := V.matrix_linear_le_lem_14 o
  have val_fld_4140 := V.log_le_lem_366 o
  generalize h_step_hyp_5574 : V.J o = J at *
  have h_le_hyp_4602 : 1 ≤ D / (d + 2) * J := (V.X o).polynomial_rings_le_lem_1932.trans hsize
  have hd : (0 : ℝ) < d := by
    have := finrank_le_lem_48 (F := (V.X o).F)
    rwa [(V.X o).finrank_eq] at this
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith
  have h2D : 2 * (D / (d + 2)) ≤ D := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hd.le hD.le]
  let y : μ → (V.X o).F := fun m => (V.C o).a m.1.2 - (V.C o).a m.1.1
  have hy0 : ∀ m, y m ≠ 0 := fun m => sub_ne_zero.mpr ((V.C o).injective.ne (Ne.symm m.2))
  have hyh : ∀ m, Height.logHeight₁ (y m) ≤ d * C * J := by
    intro m
    have h := core_arithmetic_iff_lem_228.mp (hC o m.1.1 m.1.2)
    rw [h_step_hyp_5574, max_eq_right hJ1] at h
    change Height.logHeight₁ (y m) / (Module.finrank ℚ (V.X o).F : ℝ) ≤ C * J at h
    rw [(V.X o).finrank_eq, div_le_iff₀ hd] at h
    linarith
  set S' := (V.X o).S.image FinitePlace.mk with h_step_hyp_10804
  obtain ⟨U, h_le_hyp_6554, -, hUS, h_step_hyp_55646, h_log_hyp_66⟩ :=
    hT.val_fld_2396 (V.X o).F μ y S' (d * (C : ℝ)) J R 1 h_step_hyp_14068 one_pos hy0 hyh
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
    have h1 : 2 * Fintype.card μ * (d * (C : ℝ)) * J / R ≤ D * J := by
      rw [div_le_iff₀ hR, ← h_step_hyp_22068]
      linarith [mul_le_mul_of_nonneg_right h_le_hyp_3118 h_lt_hyp_1466]
    have h2 : d * (D / (d + 2)) * J ≤ D * J := by
      have : d * (D / (d + 2)) ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      exact mul_le_mul_of_nonneg_right this h_lt_hyp_1466
    have h3 : Real.log 3 ≤ D * J := by
      have h_eq_hyp_9622 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith [mul_le_mul_of_nonneg_right h2D h_lt_hyp_1466]
    have h4 : δ * J / (64 * n) = 3 * (D * J) := by
      rw [h_step_hyp_33764]; field_simp; ring
    simp only [Nat.cast_one, Real.log_one] at h_log_hyp_66
    linarith
  have h_diff_on_diff_eventually_hyp : 4 * ((4 * n : ℕ) : ℝ) * Real.log 2 ≤ δ * J := by
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h_sum_hyp_236 : 2 ≤ D * J := by
      linarith [mul_le_mul_of_nonneg_right h2D h_lt_hyp_1466]
    have h_finrank_le_hyp_34 : δ * J = 192 * n * (D * J) := by
      rw [h_step_hyp_33764]; field_simp
    push_cast
    rw [h_finrank_le_hyp_34]
    linarith [mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 hn.le, mul_le_mul_of_nonneg_left h_sum_hyp_236 hn.le]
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
      (le_abs_self _).trans ((val_fld_4140 i).trans (mul_le_mul_of_nonneg_right hM (by linarith)))
    have h3 : 0 ≤ δ * J / (16 * n) := by positivity
    have h4 : M * J = 16 * n * M / δ * (δ * J / (16 * n)) := by
      field_simp
    calc Real.log (V.lam o i) ≤ M * J := h1
      _ = 16 * n * M / δ * (δ * J / (16 * n)) := h4
      _ ≤ A * Real.log q := mul_le_mul hA h_log_hyp_70 h3 (by positivity)
  · have h : δ * J / (32 * n) = δ * J / (16 * n) - 2 * (δ * J / (64 * n)) := by
      field_simp; ring
    linarith

theorem ArtinGaloisNs388.CoreArithmeticNs3446.witt_subspace_prop_lem_1030 (hG : CoreArithmeticNs3170 G) (hs : s.CoreArithmeticNs3446 b) (hd : d ≤ b)
    {V : ArtinGaloisNs388 hT s d Ω} (hV : V.CoreArithmeticNs3446 b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b) :
    ∃ R A : ℕ, R ≤ jump G b ∧ A ≤ jump G b ∧ ∀ o, (jump G b : ℕ) * (V.X o).size ≤ V.J o →
      ∃ U q : ℕ, (V.C o).WittSubspaceNs784 (V.lam o) ((m : ℝ)⁻¹ * V.J o) R A U q := by
  set n : ℕ := 8 * s.σ.g - 8 with h_step_hyp_57984
  set r : ℕ := s.β.r with h_step_hyp_7974
  have hg2 := s.σ.two_le
  have hgb := hs.model.genus
  have core_arithmetic_eq_lem_22782 : r ≤ b := hs.branch.values
  have hb2 : b + 2 ≤ G^[2] b := hG.combinatorics_graph_le_lem_26 (hG.combinatorics_graph_le_lem_26 (hG.core_arithmetic_le_lem_78 0 le_rfl))
  set c : ℕ := G^[3] b with h_step_hyp_13634
  have hc : 1000 * (b + 2) ≤ c := hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_2840 b) hb2
  have h4 : c ^ 4 ≤ G^[4] b := hG.artin_galois_le_of_nat_deg_lem le_rfl (by omega)
  obtain ⟨R, h_step_hyp_48382⟩ : ∃ R : ℕ, R = 384 * (r * r) * d * (2 * b + 1) * n * m + 1 := ⟨_, rfl⟩
  obtain ⟨A, h_step_hyp_56000⟩ : ∃ A : ℕ, A = 16 * n * b * m := ⟨_, rfl⟩
  have h_step_hyp_35234 : R ≤ jump G b := by
    have h7 : c ^ 7 ≤ G^[4] b := hG.artin_galois_le_of_nat_deg_lem le_rfl (by omega)
    refine hG.core_arithmetic_le_lem_386 (n := 5) (by norm_num) (h_step_hyp_48382 ▸ hG.combinatorics_graph_le_lem_26 (h7.trans' ?_))
    calc 384 * (r * r) * d * (2 * b + 1) * n * m ≤ c * (c * c) * c * c * c * c := by
          gcongr <;> omega
      _ = c ^ 7 := by ring
  have h_eq_hyp_76 : A ≤ jump G b := by
    refine hG.core_arithmetic_le_lem_386 (n := 4) (by norm_num) (h_step_hyp_56000 ▸ h4.trans' ?_)
    calc 16 * n * b * m ≤ c * c * c * c := by gcongr <;> omega
      _ = c ^ 4 := by ring
  have h_abs_le_hyp_192 : 192 * n * m * (d + 2) ≤ jump G b := by
    refine hG.core_arithmetic_le_lem_386 (n := 4) (by norm_num) (h4.trans' ?_)
    calc 192 * n * m * (d + 2) ≤ c * c * c * c := by gcongr <;> omega
      _ = c ^ 4 := by ring
  refine ⟨R, A, h_step_hyp_35234, h_eq_hyp_76, fun o ho => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have core_arithmetic_le_lem_1142 : 0 < n := by omega
  refine witt_subspace_prop_lem_1034 V (C := b + b + 1) (M := b) (inv_pos.mpr hm0)
    (fun o i j => ((coreArithmeticDef_1356 _ _).combinatorics_graph_le_lem_2338 _ _).trans
      (by have := hV.val_fld_2044.value o i; have := hV.val_fld_2044.value o j; omega))
    hV.MatrixLinearNs2798 (by omega) ?_ ?_ o ?_
  · rw [le_mul_inv_iff₀ hm0, h_step_hyp_48382]
    push_cast
    linarith
  · rw [div_inv_eq_mul, h_step_hyp_56000]
    push_cast
    exact le_of_eq (by ring)
  · have hs0 : 0 ≤ (V.X o).size := zero_le_one.trans (V.X o).polynomial_rings_le_lem_1932
    have h_le_hyp_1950 : 0 < 192 * n * m * (d + 2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) core_arithmetic_le_lem_1142) hm) (by omega)
    have hN : ((192 * n * m * (d + 2) : ℕ) : ℝ) ≤ (jump G b : ℕ) := by exact_mod_cast h_abs_le_hyp_192
    have e : (m : ℝ)⁻¹ / (192 * n) / (d + 2) * V.J o = V.J o / ((192 * n * m * (d + 2) : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [e, le_div_iff₀ (by exact_mod_cast h_le_hyp_1950)]
    linarith [mul_le_mul_of_nonneg_right hN hs0]

end Arithmetic2.CurveReduction
