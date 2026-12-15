module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.CoreArithmetic.CoreArithmeticNs592MatrixLinearNe

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs498

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem flat :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
      (∀ p : R.supp, ∀ b : Fin ArtinGaloisNs846.I,
        (R.L' p).CardLogExpStruct ArtinGaloisNs846.a₀ (fun k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b} => R.S k.1) ArtinGaloisNs846.sc.n ⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_le_hyp_6298 _ convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  refine ⟨max 8 (15 + 3 * ((a + 12) * cH + 10 * (a + 8))), fun ArtinGaloisNs846 R hx p b => ?_⟩
  have h_le_hyp_6580 : 8 ≤ ArtinGaloisNs846.x := le_trans (le_max_left _ _) hx
  have hxC : 15 + 3 * ((a + 12) * cH + 10 * (a + 8)) ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have hx1 : 1 ≤ ArtinGaloisNs846.x := by linarith
  have ha := R.prop_fld_306
  have h_le_hyp_11060 : (1 : ℝ) ≤ cH := by exact_mod_cast R.prop_fld_356
  have val_fld_2826 : 1 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by nlinarith
  have hη : 0 < ArtinGaloisNs846.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) ArtinGaloisNs846.prop_fld_2004
  have h_le_hyp_1548 := ArtinGaloisNs846.prop_fld_1322
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.val_fld_2190
  have val_fld_128 : 0 < R.coreArithmeticDef_826 := div_pos hη (by linarith)
  have h_le_hyp_10224 : R.coreArithmeticDef_826 ≤ ArtinGaloisNs846.η := div_le_self hη.le hM
  have h_le_hyp_11206 : R.coreArithmeticDef_826 ≤ 1 / 10 := by linarith
  have h_le_hyp_11980 : ArtinGaloisNs846.x ≤ (R.q₀ : ℝ) := by
    have h1 : ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 val_fld_2826
    exact h1.trans R.prop_fld_724
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_4.pos
  have h_log_hyp_534 : Real.log ArtinGaloisNs846.x ≤ R.schemeSchemeDef_22 := Real.log_le_log hx0 h_le_hyp_11980
  have hL2 : 2 ≤ R.schemeSchemeDef_22 := by
    have he : Real.exp 2 ≤ 8 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have : Real.exp 2 ≤ R.q₀ := by linarith
    have h2 := Real.log_le_log (Real.exp_pos 2) this
    rw [Real.log_exp] at h2
    exact h2
  have hT : (1 : ℝ) ≤ ArtinGaloisNs846.sc.T ^ c := one_le_pow₀ (by linarith [ArtinGaloisNs846.sc.artin_galois_le_lem_1846])
  have hh : 1 ≤ ArtinGaloisNs846.h := hT.trans ArtinGaloisNs846.prime_val_lt_lem_2.prop_fld_1688
  have ha₀ : 0 < ArtinGaloisNs846.a₀ := mul_pos (by linarith) hx0
  have hn : ArtinGaloisNs846.x ≤ (ArtinGaloisNs846.sc.n : ℝ) := by rw [ArtinGaloisNs846.prime_val_lt_lem_2.n_eq]; exact Nat.le_ceil _
  have hnm : ∀ ν τ u, coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u ≠ 0 →
      (ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η ≤ u ∧ u < ArtinGaloisNs846.start ν * ArtinGaloisNs846.η + β₀ ∧ ∃ j, ArtinGaloisNs846.ψ ν τ j ≠ 0 :=
    fun ν τ u h => CoreArithmeticNs592.matrix_linear_ne_zero_of_matrix_det_lem_18 hη (fun j hj => ArtinGaloisNs846.ψ_zero ν τ j hj) h
  have h_step_hyp_56668 : ∀ ν τ u, coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u ≠ 0 →
      0 ≤ u ∧ u < Real.log ArtinGaloisNs846.x := by
    intro ν τ u h
    obtain ⟨h1, h2, -⟩ := hnm ν τ u h
    have := ArtinGaloisNs846.abelian_heights_le_lem_1134 ν
    exact ⟨le_trans (by positivity) h1, by linarith⟩
  have hnd : ∀ ν ν' τ u, ν ≠ ν' → ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν' →
      coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u ≠ 0 →
      coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν' τ j : ℝ)) (ArtinGaloisNs846.start ν') u ≠ 0 → False := by
    intro ν ν' τ u coeff_ne_zero_of_val_lem hb h h'
    obtain ⟨h1, h2, h3⟩ := hnm ν τ u h
    obtain ⟨h_eq_hyp_8490, h2', h_eq_hyp_9622⟩ := hnm ν' τ u h'
    rcases ArtinGaloisNs846.IsMatrixLePred24 ν ν' coeff_ne_zero_of_val_lem hb τ h3 h_eq_hyp_9622 with hc | hc <;> linarith
  have h_le_hyp_10452 : ∀ b' τ u, 0 ≤ ArtinGaloisNs846.CoreArithmeticNs2796 b' τ u := by
    intro b' τ u; unfold ArtinGaloisNs692.CoreArithmeticNs2796 artinGaloisDef_1222
    exact Finset.sum_nonneg fun ν _ => CoreArithmeticNs592.matrix_linear_le_lem_1636 _ _ _ _
  have h_exists_hyp_408 : ∀ b' τ u, ∃ m : ℕ, ArtinGaloisNs846.CoreArithmeticNs2796 b' τ u = m := by
    intro b' τ u; unfold ArtinGaloisNs692.CoreArithmeticNs2796 artinGaloisDef_1222
    refine Finset.sum_induction _ (fun r : ℝ => ∃ m : ℕ, r = m) ?_ ⟨0, by simp⟩
      fun ν _ => CoreArithmeticNs592.core_arithmetic_le_lem_2318 _ _ _ _
    rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩; exact ⟨m + m', by push_cast; ring⟩
  have h_le_hyp_8652 : ∀ b' τ u, ArtinGaloisNs846.CoreArithmeticNs2796 b' τ u ≤ ArtinGaloisNs846.sc.n := by
    intro b' τ u; unfold ArtinGaloisNs692.CoreArithmeticNs2796 artinGaloisDef_1222
    by_cases h : ∃ ν, ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b' ∧ coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u ≠ 0
    · obtain ⟨ν, h_step_hyp_42862, hν⟩ := h
      rw [Finset.sum_eq_single_of_mem ν (by simp [h_step_hyp_42862]) ?_]
      · have := ArtinGaloisNs846.num_le ν
        exact (CoreArithmeticNs592.card_sum_le_lem_84 (M := ArtinGaloisNs846.num ν) (fun j => ArtinGaloisNs846.prop_fld_628 ν τ j) u).trans (by linarith)
      · intro ν' hν' coeff_ne_zero_of_val_lem; by_contra hc
        exact hnd ν' ν τ u coeff_ne_zero_of_val_lem ((Finset.mem_filter.1 hν').2.trans h_step_hyp_42862.symm) hc hν
    · push Not at h
      rw [Finset.sum_eq_zero fun ν hν => h ν (Finset.mem_filter.1 hν).2]; positivity
  have h_step_hyp_51888 : ∀ b' (i : ℕ) τ u, IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b') i τ u ≠ 0 →
      R.schemeSchemeDef_22 ≤ u ∧ u < 2 * R.schemeSchemeDef_22 := by
    intro b' i τ u h
    have hp : IsWittSubspaceLtPred2 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b') τ u ≠ 0 := by
      unfold IsConvexMeasureLePred58 at h; split_ifs at h
      · exact h
      · exact absurd rfl h
    constructor
    · by_contra hc; push Not at hc
      exact hp (convex_measure_eq_zero_lem_818 val_fld_128 τ (Or.inl hc))
    · by_contra hc; push Not at hc
      exact hp (convex_measure_eq_zero_lem_818 val_fld_128 τ (Or.inr hc))
  have hpc : ∀ b' (i : ℕ) τ u, IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b') i τ u = 0 ∨
      IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b') i τ u = IsWittSubspaceLtPred2 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b') τ u := by
    intro b' i τ u; unfold IsConvexMeasureLePred58; split_ifs <;> simp
  have hS0 : ∀ k τ u, 0 ≤ R.S k τ u := by
    intro k τ u; cases k with
    | inl ν => exact CoreArithmeticNs592.matrix_linear_le_lem_1636 _ _ _ _
    | inr bi =>
      show 0 ≤ IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 bi.1) bi.2 τ u
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      exact convex_measure_le_lem_3752 (h_le_hyp_8652 bi.1) τ u
  have h_exists_hyp_184 : ∀ k τ u, ∃ m : ℕ, R.S k τ u = m := by
    intro k τ u; cases k with
    | inl ν => exact CoreArithmeticNs592.core_arithmetic_le_lem_2318 _ _ _ _
    | inr bi =>
      show ∃ m : ℕ, IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 bi.1) bi.2 τ u = m
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      · exact ⟨0, by simp⟩
      · exact convex_measure_eq_lem_3540 (h_le_hyp_10452 bi.1) (h_le_hyp_8652 bi.1) (h_exists_hyp_408 bi.1) τ u
  have h_le_hyp_13786 : ∀ k τ u, R.S k τ u ≤ ArtinGaloisNs846.sc.n := by
    intro k τ u; cases k with
    | inl ν =>
      have := ArtinGaloisNs846.num_le ν
      exact (CoreArithmeticNs592.card_sum_le_lem_84 (M := ArtinGaloisNs846.num ν) (fun j => ArtinGaloisNs846.prop_fld_628 ν τ j) u).trans (by linarith)
    | inr bi =>
      show IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 bi.1) bi.2 τ u ≤ ArtinGaloisNs846.sc.n
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      · positivity
      · exact convex_measure_eq_zero_lem_352 (h_le_hyp_10452 bi.1) τ u
  have h_ne_zero_hyp_1674 : ∀ k τ u, R.S k τ u ≠ 0 → 0 ≤ u ∧ u < 2 * R.schemeSchemeDef_22 := by
    intro k τ u h; cases k with
    | inl ν => have := h_step_hyp_56668 ν τ u h; exact ⟨this.1, by linarith⟩
    | inr bi => have := h_step_hyp_51888 bi.1 bi.2 τ u h; exact ⟨by linarith, this.2⟩
  have h_step_hyp_13922 : ∀ k k' τ u, R.absDef_362 k = R.absDef_362 k' → k ≠ k' → R.S k τ u = 0 ∨ R.S k' τ u = 0 := by
    intro k k' τ u hb coeff_ne_zero_of_val_lem
    by_contra hc; push Not at hc; obtain ⟨h, h'⟩ := hc
    cases k with
    | inl ν => cases k' with
      | inl ν' => exact hnd ν ν' τ u (fun e => coeff_ne_zero_of_val_lem (by rw [e])) hb h h'
      | inr bi' => have := h_step_hyp_56668 ν τ u h; have := (h_step_hyp_51888 bi'.1 bi'.2 τ u h').1; linarith
    | inr bi => cases k' with
      | inl ν' => have := h_step_hyp_56668 ν' τ u h'; have := (h_step_hyp_51888 bi.1 bi.2 τ u h).1; linarith
      | inr bi' =>
        obtain ⟨mvpoly_poly_eq_lem_1986, i⟩ := bi; obtain ⟨polynomial_rings_eq_lem_4406, i'⟩ := bi'
        have hb' : mvpoly_poly_eq_lem_1986 = polynomial_rings_eq_lem_4406 := hb
        subst hb'
        have hii : (i : ℕ) ≠ i' := fun e => coeff_ne_zero_of_val_lem (by rw [Fin.ext e])
        rcases convex_measure_eq_zero_lem_682 (η' := R.coreArithmeticDef_826) (L := R.schemeSchemeDef_22) (n := ArtinGaloisNs846.sc.n) (F := ArtinGaloisNs846.CoreArithmeticNs2796 mvpoly_poly_eq_lem_1986) hii τ u with e | e
        · exact h e
        · exact h' e
  refine
    { val_fld_4422 := ha₀
      nonneg := fun k τ u => hS0 k.1 τ u
      nat := fun k τ u => h_exists_hyp_184 k.1 τ u
      sum_le := ?_
      lin_indep_submodule_disjoint_exists_lem := fun k k' τ u coeff_ne_zero_of_val_lem => h_step_hyp_13922 k.1 k'.1 τ u (k.2.trans k'.2.symm) (fun e => coeff_ne_zero_of_val_lem (Subtype.ext e))
      coreArithmeticDef_804 := ?_
      supp := ?_
      matrix_linear_exists_lem_284 := ?_ }
  · intro τ u
    by_cases h : ∃ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}, R.S k.1 τ u ≠ 0
    · obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758⟩ := h
      rw [Finset.sum_eq_single linear_recurrence_eq_lem_476 (fun k _ coeff_ne_zero_of_val_lem => (h_step_hyp_13922 k.1 linear_recurrence_eq_lem_476.1 τ u (k.2.trans linear_recurrence_eq_lem_476.2.symm)
        (fun e => coeff_ne_zero_of_val_lem (Subtype.ext e))).resolve_right core_arithmetic_exists_lem_758) (by simp)]
      exact h_le_hyp_13786 linear_recurrence_eq_lem_476.1 τ u
    · push Not at h; rw [Finset.sum_eq_zero fun k _ => h k]; positivity
  · rintro ⟨k, hk⟩
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (1 : ℝ) / 10 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    cases k with
    | inl ν =>
      refine ⟨ArtinGaloisNs846.start ν * ArtinGaloisNs846.η, fun τ u h => ?_⟩
      obtain ⟨h1, h2, -⟩ := hnm ν τ u h
      have := R.prop_fld_6
      exact ⟨h1, by linarith⟩
    | inr bi =>
      obtain ⟨hW, h_le_hyp_9018⟩ := log_le_lem_882 val_fld_128 h_le_hyp_11206
      refine ⟨(((⌈R.schemeSchemeDef_22 / R.coreArithmeticDef_826⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (logDef_52 R.coreArithmeticDef_826 : ℝ)) * R.coreArithmeticDef_826,
        fun τ u h => ?_⟩
      have hz : u < (((⌈R.schemeSchemeDef_22 / R.coreArithmeticDef_826⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (logDef_52 R.coreArithmeticDef_826 : ℝ)) * R.coreArithmeticDef_826 ∨
          (((⌈R.schemeSchemeDef_22 / R.coreArithmeticDef_826⌉ : ℤ) : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * (logDef_52 R.coreArithmeticDef_826 : ℝ)) * R.coreArithmeticDef_826 ≤ u →
          IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 bi.1) bi.2 τ u = 0 := fun core_arithmetic_eq_lem_15176 =>
        convex_measure_eq_zero_lem_402 val_fld_128 h_le_hyp_11206 _ τ (by exact_mod_cast core_arithmetic_eq_lem_15176)
      have h' : ¬ _ := fun core_arithmetic_eq_lem_15176 => h (hz core_arithmetic_eq_lem_15176)
      push Not at h'
      have coreArithmeticDef_2274 : (((⌈R.schemeSchemeDef_22 / R.coreArithmeticDef_826⌉ : ℤ) : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * (logDef_52 R.coreArithmeticDef_826 : ℝ)) * R.coreArithmeticDef_826 =
          (((⌈R.schemeSchemeDef_22 / R.coreArithmeticDef_826⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (logDef_52 R.coreArithmeticDef_826 : ℝ)) * R.coreArithmeticDef_826 +
            R.coreArithmeticDef_826 * (logDef_52 R.coreArithmeticDef_826 : ℝ) := by ring
      exact ⟨h'.1, by linarith [h'.2]⟩
  · rintro ⟨k, hk⟩ τ u h
    obtain ⟨hu0, hu2⟩ := h_ne_zero_hyp_1674 k τ u h
    have hβ : (R.L' p).g.β = R.β := R.prop_fld_414 p.1 p.2
    have h3 : Real.exp (3 * R.schemeSchemeDef_22) = (R.q₀ : ℝ) ^ 3 := by
      unfold ArtinGaloisNs1672.schemeSchemeDef_22
      rw [show 3 * Real.log R.q₀ = ((3 : ℕ) : ℝ) * Real.log R.q₀ by norm_num, Real.exp_nat_mul,
        Real.exp_log polynomial_rings_eq_lem_1442]
    constructor
    · rw [hβ, R.β_eq, ← h3, Real.exp_neg]
      show ArtinGaloisNs846.h * ArtinGaloisNs846.x / _ < ArtinGaloisNs846.h * ArtinGaloisNs846.x * _
      rw [← div_eq_mul_inv]
      exact div_lt_div_of_pos_left ha₀ (Real.exp_pos _) (Real.exp_lt_exp.2 (by linarith))
    · have htop := R.exp_le_fld p.1 p.2
      have h_val_hyp_138 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      calc ArtinGaloisNs846.a₀ * Real.exp (-u) ≤ ArtinGaloisNs846.a₀ := mul_le_of_le_one_right ha₀.le h_val_hyp_138
        _ ≤ _ := by
          show ArtinGaloisNs846.h * ArtinGaloisNs846.x ≤ (R.pl p.1 p.2).g.β * Real.exp ((((R.pl p.1 p.2).CoreArithmeticNs2718 - (R.pl p.1 p.2).m₁ : ℕ) : ℝ) *
            (R.pl p.1 p.2).N₁ * (R.pl p.1 p.2).g.η)
          rw [Nat.cast_sub (R.pl p.1 p.2).prop_fld_2270, R.prop_fld_414 p.1 p.2]
          exact htop
  · intro τ
    set m := ⌈β₀ / ArtinGaloisNs846.η⌉₊ with hm
    have h_le_hyp_3248 : β₀ ≤ m * ArtinGaloisNs846.η := by
      have := Nat.le_ceil (β₀ / ArtinGaloisNs846.η); rwa [div_le_iff₀ hη] at this
    set D : Finset ℝ := (Finset.univ.filter (fun ν => ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b)).biUnion
      (fun ν => (Finset.range (m + 1)).image (fun j : ℕ => ((ArtinGaloisNs846.start ν : ℝ) + j) * ArtinGaloisNs846.η)) with hD
    set CoreArithmeticNs3092 : Finset ℤ := ((Finset.range (R.poly_coeff_mem_of_mvpoly_lem + 2)).image
        (fun j : ℕ => ⌈R.schemeSchemeDef_22 / R.coreArithmeticDef_826⌉ + (j : ℤ) * (logDef_52 R.coreArithmeticDef_826 : ℤ))) ∪ {⌊2 * R.schemeSchemeDef_22 / R.coreArithmeticDef_826⌋} ∪
      D.biUnion (fun d => {⌊(d + R.schemeSchemeDef_22) / R.coreArithmeticDef_826⌋ - 1, ⌊(d + R.schemeSchemeDef_22) / R.coreArithmeticDef_826⌋, ⌊(d + R.schemeSchemeDef_22) / R.coreArithmeticDef_826⌋ + 1})
      with val_fld_6544
    have hFc : ∀ v v', v ≤ v' → (∀ d ∈ D, d < v ∨ v' < d) → ArtinGaloisNs846.CoreArithmeticNs2796 b τ v = ArtinGaloisNs846.CoreArithmeticNs2796 b τ v' := by
      intro v v' h_eq_hyp_9068 hd
      unfold ArtinGaloisNs692.CoreArithmeticNs2796 artinGaloisDef_1222
      refine Finset.sum_congr rfl fun ν hν =>
        CoreArithmeticNs592.core_arithmetic_eq_lem_14744 hη m h_le_hyp_3248 (fun j hj => ArtinGaloisNs846.ψ_zero ν τ j hj) h_eq_hyp_9068 fun j hj => hd _ ?_
      exact Finset.mem_biUnion.2 ⟨ν, by simpa using hν, Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
    have key : ∀ (k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}) (v v' : ℝ), v ≤ v' →
        (∀ z ∈ D ∪ CoreArithmeticNs3092.image (fun z : ℤ => (z : ℝ) * R.coreArithmeticDef_826), z < v ∨ v' < z) →
        R.S k.1 τ v = R.S k.1 τ v' := by
      rintro ⟨k, hk⟩ v v' h_eq_hyp_9068 hs
      have h_eq_hyp_5872 : ∀ d ∈ D, d < v ∨ v' < d := fun d hd => hs d (Finset.mem_union_left _ hd)
      have hsS : ∀ z ∈ CoreArithmeticNs3092, (z : ℝ) * R.coreArithmeticDef_826 < v ∨ v' < z * R.coreArithmeticDef_826 := fun z hz =>
        hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
      cases k with
      | inl ν =>
        have hk' : ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b := hk
        refine CoreArithmeticNs592.core_arithmetic_eq_lem_14744 hη m h_le_hyp_3248 (fun j hj => ArtinGaloisNs846.ψ_zero ν τ j hj) h_eq_hyp_9068 fun j hj => h_eq_hyp_5872 _ ?_
        exact Finset.mem_biUnion.2 ⟨ν, by simpa using hk', Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
      | inr bi =>
        obtain ⟨mvpoly_poly_eq_lem_1986, i⟩ := bi
        have hb1 : mvpoly_poly_eq_lem_1986 = b := hk
        subst mvpoly_poly_eq_lem_1986
        obtain ⟨hW, -⟩ := log_le_lem_882 val_fld_128 h_le_hyp_11206
        have h_step_hyp_59616 : (0 : ℤ) < (logDef_52 R.coreArithmeticDef_826 : ℤ) := by exact_mod_cast hW
        have h_mem_hyp_1152 : (i : ℕ) < R.poly_coeff_mem_of_mvpoly_lem := i.2
        show IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b) i τ v = IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b) i τ v'
        rw [CoreArithmeticNs592.core_arithmetic_eq_lem_11494, CoreArithmeticNs592.core_arithmetic_eq_lem_11494]
        refine CoreArithmeticNs592.core_arithmetic_eq_lem_18226 val_fld_128 _ h_eq_hyp_9068 fun z hz hz' => ?_
        obtain ⟨matrix_linear_eq_lem_13028, hz2⟩ := CoreArithmeticNs592.core_arithmetic_le_lem_5104 val_fld_128 hz hz'
        have hnot : z + 1 ∉ CoreArithmeticNs3092 := by
          intro hm'
          rcases hsS _ hm' with h | h <;> push_cast at h <;> linarith
        have hcol : ∀ j : ℕ, j < R.poly_coeff_mem_of_mvpoly_lem + 2 → ⌈R.schemeSchemeDef_22 / R.coreArithmeticDef_826⌉ + (j : ℤ) * (logDef_52 R.coreArithmeticDef_826 : ℤ) ∈ CoreArithmeticNs3092 :=
          fun j hj => Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩))
        have hDz : ∀ d ∈ D, d < (z : ℝ) * R.coreArithmeticDef_826 - R.schemeSchemeDef_22 ∨ ((z : ℝ) + 2) * R.coreArithmeticDef_826 - R.schemeSchemeDef_22 < d := by
          intro d hd
          by_contra hc; push Not at hc
          have he1 : z ≤ ⌊(d + R.schemeSchemeDef_22) / R.coreArithmeticDef_826⌋ := Int.le_floor.2 (by rw [le_div_iff₀ val_fld_128]; linarith)
          have matrix_linear_eq_lem_6442 : ⌊(d + R.schemeSchemeDef_22) / R.coreArithmeticDef_826⌋ < z + 3 :=
            Int.floor_lt.2 (by push_cast; rw [div_lt_iff₀ val_fld_128]; nlinarith)
          apply hnot
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d, hd, ?_⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have val_fld_1424 : ArtinGaloisNs846.CoreArithmeticNs2796 b τ ((z : ℝ) * R.coreArithmeticDef_826 - R.schemeSchemeDef_22) = ArtinGaloisNs846.CoreArithmeticNs2796 b τ (((z : ℝ) + 1) * R.coreArithmeticDef_826 - R.schemeSchemeDef_22) :=
          hFc _ _ (by nlinarith) fun d hd => (hDz d hd).imp id fun h => by nlinarith
        have val_fld_2760 : ArtinGaloisNs846.CoreArithmeticNs2796 b τ (((z : ℝ) + 1) * R.coreArithmeticDef_826 - R.schemeSchemeDef_22) =
            ArtinGaloisNs846.CoreArithmeticNs2796 b τ (((z : ℝ) + 2) * R.coreArithmeticDef_826 - R.schemeSchemeDef_22) :=
          hFc _ _ (by nlinarith) fun d hd => (hDz d hd).imp (fun h => by nlinarith) id
        refine CoreArithmeticNs592.core_arithmetic_eq_lem_13302 val_fld_128 h_step_hyp_59616 ?_ ?_ ?_ ?_ val_fld_1424 val_fld_2760
        · intro e; apply hnot; rw [e]; exact hcol i (by omega)
        · intro e; apply hnot; rw [e]
          have := hcol (i + 1) (by omega); push_cast at this; exact this
        · intro e; apply hnot; rw [e]
          have := hcol 0 (by omega); simpa using this
        · intro e; apply hnot; rw [e]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    refine ⟨D ∪ CoreArithmeticNs3092.image (fun z : ℤ => (z : ℝ) * R.coreArithmeticDef_826), ?_, ?_⟩
    · have h_step_hyp_3686 : (D.card : ℝ) ≤ ArtinGaloisNs846.x * (m + 1) := by
        have h1 : D.card ≤ (Finset.univ.filter (fun ν => ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b)).card * (m + 1) := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum (g := fun _ => m + 1) fun ν _ => Finset.card_image_le.trans (by simp)).trans ?_
          simp
        have h2 := ArtinGaloisNs846.card_le_fld_10 b
        calc (D.card : ℝ) ≤ (((Finset.univ.filter (fun ν => ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b)).card * (m + 1) : ℕ) : ℝ) := by
              exact_mod_cast h1
          _ ≤ ArtinGaloisNs846.x * (m + 1) := by push_cast; gcongr
      have h_card_le_hyp_100 : CoreArithmeticNs3092.card ≤ (R.poly_coeff_mem_of_mvpoly_lem + 2) + 1 + 3 * D.card := by
        refine (Finset.card_union_le _ _).trans ?_
        refine add_le_add ((Finset.card_union_le _ _).trans
          (add_le_add (Finset.card_image_le.trans (by simp)) (by simp))) ?_
        refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_sum fun d _ => Finset.card_le_three).trans ?_
        simp [mul_comm]
      have mvpoly_poly_supp_mem_lem_114 : (D ∪ CoreArithmeticNs3092.image (fun z : ℤ => (z : ℝ) * R.coreArithmeticDef_826)).card ≤ D.card + CoreArithmeticNs3092.card :=
        (Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_image_le)
      have h_step_hyp_4904 : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by linarith
      have hP : (R.poly_coeff_mem_of_mvpoly_lem : ℝ) ≤ 3 + 3 * ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * ArtinGaloisNs846.x := by
        have h1 : (R.poly_coeff_mem_of_mvpoly_lem : ℝ) ≤ 3 * R.schemeSchemeDef_22 := convex_measure_le_lem_2990 val_fld_128 h_le_hyp_11206 hL2
        have h2 : R.schemeSchemeDef_22 ≤ Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log ArtinGaloisNs846.x := by
          unfold ArtinGaloisNs1672.schemeSchemeDef_22
          have hq := R.prop_fld_2394
          calc Real.log R.q₀ ≤ Real.log (2 * ArtinGaloisNs846.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8))) :=
                Real.log_le_log polynomial_rings_eq_lem_1442 hq
            _ = Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log ArtinGaloisNs846.x := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0]
        have h3 : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
        have h4 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        have h5 := mul_le_mul_of_nonneg_left h3 h_step_hyp_4904
        linarith
      have hcard : ((D ∪ CoreArithmeticNs3092.image (fun z : ℤ => (z : ℝ) * R.coreArithmeticDef_826)).card : ℝ) ≤ ArtinGaloisNs846.x ^ (a + 3) :=
        (Nat.cast_le.2 mvpoly_poly_supp_mem_lem_114).trans (CoreArithmeticNs592.matrix_linear_prop_of_poly_inj_lem hx1 hxC h_step_hyp_4904 ha R.val_fld_1568 R.prop_fld_6 ArtinGaloisNs846.prop_fld_2004 hη h_step_hyp_3686 hP
          (by omega))
      exact Nat.cast_le.1 (hcard.trans (Nat.le_ceil _))
    · intro k u u' hs
      rcases le_total u u' with h | h
      · exact key k u u' h fun z hz => by
          have := hs z hz; rwa [min_eq_left h, max_eq_right h] at this
      · exact (key k u' u h fun z hz => by
          have := hs z hz; rwa [min_eq_right h, max_eq_left h] at this).symm

end ArtinDedekindLSeries.ArtinGaloisNs498
