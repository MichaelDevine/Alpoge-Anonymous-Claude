module
public import Proofs.CombinatoricsGraph.AbelianHeightsMvpolyPolyStruct350
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Arithmetic2.PolynomialRingsNs260

variable {g : ℕ}

private theorem witt_subspace_eq_lem_2002 {M : ℕ} (hM : 0 < M) : IsPrimitiveRoot (matrixLinearDef_1310 M) (8 * M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
  push_cast at h
  exact h

private theorem witt_subspace_eq_of_weighted_homog_lem_2 {M d : ℕ} {r : MvpolyPolyStruct350 g M}
    (hr : r.IsWeightedHomogeneous (combinatoricsGraphDef_74 g M) d) (t : ℂ) (v : CoreArithmeticNs3768 g M → ℂ) :
    combinatoricsGraphDef_96 (fun a => t * v a) r = t ^ d * combinatoricsGraphDef_96 v r := by
  induction hr using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq hp' hq' => rw [map_add, map_add, hp', hq', mul_add]
  | monomial m c hm =>
    subst hm
    simp only [combinatoricsGraphDef_96, aeval_monomial, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
      ← Finset.prod_pow_eq_pow_sum]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    cases o with
    | none => simp [combinatoricsGraphDef_74]
    | some a => simp [combinatoricsGraphDef_74, mul_pow]

private theorem witt_subspace_eq_lem_1230 {M : ℕ} (s : CombinatoricsGraphStruct14 g M) (v : CoreArithmeticNs3768 g M → ℂ)
    (r : MvpolyPolyStruct350 g M) :
    combinatoricsGraphDef_96 v (combinatoricsGraphDef_632 s r) =
      combinatoricsGraphDef_96 (fun a => matrixLinearDef_1310 M ^ (s.2 a : ℕ) * v (s.1 a)) r := by
  rw [combinatoricsGraphDef_632, ← AlgHom.comp_apply, comp_aeval, combinatoricsGraphDef_96]
  refine congrArg (fun f => aeval f r) (funext fun o => ?_)
  cases o <;> simp

private theorem weighted_homog_prop_lem_16 {M d : ℕ} (s : CombinatoricsGraphStruct14 g M) {r : MvpolyPolyStruct350 g M}
    (hr : r.IsWeightedHomogeneous (combinatoricsGraphDef_74 g M) d) :
    (combinatoricsGraphDef_632 s r).IsWeightedHomogeneous (combinatoricsGraphDef_74 g M) d := by
  induction hr using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add p q hp hq hp' hq' => rw [map_add]; exact hp'.add hq'
  | monomial m c hm =>
    subst hm
    have hX : ∀ o, (Option.elim o (X none) fun a =>
        (X none : MvpolyPolyStruct350 g M) ^ (s.2 a : ℕ) * X (some (s.1 a))).IsWeightedHomogeneous
          (combinatoricsGraphDef_74 g M) (combinatoricsGraphDef_74 g M o) := by
      intro o
      cases o with
      | none => exact isWeightedHomogeneous_X ℚ _ none
      | some a =>
        have h := ((isWeightedHomogeneous_X ℚ (combinatoricsGraphDef_74 g M) none).pow (s.2 a : ℕ)).mul
          (isWeightedHomogeneous_X ℚ (combinatoricsGraphDef_74 g M) (some (s.1 a)))
        simpa [combinatoricsGraphDef_74] using h
    rw [Arithmetic2.AbelianHeights.combinatoricsGraphDef_632, aeval_monomial, Finsupp.weight_apply, ← zero_add (Finsupp.sum m _), algebraMap_eq]
    exact (isWeightedHomogeneous_C _ c).mul (IsWeightedHomogeneous.prod _ _ _ fun o _ => (hX o).pow _)

private theorem mvpoly_poly_eq_lem_326 {M : ℕ} (q : MvpolyPolyStruct350 g M) (x : absDef_104 g) :
    (combinatoricsGraphDef_506 g M q).1 x = combinatoricsGraphDef_96 (fun a => x.1 none * matrixDef_668 M (matrixDef_182 x.1) a) q := by
  change ((MatrixLinearNs2920.value_2 x).restrictScalars ℚ) (combinatoricsGraphDef_506 g M q) = _
  rw [combinatoricsGraphDef_506, ← AlgHom.comp_apply, comp_aeval, combinatoricsGraphDef_96]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  cases o with
  | none => exact (MatrixLinearNs2920.value_2 x).commutes _
  | some a => exact combinatorics_graph_eq_lem_210 M a x

private theorem witt_subspace_eq_zero_lem_24 {g' M : ℕ} (j : Fin (g' + 1)) (q : MvpolyPolyStruct350 (g' + 1) M) (y : absDef_104 g') :
    (combinatoricsGraphDef_476 M j q).1 y = combinatoricsGraphDef_96 (fun a => if (a.1 j : ℕ) = 0 then
      y.1 none * matrixDef_668 M (matrixDef_182 y.1) (a.erase j) else 0) q := by
  change ((MatrixLinearNs2920.value_2 y).restrictScalars ℚ) (combinatoricsGraphDef_476 M j q) = _
  rw [combinatoricsGraphDef_476, ← AlgHom.comp_apply, comp_aeval, combinatoricsGraphDef_96]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  cases o with
  | none => exact (MatrixLinearNs2920.value_2 y).commutes _
  | some a =>
    simp only [Option.elim_some]
    split_ifs
    · exact combinatorics_graph_eq_lem_210 M _ y
    · exact map_zero _

private theorem witt_subspace_prop_of_weighted_homog_lem_2 {M d : ℕ} {q : MvpolyPolyStruct350 g M}
    (hq : q.IsWeightedHomogeneous (combinatoricsGraphDef_74 g M) d) : WittSubspaceNs1122 d (combinatoricsGraphDef_506 g M q) :=
  ⟨fun τ => combinatoricsGraphDef_96 (matrixDef_668 M τ) q, fun x => by
    rw [mvpoly_poly_eq_lem_326, witt_subspace_eq_of_weighted_homog_lem_2 hq]⟩

private theorem WittSubspaceNs1122.pow' {d : ℕ} {F : combinatoricsGraphDef_64 g} (hF : WittSubspaceNs1122 d F) (n : ℕ) :
    WittSubspaceNs1122 (n * d) (F ^ n) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => f τ ^ n, fun x => ?_⟩
  change MatrixLinearNs2920.value_2 x (F ^ n) = _
  rw [map_pow]
  change F.1 x ^ n = _
  rw [hf, mul_pow, ← pow_mul, mul_comm d n]

private theorem norm_le_lem_150 {M : ℕ} (q : MvpolyPolyStruct350 g M) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : CoreArithmeticNs3768 g M → ℂ, ‖v‖ ≤ R → ‖combinatoricsGraphDef_96 v q‖ ≤ B := by
  have hc : Continuous fun v : CoreArithmeticNs3768 g M → ℂ => combinatoricsGraphDef_96 v q := by
    have h : (fun v : CoreArithmeticNs3768 g M → ℂ => combinatoricsGraphDef_96 v q) =
        (fun w => eval w (map (algebraMap ℚ ℂ) q)) ∘ fun v o => Option.elim o (matrixLinearDef_1310 M) v := by
      funext v
      rw [Function.comp_apply, combinatoricsGraphDef_96, aeval_def, eval₂_eq_eval_map]
    rw [h]
    refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun o => ?_)
    cases o with
    | none => exact continuous_const
    | some a => exact continuous_apply a
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : CoreArithmeticNs3768 g M → ℂ) R).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun v core_arithmetic_eq_lem_15176 => (hB v (by simpa using core_arithmetic_eq_lem_15176)).trans (le_max_left _ _)⟩

private theorem witt_subspace_eq_zero_of_weighted_homog_lem {g' M : ℕ} {q : MvpolyPolyStruct350 (g' + 1) M} (s : CombinatoricsGraphStruct14 (g' + 1) M)
    (j : Fin (g' + 1)) (hq : q.IsWeightedHomogeneous (combinatoricsGraphDef_74 (g' + 1) M) 0)
    (h : combinatoricsGraphDef_476 M j (combinatoricsGraphDef_632 s q) = 0) : combinatoricsGraphDef_506 (g' + 1) M q = 0 := by
  have hconst : ∀ v, combinatoricsGraphDef_96 v q = combinatoricsGraphDef_96 (fun _ => 0) q := fun v => by
    have h0 := witt_subspace_eq_of_weighted_homog_lem_2 hq 0 v
    simp only [zero_mul, pow_zero, one_mul] at h0
    exact h0.symm
  obtain ⟨t, ht⟩ := abs_eq_lem_376 (g := g')
  have hy := congrArg (fun F : combinatoricsGraphDef_64 g' => F.1 ⟨fun o => o.elim 0 t, ht⟩) h
  simp only [witt_subspace_eq_zero_lem_24, witt_subspace_eq_lem_1230] at hy
  rw [hconst] at hy
  refine Subtype.ext (funext fun x => ?_)
  rw [mvpoly_poly_eq_lem_326, hconst]
  exact hy

private def wittSubspaceDef_556 {M : ℕ} (ℓ : ℕ)
    (i : {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M // IsCombinatoricsGraphEqPred32 σ} × CoreArithmeticNs3768 g M) :
    MvpolyPolyStruct350 g M :=
  (∏ t, X (some (i.1.1 t))) * X (some i.2) ^ ℓ

private theorem weighted_homog_card_prop_lem {M : ℕ} (ℓ : ℕ)
    (i : {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M // IsCombinatoricsGraphEqPred32 σ} × CoreArithmeticNs3768 g M) :
    (wittSubspaceDef_556 ℓ i).IsWeightedHomogeneous (combinatoricsGraphDef_74 g M) (Fintype.card (CoreArithmeticNs3768 g 2) + ℓ) := by
  have h1 := IsWeightedHomogeneous.prod Finset.univ (fun t => (X (some (i.1.1 t)) : MvpolyPolyStruct350 g M))
    (fun _ => 1) fun t _ => isWeightedHomogeneous_X ℚ (combinatoricsGraphDef_74 g M) (some (i.1.1 t))
  have h2 := (isWeightedHomogeneous_X ℚ (combinatoricsGraphDef_74 g M) (some i.2)).pow ℓ
  simpa [wittSubspaceDef_556, combinatoricsGraphDef_74] using h1.mul h2

private theorem prod_eq_lem_142 {M : ℕ} (ℓ : ℕ)
    (i : {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M // IsCombinatoricsGraphEqPred32 σ} × CoreArithmeticNs3768 g M)
    (v : CoreArithmeticNs3768 g M → ℂ) :
    combinatoricsGraphDef_96 v (wittSubspaceDef_556 ℓ i) = (∏ t, v (i.1.1 t)) * v i.2 ^ ℓ := by
  simp [wittSubspaceDef_556, combinatoricsGraphDef_96, map_prod]

private theorem witt_subspace_eq_lem_2894 {M : ℕ} (ℓ : ℕ)
    (i : {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M // IsCombinatoricsGraphEqPred32 σ} × CoreArithmeticNs3768 g M) :
    combinatoricsGraphDef_506 g M (wittSubspaceDef_556 ℓ i) = (IsProdIffPred4 M i.1.1).1 * matrixSumMatrixDef_10 M i.2 ^ ℓ := by
  rw [IsProdIffPred4, SubmonoidClass.coe_finsetProd]
  simp [wittSubspaceDef_556, combinatoricsGraphDef_506, map_prod]

private theorem witt_subspace_prop_of_matrix_exp_lem_2 {M : ℕ} [DecidableEq (CombinatoricsGraphStruct14 g M)] {c c' C₀ : ℝ}
    (r : CombinatoricsGraphStruct14 g M → Fin g → MvpolyPolyStruct350 g M) (LinearRecurrenceNs138 : CombinatoricsGraphStruct14 g M → Fin g → ℝ)
    (B : CombinatoricsGraphStruct14 g M → CombinatoricsGraphStruct14 g M → Fin g → ℝ) (hB0 : ∀ s s' j, 0 ≤ B s s' j)
    (hCs : ∀ s j τ, CombinatoricsGraphNs200 c τ →
      ‖combinatoricsGraphDef_96 (matrixDef_668 M τ) (combinatoricsGraphDef_632 s (r s j))‖ ≤ LinearRecurrenceNs138 s j * Real.exp (-c' * (τ j j).im / M ^ 2))
    (hB : ∀ s s' j (v : CoreArithmeticNs3768 g M → ℂ), ‖v‖ ≤ C₀ → ‖combinatoricsGraphDef_96 v (combinatoricsGraphDef_632 s (r s' j))‖ ≤ B s s' j)
    (hC₀ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ → ‖matrixDef_668 M τ‖ ≤ C₀) (s : CombinatoricsGraphStruct14 g M)
    {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : CombinatoricsGraphNs200 c τ) :
    ‖combinatoricsGraphDef_96 (matrixDef_668 M τ) (combinatoricsGraphDef_632 s (∏ s', ∏ j, r s' j))‖ ≤
      (∑ s, (∏ j, max (LinearRecurrenceNs138 s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j) *
        Real.exp (-c' * matrixSumMatrixDef_2 τ / M ^ 2) := by
  classical
  rw [map_prod, map_prod, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  simp only [map_prod, norm_prod]
  have hE : 0 ≤ Real.exp (-c' * matrixSumMatrixDef_2 τ / M ^ 2) := (Real.exp_pos _).le
  have hA : ∀ s, 0 ≤ (∏ j, max (LinearRecurrenceNs138 s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j := fun s =>
    mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _)
      (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => hB0 _ _ _)
  have h1 : ∏ j, ‖combinatoricsGraphDef_96 (matrixDef_668 M τ) (combinatoricsGraphDef_632 s (r s j))‖ ≤
      (∏ j, max (LinearRecurrenceNs138 s j) 0) * Real.exp (-c' * matrixSumMatrixDef_2 τ / M ^ 2) := by
    have matrix_linear_eq_lem_5150 : Real.exp (-c' * matrixSumMatrixDef_2 τ / M ^ 2) = ∏ j, Real.exp (-c' * (τ j j).im / M ^ 2) := by
      rw [← Real.exp_sum, matrixSumMatrixDef_2, Finset.mul_sum, Finset.sum_div]
    rw [matrix_linear_eq_lem_5150, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ =>
      (hCs s j τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h2 : ∏ s' ∈ Finset.univ.erase s, ∏ j, ‖combinatoricsGraphDef_96 (matrixDef_668 M τ) (combinatoricsGraphDef_632 s (r s' j))‖ ≤
      ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
    Finset.prod_le_prod₀ (fun s' _ => Finset.prod_nonneg fun j _ => norm_nonneg _) fun s' _ =>
      Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hB s s' j _ (hC₀ τ hτ)
  have h3 := Finset.single_le_sum (f := fun s => (∏ j, max (LinearRecurrenceNs138 s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j)
    (fun s _ => hA s) (Finset.mem_univ s)
  calc _ ≤ ((∏ j, max (LinearRecurrenceNs138 s j) 0) * Real.exp (-c' * matrixSumMatrixDef_2 τ / M ^ 2)) *
        ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => norm_nonneg _)
          (mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _) hE)
    _ = ((∏ j, max (LinearRecurrenceNs138 s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j) *
        Real.exp (-c' * matrixSumMatrixDef_2 τ / M ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hE

private theorem witt_subspace_prop_of_exp_card_lem {M : ℕ} [DecidablePred (IsCombinatoricsGraphEqPred32 (g := g) (M := M))]
    (hM : 0 < M) (h2 : 2 ∣ M) {c c' K C₁ A : ℝ} (hc : 0 < c) (hC₁ : 0 < C₁) (h_ne_zero_hyp_1368 : 0 ≤ A) (h_step_hyp_26672 : CoreArithmeticNs2814 g M c)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ τ, CombinatoricsGraphNs200 c τ → ∀ s : CoreArithmeticNs3768 g M, ∃ a, IsMatrixLinearEqPred618 a s ∧
      C₁ * Real.exp (-K * matrixSumMatrixDef_2 τ / M ^ 2) ≤ ‖matrixDef_668 M τ a‖)
    (h_le_hyp_1738 : ∀ τ, CombinatoricsGraphNs200 c τ → ∃ a : CoreArithmeticNs3768 g M, 1 / 2 ≤ ‖matrixDef_668 M τ a‖)
    {p : MvpolyPolyStruct350 g M} {D ℓ n₂ : ℕ} (hn₂ : Fintype.card (CoreArithmeticNs3768 g 2) = n₂)
    (hp : p.IsWeightedHomogeneous (combinatoricsGraphDef_74 g M) D)
    (h_step_hyp_19300 : ∀ s τ, CombinatoricsGraphNs200 c τ →
      ‖combinatoricsGraphDef_96 (matrixDef_668 M τ) (combinatoricsGraphDef_632 s p)‖ ≤ A * Real.exp (-c' * matrixSumMatrixDef_2 τ / M ^ 2))
    (h_cont_hyp_248 : (D : ℝ) * n₂ * K ≤ ((n₂ + ℓ : ℕ) : ℝ) * c') (x : absDef_104 g) :
    ‖(combinatoricsGraphDef_506 g M p ^ (n₂ + ℓ)).1 x‖ ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D *
      ‖fun i : {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M // IsCombinatoricsGraphEqPred32 σ} × CoreArithmeticNs3768 g M =>
        (combinatoricsGraphDef_506 g M (wittSubspaceDef_556 ℓ i)).1 x‖ ^ D := by
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := witt_subspace_eq_lem_2002 hM
  have h_dvd_hyp_98 : 8 * M ^ 2 ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have h_norm_hyp_70 : ‖matrixLinearDef_1310 M‖ = 1 := witt_subspace_prop_of_mvpoly_poly_lem_138.norm'_eq_one h_dvd_hyp_98
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  obtain ⟨Γ, hΓ⟩ := h_step_hyp_26672 (matrixDef_182 x.1) x.2
  set τ := matrixDef_182 x.1 with h_step_hyp_22742
  set τ' := Γ.act τ with hτ'
  set h_eq_hyp_7650 := Γ.factor τ with h_step_hyp_59998
  set κ := x.1 none with hκ
  let h_step_hyp_50978 : CombinatoricsGraphStruct14 g M :=
    (Γ.perm, fun a => ⟨Γ.exponent a % (8 * M ^ 2), Nat.mod_lt _ (Nat.pos_of_ne_zero h_dvd_hyp_98)⟩)
  have hθ : matrixDef_668 M τ =
      fun a => h_eq_hyp_7650 * (matrixLinearDef_1310 M ^ (h_step_hyp_50978.2 a : ℕ) * matrixDef_668 M τ' (h_step_hyp_50978.1 a)) := by
    funext a
    rw [Γ.sum_eq_of_matrix_lem_112 τ x.2 a]
    have deriv_coeff_nat_deg_le_lem_6 : matrixLinearDef_1310 M ^ Γ.exponent a = matrixLinearDef_1310 M ^ (Γ.exponent a % (8 * M ^ 2)) := by
      conv_lhs => rw [← Nat.div_add_mod (Γ.exponent a) (8 * M ^ 2), pow_add, pow_mul, witt_subspace_prop_of_mvpoly_poly_lem_138.pow_eq_one,
        one_pow, one_mul]
    show _ = h_eq_hyp_7650 * (matrixLinearDef_1310 M ^ (Γ.exponent a % (8 * M ^ 2)) * matrixDef_668 M τ' (Γ.perm a))
    rw [deriv_coeff_nat_deg_le_lem_6]
    ring
  have hnorm : ∀ a, ‖matrixDef_668 M τ a‖ = ‖h_eq_hyp_7650‖ * ‖matrixDef_668 M τ' (Γ.perm a)‖ := by
    intro a
    simp only [hθ, norm_mul, norm_pow, h_norm_hyp_70, one_pow, one_mul]
    rfl
  set V := combinatoricsGraphDef_96 (matrixDef_668 M τ') (combinatoricsGraphDef_632 h_step_hyp_50978 p) with h_step_hyp_56340
  have hPx : (combinatoricsGraphDef_506 g M p).1 x = κ ^ D * (h_eq_hyp_7650 ^ D * V) := by
    rw [mvpoly_poly_eq_lem_326, ← h_step_hyp_22742, ← hκ, witt_subspace_eq_of_weighted_homog_lem_2 hp, hθ, witt_subspace_eq_of_weighted_homog_lem_2 hp, h_step_hyp_56340,
      witt_subspace_eq_lem_1230]
  have h_eq_hyp_3660 : (combinatoricsGraphDef_506 g M p ^ (n₂ + ℓ)).1 x = (combinatoricsGraphDef_506 g M p).1 x ^ (n₂ + ℓ) :=
    map_pow (MatrixLinearNs2920.value_2 x) _ _
  have hV : ‖V‖ ≤ A * Real.exp (-c' * matrixSumMatrixDef_2 τ' / M ^ 2) := h_step_hyp_19300 h_step_hyp_50978 τ' hΓ
  let lift : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M := fun t =>
    (fun j => ⟨t.1 j, by have := (t.1 j).isLt; omega⟩, fun j => ⟨t.2 j, by have := (t.2 j).isLt; omega⟩)
  choose σ' h_step_hyp_45182 h_step_hyp_13490 using fun t => polynomial_rings_le_of_mvpoly_poly_lem_152 τ' hΓ (lift t)
  have h_step_hyp_29894 : IsCombinatoricsGraphEqPred32 σ' := fun t j =>
    ⟨(h_step_hyp_45182 t j).1.trans (Nat.mod_eq_of_lt (t.1 j).isLt), (h_step_hyp_45182 t j).2.trans (Nat.mod_eq_of_lt (t.2 j).isLt)⟩
  obtain ⟨e, he⟩ := Γ.combinatorics_graph_iff_lem_466 h2
  let σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M := fun t => Γ.perm.symm (σ' (e.symm t))
  have hσ : IsCombinatoricsGraphEqPred32 σ := by
    rw [he σ]
    convert h_step_hyp_29894 using 1
    funext t
    simp [σ]
  obtain ⟨a₀, ha₀⟩ := h_le_hyp_1738 τ' hΓ
  let i₀ : {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M // IsCombinatoricsGraphEqPred32 σ} × CoreArithmeticNs3768 g M :=
    (⟨σ, hσ⟩, Γ.perm.symm a₀)
  have h_ne_zero_hyp_1302 : ‖(combinatoricsGraphDef_506 g M (wittSubspaceDef_556 ℓ i₀)).1 x‖ =
      (‖κ‖ * ‖h_eq_hyp_7650‖) ^ (n₂ + ℓ) * ((∏ t, ‖matrixDef_668 M τ' (σ' t)‖) * ‖matrixDef_668 M τ' a₀‖ ^ ℓ) := by
    rw [mvpoly_poly_eq_lem_326, ← h_step_hyp_22742, ← hκ, witt_subspace_eq_of_weighted_homog_lem_2 (weighted_homog_card_prop_lem ℓ i₀),
      prod_eq_lem_142]
    simp only [norm_mul, norm_pow, norm_prod, hnorm, i₀, σ, Equiv.apply_symm_apply, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, hn₂]
    rw [Equiv.prod_comp e.symm (fun t => ‖matrixDef_668 M τ' (σ' t)‖), pow_add]
    ring
  have mvpoly_poly_tot_deg_le_lem_206 : (C₁ * Real.exp (-K * matrixSumMatrixDef_2 τ' / M ^ 2)) ^ n₂ ≤ ∏ t, ‖matrixDef_668 M τ' (σ' t)‖ := by
    calc (C₁ * Real.exp (-K * matrixSumMatrixDef_2 τ' / M ^ 2)) ^ n₂
        = ∏ _t : CoreArithmeticNs3768 g 2, C₁ * Real.exp (-K * matrixSumMatrixDef_2 τ' / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, hn₂]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hC₁.le (Real.exp_pos _).le) fun t _ => h_step_hyp_13490 t
  have hT : 0 ≤ matrixSumMatrixDef_2 τ' := Finset.sum_nonneg fun j _ => hc.le.trans (hΓ.2.2.1 j)
  have matrix_linear_eq_lem_5150 : Real.exp (-c' * matrixSumMatrixDef_2 τ' / M ^ 2) ^ (n₂ + ℓ) ≤ Real.exp (-K * matrixSumMatrixDef_2 τ' / M ^ 2) ^ (n₂ * D) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hu : 0 ≤ matrixSumMatrixDef_2 τ' / M ^ 2 := div_nonneg hT (pow_nonneg (Nat.cast_nonneg _) _)
    have e1 : ((n₂ + ℓ : ℕ) : ℝ) * (-c' * matrixSumMatrixDef_2 τ' / M ^ 2) =
        -(((n₂ + ℓ : ℕ) : ℝ) * c') * (matrixSumMatrixDef_2 τ' / M ^ 2) := by ring
    have e2 : ((n₂ * D : ℕ) : ℝ) * (-K * matrixSumMatrixDef_2 τ' / M ^ 2) = -(D * n₂ * K) * (matrixSumMatrixDef_2 τ' / M ^ 2) := by
      push_cast
      ring
    rw [e1, e2]
    have h := mul_le_mul_of_nonneg_right h_cont_hyp_248 hu
    linarith
  have hy : 0 ≤ ‖κ‖ * ‖h_eq_hyp_7650‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h_le_hyp_11706 : (0 : ℝ) ≤ (1 / 2) ^ ℓ := pow_nonneg (by norm_num) _
  have h_le_hyp_4390 : (‖κ‖ * ‖h_eq_hyp_7650‖) ^ (n₂ + ℓ) * ((C₁ * Real.exp (-K * matrixSumMatrixDef_2 τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ) ≤
      ‖(combinatoricsGraphDef_506 g M (wittSubspaceDef_556 ℓ i₀)).1 x‖ := by
    rw [h_ne_zero_hyp_1302]
    exact mul_le_mul_of_nonneg_left (mul_le_mul mvpoly_poly_tot_deg_le_lem_206 (pow_le_pow_left₀ (by norm_num) ha₀ ℓ)
      h_le_hyp_11706 (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (pow_nonneg hy _)
  have hC : 0 ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D :=
    div_nonneg (pow_nonneg h_ne_zero_hyp_1368 _) (pow_nonneg (mul_nonneg (pow_nonneg hC₁.le _) h_le_hyp_11706) _)
  have h_step_hyp_61668 : 0 ≤ (‖κ‖ * ‖h_eq_hyp_7650‖) ^ (n₂ + ℓ) * ((C₁ * Real.exp (-K * matrixSumMatrixDef_2 τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ) :=
    mul_nonneg (pow_nonneg hy _) (mul_nonneg (pow_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) _) h_le_hyp_11706)
  calc ‖(combinatoricsGraphDef_506 g M p ^ (n₂ + ℓ)).1 x‖ = ((‖κ‖ * ‖h_eq_hyp_7650‖) ^ D * ‖V‖) ^ (n₂ + ℓ) := by
        rw [h_eq_hyp_3660, hPx, norm_pow, norm_mul, norm_mul, norm_pow, norm_pow, ← mul_assoc, ← mul_pow]
    _ ≤ ((‖κ‖ * ‖h_eq_hyp_7650‖) ^ D * (A * Real.exp (-c' * matrixSumMatrixDef_2 τ' / M ^ 2))) ^ (n₂ + ℓ) :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hy D) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hV (pow_nonneg hy D)) _
    _ = (‖κ‖ * ‖h_eq_hyp_7650‖) ^ (D * (n₂ + ℓ)) * A ^ (n₂ + ℓ) * Real.exp (-c' * matrixSumMatrixDef_2 τ' / M ^ 2) ^ (n₂ + ℓ) := by
        ring
    _ ≤ (‖κ‖ * ‖h_eq_hyp_7650‖) ^ (D * (n₂ + ℓ)) * A ^ (n₂ + ℓ) * Real.exp (-K * matrixSumMatrixDef_2 τ' / M ^ 2) ^ (n₂ * D) :=
        mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 (mul_nonneg (pow_nonneg hy _) (pow_nonneg h_ne_zero_hyp_1368 _))
    _ = A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D * ((‖κ‖ * ‖h_eq_hyp_7650‖) ^ (n₂ + ℓ) *
          ((C₁ * Real.exp (-K * matrixSumMatrixDef_2 τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ)) ^ D := by
        field_simp
        ring
    _ ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D * ‖(combinatoricsGraphDef_506 g M (wittSubspaceDef_556 ℓ i₀)).1 x‖ ^ D :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_step_hyp_61668 h_le_hyp_4390 D) hC
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm (fun i : {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M // IsCombinatoricsGraphEqPred32 σ} ×
          CoreArithmeticNs3768 g M => (combinatoricsGraphDef_506 g M (wittSubspaceDef_556 ℓ i)).1 x) i₀) D) hC

private theorem witt_subspace_mem_of_mvpoly_poly_lem_62 {R ι : Type*} [CommRing R] [Algebra ℚ R] (I : Ideal R) (F : ι → R)
    (hF : ∀ i, F i ∈ I) {P : R} {m T : ℕ} (hT : 0 < T) (Q : ℕ → MvPolynomial ι ℚ)
    (hQ : ∀ j, (Q j).IsHomogeneous (j * T))
    (heq : P ^ m + ∑ j ∈ Finset.range m, aeval F (Q (m - j)) * P ^ j = 0) : P ^ m ∈ I := by
  have h_lt_hyp_1592 : ∀ n, 0 < n → aeval F (Q n) ∈ I := fun n hn => by
    have hmem : Q n ∈ Ideal.span (X '' Set.univ : Set (MvPolynomial ι ℚ)) := by
      rw [mem_ideal_span_X_image]
      intro mm hmm
      by_contra coeff_ne_zero_of_val_lem
      push Not at coeff_ne_zero_of_val_lem
      have h0 : mm = 0 := Finsupp.ext fun i => coeff_ne_zero_of_val_lem i (Set.mem_univ i)
      have h1 := hQ n (mem_support_iff.mp hmm)
      rw [h0, map_zero] at h1
      exact Nat.mul_ne_zero hn.ne' hT.ne' h1.symm
    have h := Ideal.mem_map_of_mem (aeval F) hmem
    rw [Ideal.map_span, Set.image_image, Set.image_univ] at h
    refine Ideal.span_le.2 ?_ (by simpa only [aeval_X] using h)
    rintro _ ⟨i, rfl⟩
    exact hF i
  rw [eq_neg_of_add_eq_zero_left heq]
  exact I.neg_mem (I.sum_mem fun j hj => I.mul_mem_right _ (h_lt_hyp_1592 _ (by simp at hj; omega)))

theorem weighted_homog_ideal_prod_exists_lem {g' M : ℕ} {c : ℝ} (hg : 1 ≤ g')
    (hL : CoreArithmeticNs422 (g' + 1) c M) (hF : ∀ g'' ≤ g' + 1, IsMatrixLinearEqPred200 g'' M) :
    ∀ r : CombinatoricsGraphStruct14 (g' + 1) M → Fin (g' + 1) → MvpolyPolyStruct350 (g' + 1) M,
      (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (combinatoricsGraphDef_74 (g' + 1) M) d) →
      (∀ s j, combinatoricsGraphDef_476 M j (combinatoricsGraphDef_632 s (r s j)) = 0) →
      (⟨combinatoricsGraphDef_506 (g' + 1) M (∏ s, ∏ j, r s j), mvpoly_poly_abs_mem_lem_4 M _⟩ : IsAbsMemPred30 (g' + 1) M) ∈
        (Ideal.span (Set.range fun σ : {σ : CoreArithmeticNs3768 (g' + 1) 2 → CoreArithmeticNs3768 (g' + 1) M //
          IsCombinatoricsGraphEqPred32 σ} => IsProdIffPred4 M σ.1)).radical := by
  classical
  have hc := hL.core_arithmetic_lt_lem_192
  have hM := hL.nat_deg_exists_lem_2
  have h4 := hL.core_arithmetic_le_lem_490
  have hA := hL.core_arithmetic_eq_lem_1726
  obtain ⟨-, -, -, hBI, -⟩ := hF (g' + 1) le_rfl
  obtain ⟨c', hc', h_step_hyp_47216⟩ := exp_norm_le_of_weighted_homog_lem g' hc
  obtain ⟨K, hK, h_eq_hyp_6426⟩ := exp_norm_exists_of_matrix_lem_2 (g' + 1) hc
  obtain ⟨C₀, hC₀⟩ := matrix_norm_le_lem_6 (g' + 1) hc
  intro r hhom IsPolyCoeffNatDegLePred6
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have h_dvd_hyp_98 : 8 * M ^ 2 ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  obtain ⟨C₁, hC₁, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := h_eq_hyp_6426 M hM hL.core_arithmetic_le_lem_1698 h2
  have h_le_hyp_1738 := norm_le_of_matrix_lem_20 (Nat.le_of_dvd hM h2) hA
  choose d hd using hhom
  have hp : (∏ s, ∏ j, r s j).IsWeightedHomogeneous (combinatoricsGraphDef_74 (g' + 1) M) (∑ s, ∑ j, d s j) :=
    IsWeightedHomogeneous.prod _ _ _ fun s _ => IsWeightedHomogeneous.prod _ _ _ fun j _ => hd s j
  set Pm : IsAbsMemPred30 (g' + 1) M := ⟨combinatoricsGraphDef_506 (g' + 1) M (∏ s, ∏ j, r s j), mvpoly_poly_abs_mem_lem_4 M _⟩
    with h_step_hyp_1450
  rcases Nat.eq_zero_or_pos (∑ s, ∑ j, d s j) with hD0 | h_lt_hyp_780
  ·
    obtain ⟨s₀⟩ : Nonempty (CombinatoricsGraphStruct14 (g' + 1) M) := ⟨(1, fun _ => ⟨0, Nat.pos_of_ne_zero h_dvd_hyp_98⟩)⟩
    have core_arithmetic_exists_lem_828 : d s₀ 0 = 0 :=
      Finset.sum_eq_zero_iff.1 ((Finset.sum_eq_zero_iff.1 hD0) s₀ (Finset.mem_univ _)) 0 (Finset.mem_univ _)
    have hr0 := hd s₀ 0
    rw [core_arithmetic_exists_lem_828] at hr0
    have h0 : combinatoricsGraphDef_506 (g' + 1) M (r s₀ 0) = 0 := witt_subspace_eq_zero_of_weighted_homog_lem s₀ 0 hr0 (IsPolyCoeffNatDegLePred6 s₀ 0)
    have hP0 : Pm = 0 := by
      refine Subtype.ext ?_
      show combinatoricsGraphDef_506 (g' + 1) M (∏ s, ∏ j, r s j) = 0
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) h0
    rw [hP0]
    exact Ideal.zero_mem _
  generalize hD : ∑ s, ∑ j, d s j = D at hp h_lt_hyp_780
  generalize hn₂ : Fintype.card (CoreArithmeticNs3768 (g' + 1) 2) = n₂
  have h_lt_hyp_1240 : 0 < n₂ := hn₂ ▸ Fintype.card_pos
  choose LinearRecurrenceNs138 hCs using fun (s : CombinatoricsGraphStruct14 (g' + 1) M) (j : Fin (g' + 1)) =>
    h_step_hyp_47216 M hM j _ (d s j) (weighted_homog_prop_lem_16 s (hd s j)) (IsPolyCoeffNatDegLePred6 s j)
  choose B hB0 hB using fun (s s' : CombinatoricsGraphStruct14 (g' + 1) M) (j : Fin (g' + 1)) =>
    norm_le_lem_150 (combinatoricsGraphDef_632 s (r s' j)) C₀
  have h_ne_zero_hyp_1368 : 0 ≤ ∑ s, (∏ j, max (LinearRecurrenceNs138 s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _)
      (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => hB0 _ _ _)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, (D : ℝ) * n₂ * K ≤ ((n₂ + ℓ : ℕ) : ℝ) * c' := by
    refine ⟨⌈(D : ℝ) * n₂ * K / c'⌉₊, ?_⟩
    have h := Nat.le_ceil ((D : ℝ) * n₂ * K / c')
    rw [div_le_iff₀ hc'] at h
    have : (0 : ℝ) ≤ n₂ * c' := mul_nonneg (Nat.cast_nonneg _) hc'.le
    push_cast
    nlinarith
  have hbound := witt_subspace_prop_of_exp_card_lem hM h2 hc hC₁ h_ne_zero_hyp_1368 (hL.core_arithmetic_prop_lem_2412 le_rfl) polynomial_rings_le_of_mvpoly_poly_lem_152 h_le_hyp_1738 hn₂ hp
    (fun s τ hτ => witt_subspace_prop_of_matrix_exp_lem_2 r LinearRecurrenceNs138 B hB0 hCs hB (hC₀ M) s hτ) hℓ
  have sumDef_264 : ∀ i : {σ : CoreArithmeticNs3768 (g' + 1) 2 → CoreArithmeticNs3768 (g' + 1) M // IsCombinatoricsGraphEqPred32 σ} ×
      CoreArithmeticNs3768 (g' + 1) M, WittSubspaceNs1122 (n₂ + ℓ) (combinatoricsGraphDef_506 (g' + 1) M (wittSubspaceDef_556 ℓ i)) := by
    intro i
    rw [← hn₂]
    exact witt_subspace_prop_of_weighted_homog_lem_2 (weighted_homog_card_prop_lem ℓ i)
  obtain ⟨m, Q, hQ, heq⟩ := hBI _ (n₂ + ℓ) D (fun i => combinatoricsGraphDef_506 (g' + 1) M (wittSubspaceDef_556 ℓ i))
    (combinatoricsGraphDef_506 (g' + 1) M (∏ s, ∏ j, r s j) ^ (n₂ + ℓ)) (fun i => ⟨mvpoly_poly_abs_mem_lem_4 M _, sumDef_264 i⟩)
    (by omega) (pow_mem (mvpoly_poly_abs_mem_lem_4 M _) _) ((witt_subspace_prop_of_weighted_homog_lem_2 hp).pow' _)
    ⟨_, hbound⟩
  let F' : {σ : CoreArithmeticNs3768 (g' + 1) 2 → CoreArithmeticNs3768 (g' + 1) M // IsCombinatoricsGraphEqPred32 σ} ×
      CoreArithmeticNs3768 (g' + 1) M → IsAbsMemPred30 (g' + 1) M :=
    fun i => ⟨combinatoricsGraphDef_506 (g' + 1) M (wittSubspaceDef_556 ℓ i), mvpoly_poly_abs_mem_lem_4 M _⟩
  have hF' : ∀ i, F' i = IsProdIffPred4 M i.1.1 *
      ⟨matrixSumMatrixDef_10 M i.2, matrix_linear_mem_lem_1004 M i.2⟩ ^ ℓ := fun i =>
    Subtype.ext (by push_cast; exact witt_subspace_eq_lem_2894 ℓ i)
  have hcoe : ∀ q : MvPolynomial ({σ : CoreArithmeticNs3768 (g' + 1) 2 → CoreArithmeticNs3768 (g' + 1) M //
      IsCombinatoricsGraphEqPred32 σ} × CoreArithmeticNs3768 (g' + 1) M) ℚ,
      ((aeval F' q : IsAbsMemPred30 (g' + 1) M) : combinatoricsGraphDef_64 (g' + 1)) =
        aeval (fun i => combinatoricsGraphDef_506 (g' + 1) M (wittSubspaceDef_556 ℓ i)) q := fun q => by
    change (IsAbsMemPred30 (g' + 1) M).val (aeval F' q) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have heq' : (Pm ^ (n₂ + ℓ)) ^ m + ∑ j ∈ Finset.range m, aeval F' (Q (m - j)) * (Pm ^ (n₂ + ℓ)) ^ j = 0 := by
    apply Subtype.val_injective
    push_cast [hcoe]
    exact heq
  refine ⟨(n₂ + ℓ) * m, ?_⟩
  rw [pow_mul]
  refine witt_subspace_mem_of_mvpoly_poly_lem_62 _ F' (fun i => ?_) h_lt_hyp_780 Q hQ heq'
  rw [hF' i]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i.1, rfl⟩)

theorem weighted_homog_ideal_prod_exists_lem_2 (hr : IsMatrixLinearExistsPred10) (hf : IsMatrixLinearExistsPred362) (g' : ℕ) (hg : 1 ≤ g') :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M →
      ∀ r : CombinatoricsGraphStruct14 (g' + 1) M → Fin (g' + 1) → MvpolyPolyStruct350 (g' + 1) M,
        (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (combinatoricsGraphDef_74 (g' + 1) M) d) →
        (∀ s j, combinatoricsGraphDef_476 M j (combinatoricsGraphDef_632 s (r s j)) = 0) →
        (⟨combinatoricsGraphDef_506 (g' + 1) M (∏ s, ∏ j, r s j), mvpoly_poly_abs_mem_lem_4 M _⟩ : IsAbsMemPred30 (g' + 1) M) ∈
          (Ideal.span (Set.range fun σ : {σ : CoreArithmeticNs3768 (g' + 1) 2 → CoreArithmeticNs3768 (g' + 1) M //
            IsCombinatoricsGraphEqPred32 σ} => IsProdIffPred4 M σ.1)).radical := by
  classical
  obtain ⟨c, M₀, hL⟩ := core_arithmetic_le_lem_1884 hr (g' + 1)
  choose Mf hMf using hf
  refine ⟨M₀ + ∑ i ∈ Finset.range (g' + 2), Mf i, fun M hM h_step_hyp_8892 h4 => ?_⟩
  refine weighted_homog_ideal_prod_exists_lem hg (hL M (by omega) hM h4) fun g'' h_step_hyp_62804 => ?_
  have h := Finset.single_le_sum (f := Mf) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega : g'' < g' + 2))
  exact hMf g'' M hM (by omega) h4

end Arithmetic2.AbelianHeights
