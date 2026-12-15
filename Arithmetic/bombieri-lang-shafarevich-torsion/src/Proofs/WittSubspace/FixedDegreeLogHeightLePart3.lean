import Proofs.CoreArithmetic.FixedDegreeWittSubspaceNs698

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open Arithmetic2.One (lead MatrixStruct32)
open AbcStatement (ht)

namespace WittSubspaceNs698
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem log_height_le_lem_88 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem mvpoly_poly_le_lem_62 {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ height_2 c := by
  unfold height_2
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => log_height_le_lem_88 (c j)]

omit [NumberField F] in
theorem log_le_lem_1510 (K : Type) [Field K] [NumberField K] : 0 ≤ discrFinrankLogDef_4 K := by
  unfold discrFinrankLogDef_4
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

omit [NumberField F] in
theorem finrank_le_lem_40 (K : Type) [Field K] [NumberField K] : 0 ≤ finrankLogDef_14 K := by
  unfold finrankLogDef_14
  linarith [Real.log_natCast_nonneg (Module.finrank ℚ K), log_le_lem_1510 K]

theorem witt_subspace_le_lem_176 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) {g : ℕ} (hg : 0 < g) : 0 < artinGaloisDef_40 0 2 g :=
  hg.trans_le (((witt_subspace_eq_of_mvpoly_poly_lem_350 0).2.2 (coreArithmeticDef_1626 0) (witt_subspace_eq_of_mvpoly_poly_lem_350 0).1).1 0 (9 ^ 2) g g (Nat.zero_le _) le_rfl)

theorem tendsto_log_prime_eventually_lem (d : WittSubspaceFactorsNs F s r) : 1 ≤ d.tensorLiouvilleDef_6 :=
  Nat.ceil_pos.2 (Real.exp_pos _)

theorem witt_subspace_lt_lem_42 (d : WittSubspaceFactorsNs F s r) (matrix_eq_zero_lem_168 : 0 < d.J) (hK : 0 < d.K) (hT : 0 < d.T) :
    0 < d.logDef_26 := by
  unfold WittSubspaceFactorsNs.logDef_26 WittSubspaceFactorsNs.tensorLiouvilleDef_6
  apply Real.log_pos
  have h1 : (1 : ℝ) < Real.exp (d.J / (10 * d.K * d.T)) := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by positivity)
  have h2 : 1 < ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1)
  exact_mod_cast h2

theorem witt_subspace_le_of_log_exp_lem {x A t : ℝ} {m N : ℕ} (hx : x ≤ Real.exp A) (ht : 0 < t)
    (hN : A + m * Real.log 2 ≤ N * Real.log t) : x * t⁻¹ ^ N ≤ ((2 : ℝ) ^ m)⁻¹ := by
  have h1 : t⁻¹ ^ N = Real.exp (-(N * Real.log t)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos ht N), inv_pow]
  have h2 : ((2 : ℝ) ^ m)⁻¹ = Real.exp (-(m * Real.log 2)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [h1, h2]
  calc x * Real.exp (-(N * Real.log t)) ≤ Real.exp A * Real.exp (-(N * Real.log t)) :=
        mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = Real.exp (A - N * Real.log t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(m * Real.log 2)) := Real.exp_le_exp.2 (by linarith)

theorem inf_place_exp_ne_lem {a ℓ : ℝ} (hℓ : 0 < ℓ) : a ≤ (⌈a / ℓ⌉₊ : ℕ) * ℓ :=
  (div_le_iff₀ hℓ).1 (Nat.le_ceil _)

theorem witt_subspace_le_of_inf_place_exp_lem_16 {φ : Type} (d : WittSubspaceFactorsNs F s r) (ch : WittSubspaceStruct172 s r φ)
    (w : InfinitePlace F) (hℓ : 0 < d.logDef_26) (hν : ∀ l a, w (d.ν l a) ≤ Real.exp (d.L a))
    {κ : WittSubspaceNs8 (Fin s ⊕ Fin r)} (schemes_curves_mem_lem_272 : κ.kind ≠ 1) (h_eq_hyp_6764 : κ.real = true) (combinatoricsGraphDef_306 : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    w (d.matrixDef_386 ch κ combinatoricsGraphDef_306 l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ := by
  rw [WittSubspaceFactorsNs.matrixDef_386, finPlaceMatrixDef_2]
  simp only [schemes_curves_mem_lem_272, WittSubspaceFactorsNs.computableDef_40, h_eq_hyp_6764, ↓reduceIte, Matrix.one_mul, Matrix.mul_diagonal]
  rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast]
  have mvpoly_poly_supp_mem_lem_114 : (0 : ℝ) < d.tensorLiouvilleDef_6 := by exact_mod_cast tendsto_log_prime_eventually_lem d
  by_cases hk : (k : ℕ) < combinatoricsGraphDef_306 ∧ (k : ℕ) < s
  · refine witt_subspace_le_of_log_exp_lem (A := max (d.L ⟨k, hk.2⟩) 0) ?_ mvpoly_poly_supp_mem_lem_114 ?_
    · simp only [WittSubspaceFactorsNs.matrixDef_10, hk, and_self, ↓reduceDIte]
      exact (hν l _).trans (Real.exp_le_exp.2 (le_max_left _ _))
    · simp only [WittSubspaceFactorsNs.size, hk, and_self, ↓reduceDIte]
      exact inf_place_exp_ne_lem hℓ
  · refine witt_subspace_le_of_log_exp_lem (A := 0) ?_ mvpoly_poly_supp_mem_lem_114 ?_
    · simp only [WittSubspaceFactorsNs.matrixDef_10, hk, ↓reduceDIte, Real.exp_zero]
      split_ifs <;> simp
    · simp only [WittSubspaceFactorsNs.size, hk, ↓reduceDIte, zero_add]
      exact inf_place_exp_ne_lem hℓ

omit [NumberField F] in
theorem witt_subspace_le_of_matrix_lem_10 (h_step_hyp_53358 : MatrixStruct32) (h_step_hyp_40528 : ArtinGaloisNs58) {w : AbsoluteValue F ℝ}
    {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹) :
    (∀ l i, w ((MatrixCardStruct M (matrixDef_434 w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((MatrixCardStruct M (matrixDef_434 w M)).2 i k) ≤ 1 := by
  have hc : ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  unfold MatrixCardStruct
  split_ifs with h
  · set τ := matrixDef_434 w M
    obtain ⟨Y, B, h_step_hyp_56102⟩ := h_step_hyp_40528 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => PolynomialRingsNs46 M τ p.1 p.2) ⟨(Y, B), h_step_hyp_56102⟩
    have hτ : ∀ i l, w (One.mvpolyPolyMvpolyDef M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := h_step_hyp_53358 F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.mvpolyPolyMvpolyDef M τ i l) ≤ w (lead M τ i.succ))
        ⟨τ', h', fun i => (hp i).1⟩).2
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ _ (Or.inl le_rfl)
    refine ⟨hY, fun i k => (hB k _ (fun l => hM l k) i).trans ?_⟩
    rw [mul_inv_cancel₀ (by positivity)]
  · refine ⟨fun l i => (hM l i).trans hc, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end WittSubspaceNs698
open WittSubspaceNs698

theorem witt_subspace_eq_lem_652 : WittSubspaceNs698 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_53358 h_step_hyp_40528 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, hs, -, hsK, h_step_hyp_27566, -, hKW, -, -, h_nat_deg_le_hyp_114, -, -, matrix_eq_zero_lem_168, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, hinf, -, -⟩ := hK
  obtain ⟨h_eq_hyp_4560, h_eq_hyp_6764, h_step_hyp_50916, huw, matrix_linear_eq_lem_5150⟩ := hinf w
  have h_ne_zero_hyp_810 := (hu true).1
  obtain ⟨h_step_hyp_22504, horder⟩ := hC.2.1 (d.inf_place_fld_8 w) h_eq_hyp_4560
    fun j => matrixDef_434 w.1 (d.matrixDef_386 ch (d.inf_place_fld_8 w) j)
  replace h_step_hyp_22504 : ch.shape (d.finPlaceInfPlaceDef ch w) = d.inf_place_fld_8 w := h_step_hyp_22504
  replace horder : ch.order (d.finPlaceInfPlaceDef ch w) =
      fun j : Fin (s + 1) => matrixDef_434 w.1 (d.matrixDef_386 ch (d.inf_place_fld_8 w) j) := horder
  have hg : 0 < g := lt_of_lt_of_le (pow_pos (Nat.succ_pos _) _) (hKW.trans h_nat_deg_le_hyp_114)
  have h_step_hyp_24042 : (1 : ℝ) ≤ artinGaloisDef_40 0 2 g := by exact_mod_cast witt_subspace_le_lem_176 witt_subspace_eq_of_mvpoly_poly_lem_350 hg
  have h_lt_hyp_600 : 0 < d.J := by
    have h1 := mvpoly_poly_le_lem_62 c
    have h2 := finrank_le_lem_40 F
    nlinarith
  have hℓ := witt_subspace_lt_lem_42 d h_lt_hyp_600 (by omega) (by omega)
  have schemes_curves_mem_lem_272 : (d.inf_place_fld_8 w).kind ≠ 1 := by rw [h_step_hyp_50916]; decide
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.matrixDef_744 ch (d.finPlaceInfPlaceDef ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.matrixDef_744 ch (d.finPlaceInfPlaceDef ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [WittSubspaceFactorsNs.matrixDef_744, h_step_hyp_22504, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact witt_subspace_le_of_matrix_lem_10 h_step_hyp_53358 h_step_hyp_40528
      (witt_subspace_le_of_inf_place_exp_lem_16 d ch w hℓ (fun l a => (hMin.2.2.1 l a).2 w) schemes_curves_mem_lem_272 h_eq_hyp_6764 j₀)
  have h_step_hyp_20038 := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, h_step_hyp_22504, h_eq_hyp_6764] using huw
  · simpa [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, h_step_hyp_22504, h_eq_hyp_6764] using (matrix_linear_eq_lem_5150 l).1
  · simp only [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, h_step_hyp_22504, h_eq_hyp_6764, h_step_hyp_50916, Sum.elim_inl,
      Sum.elim_inr, Option.getD, ↓reduceIte]
    convert (matrix_linear_eq_lem_5150 l).2 using 2
    simp only [pow_one, zpow_add₀ h_ne_zero_hyp_810, zpow_one, zpow_neg, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · simp only [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, h_step_hyp_22504, h_eq_hyp_6764, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_step_hyp_20038.1 _ _ | simp
  · simp only [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, h_step_hyp_22504, h_eq_hyp_6764, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_step_hyp_20038.1 _ _ | simp
  · simp only [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, WittSubspaceFactorsNs.computableDef_40, h_step_hyp_22504, h_eq_hyp_6764,
      Sum.elim_inr, Option.elim, ↓reduceIte]
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast tendsto_log_prime_eventually_lem d)
  · simpa [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef] using h_step_hyp_20038.2 q.1 q.2

end Arithmetic2.FixedDegree
