import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrixPart2
import Proofs.WittSubspace.FixedDegreeMonoLe116Part2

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

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Arithmetic2.RelativeForm Arithmetic2.RelativeForm.WittSubspaceNs546 WittSubspaceNs910
open Arithmetic2.One (lead MatrixStruct32)

namespace WittSubspaceNs314
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem witt_subspace_le_of_fin_place_lem_130 {w : FinitePlace F} {κ : WittSubspaceNs8 (Fin s ⊕ Fin r)} {u : F} (hu : u ≠ 0)
    (huw : w u ≤ 1) (h_step_hyp_4362 : κ.kind = 1 → κ.e κ.i₀ ≠ 0) (hwe : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (i l : Fin s ⊕ Fin r) : w (finPlaceMatrixDef_2 κ u i l) ≤ 1 := by
  by_cases hk : κ.kind = 1
  · have hM := matrix_eq_lem_216 (Int.cast_ne_zero.2 (h_step_hyp_4362 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [finPlaceMatrixDef_2, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, matrixDef_252,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · rw [map_div₀, hwe hk, div_one]
      exact huw
    · rw [show -(κ.e i : F) = ((-κ.e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe hk, div_one]
      exact fin_place_ne_zero_lem_6 w _
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · simp only [finPlaceMatrixDef_2, hk, ↓reduceIte, Matrix.one_apply]
    split_ifs <;> simp

omit [NumberField F] in
theorem witt_subspace_le_of_matrix_lem_10 (h_step_hyp_53358 : MatrixStruct32) (h_step_hyp_40528 : ArtinGaloisNs58) {w : AbsoluteValue F ℝ}
    (hna : IsNonarchimedean w) {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ 1) :
    (∀ l i, w ((MatrixCardStruct M (matrixDef_434 w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((MatrixCardStruct M (matrixDef_434 w M)).2 i k) ≤ 1 := by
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
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ 1 (Or.inr ⟨le_rfl, hna⟩)
    exact ⟨hY, fun i k => by simpa using hB k 1 (fun l => hM l k) i⟩
  · refine ⟨hM, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end WittSubspaceNs314
open WittSubspaceNs314

theorem witt_subspace_eq_lem_896 : WittSubspaceNs314 := by
  intro h_step_hyp_53358 h_step_hyp_40528 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, -, hfin, -⟩ := hK
  obtain ⟨h_eq_hyp_4560, h_eq_hyp_6764, -, huw, matrix_linear_eq_lem_5150, matrix_linear_le_lem_796⟩ := hfin w
  have h_ne_zero_hyp_810 := (hu false).1
  obtain ⟨h_step_hyp_22504, horder⟩ := hC.2.1 (d.κ₁ w) h_eq_hyp_4560
    fun j => matrixDef_434 w.1 (d.matrixDef_386 ch (d.κ₁ w) j)
  replace h_step_hyp_22504 : ch.shape (d.finPlaceDef_4 ch w) = d.κ₁ w := h_step_hyp_22504
  replace horder : ch.order (d.finPlaceDef_4 ch w) =
      fun j : Fin (s + 1) => matrixDef_434 w.1 (d.matrixDef_386 ch (d.κ₁ w) j) := horder
  have hΦ : ∀ a b, w (finPlaceMatrixDef_2 (d.κ₁ w) (d.u false) a b) ≤ 1 :=
    witt_subspace_le_of_fin_place_lem_130 h_ne_zero_hyp_810 huw h_eq_hyp_4560.2.2 fun h => (matrix_linear_le_lem_796 h).2
  have hM : ∀ (combinatoricsGraphDef_306 : ℕ) l IsCoreArithmeticLePred110, w (d.matrixDef_386 ch (d.κ₁ w) combinatoricsGraphDef_306 l IsCoreArithmeticLePred110) ≤ 1 := by
    intro combinatoricsGraphDef_306 l IsCoreArithmeticLePred110
    simp only [WittSubspaceFactorsNs.matrixDef_386, h_eq_hyp_6764, WittSubspaceFactorsNs.computableDef_40, Bool.false_eq_true, ↓reduceIte,
      one_pow, Matrix.diagonal_one, Matrix.mul_one]
    by_cases hk : (IsCoreArithmeticLePred110 : ℕ) < combinatoricsGraphDef_306 ∧ (IsCoreArithmeticLePred110 : ℕ) < s
    · simpa [Matrix.mul_apply, WittSubspaceFactorsNs.matrixDef_10, hk] using (hMin.2.2.1 l ⟨IsCoreArithmeticLePred110, hk.2⟩).1 w
    · simpa [Matrix.mul_apply, WittSubspaceFactorsNs.matrixDef_10, hk] using hΦ l (ch.π combinatoricsGraphDef_306 IsCoreArithmeticLePred110)
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [WittSubspaceFactorsNs.matrixDef_744, h_step_hyp_22504, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact witt_subspace_le_of_matrix_lem_10 h_step_hyp_53358 h_step_hyp_40528 (fun x y => w.add_le x y) (hM j₀)
  have h_step_hyp_20038 := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, h_step_hyp_22504, h_eq_hyp_6764] using huw
  · simpa [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, h_step_hyp_22504, h_eq_hyp_6764] using (matrix_linear_eq_lem_5150 l).1
  · simp only [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, h_step_hyp_22504, h_eq_hyp_6764, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    convert (matrix_linear_eq_lem_5150 l).2 using 2
    by_cases core_arithmetic_eq_lem_1694 : (d.κ₁ w).kind = 2 <;>
      simp only [core_arithmetic_eq_lem_1694, ↓reduceIte, pow_one, pow_zero, add_zero, zpow_add₀ h_ne_zero_hyp_810, zpow_one, zpow_neg,
        div_eq_mul_inv, mul_inv, inv_inv] <;> ring
  · simp only [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, h_step_hyp_22504, h_eq_hyp_6764, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_step_hyp_20038.1 _ _ | simp
  · simp only [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, h_step_hyp_22504, h_eq_hyp_6764, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_step_hyp_20038.1 _ _ | simp
  · simp [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, WittSubspaceFactorsNs.computableDef_40, h_step_hyp_22504, h_eq_hyp_6764]
  · simpa [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef] using h_step_hyp_20038.2 q.1 q.2

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.V Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open AbcStatement (ht)

namespace WittSubspaceNs604
variable {F : Type} [Field F]

theorem witt_subspace_ne_zero_of_matrix_lem (hD : ArtinGaloisNs58) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) (i : Fin n) : (MatrixCardStruct M τ).2 i i ≠ 0 := by
  unfold MatrixCardStruct
  split_ifs with h
  · obtain ⟨Y, B, h_step_hyp_56102⟩ := hD F ι n M τ h
    have hF : PolynomialRingsNs46 M τ _ _ := Classical.epsilon_spec
      (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F => PolynomialRingsNs46 M τ p.1 p.2)
      ⟨(Y, B), h_step_hyp_56102⟩
    intro h0
    have h1 := hF.2.2.1 i
    rw [h0, zero_mul] at h1
    exact h i.succ h1.symm
  · simp

theorem log_eq_lem_140 (w : AbsoluteValue F ℝ) {X P u v : F} (hX : X ≠ 0) (hP : P ≠ 0) (hu : u ≠ 0)
    (core_arithmetic_eq_lem_15176 : v ≠ 0) (D N p q : ℕ) :
    Real.log (w (X ^ D * P ^ N / (u ^ p * v ^ q))) =
      D * Real.log (w X) + N * Real.log (w P) - (p * Real.log (w u) + q * Real.log (w v)) := by
  have hX' := (w.pos hX).ne'
  have hP' := (w.pos hP).ne'
  have hu' := (w.pos hu).ne'
  have hv' := (w.pos core_arithmetic_eq_lem_15176).ne'
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Real.log_div (mul_ne_zero (pow_ne_zero _ hX') (pow_ne_zero _ hP'))
      (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')),
    Real.log_mul (pow_ne_zero _ hX') (pow_ne_zero _ hP'),
    Real.log_mul (pow_ne_zero _ hu') (pow_ne_zero _ hv'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

theorem sum_mem_lem_1938 {ι : Type} (s : Finset ι) (f a b c m : ι → ℝ) (D N p : ℝ)
    (h : ∀ i ∈ s, f i = D * a i + N * b i - c i + p * m i) :
    ∑ i ∈ s, f i = D * ∑ i ∈ s, a i + N * ∑ i ∈ s, b i - ∑ i ∈ s, c i + p * ∑ i ∈ s, m i := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

theorem log_eq_zero_of_fin_place_lem [NumberField F] {y : F} {T : Finset (FinitePlace F)}
    (h : Function.mulSupport (fun w : FinitePlace F => w y) ⊆ T) {w : FinitePlace F}
    (hw : w ∉ T) : Real.log (w y) = 0 := by
  have h1 : w y = 1 := by
    by_contra h'
    exact hw (h h')
  rw [h1, Real.log_one]

theorem witt_subspace_ne_zero_lem_26 {a b c e : ℝ} (he : 0 < e) (h : a + e * b ≤ c) : a / e + b ≤ c / e := by
  rw [div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he]
  linarith [mul_comm b e]

theorem witt_subspace_eq_lem_1358 {e N G D R X Y : ℝ} (he : e ≠ 0) :
    e * (N * (G / e) - D * (R / e) - X - Y) = N * G - D * R - e * X - e * Y := by
  field_simp

end WittSubspaceNs604

open WittSubspaceNs604 in
theorem witt_subspace_eq_lem_616 : WittSubspaceNs604 := by
  intro _ hD hG hM hE F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_le_hyp_8720, -, h_eq_hyp_7622, -, -, hK, -, -, -⟩ := id hP
  obtain ⟨hu, hinf, hfin, h_step_hyp_59630⟩ := id hK
  classical
  have hx : ∀ l, d.x l ≠ 0 := h_le_hyp_8720.ne_zero
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hX : (∏ l, d.x l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hx l
  have hb : ∀ f i, (d.matrixDef_744 ch f j).2 i i ≠ 0 := fun f i =>
    witt_subspace_ne_zero_of_matrix_lem hD _ _ i
  have h_le_hyp_8214 : ∀ f, (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixDef_744 ch f j).2 i i) ≠ 0 :=
    fun f => Finset.prod_ne_zero_iff.2 fun i _ => hb f i
  have nat_deg_eq_of_mvpoly_poly_lem_12 : (0 : ℕ) < d.tensorLiouvilleDef_6 := Nat.ceil_pos.2 (Real.exp_pos _)
  have core_arithmetic_eq_lem_15176 : ∀ a, d.computableDef_40 a ≠ 0 := by
    intro a
    cases a
    · simp [WittSubspaceFactorsNs.computableDef_40]
    · simp [WittSubspaceFactorsNs.computableDef_40, nat_deg_eq_of_mvpoly_poly_lem_12.ne']
  have diff_on_diff_exists_lem_8 : ∀ (w : AbsoluteValue F ℝ) (f : φ), Real.log (w ((d.mvpolyPolyCoeffDef ch e).β (some j) f)) =
      d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.defect j - 1 : ℕ) : ℝ) *
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.matrixDef_744 ch f j).2 i i)) -
        ((ch.shape f).artin_galois_exists_lem_16 d.D d.W * Real.log (w (d.u (ch.shape f).real)) +
          d.power_2 j * Real.log (w (d.computableDef_40 (ch.shape f).real))) := by
    intro w f
    have h1 := log_eq_lem_140 w hX (h_le_hyp_8214 f) (hu (ch.shape f).real).1 (core_arithmetic_eq_lem_15176 (ch.shape f).real) d.D
      (d.T - 2 * d.defect j - 1) ((ch.shape f).artin_galois_exists_lem_16 d.D d.W) (d.power_2 j)
    have h2 : Real.log (w (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixDef_744 ch f j).2 i i)) =
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.matrixDef_744 ch f j).2 i i)) := by
      rw [map_prod, Real.log_prod (fun i _ => (w.pos (hb f i)).ne')]
    rw [h2] at h1
    exact h1
  have h_step_hyp_6086 : ∀ v, ch.shape (d.finPlaceInfPlaceDef ch v) = d.inf_place_fld_8 v := fun v =>
    (hC.2.1 (d.inf_place_fld_8 v) (hinf v).1 _).1
  have h_step_hyp_8466 : ∀ w, ch.shape (d.finPlaceDef_4 ch w) = d.κ₁ w := fun w =>
    (hC.2.1 (d.κ₁ w) (hfin w).1 _).1
  have h_step_hyp_59410 : ∀ v : InfinitePlace F,
      Real.log (v ((d.mvpolyPolyCoeffDef ch e).β (some j) (d.finPlaceInfPlaceDef ch v))) =
        d.D * Real.log (v (∏ l, d.x l)) + ((d.T - 2 * d.defect j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (v ((d.matrixDef_744 ch (d.finPlaceInfPlaceDef ch v) j).2 i i)) -
          ((d.inf_place_fld_8 v).artin_galois_exists_lem_16 d.D d.W * Real.log (v (d.u true)) + d.power_2 j * -d.logDef_26) := by
    intro v
    have h1 := diff_on_diff_exists_lem_8 v.1 (d.finPlaceInfPlaceDef ch v)
    have h2 : v.1 (d.computableDef_40 true) = ((d.tensorLiouvilleDef_6 : ℕ) : ℝ)⁻¹ := by
      simp only [WittSubspaceFactorsNs.computableDef_40, ite_true, map_inv₀]
      exact congrArg _ (InfinitePlace.map_natCast v d.tensorLiouvilleDef_6)
    rw [h_step_hyp_6086 v, (hinf v).2.1, h2, Real.log_inv] at h1
    exact h1
  have h_step_hyp_42226 : ∀ w : FinitePlace F,
      Real.log (w ((d.mvpolyPolyCoeffDef ch e).β (some j) (d.finPlaceDef_4 ch w))) =
        d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.defect j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j).2 i i)) -
          (d.κ₁ w).artin_galois_exists_lem_16 d.D d.W * Real.log (w (d.u false)) := by
    intro w
    have h1 := diff_on_diff_exists_lem_8 w.1 (d.finPlaceDef_4 ch w)
    have h2 : w.1 (d.computableDef_40 false) = 1 := by simp [WittSubspaceFactorsNs.computableDef_40]
    rw [h_step_hyp_8466 w, (hfin w).2.1, h2, Real.log_one, mul_zero, add_zero] at h1
    exact h1
  have h_fin_place_prod_eq_hyp_2 : (Function.mulSupport fun w : FinitePlace F => w (∏ l, d.x l)).Finite :=
    FinitePlace.mulSupport_finite hX
  have hbf : ∀ f i, (Function.mulSupport fun w : FinitePlace F =>
      w ((d.matrixDef_744 ch f j).2 i i)).Finite := fun f i => FinitePlace.mulSupport_finite (hb f i)
  let T : Finset (FinitePlace F) := S ∪ h_fin_place_prod_eq_hyp_2.toFinset ∪
    Finset.univ.biUnion fun f => Finset.univ.biUnion fun i => (hbf f i).toFinset
  have h_le_hyp_286 : Function.mulSupport (fun w : FinitePlace F => w (∏ l, d.x l)) ⊆ ↑T := fun w hw =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (h_fin_place_prod_eq_hyp_2.mem_toFinset.2 hw)))
  have h_le_hyp_12414 : ∀ f i, Function.mulSupport (fun w : FinitePlace F =>
      w ((d.matrixDef_744 ch f j).2 i i)) ⊆ ↑T := fun f i w hw =>
    Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hbf f i).mem_toFinset.2 hw⟩⟩))
  have hST : S ⊆ T := fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have h_step_hyp_56098 : ∀ w ∉ S, (((d.κ₁ w).artin_galois_exists_lem_16 d.D d.W : ℕ) : ℝ) = 0 := by
    intro w hw
    simp [WittSubspaceNs8.artin_galois_exists_lem_16, (hfin w).2.2.1 hw]
  have hGf : ∀ w ∉ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j).2 i i)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun i _ => log_eq_zero_of_fin_place_lem (h_le_hyp_12414 _ i) hw
  have h_sum_hyp_158 : ∑ᶠ w : FinitePlace F,
      Real.log (w ((d.mvpolyPolyCoeffDef ch e).β (some j) (d.finPlaceDef_4 ch w))) =
      ∑ w ∈ T, Real.log (w ((d.mvpolyPolyCoeffDef ch e).β (some j) (d.finPlaceDef_4 ch w))) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun h_mem_hyp_3222 => hw ?_
    beta_reduce
    rw [h_step_hyp_42226 w, log_eq_zero_of_fin_place_lem h_le_hyp_286 h_mem_hyp_3222, hGf w h_mem_hyp_3222,
      h_step_hyp_56098 w fun h => h_mem_hyp_3222 (hST h)]
    ring
  have h_sum_hyp_310 : ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j).2 i i)) =
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j).2 i i)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun h_mem_hyp_3222 => hw (hGf w h_mem_hyp_3222)
  have CoreArithmeticNs3744 := sum_mem_lem_1938 Finset.univ
    (fun v : InfinitePlace F => (v.mult : ℝ) *
      Real.log (v ((d.mvpolyPolyCoeffDef ch e).β (some j) (d.finPlaceInfPlaceDef ch v))))
    (fun v => (v.mult : ℝ) * Real.log (v (∏ l, d.x l)))
    (fun v => (v.mult : ℝ) * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (v ((d.matrixDef_744 ch (d.finPlaceInfPlaceDef ch v) j).2 i i)))
    (fun v => (v.mult : ℝ) * ((d.inf_place_fld_8 v).artin_galois_exists_lem_16 d.D d.W : ℕ) * Real.log (v (d.u true)))
    (fun v => (v.mult : ℝ)) d.D ((d.T - 2 * d.defect j - 1 : ℕ) : ℝ) (d.power_2 j * d.logDef_26)
    (fun v _ => by rw [h_step_hyp_59410 v]; ring)
  have E2 := sum_mem_lem_1938 T
    (fun w : FinitePlace F => Real.log (w ((d.mvpolyPolyCoeffDef ch e).β (some j) (d.finPlaceDef_4 ch w))))
    (fun w => Real.log (w (∏ l, d.x l)))
    (fun w => ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j).2 i i)))
    (fun w => ((d.κ₁ w).artin_galois_exists_lem_16 d.D d.W : ℕ) * Real.log (w (d.u false)))
    (fun _ => 0) d.D ((d.T - 2 * d.defect j - 1 : ℕ) : ℝ) 0
    (fun w _ => by rw [h_step_hyp_42226 w]; ring)
  have primeZmodPrimeDef_2 : ∑ w ∈ T, ((d.κ₁ w).artin_galois_exists_lem_16 d.D d.W : ℕ) * Real.log (w (d.u false)) =
      ∑ w ∈ S, ((d.κ₁ w).artin_galois_exists_lem_16 d.D d.W : ℕ) * Real.log (w (d.u false)) :=
    (Finset.sum_subset hST fun w _ h_step_hyp_60128 => by rw [h_step_hyp_56098 w h_step_hyp_60128, zero_mul]).symm
  have PolynomialRingsNs606 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (∏ l, d.x l)) +
      ∑ w ∈ T, Real.log (w (∏ l, d.x l)) = 0 := by
    have h1 := congrArg Real.log (NumberField.prod_abs_eq_one hX)
    rw [finprod_eq_prod_of_mulSupport_subset _ h_le_hyp_286, Real.log_one,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (v.1.pos hX).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (w.1.pos hX).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (v.1.pos hX).ne'),
      Real.log_prod (fun w _ => (w.1.pos hX).ne')] at h1
    simpa only [Real.log_pow] using h1
  have CoreArithmeticNs2568 : d.wittSubspaceDef_534 ch j = -(∑ v : InfinitePlace F, (v.mult : ℝ) *
      ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (v ((d.matrixDef_744 ch (d.finPlaceInfPlaceDef ch v) j).2 i i)) +
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j).2 i i))) := by
    rw [WittSubspaceFactorsNs.wittSubspaceDef_534, h_sum_hyp_310]
  have ArtinGaloisNs896 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_step_hyp_14068 : 0 ≤ logSumFinPlaceDef d S / finrank ℚ F := by
    refine div_nonneg (neg_nonneg.2 (Finset.sum_nonpos fun w _ => ?_)) hd.le
    exact Real.log_nonpos (w.1.nonneg _) (hfin w).2.2.2.1
  have hR1 : logSumFinPlaceDef d S / finrank ℚ F ≤ 2 * d.K * d.J := by
    rw [div_le_iff₀ hd]
    have h1 : logSumFinPlaceDef d S ≤ 2 * finrank ℚ F * ∑ l, ht (d.x l) :=
      hE F (Fin s ⊕ Fin r) d.K d.D d.W d.x d.J d.u d.inf_place_fld_8 d.κ₁ S hx hK
    have h2 := mul_le_mul_of_nonneg_left h_eq_hyp_7622 (show (0 : ℝ) ≤ 2 * finrank ℚ F by positivity)
    linarith
  have h_eq_hyp_1620 := witt_subspace_ne_zero_lem_26 hd (hG ‹_› hD F s r φ d k θ g 𝓛 c V A S ch hP hC j)
  have h_finrank_eq_hyp_24 := hM F s r φ d k θ g 𝓛 c V A S ch hP hC j hj (logSumFinPlaceDef d S / finrank ℚ F)
    (d.wittSubspaceDef_534 ch j / finrank ℚ F) h_step_hyp_14068 hR1 (by linarith [h_eq_hyp_1620])
  have h_eq_hyp_3040 := mul_le_mul_of_nonneg_left h_finrank_eq_hyp_24 hd.le
  rw [witt_subspace_eq_lem_1358 hd.ne'] at h_eq_hyp_3040
  have val_fld_3162 := congrArg (fun z : ℝ => (d.D : ℝ) * z) PolynomialRingsNs606
  have val_fld_5996 := congrArg (fun z : ℝ => ((d.T - 2 * d.defect j - 1 : ℕ) : ℝ) * z) CoreArithmeticNs2568
  simp only [mul_add, mul_zero, mul_neg] at val_fld_3162 val_fld_5996
  rw [infPlaceFinPlaceDef_2, h_sum_hyp_158, CoreArithmeticNs3744, E2, primeZmodPrimeDef_2, ArtinGaloisNs896]
  unfold logSumFinPlaceDef at h_eq_hyp_3040
  linarith

end Arithmetic2.FixedDegree

end
