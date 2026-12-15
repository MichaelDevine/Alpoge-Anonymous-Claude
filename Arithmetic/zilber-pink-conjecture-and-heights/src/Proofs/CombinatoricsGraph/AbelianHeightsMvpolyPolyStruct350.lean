module
public import Proofs.CoreArithmetic.AbelianHeightsErase
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly688

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g : ℕ}

abbrev MvpolyPolyStruct350 (g M : ℕ) : Type := MvPolynomial (Option (CoreArithmeticNs3768 g M)) ℚ

def combinatoricsGraphDef_74 (g M : ℕ) : Option (CoreArithmeticNs3768 g M) → ℕ := fun o => o.elim 0 fun _ => 1

def combinatoricsGraphDef_506 (g M : ℕ) : MvpolyPolyStruct350 g M →ₐ[ℚ] combinatoricsGraphDef_64 g :=
  aeval fun o => o.elim (algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M)) (matrixSumMatrixDef_10 M)

def combinatoricsGraphDef_96 {M : ℕ} (v : CoreArithmeticNs3768 g M → ℂ) : MvpolyPolyStruct350 g M →ₐ[ℚ] ℂ :=
  aeval fun o => o.elim (matrixLinearDef_1310 M) v

def combinatoricsGraphDef_476 {g' : ℕ} (M : ℕ) (j : Fin (g' + 1)) : MvpolyPolyStruct350 (g' + 1) M →ₐ[ℚ] combinatoricsGraphDef_64 g' :=
  aeval fun o => o.elim (algebraMap ℂ (combinatoricsGraphDef_64 g') (matrixLinearDef_1310 M))
    fun a => if (a.1 j : ℕ) = 0 then matrixSumMatrixDef_10 M (a.erase j) else 0

abbrev CombinatoricsGraphStruct14 (g M : ℕ) : Type := Equiv.Perm (CoreArithmeticNs3768 g M) × (CoreArithmeticNs3768 g M → Fin (8 * M ^ 2))

def combinatoricsGraphDef_632 {M : ℕ} (s : CombinatoricsGraphStruct14 g M) : MvpolyPolyStruct350 g M →ₐ[ℚ] MvpolyPolyStruct350 g M :=
  aeval fun o => o.elim (X none) fun a => X none ^ (s.2 a : ℕ) * X (some (s.1 a))

theorem mvpoly_poly_abs_mem_lem_4 (M : ℕ) (r : MvpolyPolyStruct350 g M) : combinatoricsGraphDef_506 g M r ∈ IsAbsMemPred30 g M := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact (IsAbsMemPred30 g M).algebraMap_mem a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p o hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rcases o with _ | a
    · simpa [combinatoricsGraphDef_506] using matrix_linear_mem_lem_1524 (g := g) M
    · simpa [combinatoricsGraphDef_506] using matrix_linear_mem_lem_1004 M a

private theorem norm_sum_le_of_mvpoly_poly_lem_2 {σ : Type} [Fintype σ] (B : ℝ) (ζ : ℂ)
    (p : MvPolynomial (Option σ) ℚ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ v w : σ → ℂ, (∀ a, ‖v a‖ ≤ B) → (∀ a, ‖w a‖ ≤ B) →
      ‖aeval (fun o => o.elim ζ v) p‖ ≤ K ∧
        ‖aeval (fun o => o.elim ζ v) p - aeval (fun o => o.elim ζ w) p‖ ≤ L * ∑ a, ‖v a - w a‖ := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    refine ⟨‖(algebraMap ℚ ℂ q)‖, 0, norm_nonneg _, le_rfl, fun v w _ _ => ⟨?_, ?_⟩⟩
    · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, sub_self, norm_zero, zero_mul]
  | add p q hp hq =>
    obtain ⟨K₁, L₁, hK₁, hL₁, h₁⟩ := hp
    obtain ⟨K₂, L₂, hK₂, hL₂, h₂⟩ := hq
    refine ⟨K₁ + K₂, L₁ + L₂, add_nonneg hK₁ hK₂, add_nonneg hL₁ hL₂, fun v w core_arithmetic_eq_lem_15176 hw => ⟨?_, ?_⟩⟩
    · rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (h₁ v w core_arithmetic_eq_lem_15176 hw).1 (h₂ v w core_arithmetic_eq_lem_15176 hw).1)
    · rw [map_add, map_add, add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h₁ v w core_arithmetic_eq_lem_15176 hw).2 (h₂ v w core_arithmetic_eq_lem_15176 hw).2)
  | mul_X p o hp =>
    obtain ⟨K, L, hK, hL, h⟩ := hp
    set R := max ‖ζ‖ B
    have hR : 0 ≤ R := (norm_nonneg ζ).trans (le_max_left _ _)
    refine ⟨K * R, K + L * R, mul_nonneg hK hR, add_nonneg hK (mul_nonneg hL hR), fun v w core_arithmetic_eq_lem_15176 hw => ?_⟩
    have hx : ∀ u : σ → ℂ, (∀ a, ‖u a‖ ≤ B) → ‖(o.elim ζ u : ℂ)‖ ≤ R := by
      intro u hu
      rcases o with _ | a
      · exact le_max_left _ _
      · exact (hu a).trans (le_max_right _ _)
    have hS : 0 ≤ ∑ a, ‖v a - w a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hd : ‖(o.elim ζ v : ℂ) - o.elim ζ w‖ ≤ ∑ a, ‖v a - w a‖ := by
      rcases o with _ | a
      · simpa using hS
      · exact Finset.single_le_sum (f := fun a => ‖v a - w a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    obtain ⟨h_step_hyp_25710, h_eq_hyp_4996⟩ := h v w core_arithmetic_eq_lem_15176 hw
    have h_eq_hyp_998 := (h w w hw hw).1
    simp only [map_mul, aeval_X]
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      exact mul_le_mul h_step_hyp_25710 (hx v core_arithmetic_eq_lem_15176) (norm_nonneg _) hK
    · have e : aeval (fun o => o.elim ζ v) p * o.elim ζ v - aeval (fun o => o.elim ζ w) p * o.elim ζ w =
          aeval (fun o => o.elim ζ v) p * (o.elim ζ v - o.elim ζ w) +
            (aeval (fun o => o.elim ζ v) p - aeval (fun o => o.elim ζ w) p) * o.elim ζ w := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ K * ∑ a, ‖v a - w a‖ + L * (∑ a, ‖v a - w a‖) * R :=
            add_le_add (mul_le_mul h_step_hyp_25710 hd (norm_nonneg _) hK)
              (mul_le_mul h_eq_hyp_4996 (hx w hw) (norm_nonneg _) (mul_nonneg hL hS))
        _ = (K + L * R) * ∑ a, ‖v a - w a‖ := by ring

private theorem combinatorics_graph_eq_zero_of_matrix_lem_4 {g' M : ℕ} {c : ℝ} (j : Fin (g' + 1))
    (r : MvpolyPolyStruct350 (g' + 1) M) (hr : combinatoricsGraphDef_476 M j r = 0) {τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ}
    (hτ : CombinatoricsGraphNs200 c τ) : combinatoricsGraphDef_96 (matrixDef_256 M j τ) r = 0 := by
  obtain ⟨x, hx, hκ⟩ := combinatorics_graph_eq_of_matrix_lem_146 (hτ.matrixMatrixDef_170 j).1 1
  have hc : ((Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x).restrictScalars ℚ).comp (combinatoricsGraphDef_476 M j) =
      combinatoricsGraphDef_96 (matrixDef_256 M j τ) := by
    unfold combinatoricsGraphDef_476 combinatoricsGraphDef_96
    rw [comp_aeval]
    congr 1
    funext o
    rcases o with _ | a
    · simp only [Option.elim, AlgHom.restrictScalars_apply, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply]
    · simp only [Option.elim, AlgHom.restrictScalars_apply, matrixDef_256]
      split_ifs
      · show (matrixSumMatrixDef_10 M (a.erase j)).1 x = _
        rw [combinatorics_graph_eq_lem_210, hκ, hx, one_mul]
      · exact map_zero _
  rw [← hc, AlgHom.comp_apply, hr, map_zero]

theorem exp_norm_le_of_weighted_homog_lem (g' : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → ∀ (j : Fin (g' + 1)) (r : MvpolyPolyStruct350 (g' + 1) M) (d : ℕ),
      r.IsWeightedHomogeneous (combinatoricsGraphDef_74 (g' + 1) M) d → combinatoricsGraphDef_476 M j r = 0 →
        ∃ C : ℝ, ∀ τ, CombinatoricsGraphNs200 c τ →
          ‖combinatoricsGraphDef_96 (matrixDef_668 M τ) r‖ ≤ C * Real.exp (-c' * (τ j j).im / M ^ 2) := by
  obtain ⟨c', hc', IsPolyCoeffNatDegLePred6⟩ := exp_norm_le_lem_58 g' hc
  obtain ⟨B₁, hB₁⟩ := matrix_norm_le_lem_6 (g' + 1) hc
  obtain ⟨B₀, hB₀⟩ := matrix_norm_le_lem_6 g' hc
  refine ⟨c', hc', fun M hM j r d _ hr => ?_⟩
  obtain ⟨C₁, hC₁⟩ := IsPolyCoeffNatDegLePred6 M hM
  obtain ⟨K, L, -, hL, hKL⟩ := norm_sum_le_of_mvpoly_poly_lem_2 (max B₁ B₀) (matrixLinearDef_1310 M) r
  refine ⟨L * (Fintype.card (CoreArithmeticNs3768 (g' + 1) M) * C₁), fun τ hτ => ?_⟩
  have core_arithmetic_eq_lem_15176 : ∀ a, ‖matrixDef_668 M τ a‖ ≤ max B₁ B₀ := fun a =>
    ((norm_le_pi_norm _ a).trans (hB₁ M τ hτ)).trans (le_max_left _ _)
  have hw : ∀ a, ‖matrixDef_256 M j τ a‖ ≤ max B₁ B₀ := by
    intro a
    unfold matrixDef_256
    split_ifs
    · exact ((norm_le_pi_norm _ _).trans (hB₀ M _ (hτ.matrixMatrixDef_170 j))).trans (le_max_right _ _)
    · rw [norm_zero]
      exact ((norm_nonneg _).trans (hB₁ M τ hτ)).trans (le_max_left _ _)
  have witt_subspace_eq_zero_lem_174 := combinatorics_graph_eq_zero_of_matrix_lem_4 j r hr hτ
  have hsum : ∑ a, ‖matrixDef_668 M τ a - matrixDef_256 M j τ a‖ ≤
      Fintype.card (CoreArithmeticNs3768 (g' + 1) M) * (C₁ * Real.exp (-c' * (τ j j).im / M ^ 2)) := by
    calc _ ≤ ∑ _a : CoreArithmeticNs3768 (g' + 1) M, C₁ * Real.exp (-c' * (τ j j).im / M ^ 2) :=
          Finset.sum_le_sum fun a _ => hC₁ τ hτ j a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := (hKL _ _ core_arithmetic_eq_lem_15176 hw).2
  change ‖combinatoricsGraphDef_96 (matrixDef_668 M τ) r - combinatoricsGraphDef_96 (matrixDef_256 M j τ) r‖ ≤ _ at h
  rw [witt_subspace_eq_zero_lem_174, sub_zero] at h
  calc _ ≤ _ := h
    _ ≤ L * (Fintype.card (CoreArithmeticNs3768 (g' + 1) M) * (C₁ * Real.exp (-c' * (τ j j).im / M ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum hL
    _ = _ := by ring

end Arithmetic2.AbelianHeights
