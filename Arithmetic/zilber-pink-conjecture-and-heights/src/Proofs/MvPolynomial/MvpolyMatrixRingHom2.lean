module
public import Proofs.Matrix.MatrixComplexNorm10
public import Proofs.MvPolynomial.MvpolyPolyRingHom8

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g : ℕ}

abbrev auxDef_11693 (g M : ℕ) : Type := MvPolynomial (Option (aux_sym_10374 g M)) ℚ

def optionDef_9 (g M : ℕ) : Option (aux_sym_10374 g M) → ℕ := fun o => o.elim 0 fun _ => 1

def algHomComplexAevalDef_3 (g M : ℕ) : auxDef_11693 g M →ₐ[ℚ] aux_sym_765 g :=
  aeval fun o => o.elim (algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M)) (aux_sym_3115 M)

def complexDef_56 {M : ℕ} (v : aux_sym_10374 g M → ℂ) : auxDef_11693 g M →ₐ[ℚ] ℂ :=
  aeval fun o => o.elim (auxDef_11426 M) v

def algHomComplexAevalDef_2 {g' : ℕ} (M : ℕ) (j : Fin (g' + 1)) : auxDef_11693 (g' + 1) M →ₐ[ℚ] aux_sym_765 g' :=
  aeval fun o => o.elim (algebraMap ℂ (aux_sym_765 g') (auxDef_11426 M))
    fun a => if (a.1 j : ℕ) = 0 then aux_sym_3115 M (a.erase j) else 0

abbrev auxDef_4282 (g M : ℕ) : Type := Equiv.Perm (aux_sym_10374 g M) × (aux_sym_10374 g M → Fin (8 * M ^ 2))

def algHomAevalDef_9 {M : ℕ} (s : auxDef_4282 g M) : auxDef_11693 g M →ₐ[ℚ] auxDef_11693 g M :=
  aeval fun o => o.elim (X none) fun a => X none ^ (s.2 a : ℕ) * X (some (s.1 a))

theorem aux_mem_lem_257 (M : ℕ) (r : auxDef_11693 g M) : algHomComplexAevalDef_3 g M r ∈ aux_sym_7552 g M := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact (aux_sym_7552 g M).algebraMap_mem a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p o hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rcases o with _ | a
    · simpa [algHomComplexAevalDef_3] using alg_hom_complex_mem_lem_3 (g := g) M
    · simpa [algHomComplexAevalDef_3] using aux_sym_4061 M a

private theorem complex_norm_le_of_mvpoly_lem_5 {σ : Type} [Fintype σ] (B : ℝ) (ζ : ℂ)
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
    refine ⟨K₁ + K₂, L₁ + L₂, add_nonneg hK₁ hK₂, add_nonneg hL₁ hL₂, fun v w aux_sym_6589 hw => ⟨?_, ?_⟩⟩
    · rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (h₁ v w aux_sym_6589 hw).1 (h₂ v w aux_sym_6589 hw).1)
    · rw [map_add, map_add, add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h₁ v w aux_sym_6589 hw).2 (h₂ v w aux_sym_6589 hw).2)
  | mul_X p o hp =>
    obtain ⟨K, L, hK, hL, h⟩ := hp
    set R := max ‖ζ‖ B
    have hR : 0 ≤ R := (norm_nonneg ζ).trans (le_max_left _ _)
    refine ⟨K * R, K + L * R, mul_nonneg hK hR, add_nonneg hK (mul_nonneg hL hR), fun v w aux_sym_6589 hw => ?_⟩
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
    obtain ⟨h_step_22719, h_step_28935⟩ := h v w aux_sym_6589 hw
    have h_step_5868 := (h w w hw hw).1
    simp only [map_mul, aeval_X]
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      exact mul_le_mul h_step_22719 (hx v aux_sym_6589) (norm_nonneg _) hK
    · have e : aeval (fun o => o.elim ζ v) p * o.elim ζ v - aeval (fun o => o.elim ζ w) p * o.elim ζ w =
          aeval (fun o => o.elim ζ v) p * (o.elim ζ v - o.elim ζ w) +
            (aeval (fun o => o.elim ζ v) p - aeval (fun o => o.elim ζ w) p) * o.elim ζ w := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ K * ∑ a, ‖v a - w a‖ + L * (∑ a, ‖v a - w a‖) * R :=
            add_le_add (mul_le_mul h_step_22719 hd (norm_nonneg _) hK)
              (mul_le_mul h_step_28935 (hx w hw) (norm_nonneg _) (mul_nonneg hL hS))
        _ = (K + L * R) * ∑ a, ‖v a - w a‖ := by ring

private theorem eq_zero_of_matrix_complex_lem_11 {g' M : ℕ} {c : ℝ} (j : Fin (g' + 1))
    (r : auxDef_11693 (g' + 1) M) (hr : algHomComplexAevalDef_2 M j r = 0) {τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ}
    (hτ : AuxNs1503 c τ) : complexDef_56 (matrixComplexDef_51 M j τ) r = 0 := by
  obtain ⟨x, hx, hκ⟩ := eq_of_matrix_complex_lem_290 (hτ.matrix_complex_aux j).1 1
  have hc : ((aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x).restrictScalars ℚ).comp (algHomComplexAevalDef_2 M j) =
      complexDef_56 (matrixComplexDef_51 M j τ) := by
    unfold algHomComplexAevalDef_2 complexDef_56
    rw [comp_aeval]
    congr 1
    funext o
    rcases o with _ | a
    · simp only [Option.elim, AlgHom.restrictScalars_apply, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply]
    · simp only [Option.elim, AlgHom.restrictScalars_apply, matrixComplexDef_51]
      split_ifs
      · show (aux_sym_3115 M (a.erase j)).1 x = _
        rw [aux_eq_lem_710, hκ, hx, one_mul]
      · exact map_zero _
  rw [← hc, AlgHom.comp_apply, hr, map_zero]

theorem norm_exp_eq_zero_lem (g' : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → ∀ (j : Fin (g' + 1)) (r : auxDef_11693 (g' + 1) M) (d : ℕ),
      r.IsWeightedHomogeneous (optionDef_9 (g' + 1) M) d → algHomComplexAevalDef_2 M j r = 0 →
        ∃ C : ℝ, ∀ τ, AuxNs1503 c τ →
          ‖complexDef_56 (matrixComplexDef_138 M τ) r‖ ≤ C * Real.exp (-c' * (τ j j).im / M ^ 2) := by
  obtain ⟨c', hc', aux_sym_8921⟩ := norm_exp_le_lem_23 g' hc
  obtain ⟨B₁, hB₁⟩ := matrix_complex_le_lem_6 (g' + 1) hc
  obtain ⟨B₀, hB₀⟩ := matrix_complex_le_lem_6 g' hc
  refine ⟨c', hc', fun M hM j r d _ hr => ?_⟩
  obtain ⟨C₁, hC₁⟩ := aux_sym_8921 M hM
  obtain ⟨K, L, -, hL, hKL⟩ := complex_norm_le_of_mvpoly_lem_5 (max B₁ B₀) (auxDef_11426 M) r
  refine ⟨L * (Fintype.card (aux_sym_10374 (g' + 1) M) * C₁), fun τ hτ => ?_⟩
  have aux_sym_6589 : ∀ a, ‖matrixComplexDef_138 M τ a‖ ≤ max B₁ B₀ := fun a =>
    ((norm_le_pi_norm _ a).trans (hB₁ M τ hτ)).trans (le_max_left _ _)
  have hw : ∀ a, ‖matrixComplexDef_51 M j τ a‖ ≤ max B₁ B₀ := by
    intro a
    unfold matrixComplexDef_51
    split_ifs
    · exact ((norm_le_pi_norm _ _).trans (hB₀ M _ (hτ.matrix_complex_aux j))).trans (le_max_right _ _)
    · rw [norm_zero]
      exact ((norm_nonneg _).trans (hB₁ M τ hτ)).trans (le_max_left _ _)
  have aux_sym_6647 := eq_zero_of_matrix_complex_lem_11 j r hr hτ
  have hsum : ∑ a, ‖matrixComplexDef_138 M τ a - matrixComplexDef_51 M j τ a‖ ≤
      Fintype.card (aux_sym_10374 (g' + 1) M) * (C₁ * Real.exp (-c' * (τ j j).im / M ^ 2)) := by
    calc _ ≤ ∑ _a : aux_sym_10374 (g' + 1) M, C₁ * Real.exp (-c' * (τ j j).im / M ^ 2) :=
          Finset.sum_le_sum fun a _ => hC₁ τ hτ j a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := (hKL _ _ aux_sym_6589 hw).2
  change ‖complexDef_56 (matrixComplexDef_138 M τ) r - complexDef_56 (matrixComplexDef_51 M j τ) r‖ ≤ _ at h
  rw [aux_sym_6647, sub_zero] at h
  calc _ ≤ _ := h
    _ ≤ L * (Fintype.card (aux_sym_10374 (g' + 1) M) * (C₁ * Real.exp (-c' * (τ j j).im / M ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum hL
    _ = _ := by ring

end aux_sym_5167.aux_sym_6953
