module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112
public import Proofs.MatrixLinear.MatrixLinearNs1572Deg6
public import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open Polynomial Arithmetic2.V.EffectiveForm AbcStatement MatrixLinearNs1572

variable {F : Type} [Field F]

private def mvpolyPolyDef_886 {k : ℕ} (x : Fin (k + 1) → F) : F[X] := ∑ j, C (x j) * X ^ (j : ℕ)

private theorem nat_deg_le_lem_140 {k : ℕ} (x : Fin (k + 1) → F) :
    (mvpolyPolyDef_886 x).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)

private theorem coeff_eq_lem_762 {k : ℕ} (x : Fin (k + 1) → F) (j : Fin (k + 1)) :
    (mvpolyPolyDef_886 x).coeff j = x j := by
  simp [mvpolyPolyDef_886, finsetSum_coeff, Fin.val_inj]

private theorem matrix_linear_mem_of_coeff_lem_4 {k : ℕ} (x : Fin (k + 1) → F) (n : ℕ) :
    (mvpolyPolyDef_886 x).coeff n = 0 ∨ ∃ j, (mvpolyPolyDef_886 x).coeff n = x j := by
  by_cases h : n < k + 1
  · exact Or.inr ⟨⟨n, h⟩, coeff_eq_lem_762 x ⟨n, h⟩⟩
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by have := nat_deg_le_lem_140 x; omega))

private theorem coeff_eq_of_mvpoly_poly_lem_348 {k : ℕ} {p : F[X]} (hp : p.natDegree ≤ k) :
    mvpolyPolyDef_886 (fun j : Fin (k + 1) ↦ p.coeff j) = p := by
  rw [mvpolyPolyDef_886, Fin.sum_univ_eq_sum_range (fun j ↦ C (p.coeff j) * X ^ j) (k + 1)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private def matrixDef_188 (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11) :
    Matrix (Option (Fin 20)) (Fin 11 ⊕ Fin 11) F :=
  fun r ↦ Option.elim r (Pi.single j 1)
    fun i ↦ Sum.elim (fun k ↦ x i * y i ^ (k : ℕ)) fun k ↦ y i ^ (k : ℕ)

private def coreArithmeticDef_2588 : Option (Fin 20) → F := fun r ↦ Option.elim r 1 fun _ ↦ 0

private theorem core_arithmetic_eq_lem_25024 (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11)
    (v : Fin 11 ⊕ Fin 11 → F) : (matrixDef_188 x y j).mulVec v none = v j := by
  simp [matrixDef_188, Matrix.mulVec]

private theorem core_arithmetic_eq_lem_6924 (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11)
    (v : Fin 11 ⊕ Fin 11 → F) (i : Fin 20) :
    (matrixDef_188 x y j).mulVec v (some i) =
      abelianHeightsDef_716 (mvpolyPolyDef_886 (v ∘ Sum.inl)) (mvpolyPolyDef_886 (v ∘ Sum.inr)) (x i) (y i) := by
  simp only [matrixDef_188, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Option.elim,
    Sum.elim_inl, Sum.elim_inr, abelianHeightsDef_716, mvpolyPolyDef_886, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, Function.comp_apply, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring

section NumberField

variable [NumberField F]

private theorem core_arithmetic_prop_lem_3426 {k b : ℕ} (x : Fin (k + 1) → F) (hk : k ≤ b)
    (hx : ∀ j, ht (x j) ≤ b) : MatrixLinearNs1500 b (mvpolyPolyDef_886 x) := by
  refine ⟨(nat_deg_le_lem_140 x).trans hk, fun n ↦ ?_⟩
  rcases matrix_linear_mem_of_coeff_lem_4 x n with h | ⟨j, h⟩ <;> rw [h]
  · simp
  · exact hx j

private theorem core_arithmetic_le_lem_4772 {g : ℕ} {x y : Fin 20 → F} (hx : ∀ i, ht (x i) ≤ g)
    (hy : ∀ i, ht (y i) ≤ g) (j : Fin 11 ⊕ Fin 11) (r : Option (Fin 20))
    (k : Fin 11 ⊕ Fin 11) : ht (matrixDef_188 x y j r k) ≤ 11 * g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have deriv_coeff_nat_deg_le_lem_6 (i : Fin 20) (k : Fin 11) : ht (y i ^ (k : ℕ)) ≤ 10 * g := by
    rw [finrank_ne_zero_lem_20]
    exact mul_le_mul (by exact_mod_cast Nat.lt_succ_iff.1 k.2) (hy i) (log_height_le_lem_88 _)
      (by norm_num)
  rcases r with _ | i
  · by_cases hk : k = j <;> simp [matrixDef_188, hk, hg]
  · rcases k with k | k
    · exact (log_height_le_lem_132 _ _).trans (by linarith [hx i, deriv_coeff_nat_deg_le_lem_6 i k])
    · exact (deriv_coeff_nat_deg_le_lem_6 i k).trans (by linarith)

private theorem core_arithmetic_le_lem_6796 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (g : ℕ) :
    184 ^ 21 * (11 * g + 1) ≤ G^[5] g := by
  have h₃ : g + 1000 ≤ G^[3] g := h.log_le_lem_14 (h.core_arithmetic_le_lem_262 2 g) (h.core_arithmetic_le_lem_2840 g)
  have h₄ : 184 ^ 21 ≤ G^[4] g := h.artin_galois_le_of_nat_deg_lem (le_trans (by omega) h₃) (le_trans (by omega) h₃)
  have h_step_hyp_36200 : 11 * g + 1 ≤ G^[4] g := le_trans (by nlinarith) (h.tensor_liouville_le_lem_8 h₃ h₃)
  exact h.tensor_liouville_le_lem_8 h₄ h_step_hyp_36200

theorem core_arithmetic_eq_lem_16502 : IsAbelianHeightsEqPred544 := by
  intro G G' hG h_step_hyp_26574 g F _ _ x y hx hy
  obtain ⟨A₀, B₀, hAB₀, hA₀, hB₀, h₀⟩ :=
    MatrixLinearNs1572.finrank_deg_lt_lem F 20 10 (fun i ↦ (x i, y i)) (by norm_num)
  set v₀ : Fin 11 ⊕ Fin 11 → F := Sum.elim (fun k ↦ A₀.coeff k) fun k ↦ B₀.coeff k
  obtain ⟨j, hj⟩ : ∃ j, v₀ j ≠ 0 := by
    by_contra! core_arithmetic_eq_lem_15176
    refine hAB₀.elim (fun h ↦ h ?_) fun h ↦ h ?_
    · rw [← coeff_eq_of_mvpoly_poly_lem_348 hA₀]
      simp [mvpolyPolyDef_886, show ∀ k : Fin 11, A₀.coeff k = 0 from fun k ↦ core_arithmetic_eq_lem_15176 (Sum.inl k)]
    · rw [← coeff_eq_of_mvpoly_poly_lem_348 hB₀]
      simp [mvpolyPolyDef_886, show ∀ k : Fin 11, B₀.coeff k = 0 from fun k ↦ core_arithmetic_eq_lem_15176 (Sum.inr k)]
  obtain ⟨v, core_arithmetic_eq_lem_15176, hvb⟩ := h_step_hyp_26574 F _ _ (matrixDef_188 x y j) coreArithmeticDef_2588
    (11 * g) (by positivity) (core_arithmetic_le_lem_4772 hx hy j) (fun r ↦ by
      rcases r with _ | i <;> simp [coreArithmeticDef_2588])
    ⟨(v₀ j)⁻¹ • v₀, funext fun r ↦ by
      rcases r with _ | i
      · simp [core_arithmetic_eq_lem_25024, hj, coreArithmeticDef_2588]
      · rw [Matrix.mulVec_smul, Pi.smul_apply, core_arithmetic_eq_lem_6924]
        simp only [v₀, Sum.elim_comp_inl, Sum.elim_comp_inr, coeff_eq_of_mvpoly_poly_lem_348 hA₀,
          coeff_eq_of_mvpoly_poly_lem_348 hB₀]
        simp [h₀ i, coreArithmeticDef_2588]⟩
  have hN := hG.le (core_arithmetic_le_lem_6796 hG.1 g) (by norm_num)
  have h_le_hyp_1552 : 10 ≤ G' g := hG.le (le_trans (by norm_num) (hG.1.core_arithmetic_le_lem_2840 g)) (by norm_num)
  have hbound (k) : ht (v k) ≤ G' g := by
    refine (hvb k).trans ?_
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    calc (8 * (((11 + 11 : ℕ) : ℝ) + 1)) ^ (20 + 1) * (11 * (g : ℝ) + 1)
        = ((184 ^ 21 * (11 * g + 1) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast hN
  have h_eq_zero_hyp_56 : v j = 1 := by
    simpa [core_arithmetic_eq_lem_25024, coreArithmeticDef_2588] using congrFun core_arithmetic_eq_lem_15176 none
  refine ⟨mvpolyPolyDef_886 (v ∘ Sum.inl), mvpolyPolyDef_886 (v ∘ Sum.inr), ?_, nat_deg_le_lem_140 _,
    nat_deg_le_lem_140 _, core_arithmetic_prop_lem_3426 _ h_le_hyp_1552 fun k ↦ hbound _,
    core_arithmetic_prop_lem_3426 _ h_le_hyp_1552 fun k ↦ hbound _, fun i ↦ ?_⟩
  · rcases j with k | k
    · refine Or.inl fun h ↦ ?_
      simpa [h, h_eq_zero_hyp_56] using coeff_eq_lem_762 (v ∘ Sum.inl) k
    · refine Or.inr fun h ↦ ?_
      simpa [h, h_eq_zero_hyp_56] using coeff_eq_lem_762 (v ∘ Sum.inr) k
  · rw [← core_arithmetic_eq_lem_6924 x y j, core_arithmetic_eq_lem_15176]
    rfl

end NumberField

end Corollaries.AbelianHeightsNs156
