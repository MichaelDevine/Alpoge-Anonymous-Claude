module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoeffNatDeg

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open Polynomial Arithmetic2.V.EffectiveForm AbcStatement

variable {F : Type} [Field F]

private def mvpolyPolyDef_886 {k : ℕ} (x : Fin (k + 1) → F) : F[X] := ∑ j, C (x j) * X ^ (j : ℕ)

private theorem nat_deg_le_lem_140 {k : ℕ} (x : Fin (k + 1) → F) :
    (mvpolyPolyDef_886 x).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)

private theorem matrix_linear_mem_of_coeff_lem_4 {k : ℕ} (x : Fin (k + 1) → F) (n : ℕ) :
    (mvpolyPolyDef_886 x).coeff n = 0 ∨ ∃ j, (mvpolyPolyDef_886 x).coeff n = x j := by
  simp only [mvpolyPolyDef_886, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h : n < k + 1
  · refine Or.inr ⟨⟨n, h⟩, ?_⟩
    rw [Finset.sum_eq_single ⟨n, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp
    · simp only [ite_eq_right_iff]
      exact fun e => absurd (Fin.ext e.symm) hj
  · refine Or.inl (Finset.sum_eq_zero fun j _ => ?_)
    simp only [ite_eq_right_iff]
    intro e
    have := j.2
    omega

private theorem coeff_eq_of_mvpoly_poly_lem_348 {k : ℕ} {p : F[X]} (hp : p.natDegree ≤ k) :
    mvpolyPolyDef_886 (fun j : Fin (k + 1) => p.coeff j) = p := by
  rw [mvpolyPolyDef_886, Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j) (k + 1)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private theorem coeff_le_of_sum_lem {k : ℕ} (x : Fin (k + 1) → F) (A : F[X]) (i : ℕ) :
    (mvpolyPolyDef_886 x * A).coeff i =
      ∑ j : Fin (k + 1), (if (j : ℕ) ≤ i then A.coeff (i - j) else 0) * x j := by
  simp only [mvpolyPolyDef_886, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul']
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private def matrixDef_122 (g k : ℕ) (A B : F[X]) :
    Matrix (Fin (2 * g + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) F :=
  fun i => Sum.elim (fun j => if (j : ℕ) ≤ i then A.coeff (i - j) else 0)
    (fun j => if (j : ℕ) ≤ i then B.coeff (i - j) else 0)

private theorem coeff_eq_lem_766 (g k : ℕ) (A B : F[X])
    (x : Fin (k + 1) ⊕ Fin (k + 1) → F) (i : Fin (2 * g + 1)) :
    (matrixDef_122 g k A B).mulVec x i =
      (mvpolyPolyDef_886 (x ∘ Sum.inl) * A + mvpolyPolyDef_886 (x ∘ Sum.inr) * B).coeff i := by
  simp [Matrix.mulVec, dotProduct, matrixDef_122, Fintype.sum_sum_type, coeff_le_of_sum_lem]

section NumberField

variable [NumberField F]

private theorem core_arithmetic_prop_lem_3426 {k b : ℕ} (x : Fin (k + 1) → F) (hk : k ≤ b)
    (hx : ∀ j, ht (x j) ≤ b) : MatrixLinearNs1500 b (mvpolyPolyDef_886 x) := by
  refine ⟨(nat_deg_le_lem_140 x).trans hk, fun n => ?_⟩
  rcases matrix_linear_mem_of_coeff_lem_4 x n with h | ⟨j, h⟩ <;> rw [h]
  · simp
  · exact hx j

private theorem core_arithmetic_le_lem_1146 {g k : ℕ} {A B : F[X]} (hA : MatrixLinearNs1500 g A)
    (hB : MatrixLinearNs1500 g B) (i : Fin (2 * g + 1)) (j : Fin (k + 1) ⊕ Fin (k + 1)) :
    ht (matrixDef_122 g k A B i j) ≤ g := by
  rcases j with j | j <;> simp only [matrixDef_122, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> simp [hA.2, hB.2]

private theorem core_arithmetic_le_lem_6796 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (g : ℕ) :
    (8 * (2 * g + 3)) ^ (2 * g + 1) * (g + 1) ≤ G^[6] g := by
  have h₃ : g + 1000 ≤ G^[3] g := h.log_le_lem_14 (h.core_arithmetic_le_lem_262 2 g) (h.core_arithmetic_le_lem_2840 g)
  have h₄ : 8 * (2 * g + 3) ≤ G^[4] g := le_trans (by nlinarith) (h.tensor_liouville_le_lem_8 h₃ h₃)
  have h_step_hyp_36200 : 2 * g + 1 ≤ G^[4] g := le_trans (by nlinarith) (h.tensor_liouville_le_lem_8 h₃ h₃)
  have h₅ : g + 1 ≤ G^[5] g := h.up (le_trans (by omega) h₃) (by norm_num)
  exact h.tensor_liouville_le_lem_8 (h.artin_galois_le_of_nat_deg_lem h₄ h_step_hyp_36200) h₅

theorem core_arithmetic_eq_lem_7092 : IsAbelianHeightsEqPred316 := by
  intro G G' hG h_step_hyp_26574 g k F _ _ A B D hk hA hB hD ⟨u₀, v₀, h_ne_zero_hyp_810, hv₀, h₀⟩
  obtain ⟨x, hx, hxb⟩ := h_step_hyp_26574 F _ _ (matrixDef_122 g k A B) (fun i => D.coeff i) g
    (Nat.cast_nonneg g) (core_arithmetic_le_lem_1146 hA hB) (fun i => hD.2 i)
    ⟨Sum.elim (fun j => u₀.coeff j) (fun j => v₀.coeff j), funext fun i => by
      rw [coeff_eq_lem_766, Sum.elim_comp_inl, Sum.elim_comp_inr, coeff_eq_of_mvpoly_poly_lem_348 h_ne_zero_hyp_810,
        coeff_eq_of_mvpoly_poly_lem_348 hv₀, h₀]⟩
  have hN := hG.le (core_arithmetic_le_lem_6796 hG.1 g) (by norm_num)
  have h_step_hyp_642 : k ≤ G' g := hk.trans (hG.le (hG.1.core_arithmetic_le_lem_262 0 g) (by norm_num))
  have hbound (j) : ht (x j) ≤ G' g := by
    refine (hxb j).trans ?_
    have h_le_hyp_14672 : (k : ℝ) ≤ g := by exact_mod_cast hk
    simp only [Fintype.card_sum, Fintype.card_fin]
    calc (8 * (((k + 1 + (k + 1) : ℕ) : ℝ) + 1)) ^ (2 * g + 1) * ((g : ℝ) + 1)
        ≤ (8 * (2 * g + 3)) ^ (2 * g + 1) * ((g : ℝ) + 1) := by
          gcongr (8 * ?_) ^ _ * _
          push_cast
          linarith
      _ ≤ G' g := by exact_mod_cast hN
  refine ⟨mvpolyPolyDef_886 (x ∘ Sum.inl), mvpolyPolyDef_886 (x ∘ Sum.inr), nat_deg_le_lem_140 _,
    nat_deg_le_lem_140 _, core_arithmetic_prop_lem_3426 _ h_step_hyp_642 fun j => hbound _,
    core_arithmetic_prop_lem_3426 _ h_step_hyp_642 fun j => hbound _, ?_⟩
  ext n
  by_cases hn : n < 2 * g + 1
  · have := congrFun hx ⟨n, hn⟩
    rwa [coeff_eq_lem_766] at this
  · have IsPolyCoeffNatDegLePred6 : (mvpolyPolyDef_886 (x ∘ Sum.inl) * A + mvpolyPolyDef_886 (x ∘ Sum.inr) * B).natDegree < n := by
      refine lt_of_le_of_lt (natDegree_add_le_of_degree_le ?_ ?_) (by omega : 2 * g < n) <;>
        refine natDegree_mul_le.trans ?_
      · have := nat_deg_le_lem_140 (x ∘ Sum.inl); have := hA.1; omega
      · have := nat_deg_le_lem_140 (x ∘ Sum.inr); have := hB.1; omega
    rw [coeff_eq_zero_of_natDegree_lt IsPolyCoeffNatDegLePred6, coeff_eq_zero_of_natDegree_lt (by have := hD.1; omega)]

end NumberField

end Corollaries.AbelianHeightsNs156
