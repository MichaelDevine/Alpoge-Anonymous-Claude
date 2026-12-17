module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Polynomial.PolyMatrixDet56
public import Proofs.Measure.MeasureFilterNnrealLe10
public import Proofs.Measure.MeasureFilterNnreal10
public import Proofs.Measure.MeasureZmodFilterEq3
public import Proofs.Measure.MeasureMatrixZmodEq5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem aux_sym_1658 : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
      (∑ v, aux_decl_274 v * ∑ i : Fin m,
          aux_sym_4249.aux_sym_10343.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              aux_decl_460 v (aux_sym_10369 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * aux_sym_4249.aux_sym_10343.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (aux_sym_7106 m : ℝ) * aux_sym_9676 + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) →
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : aux_sym_1797 → aux_sym_8954 (finsetDef_78 E) N, AuxNs2909 X → ∀ B : aux_sym_788, B.Is X →
      -aux_sym_6129 ((aux_sym_10576 (w := w) (finsetDef_78 E) N ϖ R).Y X) (aux_sym_788.aux_sym_191 w.A.toAuxStruct53 B) ≤
        5 * m * H X + 5 * κ * (aux_sym_7106 m : ℝ) * aux_sym_9676 +
          15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) + aux_sym_7357.aux_decl_302 sc 5 := by
  obtain ⟨C, c, h_step_43166⟩ := MeasureZmodNs101.exp_nnreal_le_lem
  refine ⟨C, c, ?_⟩
  intro w sc g h_step_31412 ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS E hreg hE R hR₁ hR₂ X hX B hB
  set aux_sym_6050 := aux_sym_788.aux_sym_191 w.A.toAuxStruct53 B with hnB
  have aux_sym_1930 : aux_sym_6050.aux_sym_181 = 0 := MeasureFilterNs16.aux_eq_zero_lem_558 (w := w) B
  have hϖ : (0 : ℝ) < ϖ := by
    rw [hS.exp_fld_16]
    exact mul_pos (by norm_num) (mul_pos g.fld_2271 (Real.exp_pos _))
  have h_step_615 : (0 : ℝ≥0) < ϖ := by exact_mod_cast hϖ
  have aux_sym_2202 : AuxNs207.auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  set aux_sym_5578 : Fin 3 → AuxStruct302 w (aux_sym_8954 (finsetDef_78 E) N) := fun i =>
    AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (auxDef_66 (w := w) m (aux_sym_1160 i) (finsetDef_400 (finsetDef_78 E) N)) with h_step_45611
  set h_step_11665 := aux_sym_6129 ((AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R aux_sym_5578).Y X) aux_sym_6050 with h_step_18375
  have hA : ((3 : ℝ) * ϖ)⁻¹ * ∑ i, aux_sym_6129 (aux_sym_10033.aux_decl_664 R (ϖ • (aux_sym_5578 i).Y X)) aux_sym_6050 ≤ h_step_11665 := by
    have h := MeasureFilterNs9.sum_le_of_nnreal_lem_8 aux_sym_11033 aux_sym_2202 h_step_615 R aux_sym_5578 X aux_sym_6050 aux_sym_1930
    have e : ((Nat.succ 2 : ℕ) : ℝ) = 3 := by norm_num
    rw [e] at h
    exact h
  have h_step_22721 : aux_sym_6129 ((aux_sym_10576 (w := w) (finsetDef_78 E) N ϖ R).Y X) aux_sym_6050 = 3 * h_step_11665 := by
    have e : (aux_sym_10576 (w := w) (finsetDef_78 E) N ϖ R).Y X = (3 : ℝ≥0) • (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R aux_sym_5578).Y X := rfl
    rw [e, aux_sym_1725, h_step_18375]
    norm_num
  have aux_sym_9320 : ∀ i : Fin 3, (ϖ : ℝ) * ((aux_sym_4323 (aux_sym_1160 i) : ℝ) * aux_sym_6129 ((auxDef_66 (w := w) m (aux_sym_1160 i)
      (finsetDef_400 (finsetDef_78 E) N)).Y X) aux_sym_6050) - ϖ * (m + aux_sym_7357.aux_decl_302 sc 5 / 3) ≤ aux_sym_6129 (aux_sym_10033.aux_decl_664 R (ϖ • (aux_sym_5578 i).Y X)) aux_sym_6050 := by
    intro i
    have h := h_step_43166 w sc g h_step_31412 ε Θ r κ m N ϖ i₀ kl aux_sym_2565 hS E hE R hR₁ hR₂ X hX B hB i
    have e : aux_sym_6129 ((AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (auxDef_66 (w := w) m (aux_sym_1160 i) (finsetDef_400 (finsetDef_78 E) N))).Y X) aux_sym_6050 =
        (aux_sym_4323 (aux_sym_1160 i) : ℝ) * aux_sym_6129 ((auxDef_66 (w := w) m (aux_sym_1160 i) (finsetDef_400 (finsetDef_78 E) N)).Y X) aux_sym_6050 :=
      aux_sym_1725 _ _ _
    rw [e] at h
    exact h
  have h_step_24349 : ∀ (i : Fin 3) (v : Fin 3), aux_sym_1160 i = aux_sym_115 v →
      aux_sym_6129 ((auxDef_66 (w := w) m (aux_sym_1160 i) (finsetDef_400 (finsetDef_78 E) N)).Y X) aux_sym_6050 =
        -∑ j : Fin m, aux_sym_4249.aux_sym_10343.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
          fun (k : Fin κ) (l : Fin ((j : ℕ) + 1)) =>
            aux_decl_460 v (aux_sym_10369 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ j.2.le) l)) := by
    intro i v hiv
    rw [MeasureFilterNs16.finset_sum_mem_lem_25 (aux_sym_1160 i) (finsetDef_400 (finsetDef_78 E) N) X hX B hB, Finset.sum_range, hiv]
    congr 1
    exact Finset.sum_congr rfl fun j _ => MeasureMatrixNs49.zmod_of_finset_lem_2 E X hX v j
  set S : Fin 3 → ℝ := fun v => ∑ j : Fin m, aux_sym_4249.aux_sym_10343.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
      fun (k : Fin κ) (l : Fin ((j : ℕ) + 1)) =>
        aux_decl_460 v (aux_sym_10369 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ j.2.le) l)) with h_step_38171
  have aux_sym_706 := h_step_24349 0 2 rfl
  have hf1 := h_step_24349 1 1 rfl
  have hf2 := h_step_24349 2 0 rfl
  have hc0 : ((aux_sym_4323 (aux_sym_1160 0) : ℝ≥0) : ℝ) = 4 := by simp [aux_sym_4323, aux_sym_1160]
  have hc1 : ((aux_sym_4323 (aux_sym_1160 1) : ℝ≥0) : ℝ) = 3 := by simp [aux_sym_4323, aux_sym_1160]
  have aux_sym_514 : ((aux_sym_4323 (aux_sym_1160 2) : ℝ≥0) : ℝ) = 3 := by simp [aux_sym_4323, aux_sym_1160]
  have h_step_17229 := aux_sym_9320 0
  have aux_sym_2961 := aux_sym_9320 1
  have aux_sym_7560 := aux_sym_9320 2
  rw [hc0, aux_sym_706] at h_step_17229
  rw [hc1, hf1] at aux_sym_2961
  rw [aux_sym_514, hf2] at aux_sym_7560
  rw [Fin.sum_univ_three] at hA
  have h_step_10728 : aux_decl_274 0 = 3 / 5 := by simp [aux_decl_274, A]; norm_num
  have h_step_33311 : aux_decl_274 1 = 3 / 5 := by simp [aux_decl_274, A]; norm_num
  have h_step_36755 : aux_decl_274 2 = 4 / 5 := by simp [aux_decl_274, A]; norm_num
  rw [Fin.sum_univ_three, h_step_10728, h_step_33311, h_step_36755, ← MeasureMatrixNs49.zmod_eq_of_finset_lem E X hX] at hreg
  set Q : ℝ := 4 * S 2 + 3 * S 1 + 3 * S 0 with hQ
  have hsum : (ϖ : ℝ) * (-Q - (3 * m + aux_sym_7357.aux_decl_302 sc 5)) ≤
      aux_sym_6129 (aux_sym_10033.aux_decl_664 R (ϖ • (aux_sym_5578 0).Y X)) aux_sym_6050 + aux_sym_6129 (aux_sym_10033.aux_decl_664 R (ϖ • (aux_sym_5578 1).Y X)) aux_sym_6050 +
        aux_sym_6129 (aux_sym_10033.aux_decl_664 R (ϖ • (aux_sym_5578 2).Y X)) aux_sym_6050 := by
    have e : (ϖ : ℝ) * (-Q - (3 * m + aux_sym_7357.aux_decl_302 sc 5)) =
        ((ϖ : ℝ) * (4 * -S 2) - ϖ * (m + aux_sym_7357.aux_decl_302 sc 5 / 3)) + ((ϖ : ℝ) * (3 * -S 1) - ϖ * (m + aux_sym_7357.aux_decl_302 sc 5 / 3)) +
          ((ϖ : ℝ) * (3 * -S 0) - ϖ * (m + aux_sym_7357.aux_decl_302 sc 5 / 3)) := by
      rw [hQ]; ring
    rw [e]
    linarith
  have hC : (-Q - (3 * m + aux_sym_7357.aux_decl_302 sc 5)) / 3 ≤ h_step_11665 := by
    have e : (-Q - (3 * m + aux_sym_7357.aux_decl_302 sc 5)) / 3 = ((3 : ℝ) * ϖ)⁻¹ * ((ϖ : ℝ) * (-Q - (3 * m + aux_sym_7357.aux_decl_302 sc 5))) := by
      field_simp
    rw [e]
    calc ((3 : ℝ) * ϖ)⁻¹ * ((ϖ : ℝ) * (-Q - (3 * m + aux_sym_7357.aux_decl_302 sc 5)))
        ≤ ((3 : ℝ) * ϖ)⁻¹ * (aux_sym_6129 (aux_sym_10033.aux_decl_664 R (ϖ • (aux_sym_5578 0).Y X)) aux_sym_6050 + aux_sym_6129 (aux_sym_10033.aux_decl_664 R (ϖ • (aux_sym_5578 1).Y X)) aux_sym_6050 +
          aux_sym_6129 (aux_sym_10033.aux_decl_664 R (ϖ • (aux_sym_5578 2).Y X)) aux_sym_6050) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ h_step_11665 := hA
  have hL : 0 ≤ Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) := by
    have h := Real.log_natCast_nonneg (4 * ((m + 1) * κ))
    push_cast at h ⊢
    exact h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : (3 : ℝ) * m ≤ 10 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) := by nlinarith
  rw [h_step_22721]
  linarith

end aux_sym_10207.Filter
