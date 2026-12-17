module

public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureMatrixZmodEq16
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasurableMeasureIntegrable65

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs4769
open aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

namespace MeasureMatrixNs12

theorem aux_lem_6177 (g : aux_sym_6503) {m n : ℕ} (hmn : m ≤ n) (i₀ kl aux_sym_2565 : ℕ) (α : AuxStruct196 1 m) :
    aux_sym_9833.AuxNs5949 n (AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 α) := by
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · unfold AuxNs77.nnrealFinsetIndicatorDef_8
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul ((measurable_const.indicator measurableSet_Ioc))
  · refine ⟨∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565), ((m : ℝ≥0) + 1), fun j μ => ?_⟩
    unfold AuxNs77.nnrealFinsetIndicatorDef_8
    refine Finset.sum_le_sum fun i _ => ?_
    have hind : (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
      by_cases h : μ ∈ g.aux_sym_2084 i <;> simp [h]
    have hc : (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤
        (m : ℝ≥0) + 1 := by
      split_ifs
      · calc ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) ≤ ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) := by
              rcases Nat.eq_zero_or_pos m with h0 | h0
              · simp [h0]
              · exact div_le_self (by positivity) (by
                  have : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast h0
                  calc (1 : ℝ≥0) ≤ m := this
                    _ ≤ 5 * m := by nlinarith)
          _ ≤ (m : ℝ≥0) + 1 := by
              have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
              exact this.trans (le_add_of_nonneg_right zero_le_one)
      · exact le_add_of_nonneg_left (by positivity)
      · positivity
    calc _ ≤ ((m : ℝ≥0) + 1) * 1 := mul_le_mul' hc hind
      _ = _ := mul_one _
  · unfold AuxNs77.nnrealFinsetIndicatorDef_8
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    split_ifs with h1
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
    all_goals first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · funext μ
    unfold AuxNs77.nnrealFinsetIndicatorDef_8
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : m - (α.2 : ℕ) - j = 0 := by omega
    have h2 : ¬ j < m := by omega
    simp [h1, h2]

theorem aux_le_lem_10403 (g : aux_sym_6503) {m : ℕ} (i₀ kl aux_sym_2565 : ℕ) (α : AuxStruct196 1 m) (j : ℕ) (μ : ℝ) :
    AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 α j μ ≤ 1 := by
  have hcf : ∀ i, (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
    intro i
    split_ifs
    · refine div_le_one_of_le₀ ?_ (zero_le)
      have h1 : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by
        exact_mod_cast (by omega : m - (α.2 : ℕ) - j ≤ m)
      exact h1.trans (le_mul_of_one_le_left (zero_le) (by norm_num))
    · exact le_rfl
    · exact zero_le_one
  by_cases hμ : ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565), μ ∈ g.aux_sym_2084 i
  · obtain ⟨i, hi, h_step_27829⟩ := hμ
    unfold AuxNs77.nnrealFinsetIndicatorDef_8
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem h_step_27829, Pi.one_apply, mul_one]
      exact hcf i
    · intro b _ hb
      have : μ ∉ g.aux_sym_2084 b := fun h => Set.disjoint_left.mp (g.aux_lem_23971 hb) h h_step_27829
      rw [Set.indicator_of_notMem this, mul_zero]
    · intro h
      exact absurd hi h
  · have h0 : AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 α j μ = 0 := by
      unfold AuxNs77.nnrealFinsetIndicatorDef_8
      refine Finset.sum_eq_zero fun i hi => ?_
      have : μ ∉ g.aux_sym_2084 i := fun h => hμ ⟨i, hi, h⟩
      rw [Set.indicator_of_notMem this, mul_zero]
    rw [h0]
    exact zero_le_one

end MeasureMatrixNs12

theorem nnreal_le_of_log_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (g : aux_sym_6503) {m : ℕ} (hmn : m ≤ sc.n)
    (hm : (5 * m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ)) (i₀ kl aux_sym_2565 : ℕ) {N₁ : ℕ} [NeZero N₁]
    (aux_sym_7561 : ∀ α : Unit × Fin (m + 1), w.AuxNs3805 sc N₁ (AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), α.2)))
    (hN : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁) (h_step_8977 : Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    auxDef_258 sc (sc.τ / sc.T) (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (aux_sym_7561 α).toAuxStruct96.toAuxStruct302))
      (fun P E => if h : 7 ≤ (P : ℕ) then aux_sym_9833.Cone.aux_decl_413 (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), i)) (fun o i => E o ((), i)) else 0)
      (aux_sym_7357.aux_decl_302 sc 6) ∧
    AuxNs207.AuxNs243 (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (aux_sym_7561 α).toAuxStruct96.toAuxStruct302)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc' : ((5 * m : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have hnm : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hst : ∀ α : Unit × Fin (m + 1), aux_sym_9833.AuxNs5949 sc.n (AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), α.2)) :=
    fun α => MeasureMatrixNs12.aux_lem_6177 g hmn i₀ kl aux_sym_2565 _
  obtain ⟨h_step_45126, aux_sym_8683⟩ := aux_sym_86.AuxNs4733.of_log_nnreal_lem_2 (w := w) (Φ := Unit) (r := m) aux_sym_9897 N₁ (5 * m : ℝ≥0) hc'
    (a' := fun α => AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), α.2)) hst
    (fun α j μ => MeasureMatrixNs12.aux_le_lem_10403 g i₀ kl aux_sym_2565 _ j μ) aux_sym_7561 hnm hN (fun _ => h_step_8977)
  refine ⟨?_, aux_sym_8683⟩
  intro X hX
  refine AuxNs26.AuxNs6603.mono sc.ω (h_step_45126 X hX) le_rfl fun P _ h E hE h_step_52888 => ?_
  have key : (if h : 7 ≤ (P : ℕ) then aux_sym_9833.Cone.aux_decl_413 (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), i)) (fun o i => E o ((), i)) else 0) =
      (5 * m : ℝ≥0) • aux_sym_86.aux_sym_8110 P sc.n (fun (φ : Unit) (l : Fin (m + 1)) =>
        AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), (φ, l).2)) E (some 0) := by
    unfold aux_sym_86.aux_sym_8110
    split_ifs with h7
    · rw [Finset.univ_unique, aux_eq_lem_1467]
      have h_step_50981 : AuxNs2909 fun o (l : Fin (m + 1)) => E o ((), l) :=
        AuxNs2909.aux_sym_89 (E := fun α o => E o α) hE (i := fun l : Fin (m + 1) => ((), l))
          fun a b hab => congrArg Prod.snd hab
      have e0 : zmodDef_159 (w.sys P h7) sc.n (fun l => AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), l))
          (fun o l => E o ((), l)) (some 0) =
          aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) sc.n (fun l => AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), l))
            (fun o l => E o ((), l)) := by
        simp only [zmodDef_159, zmodDef_34, aux_sym_8814, Int.cast_zero, aux_eq_lem_9915, Matrix.one_mulVec]
      rw [e0]
      exact aux_sym_9833.Cone.eq_of_nnreal_lem_142 (w.sys P h7) (fun i => hst ((), i)) _ h_step_50981
    · rw [aux_sym_10020.eq_zero_of_nnreal_lem]
  beta_reduce
  rw [key]
  exact h E hE h_step_52888

end aux_sym_10207.aux_sym_142.AuxNs4769
