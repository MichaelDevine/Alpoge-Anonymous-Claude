import Proofs.Measure.MeasureMatrixDetDefs3
import Proofs.Matrix.MatrixDetFinsetEq2
import Proofs.Measure.MeasureEventuallyFilter10
import Proofs.Measure.MeasureIntegrableIntegralLe2
import Proofs.Measure.MeasureFilterDistEqZero2

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs3552

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4781.AuxNs6801

private theorem finset_sum_eq_of_nnreal_lem_6 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    aux_sym_127 n κ a = κ * ∑ l ∈ Finset.range n, (aux_sym_5807 a l : ℝ) := by
  simp only [AuxNs1028.aux_sym_127, AuxNs1028.aux_sym_5807, NNReal.coe_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : (Finset.range n).filter (· ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp only [apply_ite NNReal.toReal, NNReal.coe_zero, mul_ite, mul_zero, ← Finset.sum_filter,
    this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

def nnrealDef_194 : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → aux_sym_437 a a' →
    0 ≤ aux_sym_127 n κ a - aux_sym_127 n κ a' ∧ aux_sym_127 n κ a - aux_sym_127 n κ a' ≤ n * κ

theorem aux_lem_29910 : nnrealDef_194 := by
  intro n κ a a' hκ hi
  simp only [finset_sum_eq_of_nnreal_lem_6]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg fun l _ ↦ sub_nonneg.2 (mod_cast (hi l).1)), ?_⟩
  calc κ * ∑ l ∈ Finset.range n, ((aux_sym_5807 a l : ℝ) - aux_sym_5807 a' l)
      ≤ κ * ∑ _l ∈ Finset.range n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
          sub_le_iff_le_add'.2 (mod_cast (hi l).2.1)) hκ
    _ = n * κ := by simp [mul_comm]

def auxDef_10734 : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_3536} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : AuxNs6612 Z α γ y ρ k N H π') {d : AuxNs273 A} {n : ℕ}
        (S : AuxNs2854 d n) (s : ℤ × ℤ),
    A.AuxNs1526 y → F.AuxNs331 s → A.AuxNs1526 (F.aux_decl_154 s) ∧ aux_sym_10033.AuxNs2652 (F.aux_decl_154 s) (k * ρ) ∧
        (F.aux_decl_154 s).aux_sym_181 = k * y.aux_sym_181 ∧
      d.D (F.aux_decl_154 s) ≤ F.logDef_41 S + (k * ρ : ℝ) ^ 2 * ht s

theorem aux_lem_3292 : auxDef_10734 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have hoff := aux_lem_2138 F s hs
  have hR : F.aux_sym_2742.aux_sym_5734 = k * ρ := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, F.aux_sym_3438]
  have hz : ∀ v, F.aux_sym_2742.z v = A.aux_sym_192 (F.translation v) y := F.fld_1619
  refine ⟨aux_sym_279.aux_lem_29929 F.aux_sym_2742.toAuxStruct29 F.aux_sym_2742.fin (aux_sym_154 s), hR ▸ AuxNs4796.aux_lem_3719 F.aux_sym_2742 hoff,
    ?_, ?_⟩
  · simp [AuxNs6612.aux_decl_154, AuxNs4796.sum_eq_lem_765 F.aux_sym_2742 hoff, hz, AuxStruct53.aux_eq_lem_14757]
  · have h := S.aux_sym_9712.fld_2069 F.aux_sym_2742 s hs.1 hoff
    simp only [hz, d.aux_eq_lem_5493 _ hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hR, F.aux_sym_7207] at h
    simp only [AuxNs6612.aux_decl_154, AuxNs6612.logDef_41]
    push_cast at h ⊢
    linarith

private theorem finset_sum_mem_lem_18 {A : aux_sym_279} {σ : Type} [DecidableEq σ] {Z : σ → auxDef_3536} {α γ :
    σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : AuxNs6612 Z α γ y ρ k N H π')
    (s : ℤ × ℤ) (hs : F.aux_sym_2742.aux_sym_10349 (aux_sym_154 s)) :
    aux_sym_2804 (F.aux_decl_154 s).aux_sym_2728 ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.aux_sym_2742.aux_sym_5734), aux_sym_3844.aux_sym_6360 (F.aux_sym_2742.aux_decl_973 (e + 1)) -
        (2 * F.aux_sym_2742.aux_sym_5734 + 1) * ∑ v, (F.aux_sym_2742.z v).aux_sym_181 - F.aux_sym_2742.aux_sym_5734 * (F.aux_sym_2742.aux_sym_5734 + 1) * A.M.aux_sym_127 -
        (∑ v, (F.aux_sym_2742.z v).aux_sym_181) ^ 2 := by
  have hlg := aux_sym_10033.AuxStruct29.finset_sum_mem_lem_51 F.aux_sym_2742.toAuxStruct29 hs.1
  have h_step_47938 := aux_sym_10033.AuxStruct29.sum_eq_lem_765 F.aux_sym_2742.toAuxStruct29 hs.1
  rw [aux_sym_10033.AuxStruct29.aux_eq_lem_13012 F.aux_sym_2742.toAuxStruct29 hs] at hlg h_step_47938
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
  rw [aux_sym_6440.aux_eq_lem_10909 hm, AuxNs6612.aux_decl_154, h_step_47938]
  linarith

def auxDef_4174 : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_3536} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : AuxNs6612 Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.AuxNs331 s →
        F.AuxNs331 s' → aux_sym_2804 (F.aux_decl_154 s).aux_sym_2728 = aux_sym_2804 (F.aux_decl_154 s').aux_sym_2728

theorem aux_lem_32412 : auxDef_4174 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have h₀ : 0 ≤ aux_sym_2804 (F.aux_decl_154 s).aux_sym_2728 := dist_nonneg
  have h₀' : 0 ≤ aux_sym_2804 (F.aux_decl_154 s').aux_sym_2728 := dist_nonneg
  rw [← pow_left_inj₀ h₀ h₀' two_ne_zero, finset_sum_mem_lem_18 F s (aux_lem_2138 F s hs),
    finset_sum_mem_lem_18 F s' (aux_lem_2138 F s' hs')]

end aux_sym_4781.AuxNs3552
