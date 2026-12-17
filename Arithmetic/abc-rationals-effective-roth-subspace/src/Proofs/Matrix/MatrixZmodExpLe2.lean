import Proofs.Metric.ZmodDistNnreal5
import Proofs.General.AuxLemmas1326
import Proofs.General.AuxLemmas1340

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs6801

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

private lemma exp_le_of_log_lem_2 {P : ℕ} (hP : 0 < P) (n : ℕ) {l : ℝ} (h : Real.log P ≤ l) :
    (P : ℝ) ^ n ≤ Real.exp (n * l) := by
  rw [← Real.exp_log (Nat.cast_pos.2 hP), ← Real.exp_nat_mul]
  gcongr

def expSumDef_6 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (z : σ → ℝ) (π : ℝ),
    measureDef_6 Z z π → aux_decl_738 S Z (π + ∑ α, 2 * Real.exp (n * S.fld_2324 - z α)) 0

theorem aux_lem_5819 : expSumDef_6 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_11635, h_step_33646, -⟩ := aux_lem_26229
  intro A d n S σ _ _ Z z π aux_sym_5944
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  obtain ⟨E, hE⟩ := h_step_33646 _ Z _ aux_sym_5944.1 (h_step_11635 Z z π aux_sym_5944 _ hq)
  refine ⟨E, hE.1, hE.2.trans ?_⟩
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact exp_le_of_log_lem_2 P.2.pos n (S.log_fld_30 P hP).2

def expDef_22 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    aux_decl_738 S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        aux_decl_738 S (auxDef_9074 Z α γ β χ) p (m + 2 * T)

theorem aux_lem_30664 : expDef_22 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_14868, -⟩ := aux_lem_26229
  obtain ⟨-, -, -, -, -, -, -, h_step_30786, hAnd, -, -, -, -, h_step_14113, -⟩ := aux_lem_15950
  intro A d n S σ _ _ Z p m α γ β χ T aux_sym_5944 hαγ hβ hT
  refine h_step_30786 S _ _ _ _ (hAnd S _ _ _ _ aux_sym_5944 (h_step_14113 S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, h_step_14868 _ Z E p α γ β χ hE hαγ hu⟩

def matrixZmodSumDef_5 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → auxDef_3536) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    aux_decl_738 S Z p m →
        S.AuxNs6862 m'
        (fun P => Function.Surjective (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    aux_decl_738 S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

theorem aux_lem_29415 : matrixZmodSumDef_5 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_40869, -⟩ := aux_lem_26229
  obtain ⟨-, -, -, -, -, -, -, h_step_30786, hAnd, -⟩ := aux_lem_15950
  intro A d n S σ _ _ τ _ _ Z p m m' M aux_sym_5944 hM
  refine h_step_30786 S _ _ _ _ (hAnd S _ _ _ _ aux_sym_5944 hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  let Φ := (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom
  refine ⟨_, h_step_40869 _ Z E p _ Φ hE hs fun ω => ?_⟩
  funext β
  simp [Φ, Matrix.mulVec, dotProduct]

private lemma exp_sum_le_of_log_lem {σ : Type} [Fintype σ] {n : ℕ} {J t : ℝ} {z : σ → ℝ}
    (aux_sym_5952 : 20 ≤ J) (aux_sym_5417 : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (hz : ∀ α, t ^ 2 ≤ z α)
    (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * (11 * t) - z α) ≤ J⁻¹ := by
  have h_step_35628 : 0 < J := by linarith
  have h_step_53267 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have h_step_12338 (α : σ) : 2 * Real.exp (n * (11 * t) - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    rw [← Real.exp_log (pow_pos h_step_35628 3), ← Real.exp_neg]
    gcongr
    rw [Real.log_pow]
    push_cast
    nlinarith [hz α, mul_nonneg (h_step_53267.trans aux_sym_5417) (by linarith : (0 : ℝ) ≤ t - 11 * n - 20)]
  calc ∑ α, 2 * Real.exp (n * (11 * t) - z α)
      ≤ Fintype.card σ * (2 * (J ^ 3)⁻¹) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun α _ => h_step_12338 α
        rwa [Finset.card_univ, nsmul_eq_mul] at h
    _ ≤ J * (2 * (J ^ 3)⁻¹) := by gcongr
    _ = 2 / J * J⁻¹ := by field_simp
    _ ≤ J⁻¹ := mul_le_of_le_one_left (by positivity) ((div_le_one h_step_35628).2 (by linarith))

def cardDef_127 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → auxDef_3536) (z : σ → ℝ) (π : ℝ),
    CardStruct S b J t → LogStruct7 n b C S.aux_sym_9884 J t → measureDef_6 Z z π → (∀ α, t
        ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    aux_decl_738 S Z (π + J⁻¹) 0

theorem aux_lem_12775 : cardDef_127 := by
  intro A d n S σ _ _ b C J t Z z π hS aux_sym_9862 aux_sym_5944 hz hcard
  have hsum := exp_sum_le_of_log_lem aux_sym_9862.fld_979 aux_sym_9862.aux_sym_1586 aux_sym_9862.fld_2889.2.1 hz hcard
  rw [← hS.fld_2324] at hsum
  obtain ⟨B, hB, hE⟩ := aux_lem_5819 S Z z π aux_sym_5944
  refine ⟨B, hB, fun P hP h_step_55255 => ?_⟩
  obtain ⟨E, hE⟩ := hE P hP h_step_55255
  exact ⟨E, hE.1, hE.2.trans (by linarith)⟩

end aux_sym_4781.AuxNs6801
