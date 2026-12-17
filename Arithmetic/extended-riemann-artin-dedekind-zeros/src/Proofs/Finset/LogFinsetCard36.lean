module

public import Proofs.Measure.MeasureIntegralLogDefs
public import Proofs.Finset.FinsetCardOptionIff9

@[expose] public section

namespace aux_sym_10207.AuxNs404

open Real

variable {G : Type*} [Group G] [Fintype G]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

def optionDef_108 {K : Type} (g : K → ℕ → ℝ) : Option K → ℕ → ℝ
  | none => fun _ => 0
  | some t => g t

noncomputable def cardOptionSumDef_2 (aux_sym_7328 : ℕ → Type) (g : ∀ n, aux_sym_7328 n → ℕ → ℝ) (ρ : ∀ n, F → Option (aux_sym_7328 n)) :
    G → ℕ → ℕ → ℕ → ℝ :=
  fun _ _ n j => (Fintype.card F : ℝ)⁻¹ * ∑ y, optionDef_108 (g n) (ρ n y) j

open scoped Classical in
noncomputable def auxDef_5417 (η : ℝ) (aux_sym_7328 : ℕ → Type) (g : ∀ n, aux_sym_7328 n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (aux_sym_7328 n)) (aux_sym_5829 : ι → G) (num start : ι → ℕ) (i : ι) (y : F) : G → ℝ → ℝ :=
  fun τ u => if aux_sym_5829 i = τ then aux_sym_7892 η (optionDef_108 (g (num i)) (ρ (num i) y)) (start i) u else 0

theorem sum_eq_lem_912 {Y : Type} [Fintype Y] (η : ℝ) (ψ : Y → ℕ → ℝ) (c : ℝ) (s : ℕ) (u : ℝ) :
    c * ∑ y, aux_sym_7892 η (ψ y) s u = aux_sym_7892 η (fun j => c * ∑ y, ψ y j) s u := by
  unfold aux_sym_7892
  split_ifs <;> simp

theorem of_option_lem_49 (η : ℝ) (aux_sym_7328 : ℕ → Type) (g : ∀ n, aux_sym_7328 n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (aux_sym_7328 n)) (aux_sym_5829 : ι → G) (num start : ι → ℕ) (i : ι) :
    cardSumDef_3 (auxDef_5417 η aux_sym_7328 g ρ aux_sym_5829 num start i) =
      auxDef_6335 η (cardOptionSumDef_2 (G := G) aux_sym_7328 g ρ) aux_sym_5829 num start i := by
  classical
  funext τ u
  simp only [cardSumDef_3, auxDef_5417, auxDef_6335, cardOptionSumDef_2, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  split_ifs
  · exact sum_eq_lem_912 η _ _ _ _
  · simp

theorem sum_of_option_lem_3 (η : ℝ) (aux_sym_7328 : ℕ → Type) (g : ∀ n, aux_sym_7328 n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (aux_sym_7328 n)) (aux_sym_5829 : ι → G) (num start : ι → ℕ) :
    ∑ i, cardSumDef_3 (auxDef_5417 η aux_sym_7328 g ρ aux_sym_5829 num start i) =
      aux_decl_779 η (cardOptionSumDef_2 (G := G) aux_sym_7328 g ρ) aux_sym_5829 num start := by
  rw [sum_eq_lem_910]
  exact Finset.sum_congr rfl fun i _ => of_option_lem_49 η aux_sym_7328 g ρ aux_sym_5829 num start i

theorem of_log_option_lem (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {η β : ℝ} (hη : 0 < η)
    (hβ : β ≤ Real.log 2) (aux_sym_7328 : ℕ → Type) (g : ∀ n, aux_sym_7328 n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (aux_sym_7328 n)) (hg0 : ∀ n t (j : ℕ), β < ((j : ℝ) + 1) * η → g n t j = 0)
    (hgb : ∀ n t j, |g n t j| ≤ n) (aux_sym_5829 : ι → G) (num start : ι → ℕ) (e : ι → F)
    (he : Function.Injective e) :
    cardSumDef_10 (fun aux_sym_1303 => aux_sym_10207.integralPrimeLogDef_2 sh K0 T
        (sumDef_107 e (auxDef_5417 η aux_sym_7328 g ρ aux_sym_5829 num start) aux_sym_1303)) =
      aux_sym_10207.integralPrimeLogDef_2 sh K0 T (aux_decl_779 η (cardOptionSumDef_2 (G := G) aux_sym_7328 g ρ) aux_sym_5829 num start) := by
  classical
  have h_step_32885 : ∀ n (o : Option (aux_sym_7328 n)) (j : ℕ), β < ((j : ℝ) + 1) * η → optionDef_108 (g n) o j = 0 := by
    intro n o j hj
    cases o with
    | none => rfl
    | some t => exact hg0 n t j hj
  have h_step_4136 : ∀ n (o : Option (aux_sym_7328 n)) (j : ℕ), |optionDef_108 (g n) o j| ≤ n := by
    intro n o j
    cases o with
    | none => simp [optionDef_108]
    | some t => exact hgb n t j
  have hX : ∀ i y, AuxNs5212 (auxDef_5417 η aux_sym_7328 g ρ aux_sym_5829 num start i y) := by
    intro i y τ
    refine ⟨?_, num i, fun u => ?_⟩
    · unfold auxDef_5417
      split_ifs
      · exact measurable_lem_16 _ _ _
      · exact measurable_const
    · unfold auxDef_5417
      split_ifs
      · exact aux_le_lem_5552 (Nat.cast_nonneg _) (h_step_4136 _ _) _ _
      · simp
  have hA : ∀ i, ∃ A : ℝ, ∀ y τ v, auxDef_5417 η aux_sym_7328 g ρ aux_sym_5829 num start i y τ v ≠ 0 →
      A ≤ v ∧ v < A + β := by
    intro i
    refine ⟨(start i : ℝ) * η, fun y τ v aux_sym_6589 => ?_⟩
    unfold auxDef_5417 at aux_sym_6589
    split_ifs at aux_sym_6589
    · exact aux_le_lem_8823 hη (h_step_32885 _ _) aux_sym_6589
    · exact absurd rfl aux_sym_6589
  rw [← sum_of_option_lem_3]
  exact sum_of_log_lem_3 sh K0 T e he _ hX hβ hA

end aux_sym_10207.AuxNs404
