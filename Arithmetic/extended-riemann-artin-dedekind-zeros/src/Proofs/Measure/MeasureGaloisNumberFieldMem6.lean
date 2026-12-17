module

public import Proofs.Measure.MeasureGaloisNumberField163
public import Proofs.Measure.MeasurableMeasureIntegralIff4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_10207.AuxNs214.AuxNs6437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs214

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs24

theorem sum_mem_of_nnreal_finset_lem_8 {n : ℕ} {σ : Type} (s : Finset σ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ i, AuxNs5949 n (a i)) :
    AuxNs5949 n (∑ i ∈ s, a i) := by
  have aux_sym_398 : ∀ m μ, (∑ i ∈ s, a i) m μ = ∑ i ∈ s, a i m μ := fun m μ => by
    simp only [Finset.sum_apply]
  refine ⟨fun m => ?_, ?_, fun m μ => ?_, fun m hm => ?_⟩
  · have e : (∑ i ∈ s, a i) m = fun μ => ∑ i ∈ s, a i m μ := funext (aux_sym_398 m)
    rw [e]
    exact Finset.measurable_sum _ fun i _ => (ha i).1 m
  · choose B hB using fun i => (ha i).2.1
    exact ⟨∑ i ∈ s, B i, fun m μ => by
      rw [aux_sym_398]
      exact Finset.sum_le_sum fun i _ => hB i m μ⟩
  · rw [aux_sym_398, aux_sym_398]
    exact Finset.sum_le_sum fun i _ => (ha i).2.2.1 m μ
  · funext μ
    rw [aux_sym_398, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [(ha i).2.2.2 m hm, Pi.zero_apply]

theorem aux_lem_26641 {g : ℤ → ℕ} {n : ℕ} {β₀ η : ℝ} (hη : 0 < η) (hle : ∀ τ, g τ ≤ n)
    (hsupp : ∀ τ, g τ ≠ 0 → 0 ≤ τ ∧ (τ + 1) * η ≤ β₀) : (aux_sym_2427.aux_decl_583 g).AuxNs149 n 0 ⌈β₀ / η⌉ := by
  refine ⟨fun τ a b hab => ?_, fun j τ => ?_, fun j τ hj => ?_, fun j τ aux_sym_8036 => ?_⟩
  · simp only [aux_sym_2427.aux_decl_583]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [aux_sym_2427.aux_decl_583]
    split_ifs <;> first | exact le_rfl | exact zero_le_one
  · simp only [aux_sym_2427.aux_decl_583]
    exact if_neg (by have := hle τ; omega)
  · have hg : g τ ≠ 0 := by
      intro h0
      apply aux_sym_8036
      simp only [aux_sym_2427.aux_decl_583, h0]
      exact if_neg (Nat.not_lt_zero _)
    obtain ⟨h0, h1⟩ := hsupp τ hg
    have h2 : ((τ : ℝ) + 1) ≤ β₀ / η := (le_div_iff₀ hη).2 h1
    have h3 : (((τ + 1 : ℤ)) : ℝ) ≤ ((⌈β₀ / η⌉ : ℤ) : ℝ) := by
      push_cast
      exact h2.trans (Int.le_ceil _)
    have h4 : τ + 1 ≤ ⌈β₀ / η⌉ := by exact_mod_cast h3
    exact ⟨h0, by omega⟩

end MeasureGaloisNs24

open MeasureGaloisNs24

theorem aux_sym_3905 {N k M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    aux_sym_9270 f h η β j μ = 0 ∨ aux_sym_9270 f h η β j μ = 1 := by
  unfold aux_sym_9270 aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583
  split_ifs <;> simp

theorem aux_le_lem_8368 (hW : aux_sym_9833.auxDef_5356) {ω : AuxNs26} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : AuxNs6111 ω n k f β₀ h η)
    {P : Nat.Primes} (hP : P ∈ ω.S) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) (aux_sym_8036 : aux_sym_9270 f h η β j μ ≠ 0) :
    μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ) ∧ h ≤ μ ∧ μ ≤ 1.4 * h := by
  obtain ⟨hh, hη, -, -, h_step_3053, hβ₀, h1, h_step_18055⟩ := hw
  obtain ⟨-, hS⟩ := h_step_3053 β.1
  have hμ : 0 < μ := by
    by_contra hμ
    apply aux_sym_8036
    simp [aux_sym_9270, aux_sym_2427.aux_sym_3831, hμ]
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log (μ / h) / η := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ⌈x⌉ - 1 := ⟨_, rfl⟩
  have hj : j < f β.1 τ - (β.2.1 : ℕ) := by
    by_contra hj
    apply aux_sym_8036
    simp only [aux_sym_9270, aux_sym_2427.aux_sym_3831, aux_sym_2427.aux_decl_583, if_pos hμ, ← hx, ← hτ]
    exact if_neg hj
  obtain ⟨h0, hle⟩ := hS τ (by omega)
  have hc : ((⌈x⌉ : ℤ) : ℝ) = (τ : ℝ) + 1 := by
    rw [hτ]
    push_cast
    ring
  have hxpos : 0 < x := Int.ceil_pos.1 (by omega)
  have h_step_19527 : x * η ≤ β₀ :=
    calc x * η ≤ ((⌈x⌉ : ℤ) : ℝ) * η := mul_le_mul_of_nonneg_right (Int.le_ceil x) hη.le
      _ = ((τ : ℝ) + 1) * η := by rw [hc]
      _ ≤ β₀ := hle
  have aux_sym_5417 : x * η = Real.log (μ / h) := by
    rw [hx]
    exact div_mul_cancel₀ _ hη.ne'
  have hq : 0 < μ / h := div_pos hμ hh
  have h_step_21294 : 0 < Real.log (μ / h) := aux_sym_5417 ▸ mul_pos hxpos hη
  have hgt : 1 < μ / h := by
    have e := Real.exp_lt_exp.2 h_step_21294
    rwa [Real.exp_zero, Real.exp_log hq] at e
  have h_step_27654 : h < μ := (one_lt_div hh).1 hgt
  have h_step_24143 : Real.log (μ / h) ≤ Real.log 1.4 := by
    have e := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.4 by norm_num)
    have e2 : (1 : ℝ) / 100 ≤ 1 - (1.4 : ℝ)⁻¹ := by norm_num
    linarith
  have aux_sym_10764 : μ / h ≤ 1.4 := (Real.log_le_log_iff hq (by norm_num)).1 h_step_24143
  have h_step_46294 : μ ≤ 1.4 * h := (div_le_iff₀ hh).1 aux_sym_10764
  have h_step_35345 := h_step_18055 P hP
  rw [hW.1]
  exact ⟨⟨by linarith, by linarith⟩, h_step_27654.le, h_step_46294⟩

theorem aux_le_lem_7375 {ω : AuxNs26} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : AuxNs6111 ω n k f β₀ h η) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    aux_sym_9270 f h η β j μ + nnrealSumDef_2 (n := k) f h η β.1 (j + 1) μ ≤ nnrealSumDef_2 (n := k) f h η β.1 j μ := by
  obtain ⟨-, -, -, -, h_step_3053, -⟩ := hw
  obtain ⟨hF, -⟩ := h_step_3053 β.1
  have hβ := β.2.1.isLt
  by_cases hμ : 0 < μ
  · simp only [aux_sym_9270, nnrealSumDef_2, Finset.sum_apply, aux_sym_2427.aux_sym_3831, aux_sym_2427.aux_decl_583, hμ, ↓reduceIte]
    generalize ⌈Real.log (μ / h) / η⌉ - 1 = τ
    have h_step_4180 := hF τ
    have split : ∀ x : Fin k, (if j < f β.1 τ - (x : ℕ) then (1 : ℝ≥0) else 0) =
        (if j + 1 < f β.1 τ - (x : ℕ) then 1 else 0) + (if f β.1 τ - (x : ℕ) = j + 1 then 1 else 0) := by
      intro x
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun x _ => split x, Finset.sum_add_distrib, add_comm]
    refine add_le_add le_rfl ?_
    split_ifs with hj
    · have hk : f β.1 τ - j - 1 < k := by omega
      have key : (1 : ℝ≥0) = (fun x : Fin k => if f β.1 τ - (x : ℕ) = j + 1 then (1 : ℝ≥0) else 0)
          ⟨f β.1 τ - j - 1, hk⟩ := by
        show (1 : ℝ≥0) = if f β.1 τ - (f β.1 τ - j - 1) = j + 1 then 1 else 0
        rw [if_pos (by omega)]
      exact le_trans (le_of_eq key) (Finset.single_le_sum
        (f := fun x : Fin k => if f β.1 τ - (x : ℕ) = j + 1 then (1 : ℝ≥0) else 0)
        (fun _ _ => zero_le) (Finset.mem_univ _))
    · exact zero_le
  · simp [aux_sym_9270, nnrealSumDef_2, Finset.sum_apply, aux_sym_2427.aux_sym_3831, hμ]

theorem aux_lem_16932 {ω : AuxNs26} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hw : AuxNs6111 ω n k f β₀ h η)
    (β : Fin N × Fin k × Fin M) : AuxNs5949 n (aux_sym_9270 f h η β) := by
  obtain ⟨-, hη, -, aux_sym_11025, h_step_3053, -⟩ := hw
  obtain ⟨hF, hS⟩ := h_step_3053 β.1
  exact aux_sym_2427.aux_lem_32991 (aux_lem_26641 hη (fun τ => by have := hF τ; omega)
    (fun τ aux_sym_8036 => hS τ (by omega))) h η

theorem aux_lem_13792 {ω : AuxNs26} {n k N : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hw : AuxNs6111 ω n k f β₀ h η)
    (t : Fin N) : AuxNs5949 n (nnrealSumDef_2 (n := k) f h η t) := by
  obtain ⟨-, hη, -, aux_sym_11025, h_step_3053, -⟩ := hw
  obtain ⟨hF, hS⟩ := h_step_3053 t
  exact sum_mem_of_nnreal_finset_lem_8 _ _ fun k' => aux_sym_2427.aux_lem_32991 (aux_lem_26641 hη (fun τ => by have := hF τ; omega)
    (fun τ aux_sym_8036 => hS τ (by omega))) h η

end aux_sym_10207.AuxNs214.AuxNs6437
