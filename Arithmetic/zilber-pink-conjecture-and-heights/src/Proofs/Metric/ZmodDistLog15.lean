module
public import Proofs.Metric.ZmodDistLog16
public import Proofs.Finset.LogFinsetSum10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable (w : AuxNs1686) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

def zmodNnrealFinsetDef_5 (Ps : Finset Nat.Primes) (X : ∀ α, aux_sym_1797 → ZMod (q α)) (s : Nat.Primes → σ → ℝ≥0) :
    aux_sym_279.AuxNs3 w.A :=
  finsetDef_274 Ps fun P => aux_sym_4646 w.A.toAuxStruct53 (fun α => zmodDef_160 P (Ω α) (v α) (X α)) (s P)

theorem log_sqrt_le_of_zmod_lem (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, aux_sym_1797 → ZMod (q α)}
    (hX : AuxNs2909 fun ω α => X α ω) (Ps : Finset Nat.Primes) (s : Nat.Primes → σ → ℝ≥0) (aux_sym_3442 : Nat.Primes → ℝ)
    (hs : ∀ P α, (s P α : ℝ) ≤ aux_sym_3442 P) {z : ℝ} (hz : ∀ α, Real.log (q α) ≤ z) :
    distSumDef (zmodNnrealFinsetDef_5 w (Ω := Ω) (v := v) Ps X s) ≤
      ∑ P ∈ Ps, Real.log P * (aux_sym_3442 P * Real.sqrt (Fintype.card σ * z)) := by
  unfold zmodNnrealFinsetDef_5
  refine sum_le_of_finset_lem_30 _ _ fun P hP => ?_
  have h1 := dist_card_le_of_zmod_lem_7 w hq hX P (s P) (hs P) hz
  rw [(w.A.pl P).dist_eq_lem_21] at h1
  have h2 : aux_sym_2804 (aux_sym_4646 w.A.toAuxStruct53 (fun α => zmodDef_160 P (Ω α) (v α) (X α)) (s P)).aux_sym_2728 ≤
      |aux_sym_3442 P| * Real.sqrt (Fintype.card σ * z) := by
    have h3 := Real.abs_le_sqrt (h := h1)
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at h3
    exact le_trans (le_abs_self _) h3
  rcases isEmpty_or_nonempty σ with he | aux_sym_8036
  · have h0 : (Fintype.card σ : ℝ) = 0 := by simp
    rw [h0, zero_mul, Real.sqrt_zero, mul_zero] at h2 ⊢
    exact h2
  · obtain ⟨α₀⟩ := aux_sym_8036
    have hM : 0 ≤ aux_sym_3442 P := le_trans (NNReal.coe_nonneg _) (hs P α₀)
    rwa [abs_of_nonneg hM] at h2

theorem log_nnreal_le_of_zmod_lem_2 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (aux_sym_1797 → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, AuxNs2909 X → (S α X).aux_sym_181 = 0) {X : ∀ α, aux_sym_1797 → ZMod (q α)}
    (hX : AuxNs2909 fun ω α => X α ω) (Ps : Finset Nat.Primes) (s : Nat.Primes → σ → ℝ≥0)
    (aux_sym_3442 : Nat.Primes → ℝ≥0) (hs : ∀ P α, s P α ≤ aux_sym_3442 P) (r : ℕ) (hr : 1 ≤ r) {T τ σ₀ κ₁ κ₂ : ℝ}
    (hT : ∀ P ∈ Ps, ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ P ∈ Ps, ∀ α, (P : ℝ) / Ω α ≤ τ)
    (h_step_38468 : τ ≤ 1 / 4) (hnorm : ∀ α, aux_sym_2804 (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ P ∈ Ps, ∀ α (Δ : Type) [Fintype Δ] (Z : aux_sym_1797 → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ (2 * r : ℕ) * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (aux_sym_76 (X α) (κ ∘ Z)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) (S α (X α) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : aux_sym_1797 → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ aux_sym_6129 (S α (X α)) (aux_sym_9505 w.A.toAuxStruct53 Z))
    (h_step_19489 : ∀ α, aux_sym_6129 (S α (X α)) (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (v α) (X α))) ≤ κ₂) :
    aux_sym_2836 (zmodNnrealFinsetDef_5 w (Ω := Ω) (v := v) Ps X s) (aux_sym_4518 Finset.univ (fun α => S α (X α)) ⊞₂
             ((2 * r : ℕ) : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω)) -
        2 * aux_sym_2836 (zmodNnrealFinsetDef_5 w (Ω := Ω) (v := v) Ps X s)
          ((r : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω)) ≤
      ∑ P ∈ Ps, Real.log P * (∑ α, (s P α : ℝ) * Real.log P +
        aux_sym_3442 P * (Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * aux_sym_2300 (2 * τ) T))) +
        2 * aux_sym_2804 (aux_sym_4518 Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω)).aux_sym_2728) := by
  classical
  unfold aux_sym_2836 zmodNnrealFinsetDef_5
  rw [eq_of_finset_lem_71, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun P hP => ?_
  rw [eq_of_finset_lem_337 _ hP]
  set t : σ → ℝ≥0 := fun α => s P α / aux_sym_3442 P with h_step_40009
  have hst : s P = aux_sym_3442 P • t := by
    funext α
    simp only [h_step_40009, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne (aux_sym_3442 P) 0 with h0 | h0
    · have h := hs P α
      rw [h0] at h ⊢
      simpa using le_antisymm h zero_le
    · rw [mul_div_cancel₀ _ h0]
  have aux_sym_799 : ∀ α, t α ≤ 1 := fun α => div_le_one_of_le₀ (hs P α) zero_le
  have aux_sym_10764 := log_nnreal_le_of_zmod_lem w hq S hS hS0 hX P (s P) t (aux_sym_3442 P) hst aux_sym_799 r hr (hT P hP) (hτ P hP) h_step_38468 hnorm
    (hshift P hP) hpos h_step_19489
  have aux_sym_8976 := log_sum_le_of_zmod_lem w hq hX P (s P) (r : ℝ≥0)
  have aux_sym_5417 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have e : ∑ α, (s P α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) =
      ∑ α, (s P α : ℝ) * Real.log P + 2 * ((r : ℝ≥0) : ℝ) * ∑ α, (s P α : ℝ) * Real.log (v α) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    push_cast
    ring
  rw [e] at aux_sym_10764
  have h1 := mul_le_mul_of_nonneg_left aux_sym_10764 aux_sym_5417
  have h2 := mul_le_mul_of_nonneg_left aux_sym_8976 aux_sym_5417
  nlinarith [h1, h2]

end aux_sym_9833
