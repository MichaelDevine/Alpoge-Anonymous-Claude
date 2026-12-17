module

public import Proofs.General.AuxModule148

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs3052

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs214

open Classical in
theorem card_sum_le_of_prime_lem {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}
    (h_step_3053 : ∀ t, auxDef_10122 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η)
    {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) {D : ℕ} (hD : 0 < D) (h_step_15859 : η ≤ 1 / D)
    (p n : ℕ) [Fact p.Prime] (aux_sym_11025 : k ≤ n) {T : Type} [Fintype T] [DecidableEq T] (τ : T)
    (A : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D → T → ℕ → ℝ → ℝ≥0)
    (hA : ∀ x, (x.1.2, x.2) ∈ finsetDef_340 k r D (64 * k) → A x τ = aux_sym_9270 f h η x.1.1)
    (hA₀ : ∀ x τ', (x.1.2, x.2) ∈ finsetDef_340 k r D (64 * k) → τ' ≠ τ →
      A x τ' = aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun _ => 0) h η)
    (hA₁ : ∀ x τ', (x.1.2, x.2) ∉ finsetDef_340 k r D (64 * k) →
      A x τ' = aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k)
        (auxDef_8707 (n := k) f h η r h x.1.1 (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) h η n)) h η) :
    ∑ x : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) × T, aux_sym_9833.Cone.aux_sym_6029 p n
        (slice D (64 * k) (auxDef_8707 (n := k) f h η r h x.1.1.1
          (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2) (A x.1 x.2) ≤
      (N : ℝ) * k * M * (r + 1) * Fintype.card T * 4 * k := by
  classical
  have hz : expNnrealFinsetDef_2 (0 : ℕ → ℝ → ℝ≥0) h η n = fun _ => 0 := by
    funext k'
    simp only [expNnrealFinsetDef_2]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ aux_sym_3246
    have hlt : h * Real.exp (k' * η) < h * Real.exp ((k' + 1) * η) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hh
    have h1 := aux_sym_3246 _ hlt le_rfl
    simp at h1
  have hnn : ∀ a b : ℕ → ℝ → ℝ≥0, 0 ≤ aux_sym_9833.Cone.aux_sym_6029 p n a b := fun a b =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have aux_sym_6294 : ∀ a : ℕ → ℝ → ℝ≥0, aux_sym_9833.Cone.aux_sym_6029 p n a a = 0 := fun a =>
    Finset.sum_eq_zero fun _ _ => by simp [aux_sym_4249.AuxNs4096.aux_decl_804]
  have h_step_12338 : ∀ (x : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) (τ' : T),
      aux_sym_9833.Cone.aux_sym_6029 p n (slice D (64 * k) (auxDef_8707 (n := k) f h η r h x.1.1
          (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) (A x τ') ≤
        aux_sym_9833.Cone.aux_sym_6029 p n (slice D (64 * k) (auxDef_8707 (n := k) f h η r h x.1.1
          (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2)
          (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h x.1.1
            (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) h η n)) h η) := by
    intro x τ'
    by_cases hx : (x.1.2, x.2) ∈ finsetDef_340 k r D (64 * k)
    · have hx' := hx
      simp only [finsetDef_340, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      obtain ⟨hi, hα, hα'⟩ := hx'
      by_cases ht : τ' = τ
      · rw [if_pos ht, ht, hA x hx,
          aux_eq_lem_5093 f h_step_3053 hβ₀ hh hη hr x.1.1 x.1.2 hi (by positivity) hD _ hα hα', aux_sym_6294]
        exact hnn _ _
      · rw [if_neg ht, hA₀ x τ' hx ht,
          aux_eq_zero_lem_1190 f h_step_3053 hβ₀ hh hη hr x.1.1 x.1.2 hi (by positivity) hD _ hα, hz]
    · rw [hA₁ x τ' hx]
  calc _ ≤ ∑ x : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) × T, aux_sym_9833.Cone.aux_sym_6029 p n
          (slice D (64 * k) (auxDef_8707 (n := k) f h η r h x.1.1.1
            (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2)
          (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h x.1.1.1
            (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2) h η n)) h η) :=
        Finset.sum_le_sum fun x _ => h_step_12338 x.1 x.2
    _ = ∑ y : (Fin N × Fin k × Fin M) × Fin (r + 1), ∑ τ' : T, ∑ α : Fin D, aux_sym_9833.Cone.aux_sym_6029 p n
          (slice D (64 * k) (auxDef_8707 (n := k) f h η r h y.1 (if τ' = τ then y.2 else Fin.rev y.2)) α)
          (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h y.1
            (if τ' = τ then y.2 else Fin.rev y.2)) α) h η n)) h η) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ ≤ ∑ _y : (Fin N × Fin k × Fin M) × Fin (r + 1), ∑ h_step_14530 : T, (4 * k : ℝ) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun τ' _ => ?_
        exact (Fin.sum_univ_eq_sum_range (fun a : ℕ => aux_sym_9833.Cone.aux_sym_6029 p n
          (slice D (64 * k) (auxDef_8707 (n := k) f h η r h y.1 (if τ' = τ then y.2 else Fin.rev y.2)) a)
          (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (expNnrealFinsetDef_2 (slice D (64 * k) (auxDef_8707 (n := k) f h η r h y.1
            (if τ' = τ then y.2 else Fin.rev y.2)) a) h η n)) h η)) D).le.trans
          (finset_sum_le_of_prime_lem_4 f h_step_3053 hβ₀ hh hη hr hk y.1 _ hD h_step_15859 p n aux_sym_11025).1
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end aux_sym_10207.AuxNs214.AuxNs3052
