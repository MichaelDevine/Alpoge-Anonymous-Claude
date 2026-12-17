module

public import Proofs.Galois.GaloisNumberFieldAlgHom17

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace aux_sym_10207.GaloisNumberFieldNs48

open aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {E : AuxNs3964 L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}

theorem eq_zero_of_alg_hom_lem_47 (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hj : E.aux_sym_3794 j = ∅) :
    E.flat a₀ (S k) τ j = 0 := by
  simp [AuxNs3964.flat, hj]

theorem log_le_of_alg_hom_lem (h : AlgHomExpLogStruct E a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ E.aux_sym_3794 j) : (E.flat a₀ (S k) τ j : ℝ) ≤ S k τ (Real.log (a₀ / μ)) := by
  have hb : BddBelow ((fun μ => S k τ (Real.log (a₀ / μ))) '' E.aux_sym_3794 j) :=
    ⟨0, by rintro _ ⟨μ', -, rfl⟩; exact h.nonneg _ _ _⟩
  have h0 : 0 ≤ sInf ((fun μ => S k τ (Real.log (a₀ / μ))) '' E.aux_sym_3794 j) :=
    Real.sInf_nonneg (by rintro _ ⟨μ', -, rfl⟩; exact h.nonneg _ _ _)
  exact (Nat.floor_le h0).trans (csInf_le hb ⟨μ, hμ, rfl⟩)

theorem le_of_alg_hom_log_lem (h : AlgHomExpLogStruct E a₀ S n J) {M : ℝ} (aux_sym_7333 : 0 ≤ M)
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.aux_sym_7328 + 1), ∑ k, S k (E.aux_sym_2504 ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : (E.flat a₀ (S k) τ j : ℝ) ≤ M := by
  rcases (E.aux_sym_3794 j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
  · rw [eq_zero_of_alg_hom_lem_47 k τ j hj]
    simpa using aux_sym_7333
  · refine (log_le_of_alg_hom_lem h k τ j hμ).trans ?_
    have hnn : ∀ (i : ℕ) (k' : κ), 0 ≤ S k' (E.aux_sym_2504 ^ i * τ) (Real.log (a₀ / μ) + i * Real.log E.P) :=
      fun i k' => h.nonneg _ _ _
    have h1 : S k τ (Real.log (a₀ / μ)) ≤
        ∑ k', S k' (E.aux_sym_2504 ^ (0 : ℕ) * τ) (Real.log (a₀ / μ) + ((0 : ℕ) : ℝ) * Real.log E.P) := by
      have := Finset.single_le_sum (f := fun k' => S k' (E.aux_sym_2504 ^ (0 : ℕ) * τ)
        (Real.log (a₀ / μ) + ((0 : ℕ) : ℝ) * Real.log E.P)) (fun k' _ => hnn 0 k') (Finset.mem_univ k)
      simpa using this
    have h2 := Finset.single_le_sum (f := fun i : ℕ => ∑ k', S k' (E.aux_sym_2504 ^ i * τ)
      (Real.log (a₀ / μ) + (i : ℝ) * Real.log E.P))
      (fun i _ => Finset.sum_nonneg fun k' _ => hnn i k') (Finset.mem_range.2 (Nat.succ_pos E.aux_sym_7328))
    exact h1.trans (h2.trans (hM τ _))

theorem eq_zero_of_alg_hom_lem_13 (h : AlgHomExpLogStruct E a₀ S n J) {k k' : κ} (hk : k ≠ k') (τ : L ≃ₐ[ℚ] L) (j : ℕ)
    (hf : E.flat a₀ (S k) τ j ≠ 0) : E.flat a₀ (S k') τ j = 0 := by
  by_contra hf'
  rcases (E.aux_sym_3794 j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
  · exact hf (eq_zero_of_alg_hom_lem_47 k τ j hj)
  · have h1 : (1 : ℝ) ≤ S k τ (Real.log (a₀ / μ)) :=
      le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hf) (log_le_of_alg_hom_lem h k τ j hμ)
    have h_step_48525 : (1 : ℝ) ≤ S k' τ (Real.log (a₀ / μ)) :=
      le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hf') (log_le_of_alg_hom_lem h k' τ j hμ)
    rcases h.aux_sym_9193 k k' τ (Real.log (a₀ / μ)) hk with h0 | h0 <;> linarith

open Classical in
theorem aux_sym_2897 (h : AlgHomExpLogStruct E a₀ S n J) {M : ℝ}
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.aux_sym_7328 + 1), ∑ k, S k (E.aux_sym_2504 ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (V : (L ≃ₐ[ℚ] L) × ℕ) : (E.algHomFinsetSumDef_4 (fun τ j => ∑ k, E.flat a₀ (S k) τ j) V : ℝ) ≤ M := by
  have := AuxNs3964.finset_sum_le_of_alg_hom_lem h hM V
  unfold AuxNs3964.algHomFinsetSumDef_4
  push_cast
  rw [Finset.sum_comm]
  exact this

theorem finset_sum_eq_lem_28 {ι : Type} [DecidableEq ι] (aux_sym_7739 : κ → ι) (b : ι) {M : Type*} [AddCommMonoid M]
    (g : κ → M) : ∑ k ∈ Finset.univ.filter (fun k => aux_sym_7739 k = b), g k = ∑ k : {k // aux_sym_7739 k = b}, g k.1 :=
  Finset.sum_subtype _ (by simp) g

end aux_sym_10207.GaloisNumberFieldNs48
