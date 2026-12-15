module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesBlockLogLt

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs1136

open ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {E : SchemesCurvesNs564 L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}

theorem artin_galois_eq_zero_lem_926 (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hj : E.artinGaloisDef_566 j = ∅) :
    E.flat a₀ (S k) τ j = 0 := by
  simp [SchemesCurvesNs564.flat, hj]

theorem log_le_lem_428 (h : CardLogExpStruct E a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ E.artinGaloisDef_566 j) : (E.flat a₀ (S k) τ j : ℝ) ≤ S k τ (Real.log (a₀ / μ)) := by
  have hb : BddBelow ((fun μ => S k τ (Real.log (a₀ / μ))) '' E.artinGaloisDef_566 j) :=
    ⟨0, by rintro _ ⟨μ', -, rfl⟩; exact h.nonneg _ _ _⟩
  have h0 : 0 ≤ sInf ((fun μ => S k τ (Real.log (a₀ / μ))) '' E.artinGaloisDef_566 j) :=
    Real.sInf_nonneg (by rintro _ ⟨μ', -, rfl⟩; exact h.nonneg _ _ _)
  exact (Nat.floor_le h0).trans (csInf_le hb ⟨μ, hμ, rfl⟩)

theorem artin_galois_le_of_log_sum_lem (h : CardLogExpStruct E a₀ S n J) {M : ℝ} (prop_fld_1538 : 0 ≤ M)
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.CoreArithmeticNs2718 + 1), ∑ k, S k (E.MatrixLinearNs718 ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : (E.flat a₀ (S k) τ j : ℝ) ≤ M := by
  rcases (E.artinGaloisDef_566 j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
  · rw [artin_galois_eq_zero_lem_926 k τ j hj]
    simpa using prop_fld_1538
  · refine (log_le_lem_428 h k τ j hμ).trans ?_
    have hnn : ∀ (i : ℕ) (k' : κ), 0 ≤ S k' (E.MatrixLinearNs718 ^ i * τ) (Real.log (a₀ / μ) + i * Real.log E.P) :=
      fun i k' => h.nonneg _ _ _
    have h1 : S k τ (Real.log (a₀ / μ)) ≤
        ∑ k', S k' (E.MatrixLinearNs718 ^ (0 : ℕ) * τ) (Real.log (a₀ / μ) + ((0 : ℕ) : ℝ) * Real.log E.P) := by
      have := Finset.single_le_sum (f := fun k' => S k' (E.MatrixLinearNs718 ^ (0 : ℕ) * τ)
        (Real.log (a₀ / μ) + ((0 : ℕ) : ℝ) * Real.log E.P)) (fun k' _ => hnn 0 k') (Finset.mem_univ k)
      simpa using this
    have h2 := Finset.single_le_sum (f := fun i : ℕ => ∑ k', S k' (E.MatrixLinearNs718 ^ i * τ)
      (Real.log (a₀ / μ) + (i : ℝ) * Real.log E.P))
      (fun i _ => Finset.sum_nonneg fun k' _ => hnn i k') (Finset.mem_range.2 (Nat.succ_pos E.CoreArithmeticNs2718))
    exact h1.trans (h2.trans (hM τ _))

theorem artin_galois_eq_zero_lem_136 (h : CardLogExpStruct E a₀ S n J) {k k' : κ} (hk : k ≠ k') (τ : L ≃ₐ[ℚ] L) (j : ℕ)
    (hf : E.flat a₀ (S k) τ j ≠ 0) : E.flat a₀ (S k') τ j = 0 := by
  by_contra hf'
  rcases (E.artinGaloisDef_566 j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
  · exact hf (artin_galois_eq_zero_lem_926 k τ j hj)
  · have h1 : (1 : ℝ) ≤ S k τ (Real.log (a₀ / μ)) :=
      le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hf) (log_le_lem_428 h k τ j hμ)
    have h_eq_hyp_8490 : (1 : ℝ) ≤ S k' τ (Real.log (a₀ / μ)) :=
      le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hf') (log_le_lem_428 h k' τ j hμ)
    rcases h.lin_indep_submodule_disjoint_exists_lem k k' τ (Real.log (a₀ / μ)) hk with h0 | h0 <;> linarith

open Classical in
theorem sum_le_of_log_lem (h : CardLogExpStruct E a₀ S n J) {M : ℝ}
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.CoreArithmeticNs2718 + 1), ∑ k, S k (E.MatrixLinearNs718 ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (V : (L ≃ₐ[ℚ] L) × ℕ) : (E.sumDef_312 (fun τ j => ∑ k, E.flat a₀ (S k) τ j) V : ℝ) ≤ M := by
  have := SchemesCurvesNs564.sum_le_of_log_lem_2 h hM V
  unfold SchemesCurvesNs564.sumDef_312
  push_cast
  rw [Finset.sum_comm]
  exact this

theorem artin_galois_eq_of_sum_lem_10 {ι : Type} [DecidableEq ι] (core_arithmetic_eq_lem_17920 : κ → ι) (b : ι) {M : Type*} [AddCommMonoid M]
    (g : κ → M) : ∑ k ∈ Finset.univ.filter (fun k => core_arithmetic_eq_lem_17920 k = b), g k = ∑ k : {k // core_arithmetic_eq_lem_17920 k = b}, g k.1 :=
  Finset.sum_subtype _ (by simp) g

end ArtinDedekindLSeries.ArtinGaloisNs1136
