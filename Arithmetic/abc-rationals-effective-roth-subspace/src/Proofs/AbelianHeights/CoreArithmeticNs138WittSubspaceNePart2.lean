import Proofs.WittSubspace.CoreArithmeticNs138Matrix532Part2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem witt_subspace_ne_zero_lem_256 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hw : WittSubspaceNs940.LiesOver2 w q)
    :
    0 < WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := by
    have := (w.valuation_lt_one_iff_mem (K := L) (q : 𝓞 L)).2 hw.2
    simpa using this
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  have h2 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [WithZero.log_lt_iff_lt_exp h0]; simpa using h1
  simp only [WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6]
  omega

private theorem abelian_heights_le_of_prime_spectrum_val_lem_12 {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0)
    (hz : z ≠ 0) (h : w.valuation L y ≤ w.valuation L z) : WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w z ≤
        WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6, neg_le_neg_iff]
  exact (WithZero.log_le_log hy' hz').2 h

private theorem artin_galois_ne_zero_lem_4 {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (y * z) = WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y + WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w z := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6, map_mul, WithZero.log_mul hy' hz']
  ring

private theorem sum_prod_mem_lem_162 {w : HeightOneSpectrum (𝓞 L)} {ι : Type} (t : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ t, f i ≠ 0) : WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (∏ i ∈ t, f i) = ∑ i ∈ t, WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6
        w (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6]
  | insert a t ha ih =>
    have h_prod_mem_hyp_4 : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      artin_galois_ne_zero_lem_4 (hf a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.2 h_prod_mem_hyp_4), ih h_prod_mem_hyp_4]

private theorem abelian_heights_eq_of_prime_spectrum_lem_40 {w : HeightOneSpectrum (𝓞 L)} (u : ℤˣ) (y : L) :
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (u • y) = WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h, WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6, Units.smul_def]

theorem abelian_heights_lt_lem_50 : PrimeSpectrumMatrixDetStruct2 := by
  intro L _ _ w q s N β ℓ hw hℓ hN diff_det_eq_of_matrix_lem_6
  classical
  have hc : (0 : ℝ) < (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) : ℝ) := by exact_mod_cast witt_subspace_ne_zero_lem_256 hw
  set t : Equiv.Perm (Fin s) → L := fun σ => Equiv.Perm.sign σ • ∏ i, N (σ i) i with h_step_hyp_29808
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image Finset.univ (fun σ => w.valuation L (t σ))
    Finset.univ_nonempty
  have hle : w.valuation L N.det ≤ w.valuation L (t σ) := by
    rw [Matrix.det_apply]
    exact Valuation.map_sum_le _ fun τ _ => hσ τ (Finset.mem_univ τ)
  have ht : t σ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hle
    exact diff_det_eq_of_matrix_lem_6 ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  have hentry : ∀ i, N (σ i) i ≠ 0 := by
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, N (σ i) i ≠ 0 := fun h => ht (by simp [h_step_hyp_29808, h])
    exact fun i => Finset.prod_ne_zero_iff.1 mvpoly_poly_tot_deg_le_lem_206 i (Finset.mem_univ i)
  have h_step_hyp_30152 : WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (t σ) = ∑ i, WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (N (σ i) i) := by
    rw [h_step_hyp_29808, abelian_heights_eq_of_prime_spectrum_lem_40, sum_prod_mem_lem_162 _ _ fun i _ => hentry i]
  have h1 : WittSubspaceNs940.wittSubspaceDef_478 w q (t σ) ≤ WittSubspaceNs940.wittSubspaceDef_478 w q N.det := by
    have := abelian_heights_le_of_prime_spectrum_val_lem_12 diff_det_eq_of_matrix_lem_6 ht hle
    unfold WittSubspaceNs940.wittSubspaceDef_478
    gcongr
  have h2 : WittSubspaceNs940.wittSubspaceDef_478 w q (t σ) = ∑ i, WittSubspaceNs940.wittSubspaceDef_478 w q (N (σ i) i) :=
      by
    simp only [WittSubspaceNs940.wittSubspaceDef_478, h_step_hyp_30152, Int.cast_sum, Finset.sum_div]
  have h3 : ∑ i, (β i - ℓ (σ i) i) ≤ ∑ i, WittSubspaceNs940.wittSubspaceDef_478 w q (N (σ i) i) :=
    Finset.sum_le_sum fun i _ => hN _ _ (hentry i)
  have h4 : ∑ i, ℓ (σ i) i ≤ ∑ a, ∑ a', ℓ a a' := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun a => ℓ a i) (fun a _ => hℓ a i) (Finset.mem_univ _)
  rw [Finset.sum_sub_distrib] at h3
  linarith

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
