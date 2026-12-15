module
public import Proofs.CoreArithmetic.MatrixLinearNs1844WittSubspacePrime
public import Proofs.ArtinGalois.MatrixLinearNs1844ArtinGalois2526

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace MatrixLinearNs1844

theorem polynomial_rings_iff_lem_454 {M : Type} [AddCommGroup M] (f : Module.End ℤ M) (H : AddSubgroup M)
    (hH : ∀ b, b ∈ H ↔ f b ∈ H) (j : ℕ) (b : M) : b ∈ H ↔ (f ^ j) b ∈ H := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Module.End.mul_apply, ← hH, ih]

end MatrixLinearNs1844

open MatrixLinearNs1844 in
theorem polynomial_rings_iff_lem_206 : MatrixLinearNs1844 := by
  intro h_step_hyp_43276 h_step_hyp_57458 G G' G'' matrix_eq_zero_lem_168 hJ' hT h_eq_hyp_9156 h_step_hyp_5954 h_ne_zero_hyp_832 val_fld_1746 h_step_hyp_9386 S g θ hS Ω _ _ _ _ _ _ P o ξ T Ψ σ Φ x w h_le_hyp_2960 hΦ hΦs
    hxw hgen h_diff_hyp_60
  have hH : ∀ b, b ∈ Ψ.H ↔ S.arithmeticAction σ b ∈ Ψ.H := fun b => (Ψ.artin_galois_prop_of_submodule_lem_10 σ h_le_hyp_2960 b).2
  obtain ⟨Φ₁, hn, h0, hs₁, hΦ₁⟩ := witt_subspace_prop_of_prime_spectrum_ideal_lem (S.arithmeticAction σ) Ψ.H hH hΦ hΦs
  obtain ⟨q, N, hxq, hN, h_tot_deg_le_hyp_6, hq⟩ := artin_galois_prop_lem_2526 h_step_hyp_43276 h_step_hyp_57458 matrix_eq_zero_lem_168 hJ' hT h_eq_hyp_9156 h_step_hyp_5954 h_ne_zero_hyp_832 val_fld_1746 h_step_hyp_9386 S g θ hS Ω P
    o ξ T Ψ σ h_le_hyp_2960 Φ₁ hn h0 hs₁ x w hxw hgen (hΦ₁ x h_diff_hyp_60)
  obtain ⟨c, hc⟩ := h_tot_deg_le_hyp_6
  have h_dvd_hyp_212 : (S.arithmeticAction σ ^ (G'' g).factorial) q = q := by
    rw [hc, pow_mul]
    clear hc
    induction c with
    | zero => simp
    | succ c ih => rw [pow_succ, Module.End.mul_apply, hq, ih]
  have h_exists_hyp_124 := (polynomial_rings_iff_lem_454 (S.arithmeticAction σ) Ψ.H hH (G'' g).factorial (x - q)).1 hxq
  have key : (S.arithmeticAction σ ^ (G'' g).factorial) x - x =
      (S.arithmeticAction σ ^ (G'' g).factorial) (x - q) - (x - q) := by
    rw [map_sub, h_dvd_hyp_212]
    abel
  rw [key]
  exact Ψ.H.sub_mem h_exists_hyp_124 hxq

end Corollaries.LogCotangent
