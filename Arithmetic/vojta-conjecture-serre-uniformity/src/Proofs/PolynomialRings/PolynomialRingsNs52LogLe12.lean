module
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.WittSubspace.WittSubspaceNs48DegreeWittSubspaceMem

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.CoreArithmeticNs174 Arithmetic2.V.WittSubspaceNs48
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

namespace PolynomialRingsNs1284

theorem log_le_lem_12 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g s n : ℕ} (hs : s ≤ g) :
    g + n + 2 * (s + 1) * n ≤ G^[3] (g + n) := by
  have h₂ : 2 * (s + 1) ≤ G^[1] (g + n) := by
    have hb := hG.2 (g + n)
    have h2 : 2 * (s + 1) ≤ (g + n + 2) ^ (g + n + 2) :=
      calc 2 * (s + 1) ≤ (g + n + 2) ^ 2 := by rw [sq]; nlinarith [Nat.zero_le (g + n), Nat.zero_le s]
        _ ≤ (g + n + 2) ^ (g + n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using h2.trans hb
  have hn : n ≤ G^[1] (g + n) := (by omega : n ≤ g + n).trans (hG.core_arithmetic_le_lem_262 1 _)
  have h₁ : 2 * (s + 1) * n ≤ G^[2] (g + n) := hG.tensor_liouville_le_lem_8 h₂ hn
  exact hG.log_le_lem_14 (hG.core_arithmetic_le_lem_262 2 _) h₁

theorem matrix_linear_le_lem_1738 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g n k a D' : ℕ} (hD : D' ≤ G^[4] (g + n)) :
    a * k + D' ≤ G^[5] (g + n + k + a) := by
  have hak : a * k ≤ G^[4] (g + n + k + a) :=
    hG.up (hG.tensor_liouville_le_lem_8 (i := 0) (by simp only [Function.iterate_zero, id_eq]; omega) (by simp only [Function.iterate_zero, id_eq]; omega)) (by norm_num)
  have hD' : D' ≤ G^[4] (g + n + k + a) := hD.trans (hG.core_arithmetic_le_lem_2330 le_rfl (by omega))
  exact hG.log_le_lem_14 hak hD'

theorem polynomial_rings_le_lem_1926 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g s n k a : ℕ} (hs : s ≤ g) :
    s + n + a * k ≤ G^[2] (g + n + k + a) := by
  have h₀ : s + n ≤ G^[1] (g + n + k + a) := (by omega : s + n ≤ g + n + k + a).trans (hG.core_arithmetic_le_lem_262 1 _)
  have h₁ : a * k ≤ G^[1] (g + n + k + a) := hG.tensor_liouville_le_lem_8 (i := 0) (by simp only [Function.iterate_zero, id_eq]; omega) (by simp only [Function.iterate_zero, id_eq]; omega)
  exact hG.log_le_lem_14 h₀ h₁

end PolynomialRingsNs1284

open PolynomialRingsNs1284 in
theorem core_arithmetic_le_lem_6484 : PolynomialRingsNs1284 := by
  intro G G' hL taylor elim γ Φ B _ _ _ s 𝓜 I g hM hC hB n hn
  have hG : CoreArithmeticNs3170 G := hL.1
  have hs : s ≤ g := by have := hB.1; omega
  obtain ⟨D', h_irred_le_hyp, hD'⟩ := taylor γ Φ B s 𝓜 I g hM hC hB n (2 * (s + 1) * n) hn
  have h_le_hyp_3528 : D' ≤ G^[4] (g + n) := by
    have := hG.abelian_heights_le_lem_2 (log_le_lem_12 hG (n := n) hs)
    exact h_irred_le_hyp.trans (by simpa [Function.iterate_succ_apply'] using this)
  refine ⟨D', hL.le h_le_hyp_3528 (by norm_num), fun k a => ?_⟩
  obtain ⟨e₀, h_step_hyp_60512, he₀⟩ := elim s n (a * k) hn
  have h_le_hyp_13084 : e₀ ≤ G^[3] (g + n + k + a) := by
    have := hG.abelian_heights_le_lem_2 (polynomial_rings_le_lem_1926 hG (n := n) (k := k) (a := a) hs)
    exact h_step_hyp_60512.trans (by simpa [Function.iterate_succ_apply'] using this)
  refine ⟨max e₀ (a * k + D'), hL.le (max_le (hG.up h_le_hyp_13084 (by norm_num)) (matrix_linear_le_lem_1738 hG h_le_hyp_3528)) (by norm_num),
    fun p _ hp c hc Q₀ h_step_hyp_43780 hk => ?_⟩
  obtain ⟨m, J, A, h, hh, IsPolyCoeffNatDegLePred6, h_step_hyp_40868, h_mem_hyp_3576⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp) (MatrixLinearNs370.AlgClosureLoc6 p)
    (Q₀ ^ a) (pow_ne_zero a h_step_hyp_43780) (witt_subspace_mem_lem_152 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, IsPolyCoeffNatDegLePred6.trans (le_max_left _ _), h_step_hyp_40868, fun i =>
    ⟨witt_subspace_mem_lem_182 (h_mem_hyp_3576 i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a) (R₀ ^ a)
    (witt_subspace_mem_lem_152 hR₀ a) (witt_subspace_prop_of_witt_prime_lem_14 𝓜 κ hF a) (J i) (h_mem_hyp_3576 i).1
  exact ⟨R', witt_subspace_mem_lem_182 hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
