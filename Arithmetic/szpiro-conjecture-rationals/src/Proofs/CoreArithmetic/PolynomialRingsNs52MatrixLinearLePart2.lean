module
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv
public import Proofs.WittSubspace.WittSubspaceNs48DegreeWittSubspaceMem

@[expose] public section

namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V.CoreArithmeticNs174 Arithmetic2.V.WittSubspaceNs48

variable {G : ℕ → ℕ}

private theorem matrix_linear_le_lem_1518 (hG : CoreArithmeticNs3170 G) {x b : ℕ} (h : x ≤ (b + 2) ^ 2) : x ≤ G b :=
  h.trans <| (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le
    (fun x => show x ≤ G x from matrix_linear_le_lem_1518 hG (by nlinarith)) hij b

theorem core_arithmetic_le_lem_6484 : PolynomialRingsNs1284 := by
  intro G G' hL taylor elim γ Φ B _ _ _ s 𝓜 I g hM hC hB n hn
  have hs : s ≤ g := by have := hB.1; omega
  obtain ⟨D', h_irred_le_hyp, hD'⟩ := taylor γ Φ B s 𝓜 I g hM hC hB n (2 * (s + 1) * n) hn
  have h_le_hyp_4678 : D' ≤ G^[2] (g + n) :=
    h_irred_le_hyp.trans (hL.1.1 (matrix_linear_le_lem_1518 hL.1 (by nlinarith)))
  refine ⟨D', h_le_hyp_4678.trans ((combinatorics_graph_le_lem_1586 hL.1 (by norm_num) _).trans (hL.2 _)), fun k a => ?_⟩
  obtain ⟨e₀, h_step_hyp_60512, he₀⟩ := elim s n (a * k) hn
  have h_le_hyp_3878 : e₀ ≤ G^[2] (g + n + k + a) :=
    h_step_hyp_60512.trans (hL.1.1 (matrix_linear_le_lem_1518 hL.1 (by nlinarith)))
  have hsum : a * k + D' ≤ G^[3] (g + n + k + a) := by
    have hak : a * k ≤ G (g + n + k + a) := matrix_linear_le_lem_1518 hL.1 (by nlinarith)
    replace hak : a * k ≤ G^[2] (g + n + k + a) :=
      hak.trans (hL.1.1 (matrix_linear_le_lem_1518 hL.1 (by nlinarith)))
    have h_le_hyp_7738 : D' ≤ G^[2] (g + n + k + a) := h_le_hyp_4678.trans ((hL.1.1.iterate 2) (by omega))
    rw [Function.iterate_succ_apply']
    exact matrix_linear_le_lem_1518 hL.1 (by nlinarith)
  refine ⟨max e₀ (a * k + D'), ?_, fun p _ hp c hc Q₀ h_step_hyp_43780 hk => ?_⟩
  · exact (max_le (h_le_hyp_3878.trans (combinatorics_graph_le_lem_1586 hL.1 (by norm_num) _)) hsum).trans
      ((combinatorics_graph_le_lem_1586 hL.1 (by norm_num) _).trans (hL.2 _))
  obtain ⟨m, J, A, h, hh, IsPolyCoeffNatDegLePred6, h_step_hyp_40868, h_mem_hyp_3576⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp)
    (MatrixLinearNs370.AlgClosureLoc6 p) (Q₀ ^ a) (pow_ne_zero a h_step_hyp_43780) (witt_subspace_mem_lem_152 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, IsPolyCoeffNatDegLePred6.trans (le_max_left _ _), h_step_hyp_40868, fun i =>
    ⟨witt_subspace_mem_lem_182 (h_mem_hyp_3576 i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a)
    (R₀ ^ a) (witt_subspace_mem_lem_152 hR₀ a) (witt_subspace_prop_of_witt_prime_lem_14 𝓜 κ hF a) (J i) (h_mem_hyp_3576 i).1
  exact ⟨R', witt_subspace_mem_lem_182 hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
