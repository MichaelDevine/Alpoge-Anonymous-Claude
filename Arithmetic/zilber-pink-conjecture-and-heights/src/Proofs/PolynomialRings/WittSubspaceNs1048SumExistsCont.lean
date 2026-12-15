module
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2
public import Foundations.TensorSpectrum.WittJetPolynomialsWittSubspaceEq
import Proofs.WittSubspace.WittSubspaceNs738WittEq70Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

theorem sum_exists_of_cont_lem (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : CoreArithmeticNs16 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ IsSubmoduleAbsLePred p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ submoduleDef_36 _ K (wittDef_82 p K ω) 1 θ) → Q = 0 :=
  WittSubspaceNs738.measurableDef_6 d n M

theorem sum_eq_lem_274 (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : CoreArithmeticNs16 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ IsSubmoduleAbsLePred p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
        Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval ω (Ξ l)) (wittSubspaceDef_564 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval z (Ξ l)) (wittSubspaceDef_564 T) θ' := by
  obtain ⟨B, hB⟩ := WittSubspaceNs738.measurableDef_6 d n M
  refine ⟨B, fun p _ h_eq_hyp_7758 K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_step_hyp_60028 hθ hN hQ hω z =>
    witt_subspace_eq_zero_lem_66.2 fun I hI => ?_⟩
  have hT : ∀ l, wittSubspaceDef_564 T l ≤ (1 : ι → ℝ) l := fun l => by unfold wittSubspaceDef_564; split_ifs <;> norm_num
  have hR : D p K I Q ∈ IsSubmoduleAbsLePred p dep K 1 N := supp_iff_lem_50.2 fun a ha => by
    have := supp_iff_lem_50.1 (witt_subspace_mem_lem_516 I hQ) a ha
    linarith [witt_subspace_le_lem_98 (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) I]
  have h_mem_hyp_4262 : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      D p K I Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => by
    refine witt_subspace_eq_zero_lem_66.2 fun J matrix_eq_zero_lem_168 => ?_
    refine witt_subspace_eq_zero_lem_66.1 (witt_subspace_mem_lem_36 I (hω ω h)) J ?_
    linarith [sum_le_lem_1482 (p := p) hT J]
  have h0 := hB p h_eq_hyp_7758 K (e₀ * N) θ _ hθ hN (WittSubspaceNs738.witt_subspace_mem_of_tot_deg_lem_2 hn h_step_hyp_60028 hR)
    fun ω h => WittSubspaceNs738.witt_subspace_mem_lem_210 hn ω (h_mem_hyp_4262 ω h)
  rw [← WittSubspaceNs738.witt_subspace_eq_lem_308 hn z, h0, map_zero]

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
