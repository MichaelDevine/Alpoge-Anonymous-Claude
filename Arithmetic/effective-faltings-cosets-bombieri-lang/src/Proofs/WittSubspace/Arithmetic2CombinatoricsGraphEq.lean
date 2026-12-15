module
public import Proofs.WittSubspace.Arithmetic2WittPrime26

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
namespace WittSubspaceNs88

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem combinatorics_graph_eq_of_supp_zmod_lem_2 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : ArtinGaloisNs1088 p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, aeval_X]
  exact h v.1.1 v.1.2 v.2

theorem mvpoly_poly_exists_lem_188 {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ)
    (ψ : S →ₐ[K] S') (z : ArtinGaloisNs1088 p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) = ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, AlgHom.comp_apply, aeval_X, WittVector.map_coeff]
  rfl

theorem witt_subspace_mem_of_witt_lem_30 (h_step_hyp_31798 : IsWittPrimeMemPred) (κ : Type) (d n k : ℕ) (e : Fin d → Fin d → WittVector p K)
    {P : CoreArithmeticNs16 K (fun _ : κ × Fin d => n)}
    (hP : P ∈ IsSubmoduleAbsLePred4 p (fun _ : κ × Fin d => n) K 1 1 ⊓ IsSubmoduleAbsLePred p (fun _ : κ × Fin d => n) K 1 k) :
    wittPrimeDef_26 p K κ d n e P ∈ IsSubmoduleAbsLePred4 p (fun _ : κ × Fin d => n) K 1 1 ⊓ IsSubmoduleAbsLePred p (fun _ : κ × Fin d => n) K 1 k := by
  rw [Submodule.mem_inf] at hP
  obtain ⟨h1, h2⟩ := hP
  rw [IsSubmoduleAbsLePred4, mem_restrictSupport_iff] at h1
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at h2
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ (fun a ha => ?_)
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd : wittPrimeDef_26 p K κ d n e (monomial a 1) ∈
      submoduleAbsDef_16 p (fun _ : κ × Fin d => n) K 1 (deg_ne_lem p (1 : κ × Fin d → ℝ) a) :=
    h_step_hyp_31798 p K κ d n e (fun _ => 1) a
  rw [submoduleAbsDef_16, mem_restrictSupport_iff] at hd
  have polynomial_rings_lt_lem_106 : 1 ≤ deg_ne_lem p (1 : κ × Fin d → ℝ) a := h1 ha
  have matrix_linear_eq_lem_2406 : deg_ne_lem p (1 : κ × Fin d → ℝ) a ≤ k := h2 ha
  rw [Submodule.mem_inf, IsSubmoduleAbsLePred4, IsSubmoduleAbsLePred, mem_restrictSupport_iff, mem_restrictSupport_iff]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hb' : deg_ne_lem p (1 : κ × Fin d → ℝ) b = deg_ne_lem p (1 : κ × Fin d → ℝ) a := hd hb
    show 1 ≤ deg_ne_lem p (1 : κ × Fin d → ℝ) b
    rw [hb']
    exact polynomial_rings_lt_lem_106
  · have hb' : deg_ne_lem p (1 : κ × Fin d → ℝ) b = deg_ne_lem p (1 : κ × Fin d → ℝ) a := hd hb
    show deg_ne_lem p (1 : κ × Fin d → ℝ) b ≤ k
    rw [hb']
    exact matrix_linear_eq_lem_2406

end WittSubspaceNs88

open WittSubspaceNs88 in
theorem witt_subspace_eq_lem_318 (h_step_hyp_31798 : IsWittPrimeMemPred) (h_step_hyp_61088 : IsWittPrimeSumEqPred) : IsWittPrimeCoeffLtPred4 := by
  intro p _ K _ ν κ d n k ψ e r r' h
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨wittPrimeDef_26 p K κ d n e P, WittSubspaceNs88.witt_subspace_mem_of_witt_lem_30 h_step_hyp_31798 κ d n k e hP, ?_⟩
  have h1 := h_step_hyp_61088 p K κ d n e (CoreArithmeticNs16 K (fun _ : ν => n)) r'
  have h2 := WittSubspaceNs88.mvpoly_poly_exists_lem_188 (K := K) n ψ r
  simp only [AlgHom.toLinearMap_apply]
  calc ev K (fun _ : κ × Fin d => n) r' (wittPrimeDef_26 p K κ d n e P)
      = ((ev K (fun _ : κ × Fin d => n) r').comp (wittPrimeDef_26 p K κ d n e)) P := rfl
    _ = ev K (fun _ : κ × Fin d => n) (fun l => WittVector.map ψ.toRingHom (r l)) P := by
        rw [h1]
        congr 1
        apply WittSubspaceNs88.combinatorics_graph_eq_of_supp_zmod_lem_2
        intro l j hj
        rw [MvPolynomial.algebraMap_eq]
        exact (h l.1 l.2 j hj).symm
    _ = (ψ.comp (ev K (fun _ : κ × Fin d => n) r)) P := by rw [h2]
    _ = ψ (ev K (fun _ : κ × Fin d => n) r P) := rfl

end Arithmetic2
