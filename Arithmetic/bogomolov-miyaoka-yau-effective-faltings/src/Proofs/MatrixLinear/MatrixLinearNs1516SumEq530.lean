import Proofs.ArtinGalois.ConePlace

noncomputable section

namespace Arithmetic2.MilnorWood.Cone.MatrixLinearNs1516
open MvPolynomial Module Arithmetic2.V.EffectiveForm PolynomialRingsNs966

private theorem sum_eq_lem_530 {K : Type} [Field K] [CharZero K] {ι : Type} (s : Finset ι) (f : ι → Derivation ℚ K K)
    (x : K) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem schemes_curves_eq_of_deriv_lem_2 (hD : V.MatrixLinearNs2526.PolynomialRingsStruct130) (hE : V.MatrixLinearNs2526.PolynomialRingsStruct226)
    {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (hτ : IsTranscendenceBasis ℚ τ) :
    ∃ D : Basis (Fin n) K (Derivation ℚ K K), IsPolynomialRingsEqPred858 D τ := by
  have hτ' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) τ :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hτ
  obtain ⟨D, h_submodule_eq_hyp_12, h_sum_hyp_218⟩ := hD K ⊥ (Fin n) τ hτ'
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg (fun d : Derivation ℚ K K => d (τ j)) hc
    simpa [sum_eq_lem_530, h_sum_hyp_218] using this
  have mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have hd : d = ∑ i, d (τ i) • D i := by
      have h0 := hE K ⊥ K (Fin n) τ hτ' (d - ∑ i, d (τ i) • D i) ?_ ?_
      · exact sub_eq_zero.1 h0
      · intro x hx
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
        exact Derivation.map_algebraMap _ q
      · intro i
        simp [h_sum_hyp_218]
    rw [hd]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Basis.mk hli mvpoly_poly_submodule_exists_lem_6, fun i j => ?_⟩
  simp [Basis.mk_apply, h_sum_hyp_218]

end Arithmetic2.MilnorWood.Cone.MatrixLinearNs1516
