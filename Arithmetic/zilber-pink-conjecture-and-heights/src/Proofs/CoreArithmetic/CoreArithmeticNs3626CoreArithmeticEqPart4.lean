import Proofs.WittSubspace.CoreArithmeticNs3626WittSubspaceEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

private theorem core_arithmetic_eq_lem_6696 {α L : Type} [Lattice L] [ConvexMeasureNs2062 L] {f g : α → L}
    (h : ∀ x : ArtinGaloisJoinNs α, ConvexMeasureNs2062.val (x.eval f) = ConvexMeasureNs2062.val (x.eval g)) (x y : ArtinGaloisJoinNs α) :
    ConvexMeasureNs2062.rel (x.eval f) (y.eval f) = ConvexMeasureNs2062.rel (x.eval g) (y.eval g) := by
  have hxy := h (.inf x y)
  simp only [ArtinGaloisJoinNs.eval] at hxy
  simp only [ConvexMeasureNs2062.rel, h x, hxy]

private theorem matrix_prop_of_prime_lem {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] :
    IsFrame (Matrix.of (zmodDef_304 dep p)) := by
  unfold IsFrame
  have hrows : (fun α l => (Matrix.of (zmodDef_304 dep p) α l).coeff 0) =
      fun α => Pi.basisFun (AlgClosureLoc6 p) (G.MatrixLinearNs1586 dep) α := by
    funext α l
    by_cases hl : l = α
    · subst hl; simp [zmodDef_304]
    · simp [zmodDef_304, hl]
  rw [hrows]
  exact (Pi.basisFun (AlgClosureLoc6 p) (G.MatrixLinearNs1586 dep)).linearIndependent

theorem core_arithmetic_eq_lem_24548 : IsWittSubspaceEqPred578 := by
  intro hF hU ι _ _ dep n k hι h_lin_indep_not_hyp hk ε hε prop_fld_734 h_le_hyp_11280 hc A ρ v₀ σ₀ hA hv₀ hP p _ _ W ζ ξ σ l B _ _ Z w V y hC IsConvexMeasureExistsPred82 hw
    hσ hp
  obtain ⟨E, hE, -⟩ := hC.transport (I := Empty) (τ := fun _ => Unit) Z (Matrix.of w) (fun i => i.elim)
    (fun i => i.elim) IsConvexMeasureExistsPred82 hw (fun i => i.elim)
  have hrel := core_arithmetic_eq_lem_6696 (fun x => hF p W n ζ ξ (σ ^ 2) σ l dep Z w E (zmodDef_304 dep p) x hC IsConvexMeasureExistsPred82 hw hE
    (matrix_prop_of_prime_lem dep p))
  have hbase : wittSubspaceDef_712 ξ Z w σ ⟨A, ε, hA, hε⟩ = wittSubspaceDef_712 ξ E (zmodDef_304 dep p) σ ⟨A, ε, hA, hε⟩ := hrel _ _
  obtain ⟨h1, h2⟩ := hU dep n k hι h_lin_indep_not_hyp hk ε hε prop_fld_734 h_le_hyp_11280 hc A ρ v₀ σ₀ hA hv₀ hP p W ζ ξ σ l E y hC hE hσ hp
  refine ⟨hbase ▸ h1, fun x x' hx hx' hk' => ?_⟩
  rw [hbase]
  convert h2 x x' hx hx' hk' using 3
  exact hrel _ _

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
