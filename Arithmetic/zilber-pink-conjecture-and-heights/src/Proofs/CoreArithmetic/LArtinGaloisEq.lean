import Proofs.MatrixLinear.LMatrixLinear406

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : PolynomialRingsNs280} {y b : IsPolynomialRingsEqPred490 D.n ℝ} {w : IsPolynomialRingsEqPred490 D.n ℂ}

theorem artin_galois_eq_lem_2426 : N.InjStruct50 := fun D y h H m => by
  have p := matrix_linear_mem_lem_2604 h
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 p) (((matrix_linear_iff_lem_1196 p).1 m).sym p)
  obtain ⟨t, t1, o, k⟩ := spec p ((matrix_linear_iff_lem_1196 p).1 m) c
  let σ : Fin t.card ≃ t := Fin.revPerm.trans (t.orderIsoOfFin rfl).toEquiv
  have o' : MatrixLinearNs2470 D.L y fun i => c.E (σ i) *ᵥ y := ⟨fun i j => ⟨(o.polynomialRingsDef_124 _ _).1, fun d => (o.polynomialRingsDef_124 _ _).2 (σ.injective.ne d)⟩, fun i => by
    rw [σ.sum_comp fun a => c.E a *ᵥ y + matrixDef_210 D.L y *ᵥ c.E a *ᵥ y]; exact o.IsCombinatoricsGraphLtPred14 _, fun i => o.sl2 _⟩
  exact ⟨_, _, fun i => σ i, fun i j d => (t.orderIsoOfFin rfl).strictMono (Fin.rev_lt_rev.2 d), fun i => t1 _ (σ i).2,
    ⟨o'.polynomialRingsDef_124, o'.IsCombinatoricsGraphLtPred14, o'.sl2, o'.witt_subspace_exists_lem_2 p⟩, k.trans ((σ.sum_comp _).symm.trans (sum_congr rfl fun i _ => by
      rw [sumDef, smul_smul, mul_comm]; rfl))⟩


end PureShimura.L
