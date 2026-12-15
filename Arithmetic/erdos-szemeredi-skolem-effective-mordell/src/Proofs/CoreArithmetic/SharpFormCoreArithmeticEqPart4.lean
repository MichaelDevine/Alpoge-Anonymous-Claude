module
public import Proofs.PolynomialRings.SharpFormMvpolyPolySum
public import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm

theorem core_arithmetic_eq_lem_11020 : IsPolynomialRingsEqPred1402 := by
  intro hS F _ 𝒢 a X L ι _ y P hs ha hX hι hy hP
  exact ⟨(mvpoly_poly_mem_lem_304 𝒢.z y (fun l => (hy l).1) P).1,
    (hS a X L 𝒢.s 𝒢.K ι 𝒢.T y 𝒢.basis hs ha hX hι fun l => (hy l).2).1 P hP⟩

end Arithmetic2.V.SharpForm
