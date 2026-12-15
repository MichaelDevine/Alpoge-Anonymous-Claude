import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608

open Module MatrixLinearNs86
open scoped Classical NNReal

theorem matrix_linear_eq_lem_6980 : IsMatrixLinearEqPred554 := by
  intro PolynomialRingsNs712 polynomial_rings_iff_lem_218 de combinatoricsGraphDef_350 matrixLinearDef_216 ga hb hl L Ω F _ _ _ _ _ _ t ht hg C n hn
  have n0 : n ≥ 0 := by omega
  obtain ⟨r, e, he, li, inv, -⟩ := de L Ω F t ht hg C (C.X.R n 0) (PolynomialRingsNs712.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_3990 _ _ _) fun γ =>
    (polynomial_rings_iff_lem_218 Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.mvpoly_poly_eq_lem_416 γ⟩ (C.fix γ)).2.1 n
  have em : ∀ j, e j ∈ C.X.R n 0 := fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩
  have lo := hl L Ω F t ht hg C n n0
  have mv : ∀ (γ : Ω ≃ₐ[C.N.1] Ω) (a : Fin r → Ω), C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • e i := fun γ a => by
    simp only [map_sum, Algebra.smul_def, map_mul, C.mvpoly_poly_eq_lem_416, inv]
  have IsMvpolyPolyCoeffNeZeroPred := fun γ b b' h (a : Fin r → Ω) => mv γ a ▸ (lo b _ (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (a j) (em j))).2.2.1 γ b' h
  have r1 : WittSubspaceNs60 C.N (C.ν n) e := fun γ b b' h a => (IsMvpolyPolyCoeffNeZeroPred γ b b' h a).1
  have r2 : WittSubspaceNs60 C.N (C.hat n) e := fun γ b b' h a => (IsMvpolyPolyCoeffNeZeroPred γ b b' h a).2
  have al := combinatoricsGraphDef_350 L Ω F t ht hg C n n0 r e li em
  refine ⟨⟨fun b => (matrixLinearDef_216 L Ω F t ht hg C b n n0).1, C.N, r, e, he, r1, al⟩, ⟨fun b => ?_, C.N, r, e, he, r2,
    al.imp fun a h => ⟨h.1, fun b hb => ga Ω F b.1 _ r e li
      (fun j => ⟨em j, (inv · j), ((sum_le_lem_1456 (h.2 b hb)).1 j).le⟩) fun q hq => ?_⟩⟩, ⟨r, e, he, li, inv, r1, r2⟩,
    fun b q hq => ⟨(lo b q hq).1, (lo b q hq).2.1⟩, fun n' hn' b q hq q' hq' =>
      ⟨((matrixLinearDef_216 L Ω F t ht hg C b n n0).2 n' (by omega) q hq q' hq').2, (lo b q hq).2.2.2 n' (by omega) q' hq'⟩⟩
  · obtain ⟨r', e', h1, -, -, h2, -⟩ := hb L Ω F t ht hg C b n n0
    exact ⟨r', e', h1, h2⟩
  · obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he.ge hq.1)
    exact ⟨x, fun j => ((sum_le_lem_1456 (h.2 b hb)).2 x j).trans hq.2.2, rfl⟩

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608
