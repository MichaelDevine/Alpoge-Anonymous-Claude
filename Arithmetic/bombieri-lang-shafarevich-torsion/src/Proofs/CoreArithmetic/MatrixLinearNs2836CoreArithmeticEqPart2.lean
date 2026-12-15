module
public import Proofs.CombinatoricsGraph.MatrixLinearNs2836MatrixDetEq
public import Proofs.CoreArithmetic.MatrixLinearNs24CoreArithmeticEqPart7

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MatrixLinearNs24 Matrix

public theorem core_arithmetic_eq_lem_3220 : IsPrimeEqPred30 := by
  intro p _ k E T T' _ _ _ _ _ _ _ 𝒮 M M' φ η η' u v s P₀ P δ' h_step_hyp_49572 hcol hc hη prop_fld_1140 h_irred_hyp l f e
  obtain ⟨δ, h_step_hyp_18264, ϖ, hδ, hϖ, hP⟩ := hcol
  have : Nontrivial T := φ.mvpolyPolySuppDef_80.domain_nontrivial
  have : CharP T p := charP_of_injective_algebraMap' k p
  have : CharP T' p := charP_of_injective_algebraMap' k p
  have : CharP M'.Total p := charP_of_injective_algebraMap M'.schemesCurvesDef_320.injective p
  set W := algebraMap 𝒮.Base M.val_fld_1912 (𝒮.jacobian f) with hW
  set x : 𝒮.Coord → M.val_fld_1912 := fun i => algebraMap 𝒮.Base M.val_fld_1912 (𝒮.frame f i) with hx
  set w := φ.mvpolyPolySuppDef_80 (M.schemesCurvesDef_320.base W) ^ p with hw
  have h_exists_hyp_268 : ∀ b, w * δ' b = φ.mvpolyPolySuppDef_80 ((M.schemesCurvesDef_726 f).sumDef_594 p M.schemesCurvesDef_320.base δ b) +
      ∑ i, δ' (x i) * φ.mvpolyPolySuppDef_80 ((M.schemesCurvesDef_726 f).schemesCurvesDef_286 p M.schemesCurvesDef_320.base i b) := fun b => by
    simpa using (core_arithmetic_eq_lem_3000 p M.val_fld_1912 T 𝒮.Coord x W (M.schemesCurvesDef_726 f) M.schemesCurvesDef_320.base δ hδ).2.2.2.2 T'
      φ.mvpolyPolySuppDef_80 1 δ' prop_fld_1140 b
  have hT := convex_measure_le_lem_14 p 𝒮.dim 𝒮.order 𝒮.polynomialRingsDef_1236 𝒮.ComplexAnalyticNs64 M.val_fld_1912 M.Lift T M.Total M'.val_fld_1912 M'.Lift T'
    M'.Total (Option 𝒮.Coord) M.schemesCurvesDef_320 M'.schemesCurvesDef_320 φ (fun i => i.elim (M.schemesCurvesDef_320.base W ^ p) fun _ => 0)
    (fun i => i.elim ((M.schemesCurvesDef_726 f).sumDef_594 p M.schemesCurvesDef_320.base δ) ((M.schemesCurvesDef_726 f).schemesCurvesDef_286 p M.schemesCurvesDef_320.base))
    (fun i => i.elim (h_step_hyp_18264 f) (ϖ f)) 1 δ' h_step_hyp_49572 (fun i => i.elim 1 fun j => δ' (x j)) w
    (fun i => by cases i; exacts [(hϖ f).1, (hϖ f).2 _]) h_irred_hyp (by simp [Fintype.sum_option, hw])
    (fun b => by simp [Fintype.sum_option, h_exists_hyp_268 b])
  choose z hz using hT
  have key : ∀ a, artinGaloisDef_450 M' l (φ.push (h_step_hyp_18264 f a)) + ∑ i, δ' (x i) * artinGaloisDef_450 M' l (φ.push (ϖ f i a)) =
      w * ∑ c, φ.matrix c a ^ p * artinGaloisDef_450 M' l (h_step_hyp_49572 c) := by
    intro a
    have h := congrArg (combinatoricsGraphDef_372 M' l) (hz a)
    simp only [map_add, map_sum, map_smul, combinatorics_graph_eq_zero_lem_296, combinatorics_graph_eq_zero_lem_592, smul_eq_mul,
      Fintype.sum_option, Option.elim, one_mul, add_zero] at h
    exact h.symm
  have h_step_hyp_46074 : M.schemesCurvesDef_320.base W = M.coord (𝒮.red (𝒮.jacobian f)) := M.prop_fld_1670 _
  have artin_galois_le_lem_3434 : ∀ c, ∑ a, φ.matrix c a * φ.mvpolyPolySuppDef_80 (M.schemesCurvesDef_320.base (η e a)) = s * M'.schemesCurvesDef_320.base (η' e c) :=
    fun c => congrFun (hη e) c
  set C := u ^ 𝒮.rank * v ^ (𝒮.rank + 1)
  calc φ.mvpolyPolySuppDef_80 (P₀ l f e) + ∑ i, φ.mvpolyPolySuppDef_80 (P l f e i) * δ' (x i)
      = ∑ a, C * φ.mvpolyPolySuppDef_80 (M.schemesCurvesDef_320.base (η e a)) ^ p *
          (artinGaloisDef_450 M' l (φ.push (h_step_hyp_18264 f a)) + ∑ i, δ' (x i) * artinGaloisDef_450 M' l (φ.push (ϖ f i a))) := by
        simp only [(hP l f e).1, (hP l f e).2, sumDef_138, map_sum, map_mul, map_pow, combinatorics_graph_eq_lem_2046 M hc,
          Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := Finset.univ (α := 𝒮.Coord))]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = C * w * ∑ c, (∑ a, φ.matrix c a * φ.mvpolyPolySuppDef_80 (M.schemesCurvesDef_320.base (η e a))) ^ p * artinGaloisDef_450 M' l (h_step_hyp_49572 c) := by
        simp only [key, sum_pow_char, mul_pow, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [artin_galois_le_lem_3434, mul_pow, sumDef_138, Finset.mul_sum, hw, h_step_hyp_46074]
        exact Finset.sum_congr rfl fun _ _ => by ring

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
