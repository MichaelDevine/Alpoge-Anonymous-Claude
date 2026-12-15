module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois416
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardLePart7
public import Proofs.MatrixLinear.PlacedTensorLiouvilleDirectedCoreArithmeticEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
namespace ArtinGaloisNs2212
open ArtinGaloisNs1896
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

theorem artin_galois_eq_of_matrix_inj_lem {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (hc : Fintype.card κ = Fintype.card κ') (MatrixLinearNs556 : Matrix κ' κ (𝓞 L))
    (hinj : Function.Injective (matrixDef_8 h.ω MatrixLinearNs556).mulVec) {U : h.W.M.Sub Unit} (hU : h.W.ConvexMeasureNs104 U) :
    h.sumDef_304 ((CoreArithmeticNs170.Sub.pow κ U).map (toF MatrixLinearNs556)) = h.sumDef_304 (CoreArithmeticNs170.Sub.pow κ U) := by
  classical
  have hO : Function.Injective MatrixLinearNs556.mulVec := by
    have key : ∀ (x : κ × h.D → ℤ) (p : κ' × h.D),
        (matrixDef_8 h.ω MatrixLinearNs556).mulVec x p = h.ω.repr (MatrixLinearNs556.mulVec (fun i => ∑ c, x (i, c) • h.ω c) p.1) p.2 := by
      intro x p
      simp only [Matrix.mulVec, dotProduct, matrixDef_8, Fintype.sum_prod_type]
      rw [map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have hsum : ∀ y : κ → 𝓞 L, (fun i => ∑ c, (fun q : κ × h.D => h.ω.repr (y q.1) q.2) (i, c) • h.ω c) = y := by
      intro y
      funext i
      exact h.ω.sum_repr (y i)
    intro y z hyz
    have core_arithmetic_eq_lem_15176 : (matrixDef_8 h.ω MatrixLinearNs556).mulVec (fun q : κ × h.D => h.ω.repr (y q.1) q.2) =
        (matrixDef_8 h.ω MatrixLinearNs556).mulVec (fun q : κ × h.D => h.ω.repr (z q.1) q.2) := by
      funext p
      rw [key, key, hsum, hsum, hyz]
    have hv' := hinj core_arithmetic_eq_lem_15176
    funext i
    refine h.ω.repr.injective (Finsupp.ext fun c => ?_)
    exact congrFun hv' (i, c)
  let e : κ ≃ κ' := Fintype.equivOfCardEq hc
  let G' : Matrix κ' κ' (𝓞 L) := MatrixLinearNs556.submatrix id e.symm
  have hG' : Function.Injective G'.mulVec := by
    intro y z hyz
    have h1 : ∀ w : κ' → 𝓞 L, G'.mulVec w = MatrixLinearNs556.mulVec (fun i => w (e i)) := by
      intro w
      funext p
      simp only [G', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
      exact (Fintype.sum_equiv e.symm _ _ fun j => by simp)
    rw [h1, h1] at hyz
    have := hO hyz
    funext j
    simpa using congrFun this (e.symm j)
  have diff_det_eq_of_matrix_lem_6 : G'.det ≠ 0 := by
    intro h0
    obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact abs_sum_le_lem_246 (hG' (by rw [core_arithmetic_eq_lem_15176, Matrix.mulVec_zero]))
  have h_step_hyp_52292 : (toF (𝔽 := L) G').det ≠ 0 := by
    have hm := (algebraMap (𝓞 L) L).map_det G'
    rw [show toF (𝔽 := L) G' = (algebraMap (𝓞 L) L).mapMatrix G' from rfl, ← hm]
    exact fun h0 => diff_det_eq_of_matrix_lem_6 (FaithfulSMul.algebraMap_injective (𝓞 L) L (by rw [h0, map_zero]))
  have hunit : IsUnit (toF (𝔽 := L) G').det := isUnit_iff_ne_zero.2 h_step_hyp_52292
  have h_step_hyp_16948 : toF (𝔽 := L) MatrixLinearNs556 = (toF (𝔽 := L) G').submatrix id e := by
    ext p i
    simp [G', toF]
  have hright : toF (𝔽 := L) MatrixLinearNs556 * ((toF (𝔽 := L) G')⁻¹).submatrix e id = 1 := by
    rw [h_step_hyp_16948, Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hunit, Matrix.submatrix_id_id]
  have h_step_hyp_6472 : (CoreArithmeticNs170.Sub.pow κ U).map (toF MatrixLinearNs556) = CoreArithmeticNs170.Sub.pow κ' U := CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_14 hright U
  rw [h_step_hyp_6472, ← ConvexMeasureNs2026.CoreArithmeticDirectedNs.core_arithmetic_prop_lem_1576, ← ConvexMeasureNs2026.CoreArithmeticDirectedNs.core_arithmetic_prop_lem_1576,
    h.toExt.sum_eq_lem_1308 _ fun _ => hU, h.toExt.sum_eq_lem_1308 _ fun _ => hU]
  simp [Finset.sum_const, Finset.card_univ, hc]

end ArtinGaloisNs2212
end AnalyticZeroFree.Field
