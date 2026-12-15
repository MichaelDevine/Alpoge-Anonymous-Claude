import Proofs.WittSubspace.CoreArithmeticNs524WittSubspaceLe

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs524
open Finset V V.PolynomialRingsNs106

namespace CoreArithmeticNs2790

theorem sum_eq_lem_1382 (S : System) {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.MatrixLinearNs104 x v) (I : S.σ → S.σ ⊕ S.ν) (s : S.σ) {b : S.σ ⊕ S.ν} (hb : S.β b = S.β (.inl s)) :
    CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v I * x b = ∑ t, (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
      CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v (Function.update I t b) := by
  classical
  set A : Matrix S.σ S.σ F := Matrix.of fun r t => v r (I t) with hA
  have hc : ∀ t, Matrix.cramer A (fun r => v r b) t = CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v (Function.update I t b) := by
    intro t
    rw [Matrix.cramer_apply, CombinatoricsGraphNs144.mvpolyPolyMvpolyDef]
    congr 1
    ext r t'
    by_cases ht : t' = t
    · subst ht
      simp
    · simp [hA, ht]
  have e := congrArg (fun y : S.σ → F =>
    ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)), x (.inl r) * y r)
    (Matrix.mulVec_cramer A (fun r => v r b))
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hc] at e
  have lhs : ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)),
      x (.inl r) * ∑ t, A r t * CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v (Function.update I t b) =
      ∑ t, (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
        CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v (Function.update I t b) := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, ← CombinatoricsGraphNs144.sum_mem_lem_280 S h]
    rfl
  have rhs : ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)), x (.inl r) * (A.det * v r b) =
      CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v I * x b := by
    simp only [mul_left_comm _ A.det, ← Finset.mul_sum, CombinatoricsGraphNs144.sum_mem_lem_280 S h, hb, ite_true]
    rfl
  rw [← lhs, ← rhs]
  exact e.symm

end CoreArithmeticNs2790

theorem core_arithmetic_eq_lem_15308 : CoreArithmeticNs2790 := by
  classical
  intro S F _ x v h abv κ hκ I hI s b hb
  obtain ⟨t0, matrix_linear_exists_lem_1318, h_step_hyp_57618⟩ := Finset.exists_max_image (univ.filter fun t => S.β (.inl t) = S.β (.inl s))
    (fun t => abv (x (I t)) * abv (CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v (Function.update I t b))) ⟨s, by simp⟩
  refine ⟨t0, (Finset.mem_filter.mp matrix_linear_exists_lem_1318).2, ?_⟩
  have hsum := hκ (fun t => (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
      CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v (Function.update I t b))
    (abv (x (I t0)) * abv (CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v (Function.update I t0 b)))
    (by positivity) (fun t => by
      split_ifs with h_le_hyp_15188
      · rw [map_mul]
        exact h_step_hyp_57618 t (by simp [← hI t, h_le_hyp_15188])
      · simp only [zero_mul, map_zero]
        positivity)
  rw [← CoreArithmeticNs2790.sum_eq_lem_1382 S h I s hb, map_mul] at hsum
  rw [mul_comm (abv (x b)), mul_assoc]
  exact hsum

end Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs524
