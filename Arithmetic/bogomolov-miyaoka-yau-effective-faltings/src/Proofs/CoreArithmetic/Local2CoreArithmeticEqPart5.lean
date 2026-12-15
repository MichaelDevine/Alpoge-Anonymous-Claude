import Proofs.MatrixLinear.CoreArithmeticNs3662Ground
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_4216 : IsMatrixLinearEqPred368 := by
  intro hC L Ω F _ _ _ _ _ _ t hB X b S M hM F' _ _ _ j hj
  have hV := hM.toCoreArithmeticNs1792
  have IsPolynomialRingsIffPred48 := fun x f => (hC.val_fld_4910 _ _ _ j x f).1
  have matrix_linear_le_lem_2338 : ∀ (c : Ω) (a : F'), j.σ (c • a) = j.τ c • j.σ a := fun c a => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, j.comm]
  have ge : ∀ (x : Place Ω F') a, (x.convex_measure_le_lem_14 j).suppSumProdDef 0 (j.σ a) ↔ x.suppSumProdDef 0 a := fun x a => by
    rw [Place.suppSumProdDef, Place.suppSumProdDef, IsPolynomialRingsIffPred48, map_eq_zero]
  have hO : ∀ β a, a ∈ (M.move j).CoreArithmeticNs16 β ↔ j.σ a ∈ M.CoreArithmeticNs16 β := fun β a => and_congr_left'
    ⟨fun h => (Place.bij_eq_lem_30 j).2.forall.mpr fun x hx => (ge x a).mpr (h x hx),
      fun h x hx => (ge x a).mp (h _ hx)⟩
  refine ⟨⟨fun i c => (congrArg _ (j.comm c)).trans (hV.ext i _), fun i i' h => hV.inj (Valuation.ext fun f => ?_),
    fun i f f' h h' => (congrArg _ (map_add j.σ f f')).trans (hV.zmod_le_lem_42 i _ _ h h'),
    fun i f f' h h' => (congrArg _ (map_mul j.σ f f')).trans (hV.zmod_le_lem_74 i _ _ h h'),
    fun i c => (congrArg _ ((j.comm _).trans (congrArg _ (hj c)))).trans (hV.val_iff_lem_208 i c),
    fun i f => hV.core_arithmetic_eq_zero_lem_196 i _, fun i y => j.σ.surjective.exists.mp (hV.prop_fld_1048 i y), fun i => ?_⟩,
    fun β a c c' h h' => ?_, fun β => ?_, fun w hw => ?_⟩
  · obtain ⟨g, rfl⟩ := j.σ.surjective f
    exact DFunLike.congr_fun h g
  · change M.v i (j.σ (j.σ.symm _)) ≤ 1 ∧ M.red i (j.σ (j.σ.symm _)) = _
    rw [j.σ.apply_symm_apply]
    exact hV.frame i
  · have := hM.slope β (j.σ a) (j.τ c) (j.τ c') (matrix_linear_le_lem_2338 c a ▸ h) (matrix_linear_le_lem_2338 c' a ▸ h')
    rw [← matrix_linear_le_lem_2338, ← matrix_linear_le_lem_2338, ← finsum_comp _ (Place.bij_eq_lem_30 j)] at this
    simp only [IsPolynomialRingsIffPred48] at this
    exact this
  · obtain ⟨h1, h2, h3⟩ := hM.par β
    rw [← j.σ.apply_symm_apply (M.par β)] at h1 h2
    refine ⟨(hO β _).mpr h1, h2, fun hβ => ?_⟩
    obtain ⟨c, c0, c1, e⟩ := j.τ.surjective.exists.mp (h3 hβ)
    refine ⟨c, fun h => c0 (by rw [h, map_zero]), c1, j.σ.injective ?_⟩
    rw [j.comm, ← e, map_mul]
    exact congrArg₂ _ (j.σ.apply_symm_apply _) (j.σ.apply_symm_apply _)
  · obtain ⟨β, h⟩ := hM.centre (w.comap j.σ.symm.toRingHom) (j.τ.surjective.forall.mpr fun c => by
      rw [← j.comm]
      exact (congrArg w (j.σ.symm_apply_apply _)).trans (hw c))
    exact ⟨β, fun a ha => (congrArg w (j.σ.symm_apply_apply a)).ge.trans (h _ ((hO β a).mp ha))⟩

end Arithmetic2.CoreArithmeticNs3662.Local2
