import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608

open Module MatrixLinearNs86
open scoped Classical NNReal

theorem core_arithmetic_eq_lem_10354 : IsMatrixLinearEqPred88 := by
  intro cl Ω F _ _ _ _ X j hx
  have hD : ∀ f, X.D (j.σ f) = j.σ (X.D f) := fun f => by
    let δ : Derivation Ω F F := Derivation.mk'
      { toFun := fun f => j.σ.symm (X.D (j.σ f))
        map_add' := by simp
        map_smul' := fun a f => j.σ.injective (by simp [Algebra.smul_def, j.comm]) } (by simp)
    have := congrArg (fun D : Derivation Ω F F => D f) (cl.val_fld_2134 Ω F X.D δ _ X.hD)
    exact j.σ.symm_apply_eq.1 (by simpa [δ, hx, X.hD] using this)
  refine ⟨hD, fun n q hq => (artin_galois_iff_lem_136 cl).2 fun P => ?_, fun n b b' hb q => congrArg sSup (Set.ext fun s => ⟨?_, ?_⟩)⟩
  · obtain ⟨P, rfl⟩ := (Place.bij_eq_lem_30 j).2 P
    have o := fun f => (cl.val_fld_4910 Ω F F j P f).1
    have matrix_linear_mem_lem_1776 := P.matrix_linear_exists_lem_1188 cl.val_fld_3306
    rw [cl.val_fld_2682 Ω F X _ _ ((o _).trans matrix_linear_mem_lem_1776), hD, o, ← cl.val_fld_2682 Ω F X _ _ matrix_linear_mem_lem_1776]
    exact ((artin_galois_iff_lem_136 cl).1 hq P).imp (fun h => by rw [h, map_zero]) fun h => by rwa [o]
  · rintro ⟨w, z, hw, rfl⟩
    refine ⟨w.comap j.σ.symm.toRingHom, j.σ z, fun c => ?_, by simp [hD]⟩
    obtain ⟨c, rfl⟩ := j.τ.surjective c
    simpa [← j.comm, hb] using hw c
  · rintro ⟨w, z, hw, rfl⟩
    obtain ⟨z, rfl⟩ := j.σ.surjective z
    refine ⟨w.comap j.σ.toRingHom, z, fun c => ?_, by simp [hD]⟩
    simpa [j.comm, hb, Valuation.comap_apply] using hw (j.τ c)

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608
