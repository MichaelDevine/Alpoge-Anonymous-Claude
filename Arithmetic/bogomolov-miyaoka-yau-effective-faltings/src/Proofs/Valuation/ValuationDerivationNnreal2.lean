import Proofs.Valuation.ValuationMatrixDet
import Proofs.Valuation.ValuationAlgHomNnrealNeZero
import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs6143

open Module AuxNs253
open scoped Classical NNReal

theorem aux_lem_13404 : auxDef_869 := by
  intro cl Ω F _ _ _ _ X j hx
  have hD : ∀ f, X.D (j.σ f) = j.σ (X.D f) := fun f => by
    let δ : Derivation Ω F F := Derivation.mk'
      { toFun := fun f => j.σ.symm (X.D (j.σ f))
        map_add' := by simp
        map_smul' := fun a f => j.σ.injective (by simp [Algebra.smul_def, j.comm]) } (by simp)
    have := congrArg (fun D : Derivation Ω F F => D f) (cl.fld_949 Ω F X.D δ _ X.hD)
    exact j.σ.symm_apply_eq.1 (by simpa [δ, hx, X.hD] using this)
  refine ⟨hD, fun n q hq => (aux_iff_lem_444 cl).2 fun P => ?_, fun n b b' hb q => congrArg sSup (Set.ext fun s => ⟨?_, ?_⟩)⟩
  · obtain ⟨P, rfl⟩ := (aux_sym_9762.aux_bijective_lem_27 j).2 P
    have o := fun f => (cl.fld_2163 Ω F F j P f).1
    have aux_sym_7014 := P.aux_eq_lem_12895 cl.fld_1474
    rw [cl.fld_1197 Ω F X _ _ ((o _).trans aux_sym_7014), hD, o, ← cl.fld_1197 Ω F X _ _ aux_sym_7014]
    exact ((aux_iff_lem_444 cl).1 hq P).imp (fun h => by rw [h, map_zero]) fun h => by rwa [o]
  · rintro ⟨w, z, hw, rfl⟩
    refine ⟨w.comap j.σ.symm.toRingHom, j.σ z, fun c => ?_, by simp [hD]⟩
    obtain ⟨c, rfl⟩ := j.τ.surjective c
    simpa [← j.comm, hb] using hw c
  · rintro ⟨w, z, hw, rfl⟩
    obtain ⟨z, rfl⟩ := j.σ.surjective z
    refine ⟨w.comap j.σ.toRingHom, z, fun c => ?_, by simp [hD]⟩
    simpa [j.comm, hb, Valuation.comap_apply] using hw (j.τ c)

end aux_sym_5167.AuxNs6291.AuxNs6143
