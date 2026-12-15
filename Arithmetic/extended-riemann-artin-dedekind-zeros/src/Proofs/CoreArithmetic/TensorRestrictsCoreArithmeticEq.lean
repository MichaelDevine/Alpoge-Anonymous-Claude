module

public import Proofs.CoreArithmetic.MatrixLinearNs116CoreArithmeticLt
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinDedekindLSeries.Local2.CoreArithmeticNs3248.TensorRestricts

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.Local2.CoreArithmeticNs3248

variable {S : CoreArithmeticNs3722} {D : Type} [Fintype D] [DecidableEq D] (L : CoreArithmeticNs2822 S D)

theorem core_arithmetic_eq_lem_14296 : MatrixLinearNs1134 fun ω => (L.tensor_liouville_le_lem_2 S.r ω, L.V ω, L.A ω) := by
  have hdvd : S.P ^ S.r ∣ S.Ω := ⟨S.w, rfl⟩
  let g : ZMod S.Ω →+* ZMod (S.P ^ S.r) := ZMod.castHom hdvd (ZMod (S.P ^ S.r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let coreArithmeticDef_2922 : convexMeasureDef_696 D S.Ω →+ convexMeasureDef_696 D (S.P ^ S.r) := AddMonoidHom.compLeft g.toAddMonoidHom D
  have h_mem_hyp_16 : Function.Surjective coreArithmeticDef_2922 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : convexMeasureDef_696 D S.Ω × convexMeasureDef_696 D S.cardSumZmodDef × ((j : Fin S.r) → convexMeasureDef_696 D (S.N (j + 1))) × (Fin S.r → convexMeasureDef_696 D S.IsDetNormEqPred) →+
      convexMeasureDef_696 D (S.P ^ S.r) × convexMeasureDef_696 D S.cardSumZmodDef × ((j : Fin S.r) → convexMeasureDef_696 D (S.N (j + 1))) :=
    coreArithmeticDef_2922.prodMap ((AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _))
  have hf : Function.Surjective f := by
    rintro ⟨y, v, a⟩
    obtain ⟨x, hx⟩ := h_mem_hyp_16 y
    exact ⟨(x, v, a, 0), by simp [f, hx]⟩
  have h := MatrixLinearNs1134.comp L.deriv_norm_eventually_lem (convex_measure_prop_of_surj_lem_8 f hf)
  convert h using 1
  funext ω
  simp [f, coreArithmeticDef_2922, g, CoreArithmeticNs2822.tensor_liouville_le_lem_2]
  funext c
  show ((L.IsAbsLePred26 ω c).val : ZMod (S.P ^ S.r)) = ZMod.cast (L.IsAbsLePred26 ω c)
  rw [ZMod.cast_eq_val]

end ArtinDedekindLSeries.Local2.CoreArithmeticNs3248.TensorRestricts
