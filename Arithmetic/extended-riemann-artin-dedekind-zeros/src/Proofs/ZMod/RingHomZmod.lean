module

public import Proofs.ZMod.ZmodLt
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section
open scoped BigOperators

namespace aux_sym_10207.aux_sym_141.AuxNs5544.AuxNs451

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.aux_sym_141.AuxNs5544

variable {S : AuxNs6424} {D : Type} [Fintype D] [DecidableEq D] (L : AuxNs4832 S D)

theorem aux_lem_18522 : AuxNs2909 fun ω => (L.aux_sym_81 S.r ω, L.V ω, L.A ω) := by
  have hdvd : S.P ^ S.r ∣ S.Ω := ⟨S.w, rfl⟩
  let g : ZMod S.Ω →+* ZMod (S.P ^ S.r) := ZMod.castHom hdvd (ZMod (S.P ^ S.r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let aux_sym_10916 : aux_sym_8728 D S.Ω →+ aux_sym_8728 D (S.P ^ S.r) := AddMonoidHom.compLeft g.toAddMonoidHom D
  have h_step_234 : Function.Surjective aux_sym_10916 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : aux_sym_8728 D S.Ω × aux_sym_8728 D S.aux_sym_2654 × ((j : Fin S.r) → aux_sym_8728 D (S.N (j + 1))) × (Fin S.r → aux_sym_8728 D S.aux_sym_3030) →+
      aux_sym_8728 D (S.P ^ S.r) × aux_sym_8728 D S.aux_sym_2654 × ((j : Fin S.r) → aux_sym_8728 D (S.N (j + 1))) :=
    aux_sym_10916.prodMap ((AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _))
  have hf : Function.Surjective f := by
    rintro ⟨y, v, a⟩
    obtain ⟨x, hx⟩ := h_step_234 y
    exact ⟨(x, v, a, 0), by simp [f, hx]⟩
  have h := AuxNs2909.comp L.aux_sym_4795 (aux_lem_30302 f hf)
  convert h using 1
  funext ω
  simp [f, aux_sym_10916, g, AuxNs4832.aux_sym_81]
  funext c
  show ((L.aux_sym_1535 ω c).val : ZMod (S.P ^ S.r)) = ZMod.cast (L.aux_sym_1535 ω c)
  rw [ZMod.cast_eq_val]

end aux_sym_10207.aux_sym_141.AuxNs5544.AuxNs451
