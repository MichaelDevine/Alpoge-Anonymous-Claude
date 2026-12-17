module

public import Proofs.WittVector.WittIntermediateFieldKaehler
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open KaehlerDifferential TensorProduct

theorem aux_lem_26021 : submoduleLinIndepAlgHomDef_2 := by
  intro k E L _ _ _ _ _ _ _ _ g y hli aux_sym_2720
  have : Algebra.FormallyEtale E L := Algebra.FormallyEtale.of_isSeparable E L
  let b : Module.Basis (Fin g) E Ω[E⁄k] := Module.Basis.mk hli (by rw [aux_sym_2720])
  let b' : Module.Basis (Fin g) L Ω[L⁄k] :=
    (b.baseChange L).map (tensorKaehlerEquivOfFormallyEtale k E L)
  have hb' : ⇑b' = fun j => D k L (algebraMap E L (y j)) := by
    funext j
    simp only [b', b, Module.Basis.map_apply, Module.Basis.baseChange_apply,
      Module.Basis.mk_apply]
    rw [← tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k E L (y j),
      LinearEquiv.apply_symm_apply]
  refine ⟨hb' ▸ b'.linearIndependent, ?_⟩
  rw [← hb']
  exact b'.span_eq

end aux_sym_5167.aux_sym_6953
