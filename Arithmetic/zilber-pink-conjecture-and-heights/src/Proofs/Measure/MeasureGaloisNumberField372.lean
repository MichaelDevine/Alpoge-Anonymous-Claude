module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.ZMod.ZmodExpNnrealLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem AuxNs6522.aux_sym_89 {sc : AuxStruct286} (hω : w.AuxStruct101 sc.ω) {ν ν' : Type} [Fintype ν] [DecidableEq ν]
    [Fintype ν'] [DecidableEq ν'] (e : ν ≃ ν') {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ∀ i, AuxNs5949 sc.n (a i)) {V : ν → aux_sym_1797 → 𝓞 L} {x : w.W.M.F} (h : w.AuxNs6522 sc a V x) :
    w.AuxNs6522 sc (fun i => a (e.symm i.1, i.2)) (fun β => V (e.symm β)) x := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, AuxNs26.AuxNs6603.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E hE
  obtain ⟨h_step_50981, h_step_36968⟩ := hE
  let e' : ν' × (L ≃ₐ[ℚ] L) ≃ ν × (L ≃ₐ[ℚ] L) := Equiv.prodCongr e.symm (Equiv.refl _)
  have h_step_42058 : AuxNs2909 fun o k => E (e'.symm k) o := AuxNs2909.aux_sym_89 (by convert h_step_50981) e'.symm.injective
  have hp' : ∀ α τ', aux_sym_297 (fun o => E (e'.symm (α, τ')) o ≠ w.aux_sym_3555 P sc.n (τ' • V α o)) ≤ sc.τ := by
    intro α τ'
    have := h_step_36968 (e α) τ'
    simpa [e', Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e'.symm k)) ⟨by convert h_step_42058, hp'⟩
  have hb := aux_sym_9833.aux_sym_8696.finset_of_zmod_nnreal_lem_2 w.aux_sym_345 P sc.n e' hs h_step_42058
  simp only [Equiv.symm_apply_apply] at hb
  have hb' : (aux_sym_4518 Finset.univ fun i : ν' × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P sc.n (a (e.symm i.1, i.2)) (E i)) =
      aux_sym_4518 Finset.univ fun k => w.aux_sym_345.aux_decl_194 P sc.n (a k) (E (e'.symm k)) := hb
  exact (congrArg (dist (w.aux_sym_27 P x)) hb').le.trans hd

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
