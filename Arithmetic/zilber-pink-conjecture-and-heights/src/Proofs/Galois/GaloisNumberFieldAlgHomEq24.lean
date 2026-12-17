module
public import Proofs.Galois.GaloisNumberFieldAlgHomEq29
public import Proofs.Galois.GaloisNumberFieldNnreal21
public import Proofs.Galois.GaloisNumberFieldMatrix33
public import Proofs.Measure.MeasureGaloisNumberFieldEq139
public import Proofs.Galois.GaloisNumberFieldAlgHom31

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem star (I J : Finset aux_sym_247) (hIJ : Disjoint I J) (S T : h.W.M.Sub Unit)
    (hS : AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F I) Unit S) (hT : AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F J) Unit T) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, aux_sym_3844.aux_sym_6360 (S ⊓ h.aux_sym_7594 σ Unit T) = Fintype.card h.D * aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 T := by
  have hd : (0 : ℝ) < Fintype.card h.D := by
    haveI : Nonempty h.D := h.b.index_nonempty
    exact_mod_cast Fintype.card_pos
  have h1 := AuxNs2043.alg_hom_card_lem h S T
  have h2 := AuxNs2568.aux_lem_150 h.A.prod hIJ (h.e Unit S) (AuxNs2043.of_finset_lem_203 h I S hS) (h.e Unit T)
    (AuxNs2043.of_finset_lem_203 h J T hT)
  rw [h2, h.card_fld_10, h.card_fld_10] at h1
  have h3 : (Fintype.card h.D : ℝ) * ∑ᶠ σ : L ≃ₐ[ℚ] L, aux_sym_3844.aux_sym_6360 (S ⊓ h.aux_sym_7594 σ Unit T) =
      Fintype.card h.D * (Fintype.card h.D * aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 T) := by
    rw [← h1]; ring
  exact mul_left_cancel₀ hd.ne' h3

theorem alg_hom_card_eq_of_finset_lem (I J : Finset aux_sym_247) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : h.AuxNs1526 y) (hu : h.AuxNs1526 u)
    (hyI : ∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F I) Unit (y.step a))
    (h_step_31377 : ∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, aux_sym_6129 y (h.alg_hom_aux_3 σ u) = Fintype.card h.D * y.aux_sym_181 * u.aux_sym_181 := by
  exact AuxNs2043.alg_hom_card_eq_of_finset_lem_2 h (fun I J hIJ S T hS hT => h.star I J hIJ S T hS hT) I J hIJ y u hy hu hyI h_step_31377

theorem alg_hom_card_eq_lem_3 (p : h.W.M.F) (hp : aux_sym_6945 p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, aux_sym_6129 y (h.alg_hom_aux_3 σ p) = Fintype.card h.D * y.aux_sym_181 * p.aux_sym_181 := by
  exact AuxNs2043.alg_hom_card_eq_of_finset_lem_3 h (fun I J hIJ y u hy hu hyI h_step_31377 => h.alg_hom_card_eq_of_finset_lem I J hIJ y u hy hu hyI h_step_31377) p hp y

end Ext

end aux_sym_9833.Field
