module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Galois.GaloisNumberFieldMatrix42

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

namespace Ext.MeasureGaloisNs91
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem card_lem_2 : 0 < Fintype.card h.D := by
  rw [← Module.finrank_eq_card_basis h.b]
  exact Module.finrank_pos

theorem aux_lem_19961 (U : h.A.M.Sub Unit) : aux_sym_3844.aux_sym_6360 (h.ext Unit U) = aux_sym_3844.aux_sym_6360 U := by
  have h1 := h.card_fld_10 (h.ext Unit U)
  rw [h.aux_sym_2495, aux_sym_3844.sum_eq_lem_443] at h1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast card_lem_2 h
  exact (mul_left_cancel₀ hd.ne' h1).symm

theorem aux_eq_lem_270 : h.ext Unit ⊤ = ⊤ := by
  apply h.e_inj Unit
  rw [h.aux_sym_2495, map_top]
  simp

theorem aux_lem_120 (U V : h.A.M.Sub Unit) : h.ext Unit (U ⊓ V) = h.ext Unit U ⊓ h.ext Unit V := by
  apply h.e_inj Unit
  rw [map_inf (h.e Unit), h.aux_sym_2495, h.aux_sym_2495, h.aux_sym_2495]
  exact (AuxStruct26.Sub.aux_eq_lem_2226 _ _)

def auxDef_3681 (y : h.A.M.F) : h.W.M.F :=
  aux_sym_6440.aux_decl_211 (h.ext Unit) (fun U => aux_lem_19961 h U) (aux_eq_lem_270 h) y

theorem aux_lem_25490 (x : aux_sym_1917 aux_sym_247) (hx : x.AuxNs392) : h.W.F x = auxDef_3681 h (h.A.F x) :=
  aux_sym_6440.ext (funext fun a => by simp [auxDef_3681, aux_sym_6440.aux_sym_824, h.fld_1952 x a hx])

theorem aux_eq_lem_9238 (y : h.A.M.F) {δ θ : ℝ} (hδ : 0 < δ) :
    auxDef_3681 h (y.aux_decl_82 δ θ hδ) = (auxDef_3681 h y).aux_decl_82 δ θ hδ :=
  aux_sym_6440.ext (funext fun a => by simp [auxDef_3681, aux_sym_6440.aux_sym_824, aux_sym_6440.aux_eq_lem_12189])

theorem eq_of_nnreal_lem_551 (y : h.A.M.F) (a : ℝ≥0) : auxDef_3681 h (y.aux_decl_133 a) = (auxDef_3681 h y).aux_decl_133 a :=
  aux_sym_6440.eq_of_nnreal_lem_240 _ _ _ a y

theorem aux_lem_5871 {y : h.A.M.F} (hy : h.A.AuxNs1526 y) : h.AuxNs1526 (auxDef_3681 h y) := by
  refine ⟨?_, fun a => ?_⟩
  · have : Set.range (auxDef_3681 h y).step = (h.ext Unit) '' Set.range y.step := by
      ext U; simp [auxDef_3681, aux_sym_6440.aux_sym_824]
    rw [this]; exact hy.1.image _
  · simp only [auxDef_3681, aux_sym_6440.aux_sym_824]
    exact h.aux_sym_11001 _ (hy.2 a)

theorem aux_eq_lem_4863 {y : h.A.M.F} (hy : h.A.AuxNs1526 y) : h.aux_decl_136 (auxDef_3681 h y) = h.deg.D y := by
  simp only [Ext.aux_decl_136, AuxNs273.D, auxDef_3681, aux_sym_6440.aux_sym_824]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => h.aux_eq_lem_4372 _ (hy.2 a))

theorem aux_eq_lem_6184 (y : h.A.M.F) : aux_sym_2804 (auxDef_3681 h y) = aux_sym_2804 y := by
  have h0 : auxDef_3681 h 0 = 0 := aux_sym_6440.aux_eq_zero_lem_473 _ _ _
  unfold aux_sym_2804
  rw [← h0]
  exact (aux_sym_6440.aux_lem_12860 _ _ _ (aux_lem_120 h)).dist_eq y 0

end Ext.MeasureGaloisNs91

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

open Ext.MeasureGaloisNs91 in
theorem iff_of_nnreal_lem_5 (x : aux_sym_1917 aux_sym_247) (hx : x.AuxNs392) {δ θ : ℝ} (hδ : 0 < δ) (a : ℝ≥0) :
    (h.AuxNs1526 (((h.W.F x).aux_decl_82 δ θ hδ).aux_decl_133 a) ↔ h.A.AuxNs1526 (((h.A.F x).aux_decl_82 δ θ hδ).aux_decl_133 a)) ∧
      h.aux_decl_136 (((h.W.F x).aux_decl_82 δ θ hδ).aux_decl_133 a) = h.deg.D (((h.A.F x).aux_decl_82 δ θ hδ).aux_decl_133 a) := by
  have hA := (h.aux_sym_8186.aux_sym_8746 x δ θ hδ a hx).1
  have hE : ((h.W.F x).aux_decl_82 δ θ hδ).aux_decl_133 a = auxDef_3681 h.toExt (((h.A.F x).aux_decl_82 δ θ hδ).aux_decl_133 a) := by
    rw [aux_lem_25490 h.toExt x hx, eq_of_nnreal_lem_551, aux_eq_lem_9238]
  rw [hE]
  exact ⟨⟨fun _ => hA, fun _ => aux_lem_5871 h.toExt hA⟩, aux_eq_lem_4863 h.toExt hA⟩

open Ext.MeasureGaloisNs91 in
theorem aux_sym_2657 (x : aux_sym_1917 aux_sym_247) (hx : x.AuxNs392) : aux_sym_2804 (h.W.F x) = aux_sym_2804 (h.A.F x) := by
  rw [aux_lem_25490 h.toExt x hx, aux_eq_lem_6184]

theorem aux_exists_lem_123 : ∃ c : ℝ, ∀ aux_sym_9065 ≥ c, h.nnrealDef_145 aux_sym_9065 := by
  refine ⟨2000, fun aux_sym_9065 hc x δ θ hδ a hx => ?_⟩
  obtain ⟨hiff, h_step_43670⟩ := h.iff_of_nnreal_lem_5 x hx hδ a
  obtain ⟨hA, hD⟩ := h.aux_sym_8186.aux_sym_8746 x δ θ hδ a hx
  refine ⟨hiff.2 hA, ?_⟩
  rw [h_step_43670, h.aux_sym_2657 x hx]
  have hn : 0 ≤ aux_sym_2804 (h.A.F x) + δ := add_nonneg (aux_sym_6881 _) hδ.le
  exact hD.trans (mul_le_mul_of_nonneg_right hc hn)

end AuxStruct6

end aux_sym_9833.Field
