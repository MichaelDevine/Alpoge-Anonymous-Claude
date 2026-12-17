module
public import Proofs.Weierstrass.WeierstrassNumberFieldRingHomEqZero
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateFieldEq2
public import Proofs.Weierstrass.WeierstrassNumberFieldValuation4
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberFieldLe6
public import Proofs.NumberField.NumberFieldValuationMatrixLe

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem aux_lem_27783 : weierstrassNumberFieldMatrixDef_3 := by
  intro B hB F _ _ W p d _ L _ _ f a b h_step_23599 hd hp h_step_21788 hab h_step_6688
  obtain ⟨hΔ, aux_sym_7610, h_step_46349, -⟩ := h_step_23599
  have hj := ne_zero_of_weierstrass_number_field_lem_2 hΔ aux_sym_7610
  have hj' := ne_of_weierstrass_number_field_lem hΔ aux_sym_7610
  obtain ⟨X₀, h_step_36059, hgen⟩ :=
    eq_of_complex_lem_865 (fun _ hα => eq_of_ring_hom_complex_lem_31 f hΔ aux_sym_7610 a hα) h_step_6688
  have aux_sym_6395 := det_le_of_matrix_finrank_lem hB f hΔ aux_sym_7610 hd a b h_step_36059 hgen
  have hpos : 0 < X₀.det := h_step_36059.1
  have hn : 1000 * X₀.det < p := by
    have : ((1000 * B (60 * d ^ 2) : ℕ) : ℤ) < p := by exact_mod_cast h_step_21788
    push_cast at this
    linarith
  have aux_sym_5060 : (X₀.map ((↑) : ℤ → ZMod p)).det = ((X₀.det : ℤ) : ZMod p) := by
    rw [show X₀.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X₀ from rfl,
      ← RingHom.map_det]
    rfl
  have hY : (X₀.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
    rw [aux_sym_5060]
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have := Int.le_of_dvd hpos h
    linarith
  obtain ⟨M, aux_sym_7333, hMp, hM⟩ :=
    matrix_ring_hom_eq_zero_of_intermediate_field_lem f h_step_46349 hp a b hab h_step_36059 hn
  refine ⟨X₀, X₀.map ((↑) : ℤ → ZMod p), M, rfl, hgen, hY,
    zmod_eq_of_matrix_det_lem_2 hB f hΔ hj hj' aux_sym_7610 hd hp h_step_21788 a b h_step_36059 hgen hY, aux_sym_7333, hMp, ?_⟩
  intro w s hw h_step_26083 hs hsab
  refine ⟨hM w s hw h_step_26083 hs hsab, ?_⟩
  have h_step_33581 : aux_sym_7900 w (6 * p : L) = 0 := by
    have h := eq_zero_of_number_field_lem_21 (w := w) (x := 6 * p) (y := M) aux_sym_7333.ne'
      (by push_cast; exact hw)
    push_cast at h
    exact h
  exact matrix_zmod_le_of_finrank_lem hB f hΔ hj hj' aux_sym_7610 hd hp h_step_21788 a b h_step_36059 hgen w s h_step_33581 h_step_26083 hs hsab

end AuxNs3019.AuxNs273
