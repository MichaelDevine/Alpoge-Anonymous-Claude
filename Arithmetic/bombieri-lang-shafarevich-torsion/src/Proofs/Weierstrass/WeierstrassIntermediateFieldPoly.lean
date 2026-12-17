import Mathlib
import Proofs.Weierstrass.WeierstrassPolyRingHomEq
import Proofs.Weierstrass.WeierstrassPolyMatrix
import Proofs.Weierstrass.WeierstrassPolyAlgHom4
import Proofs.Weierstrass.WeierstrassPolyMatrixIff
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField2
import Proofs.Weierstrass.WeierstrassMod2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.G.AuxNs818

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem aux_lem_1843 (aux_sym_7933 : algebraicClosure ℚ ℂ) :
    (aux_sym_8266.aux_sym_7379 aux_sym_7933).map (algebraMap (algebraicClosure ℚ ℂ) ℂ) =
      aux_sym_8266.aux_sym_7379 (algebraMap (algebraicClosure ℚ ℂ) ℂ aux_sym_7933) := by
  ext <;> simp [aux_sym_8266.aux_sym_7379, aux_sym_8266.aux_decl_67]

theorem aux_lem_32499 : aux_sym_1422.G.auxDef_6006 := by
  intro l L hl hc w N hN hw L' hL'
  obtain ⟨aux_sym_7933, rfl⟩ : ∃ aux_sym_7933 : algebraicClosure ℚ ℂ, algebraMap (algebraicClosure ℚ ℂ) ℂ aux_sym_7933 = l :=
    ⟨⟨l, mem_algebraicClosure_iff.2 hl⟩, rfl⟩
  set ι := algebraMap (algebraicClosure ℚ ℂ) ℂ with h_step_29164
  obtain ⟨m, h_step_53098, h_step_37410⟩ := aux_sym_8266.C.aux_lem_3361 (algebraicClosure ℚ ℂ) ℂ ι aux_sym_7933
  have hfin := of_complex_lem_925 (ι aux_sym_7933) L hc w N hN hw
  have aux_sym_4786 : ∃ aux_sym_8380 : (aux_sym_8266.aux_sym_7379 aux_sym_7933).toAffine.Point, m aux_sym_8380 = complexDef_307 L (ι aux_sym_7933) w := by
    cases hT : complexDef_307 L (ι aux_sym_7933) w with
    | zero => exact ⟨0, map_zero m⟩
    | some x y h =>
      have h_step_26621 : addOrderOf (Point.some x y h : (aux_sym_8266.aux_sym_7379 (ι aux_sym_7933)).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := aux_sym_8266.aux_sym_6392.aux_lem_25525 (ι aux_sym_7933) hl x y h h_step_26621
      obtain ⟨x0, rfl⟩ : ∃ x0 : algebraicClosure ℚ ℂ, ι x0 = x :=
        ⟨⟨x, mem_algebraicClosure_iff.2 hx⟩, rfl⟩
      obtain ⟨aux_sym_3129, rfl⟩ : ∃ aux_sym_3129 : algebraicClosure ℚ ℂ, ι aux_sym_3129 = y :=
        ⟨⟨y, mem_algebraicClosure_iff.2 hy⟩, rfl⟩
      have h0 : (aux_sym_8266.aux_sym_7379 aux_sym_7933).toAffine.Nonsingular x0 aux_sym_3129 := by
        refine (WeierstrassCurve.Affine.map_nonsingular (aux_sym_8266.aux_sym_7379 aux_sym_7933).toAffine ι.injective x0 aux_sym_3129).1 ?_
        convert h using 2
        exact aux_lem_1843 aux_sym_7933
      obtain ⟨h', e⟩ := h_step_37410 x0 aux_sym_3129 h0
      exact ⟨_, e⟩
  obtain ⟨aux_sym_8380, aux_sym_4786⟩ := aux_sym_4786
  have h_step_27840 : IsOfFinAddOrder aux_sym_8380 := by
    rw [← addOrderOf_pos_iff, ← addOrderOf_injective m h_step_53098, aux_sym_4786, addOrderOf_pos_iff]
    exact hfin
  have : Finite (AddSubgroup.zmultiples aux_sym_8380) := h_step_27840.finite_zmultiples
  have aux_sym_6589 := (aux_sym_8266.F.aux_lem_32996 (algebraicClosure ℚ ℂ) ℂ ι aux_sym_7933 m h_step_37410
    (AddSubgroup.zmultiples aux_sym_8380)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, aux_sym_4786] at aux_sym_6589
  have h_step_41376 : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := aux_sym_8266.aux_sym_6392.aux_lem_22098 (ι aux_sym_7933) L L' hc h_step_41376
  rw [eq_of_complex_lem_421 (ι aux_sym_7933) L L' hc w hL'] at h1
  have h_step_6521 : aux_sym_8266.aux_sym_6392.aux_sym_1134 L' (aux_sym_8266.aux_decl_67 (ι aux_sym_7933)) = (aux_sym_8266.g aux_sym_7933 (AddSubgroup.zmultiples aux_sym_8380)).map ι := by
    rw [h1]
    convert aux_sym_6589 using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) h_step_6521
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) h_step_6521
  simp only [coeff_map, (coeff_eq_of_complex_lem_3 L' _).1, (coeff_eq_of_complex_lem_3 L' _).2] at c1 c0
  have ha : aux_sym_8266.aux_decl_67 (ι aux_sym_7933) = ι (aux_sym_8266.aux_decl_67 aux_sym_7933) := by simp [aux_sym_8266.aux_decl_67]
  rw [ha] at c1 c0
  set aux_sym_1323 := (aux_sym_8266.g aux_sym_7933 (AddSubgroup.zmultiples aux_sym_8380)).coeff 1
  set q0 := (aux_sym_8266.g aux_sym_7933 (AddSubgroup.zmultiples aux_sym_8380)).coeff 0
  have hg2 : L'.g₂ = ι (4 * (aux_sym_8266.aux_decl_67 aux_sym_7933 ^ 2 / 3 - aux_sym_1323)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι (4 * (aux_sym_8266.aux_decl_67 aux_sym_7933 ^ 3 / 27 - 4 * (aux_sym_8266.aux_decl_67 aux_sym_7933 ^ 2 / 3 - aux_sym_1323) * aux_sym_8266.aux_decl_67 aux_sym_7933 / 12 - q0)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c0 + (4 * ι (aux_sym_8266.aux_decl_67 aux_sym_7933) / 3) * c1
  have hK : ∀ q : algebraicClosure ℚ ℂ, IsAlgebraic ℚ (ι q) := fun q =>
    mem_algebraicClosure_iff.1 (by rw [h_step_29164, IntermediateField.algebraMap_apply]; exact q.2)
  rw [hg2, hg3]
  exact ⟨hK _, hK _⟩

end

end aux_sym_1422.G.AuxNs818

namespace aux_sym_1422.G

theorem aux_lem_25920 : auxDef_6006 := AuxNs818.aux_lem_32499

theorem aux_lem_11762 : aux_sym_10825 := ⟨aux_lem_6662, aux_lem_17992, aux_lem_25920⟩

end aux_sym_1422.G
