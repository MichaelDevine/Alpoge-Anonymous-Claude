import Proofs.Matrix.MatrixLinearMapComplex22
import Proofs.Matrix.MatrixSubmoduleLinearMapEq41

set_option autoImplicit false
namespace AuxNs5875.AuxNs3580
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.Lie aux_sym_6671.LT aux_sym_6671.LT.A

theorem aux_sym_7791 : H.matrixLinearMapDef_13 := fun D U y h => by
  obtain ⟨m, L', φ, ψ, hm, -, mU, aux_sym_11010, aux_sym_7854, aux_sym_6728, -⟩ := matrix_linear_map_iff_lem_2 (E := ⊥) (aux_sym_2353 (aux_lem_29533 h).2.1)
  have inj : Function.Injective (aux_sym_10798 φ).mulVec := Function.LeftInverse.injective aux_sym_11010
  have q : aux_sym_4062 (φ.map (Int.cast : ℤ → ℚ)) = aux_sym_833 φ := Matrix.ext fun _ _ => Rat.cast_intCast _
  have ir : Function.Injective (aux_sym_833 φ).mulVec := fun x y e => aux_injective_lem_170 (inj ((aux_eq_lem_3172 φ x).symm.trans ((congrArg aux_sym_135 e).trans (aux_eq_lem_3172 φ y))))
  have hr : ∀ x, aux_sym_833 φ * ad L' ℝ x = ad D.L ℝ (aux_sym_833 φ *ᵥ x) * aux_sym_833 φ := fun x => ext_iff_mulVec.2 fun y => aux_injective_lem_170 (by
    simp only [← mulVec_mulVec, aux_eq_lem_7569, aux_eq_lem_3172, hm])
  have aux_sym_5652 : ∀ x, x ∈ aux_sym_4713 (D.aux_sym_1508 U) ↔ ∃ u, aux_sym_833 φ *ᵥ u = x := fun x => ⟨fun a => (aux_lem_29 ((aux_sym_6728 aux_sym_4629 _).trans (congrArg ψ (aux_eq_lem_7416 x)))).imp fun y e =>
    aux_injective_lem_170 (by rw [aux_eq_lem_3172, e, aux_sym_7854 _ (aux_lem_1289.2 a)]), fun ⟨y, e⟩ => aux_lem_1289.1 (by rw [← e, aux_eq_lem_3172]; exact mU _)⟩
  have l := aux_sym_2070.2 (aux_sym_10098 h)
  obtain ⟨b, i, j⟩ := aux_mem_lem_2443 h h.2.2
  obtain ⟨J', rfl⟩ := (aux_sym_5652 b).1 i
  obtain ⟨p, e⟩ := aux_sym_8522 (J' := J') h.1 ir hr (ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, aux_eq_lem_10312, aux_iff_lem_1689.1 (aux_eq_lem_7561.le j).2 _ (l ((aux_sym_5652 _).2 ⟨v, rfl⟩)), neg_zero, zero_mulVec])
    (fun x a => ir ((aux_eq_zero_lem_425 h ((aux_sym_5652 _).2 ⟨x, rfl⟩) fun w c => by
      obtain ⟨w, rfl⟩ := (aux_sym_5652 w).1 c
      rw [mulVec_mulVec, ← hr, a, Matrix.mul_zero, zero_mulVec]).trans (mulVec_zero _).symm)) aux_sym_5652 l h.2.2 aux_mem_lem_985
  have t : aux_sym_4713 (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) = aux_sym_4713 (D.aux_sym_1508 U) := by
    rw [← Submodule.map_top, aux_lem_7492, q]
    exact Submodule.ext fun x => ⟨fun ⟨u, _, e⟩ => (aux_sym_5652 x).2 ⟨u, e⟩, fun a => ((aux_sym_5652 x).1 a).imp fun u e => ⟨aux_lem_29828, e⟩⟩
  refine ⟨⟨m, L', J', p⟩, φ.map Int.cast, (LinearMap.finrank_range_of_inj (f := (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) fun x y e => aux_lem_29068 (inj
    ((aux_eq_lem_12289 φ x).symm.trans ((congrArg aux_decl_38 e).trans (aux_eq_lem_12289 φ y))))).trans (Module.finrank_fin_fun ℚ), fun x => ext_iff_mulVec.2 fun y =>
      aux_lem_29068 (by simp only [← mulVec_mulVec, aux_eq_lem_12169, aux_eq_lem_12289 φ, hm]), le_antisymm (aux_sym_2070.1 t.le) (aux_sym_2070.1 t.ge), ?_, ?_⟩ <;> rw [q]
  exacts [j, e]
end AuxNs5875.AuxNs3580
