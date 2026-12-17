import Proofs.NumberField.NumberFieldMvpolyPowerSeries2
import Proofs.Derivation.DerivationMvpolyMatrix8
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq3

namespace aux_sym_5167.AuxNs108
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 AuxNs5160

theorem aux_lem_25718 : mvpolyMatrixAevalDef_5 := by
  intro k _ _ d g e N 𝓛 c a v ξ he h_step_7586 hg hS aux_sym_6589 hξ ha
  have hr : 𝓛.s + aux_decl_128 𝓛 a ξ ≤ d + N + 1 := by
    have h1 : Fintype.card (finsetDef_145 𝓛) = d - 𝓛.s := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
    have h2 : 𝓛.s ≤ d := by simpa using Finset.card_le_univ (Finset.univ.map 𝓛.e)
    have h3 : Fintype.card (aevalDef_26 a ξ) ≤ N := by
      simpa using Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i => aeval a (ξ i) ≠ 0))
    simp only [aux_decl_128, AuxNs105, Fintype.card_sum, Fintype.card_unit]
    omega
  have hT : ∀ j : Fin 𝓛.s, j ∈ Finset.univ.map (aux_sym_2671 𝓛 a ξ).e := fun j =>
    Finset.mem_map_of_mem (aux_sym_2671 𝓛 a ξ).e (Finset.mem_univ j)
  refine ⟨aux_decl_128 𝓛 a ξ, aux_sym_2671 𝓛 a ξ, c, aux_sym_296 𝓛 a ξ, aux_decl_207 𝓛 a ξ v, aux_decl_207 𝓛 a ξ v,
    fun z => .inr ((aux_sym_329 𝓛 a ξ).symm (.inr (.inr z))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, hr, rfl,
    aux_lem_22507 𝓛 a ξ hg h_step_7586 hξ, rfl, ?_, rfl, fun z => ⟨by simp [aux_sym_296, aevalDef_19], fun j => by
      simp [aux_decl_207, mvpolyMatrixAevalDef_2]⟩, mvpoly_aeval_eq_lem_68 𝓛 a ξ he hξ⟩
  exact
    { ne_zero := aux_ne_zero_lem_1156 ξ ha
      zero := fun i => aux_eq_zero_lem_1759 ξ c hS (aux_sym_329 𝓛 a ξ i)
      aeval_fld_4 := aeval_ne_zero_lem_18 ξ c hS
      etale := ⟨fun i hi => absurd (hT i) hi, fun w hw _ => funext fun l => hw l (hT l)⟩
      dual := fun i j => rfl
      tangent := fun i m => eq_zero_of_matrix_lem_18 ξ c aux_sym_6589 i (aux_sym_329 𝓛 a ξ m)
      aux_sym_1516 := fun i j => rfl
      aux_sym_8078 := fun i => ⟨fun m => eq_zero_of_matrix_lem_18 ξ c aux_sym_6589 i (aux_sym_329 𝓛 a ξ m),
        fun j hj => absurd (hT j) hj⟩ }

end aux_sym_5167.AuxNs108
