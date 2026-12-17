import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule2
import Proofs.NumberField.NumberFieldDerivationMvpolyMem
import Proofs.Valuation.ValuationAlgHomSubalgebra
import Proofs.IntermediateField.IntermediateFieldValuationDerivationNeZero4
set_option autoImplicit false
noncomputable section
namespace aux_sym_3197.AuxNs1759
open Set aux_sym_10583 aux_sym_9017 AuxNs5267.aux_sym_2504.J
theorem aux_sym_2548 (aux_sym_2734 : aux_sym_3197.auxDef_5933) (aux_sym_7694 : aux_sym_9017.prodDef_39) (aux_sym_7975 : aux_sym_9017.submoduleDef_7) (aux_sym_1588 : aux_sym_3197.auxDef_2600) : aux_sym_3197.algHomFinsetDef_6 := by
  intro Ω R _ _ _ _ n z D co ι _ J x ⟨j₀, _, x₀⟩ m m0 g aux_sym_7426 kl
  have key : ∀ O : ValuationSubring R, Over Ω O → ∃ u : Fin n → R, (aux_sym_10349 J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧
      ∃ _ : Unit, O.valuation g ≤ O.valuation (auxDef_7729 D u ^ m) := fun O o => by
    by_cases aux_sym_6713 : g = 0
    · exact ⟨1, fun _ _ => map_one _, (), by rw [aux_sym_6713, map_zero]; exact zero_le⟩
    by_cases off : aux_sym_10349 J O.valuation x
    · obtain ⟨j, aux_sym_9735, l⟩ := off
      have xj : x j ≠ 0 := (Valuation.pos_iff _).1 (((Valuation.pos_iff O.valuation).2 x₀).trans_le (l j₀))
      have q : ∀ (V : ValuationSubring R) i, x i / x j ∈ V ↔ V.valuation (x i) ≤ V.valuation (x j) := fun V i => by
        rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 xj)]
      have a := ((aux_sym_7975 Ω R co.1 _ z D co.aux_sym_4243 _ m _).2.2 g aux_sym_7426).2.2 _ (fun i => x ((Fintype.equivFin ι).symm i) / x j) fun V _ h => by
        have b : aux_sym_10349 J V.valuation x := ⟨j, aux_sym_9735, fun i => (q V i).1 (by simpa using h (Fintype.equivFin ι i))⟩
        exact ite_eq_left fun _ => b
      obtain ⟨u, aux_sym_8300, b⟩ := aux_sym_2734 Ω R n z D co m m0 _ _ m g (fun V v => (a V v).mono (one_mul _).le) O o fun i => (q O _).2 (l _)
      rw [one_mul] at b
      obtain ⟨y, -, aux_sym_2778, y2⟩ := IntermediateFieldValuationNs36.aux_decl_863 (D := D) aux_sym_8300 fun e => aux_sym_6713 (by simpa [e, m0.ne'] using b)
      exact ⟨y, fun _ => aux_sym_2778, (), by rwa [map_pow, y2]⟩
    obtain ⟨l, e, h, aux_sym_2833, -, q⟩ := aux_sym_7694 Ω R co.1 _ z D co.aux_sym_4243 m m0 g aux_sym_6713 kl O o
    have h0 : ∏ c, h c ≠ 0 := fun a => aux_sym_6713 (by rw [q, a, div_zero, zero_pow m0.ne', mul_zero])
    refine ⟨h, fun a => absurd a off, (), ?_⟩
    rw [q, IntermediateFieldValuationNs36.aux_sym_6436 fun j => Finset.prod_ne_zero_iff.1 h0 j (Finset.mem_univ j), mul_div_cancel_left₀ _ h0, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => aux_sym_2833 j))
  obtain ⟨U, T, H⟩ := AuxNs752.AuxNs334 (Ω := Ω) aux_sym_1588 J x (fun u : Fin n → R => u) g (fun u (_ : Unit) => auxDef_7729 D u ^ m) key
  refine ⟨U, T, fun O => ?_⟩
  obtain ⟨u, aux_sym_2578, a, c, c1, -, b⟩ := H O
  refine ⟨u, aux_sym_2578, b.trans ?_, a⟩
  rw [map_mul, map_pow]
  refine mul_le_mul' ?_ le_rfl
  rcases c1 with rfl | c1
  · rw [map_one, map_one]
    exact aux_le_lem_338 _ _
  · exact aux_le_lem_7029 (fun c : T => algebraMap Ω R c) O ⟨c, c1⟩
end aux_sym_3197.AuxNs1759
