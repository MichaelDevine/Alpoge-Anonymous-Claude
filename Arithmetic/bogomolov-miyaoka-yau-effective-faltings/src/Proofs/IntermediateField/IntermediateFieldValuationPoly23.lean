import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val

open Module AuxNs6291 IntermediateField Polynomial
open scoped NNReal Classical

theorem aux_lem_33004 : auxDef_10448 := by
  intro hRS h_step_41530 hH h_step_30612 hP k K _ _ _ _ X s b hb β η hη
  obtain ⟨p, hp, -⟩ := hP k β s b hb.inj
  have hsum : ∑ i, aux_sym_4713 X (b i) η = 0 := (hRS k K X s b hb η hη).1
  have aux_sym_1982 : 0 ≤ aux_sym_5630 (aux_decl_53 β) X b 2 η :=
    (hH k K X s b hb (aux_decl_53 β) (fun a => (β a).2) (by simp [aux_decl_53]) (fun a a' => by simp [aux_decl_53]) 2 η hη 1).2.1
  refine ⟨fun π => if π.2 = p π.1 then
    (b π.1 - b π.2) * (∑ l with β (b l - b π.1) < β (b π.1 - b π.2), aux_sym_4713 X (b l) η) else 0, ?_, ?_⟩
  · intro π
    dsimp only
    split_ifs with h
    · by_cases aux_sym_8036 : π.1 = π.2
      · simpa [aux_sym_8036] using aux_sym_1982
      have hpos : (0 : ℝ) < β (b π.1 - b π.2) := by
        have : b π.1 - b π.2 ≠ 0 := sub_ne_zero.2 (fun e => aux_sym_8036 (hb.inj e))
        exact_mod_cast (Valuation.pos_iff β).2 this
      have hd := (h_step_30612 k K X s b hb β η hη (b π.1) _ hpos).1
      have hle : aux_sym_7356 (aux_decl_53 β) X b 2 η (b π.1) (β (b π.1 - b π.2)) ≤ aux_sym_5630 (aux_decl_53 β) X b 2 η :=
        le_ciSup (f := fun π : Fin s × Fin s => aux_sym_7356 (aux_decl_53 β) X b 2 η (b π.1) (aux_decl_53 β (b π.1 - b π.2)))
          (Set.finite_range _).bddAbove π
      simp only [NNReal.coe_lt_coe] at hd
      rw [map_mul, NNReal.coe_mul, mul_comm]
      exact hd.trans hle
    · simpa using aux_sym_1982
  · intro u
    rw [(h_step_41530 k K X s b hb η hη).2.2.2 u, hp u _ hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hi : b i - b (p i) = 0
    · have : i = p i := hb.inj (sub_eq_zero.1 hi)
      rw [← this]
      simp
    · simp only [aux_sym_326]
      rw [← mul_assoc, div_mul_cancel₀ _ hi]

end aux_sym_5167.AuxNs6225.Val
