import Proofs.IntermediateField.IntermediateFieldMvpolyPoly20
import Proofs.MvPolynomial.MvpolyPolyIdealEqZero

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs6037
open MvPolynomial

theorem aux_decl_27 (aux_sym_3308 : aux_sym_9017.ringHomAlgHomProdDef) : AuxNs2186.auxDef_7607 := by
  intro k K _ _ _ _ fg σ _ _ ι κ _ _ x y x1 tb e O b ⟨aux_sym_3389, aux_sym_8180, u, i, d, hu⟩
  have o := (aux_sym_3308 k K fg σ O u i d).1.2
  refine ⟨o, fun τ δ P ⟨p1, p2⟩ => le_antisymm (Finset.sup_le fun α m => ?_) ?_⟩
  · rw [aux_sym_5223, coeff_map]
    exact aux_sym_2926 o ((Finset.le_sup (f := fun α => (P.coeff α).totalDegree) (support_map_subset _ _ m)).trans p2.le)
  · obtain ⟨α, m, s⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 fun z : P = 0 =>
      not_isUnit_zero (p1 0 fun α => by simp [z])) fun α => (P.coeff α).totalDegree
    obtain ⟨β, l⟩ := top aux_sym_3308 fg x1 tb e aux_sym_3389 aux_sym_8180 d hu (p := fun α => P.coeff α) p1 (mem_support_iff.1 m)
    have c : (aux_sym_5223 y P).coeff β = aeval y (P.coeff β) := coeff_map _ _ _
    rw [← s, p2, ← c] at l
    refine l.trans (Finset.le_sup (f := fun α => O.valuation ((aux_sym_5223 y P).coeff α)) (mem_support_iff.2 fun z => ?_))
    rw [z, map_zero] at l
    exact (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) δ).not_ge l

end AuxNs2186.AuxNs6037
