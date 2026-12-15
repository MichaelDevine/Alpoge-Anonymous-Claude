import Proofs.PolynomialRings.UniformPoints2MvpolyPolySupp
import Proofs.PolynomialRings.PolynomialRingsNs2022PolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.PolynomialRingsNs2022
open MvPolynomial

theorem sum_eq_lem_6 (val_iff_lem_160 : UniformBounds.IsMatrixLinearExistsPred558) : UniformPoints2.IsPolynomialRingsMemPred18 := by
  intro k K _ _ _ _ fg σ _ _ ι κ _ _ x y x1 tb e O b ⟨matrix_linear_eq_lem_4104, val_mem_fld, u, i, d, hu⟩
  have o := (val_iff_lem_160 k K fg σ O u i d).1.2
  refine ⟨o, fun τ δ P ⟨p1, p2⟩ => le_antisymm (Finset.sup_le fun α m => ?_) ?_⟩
  · rw [mvpolyPolyMvpolyDef_202, coeff_map]
    exact IsMvpolyPolyCardExistsPred10 o ((Finset.le_sup (f := fun α => (P.coeff α).totalDegree) (support_map_subset _ _ m)).trans p2.le)
  · obtain ⟨α, m, s⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 fun z : P = 0 =>
      not_isUnit_zero (p1 0 fun α => by simp [z])) fun α => (P.coeff α).totalDegree
    obtain ⟨β, l⟩ := top val_iff_lem_160 fg x1 tb e matrix_linear_eq_lem_4104 val_mem_fld d hu (p := fun α => P.coeff α) p1 (mem_support_iff.1 m)
    have c : (mvpolyPolyMvpolyDef_202 y P).coeff β = aeval y (P.coeff β) := coeff_map _ _ _
    rw [← s, p2, ← c] at l
    refine l.trans (Finset.le_sup (f := fun α => O.valuation ((mvpolyPolyMvpolyDef_202 y P).coeff α)) (mem_support_iff.2 fun z => ?_))
    rw [z, map_zero] at l
    exact (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) δ).not_ge l

end UniformPoints2.PolynomialRingsNs2022
