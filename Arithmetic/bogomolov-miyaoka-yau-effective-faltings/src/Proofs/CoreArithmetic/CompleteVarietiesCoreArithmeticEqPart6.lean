module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing
public import Proofs.WittSubspace.WittSubspaceNs196WittSubspaceEq

@[expose] public section

namespace Arithmetic2.CompleteVarieties

theorem core_arithmetic_eq_lem_21290 : WittSubspaceNs196 := by
  intro hL k _ _ V D l hl F _ _ _ P hP
  obtain ⟨U, f, s, t, hxU, hf, -, hb⟩ := hl P.pt
  obtain ⟨N, hN⟩ := WittSubspaceNs196.witt_subspace_le_lem_618 fun j => P.value_2 (t j)
  obtain ⟨N', hN'⟩ := hb N
  have hD : SchemesCurvesPointsNs.IsUnitAt P.pt (D.eqn P.pt) := not_not.1 hP
  have hu : SchemesCurvesPointsNs.IsUnitAt P.pt f := by
    simpa [div_mul_cancel₀ _ (D.schemes_curves_ne_zero_lem_142 P.pt)] using (hf P.pt hxU).mul hD
  have core_arithmetic_eq_lem_15176 : P.value_2 f ≠ 0 := P.schemes_curves_iff_lem_154.2 hu
  have h_step_hyp_43518 : ((N' : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N'.ne_zero
  refine (((hL F).2.2.1 _ core_arithmetic_eq_lem_15176).1.union ((hL F).2.2.1 _ h_step_hyp_43518).1).subset fun w hw => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  have hB : w.bound N' = 1 := by simp [Place.bound, hc.2]
  have h := hN' F P w hxU hP fun j => hN w j
  rw [hB, Real.log_one, hc.1, Real.log_one, add_zero] at h
  exact hw (abs_nonpos_iff.1 h)

end Arithmetic2.CompleteVarieties
