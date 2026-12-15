import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEqPart2
import Proofs.SchemesCurves.SchemesCurvesNs522PolynomialRingsIff

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12

theorem schemes_curves_eq_lem_3410 (_ : SchemesCurvesStruct212) : IsSchemesCurvesEventuallyPred := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc hE hK M fn O hO
  by_cases top : O = ⊤
  · exact ⟨fun _ => ⊤, fun _ _ => trivial, fun z _ _ _ => top ▸ trivial⟩
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := core_arithmetic_eq_lem_13762.val_fld_1790 K M fn.ex ⟨fn.ex, fun x hx =>
    (minpoly.mem_range_of_degree_eq_one K x (IsAlgClosed.degree_eq_one_of_irreducible K
      (minpoly.irreducible hx.isIntegral)))⟩ O hO top
  obtain ⟨w, hw⟩ := hl.1 u
  have : ∀ k, ∃ (P : ValuationSubring (L k)) (c : E k), Over (E k) P ∧ (w k ∈ P → w k = algebraMap _ _ c) := fun k => by
    by_cases a : IsIntegral (E k) (w k)
    · obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one (E k) _ (IsAlgClosed.degree_eq_one_of_irreducible _
        (minpoly.irreducible a))
      exact ⟨⊤, c, fun _ => trivial, fun _ => hc.symm⟩
    · have m : w k ∉ (integralClosure (E k) (L k)).toSubring := a
      have : IsIntegrallyClosedIn (integralClosure (E k) (L k)).toSubring (L k) :=
        inferInstanceAs (IsIntegrallyClosedIn (integralClosure (E k) (L k)) (L k))
      obtain ⟨V, v1, v2⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn m
      exact ⟨V, 0, fun c => v1 (Subalgebra.algebraMap_mem _ c), fun h => (v2 h).elim⟩
  choose P c p1 p2 using this
  obtain ⟨R, hR, -⟩ := core_arithmetic_eq_lem_13762.val_fld_4956 𝒰 L Ω ℓ (fun k _ => P k) hl fun k => ⟨fun _ _ => le_rfl,
    fun _ _ _ a _ => mul_mem a, fun _ _ _ a _ => add_mem a, (P k).mem_or_inv_mem,
      fun N => by simpa using p1 k ((N : ℕ) : E k)⁻¹⟩
  simp only [exists_const, SetLike.mem_coe] at hR
  have eq : R.comap (algebraMap M Ω) = O := by
    by_contra n
    have := core_arithmetic_eq_lem_20322 _ n fun a => by
      obtain ⟨a, rfl⟩ := he.1 a
      exact (congrArg (· ∈ R) (hc a)).mpr ((hR _).2 (.of_forall fun k => p1 k _))
    have := (SchemesCurvesNs528.polynomial_rings_iff_of_mvpoly_poly_lem hl).2 (((hR w).1 (hw ▸ this)).mono p2)
    rw [← hc, hw] at this
    exact u1 ((Subtype.ext this : u = algebraMap K M (e c)) ▸ hO _)
  refine ⟨P, p1, fun z w a b => eq ▸ ?_⟩
  exact (congrArg (· ∈ R) a).mpr ((hR w).2 b)

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
