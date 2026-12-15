import Proofs.ArtinGalois.ArtinGaloisNs2428Transfer
import Proofs.ArtinGalois.ArtinGaloisNs2428CoreArithmeticExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042.ArtinGaloisNs2428
open MvPolynomial IntermediateField MatrixLinearSysNs
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {O V : ValuationSubring Ω} {E : IntermediateField k Ω} {m : ℕ}

theorem artin_galois_prop_of_mvpoly_poly_lem_96 {O' : ValuationSubring Ω} {E' : IntermediateField k Ω} (hle : E ≤ E') (hO : Over k O)
    (G : Finset (MvPolynomial ι Ω)) (hG : abelianHeightsDef_160 G ⊆ E) {x : ι → Ω} (h0 : ∀ g ∈ G, eval x g = 0)
    (hd : IsMvpolyPolyExistsPred82 G {P | MatrixLinearNs730 P E ∧ eval x P = 0})
    (hc : ∀ a ∈ Algebra.adjoin k (abelianHeightsDef_160 G), a ∈ O ∧ a ∈ O' ∧ (O.valuation a < 1 ↔ O'.valuation a < 1))
    {h : MvPolynomial ι k} (H : SchemesCurvesNs922 E' O' x m h) : SchemesCurvesNs922 E O x m h := by
  obtain ⟨V, ⟨h1, h2, w, h3⟩, h4⟩ := H
  have hR : ∀ r ∈ Algebra.adjoin k (abelianHeightsDef_160 G), r ∈ E' := fun r hr => hle ((Algebra.adjoin_le hG : _ ≤ E.toSubalgebra) hr)
  refine artin_galois_prop_of_mvpoly_poly_lem_242 hO x w h fun j Q P a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 => ?_
  let A : Subring Ω := E.toSubring ⊓ O.toSubring
  let c : k →+* A := (algebraMap k Ω).codRestrict A fun a => ⟨E.algebraMap_mem a, hO a⟩
  have hA : MatrixLinearNs730 (MvPolynomial.map (algebraMap k Ω) h ^ j * bind₁ (fun i => MvPolynomial.map (algebraMap k Ω) (w i)) Q - P)
      A := fun α => by
    obtain ⟨Q, rfl⟩ := convex_measure_eq_lem_2872 A.subtype Q fun α => ⟨⟨_, a1 α, a2 α⟩, rfl⟩
    have e : ∀ T : MvPolynomial ι k, MvPolynomial.map (algebraMap k Ω) T =
      MvPolynomial.map A.subtype (MvPolynomial.map c T) := fun T => (MvPolynomial.map_map c A.subtype T).symm
    simp only [e]
    rw [← map_bind₁, ← map_pow, ← map_mul, coeff_sub, coeff_map]
    exact sub_mem (Subtype.property _) ⟨a3 α, (O.valuation_le_one_iff _).1 (polynomial_rings_le_lem_1128 α).le⟩
  obtain ⟨a, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hd A (fun r hr => ⟨hG hr, (hc r (Algebra.subset_adjoin hr)).1⟩) _ ⟨fun α => (hA α).1, by
    rw [map_sub, map_mul, map_pow, matrix_linear_iff_of_mvpoly_poly_lem_4, ← polynomial_rings_le_lem_1056, sub_eq_zero, ← funext fun a => matrix_linear_iff_of_mvpoly_poly_lem_4 x (w a)]
    exact congrArg _ (eval₂Hom_bind₁ _ _ _ _)⟩ hA
  exact artin_galois_prop_of_mvpoly_poly_lem_230 G (fun r hr => hle (hG hr)) (fun r hr => ⟨(hc r hr).1, (h1 r (hR r hr)).2 (hc r hr).2.1,
    (hc r hr).2.2.trans (mvpoly_poly_val_iff_lem h1 (hR r hr)).symm⟩) h2 h0 h3 h4 j Q P a a2 polynomial_rings_le_lem_1128 (fun g α => (mvpoly_poly_eq_lem_1986 g α).2) polynomial_rings_eq_lem_4406

end
end ArtinGaloisNs3042.ArtinGaloisNs2428
