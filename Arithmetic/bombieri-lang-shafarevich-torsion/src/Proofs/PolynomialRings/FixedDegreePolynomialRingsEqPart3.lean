import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

theorem polynomial_rings_eq_lem_1264 : IsMvpolyPolyProdEqPred := by
  intro hL σ ι _ F a N B b k ha hF
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i, Bounded2 (N * B) (F i ^ (N - k i)) := fun i =>
    (hL σ σ ((N - k i) * B) (N * B) (F i ^ (N - k i)) 0).1
      (Nat.mul_le_mul_right B (Nat.sub_le N (k i)))
      ((hL σ σ B 0 (F i) 0).2.2.2.2.2.2.2.1 (hF i) (N - k i))
  have mvpoly_poly_tot_deg_le_lem_206 : Bounded2 (card ι * (N * B)) (∏ i, F i ^ (N - k i)) := by
    have h := ((hL σ ι (N * B) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun i => F i ^ (N - k i)) fun i _ => deriv_coeff_nat_deg_le_lem_6 i).2
    simpa [Finset.card_univ] using h
  exact (hL σ σ b (card ι * (N * B)) a (∏ i, F i ^ (N - k i))).2.2.2.2.2.2.1 ha mvpoly_poly_tot_deg_le_lem_206

end Arithmetic2.FixedDegree
