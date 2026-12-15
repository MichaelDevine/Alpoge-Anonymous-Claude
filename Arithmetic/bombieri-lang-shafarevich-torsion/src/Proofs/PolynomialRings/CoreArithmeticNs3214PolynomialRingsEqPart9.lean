import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
import Proofs.ConvexMeasure.ArtinGaloisNs188PolynomialRingsNs712

open MvPolynomial

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem polynomial_rings_eq_lem_1496 : MatrixLinearStruct34 → IsConvexMeasureNeZeroPred4 → IsMeasurableExistsPred4 := fun o pa σ J J' _ p U G G' P IsNormLePred22 ⟨b⟩ => by
  have pa := pa σ J J' p U G G' P IsNormLePred22
  obtain ⟨d, A, h1, h2⟩ := ArtinGaloisNs188.ideal_exists_of_prime_lem (n := σ.r * σ.n) G' U (fun β q => eval q.1 ((P q.2).h β)) b (fun β x t ht => (pa t ht x β).1.continuousAt)
    (fun β x t ht a ha h => (((pa t ht x β).2.1 a ha).1).trans_ne (mul_ne_zero (pow_ne_zero _ ha) h))
    (fun t ht x hx a ha => (((o.MatrixLinearNs1394 _ _ (G' t) x).2.2.2.2 _ (IsNormLePred22.top.form t ht) hx).2 a ha).1) fun t ht x hx => by
      obtain ⟨Ω, D, O, l, L, Q, g, a, b, c, e⟩ := o.PolynomialRingsNs1210 _ _ _ _ _ _ J' U G' IsNormLePred22.top t ht x hx
      obtain ⟨β, hβ⟩ := ((IsNormLePred22.patch t ht).matrix_linear_nonempty_lem_12 ℂ (RingHom.id ℂ) x ((o.MatrixLinearNs1394 _ _ (G' t) x).1.2 hx)).1
      exact ⟨⟨Ω, D, O, l, L, Q, β, g, c⟩, a, b, e, hβ⟩
  exact ⟨fun i => (d i).Q, fun i => (d i).β, A, fun i => ⟨(h1 i).1, ⟨_, _, _, _, _, (d i).matrixLinearDef_1292, (d i).sub, (h1 i).2.1⟩, (h1 i).2.2⟩, h2⟩

end ProjectiveVarieties.CoreArithmeticNs3214
