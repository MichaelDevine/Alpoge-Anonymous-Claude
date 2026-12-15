import Proofs.PolynomialRings.PolynomialRingsNs1080HomArtinGaloisNs1088
import Proofs.PolynomialRings.PolynomialRingsNs1456MvpolyPolyTot

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080.PolynomialRingsNs1456
open MvPolynomial Filter PolynomialRingsNs2250.A

theorem ideal_eq_lem_406 (convex_measure_eq_lem_6468 : IdealClosedMatrixStruct) (cut : PolynomialRingsNs1500) (cm : PolynomialRingsNs2250.CoreArithmeticNs2796.IdealPrimeStruct10) : PolynomialRingsStruct272 := fun ι _ b Z ⟨r, _, a, _, ⟨π, B, p1, constantZero, _, hB⟩, lt, h⟩ => by
  let I : Ideal (CoreArithmeticNs226 ι) := ⨅ y ∈ Z, RingHom.ker (eval y)
  have ideal_iff_lem_78 : ∀ P, P ∈ I ↔ ∀ y ∈ Z, eval y P = 0 := fun P => by simp only [I, Ideal.mem_iInf, RingHom.mem_ker]
  obtain ⟨w, wp, le, hw⟩ := mvpoly_poly_ideal_eq_zero_lem_18 π I fun A m => (mul_eq_zero.1 (MvPolynomial.funext (p := A * B) (q := 0) fun t => by
    rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_right]
    intro n
    obtain ⟨x, hx, rfl⟩ := hB t n
    exact (mvpoly_poly_tot_deg_ne_zero_lem_12 π x A).symm.trans ((ideal_iff_lem_78 _).1 m x hx))).resolve_right constantZero
  obtain ⟨q, h_step_hyp_35734, qp, hq, d⟩ := cm.1 ι Z w wp fun P m => le ((ideal_iff_lem_78 P).2 m)
  have d' := (((convex_measure_eq_lem_6468 ι q).1 qp).2.2 Z).2.1 d
  have rel : ∀ π' : Fin (r + 1) → CoreArithmeticNs226 ι, (∀ i, (π' i).totalDegree ≤ 1) → ∃ A ≠ 0, A.totalDegree ≤ a ∧ bind₁ π' A ∈ q := fun π' l =>
    (lt π' l).imp fun A ⟨n, t, z⟩ => ⟨n, t, hq _ fun y m => (mvpoly_poly_tot_deg_ne_zero_lem_12 π' y A).trans (z y m)⟩
  have var : ConvexMeasureNs106 q r := ⟨qp, mvpoly_poly_eq_lem_4 π q (fun A m => hw A (h_step_hyp_35734 m)) fun i => (rel _ fun j => by
    cases _root_.finSuccEquiv r j with
    | none => exact (totalDegree_X i).le
    | some k => exact p1 k).imp fun A t => ⟨t.1, t.2.2⟩⟩
  have sub : ∀ x ∈ Z, x ∈ IsMvpolyPolyIdealLePred6 q := fun x hx => by_contra fun n => by
    obtain ⟨π', A₀, l, n0, val_iff_lem_160⟩ := cut ι q r var x n
    obtain ⟨A, PolynomialRingsNs498, t, m⟩ := rel π' l
    obtain ⟨A', n', -, z⟩ := (h (bind₁ π' A₀) ((mvpoly_poly_tot_deg_le_lem_230 π' l A₀).trans ((mvpoly_poly_ideal_exists_lem_2 ((val_iff_lem_160 A).1 m) PolynomialRingsNs498).trans t))).resolve_left
      (fun z => n0 ((mvpoly_poly_tot_deg_ne_zero_lem_12 π' x A₀).symm.trans (z x hx))) π p1
    obtain ⟨y, hy, v, ne⟩ := d' (bind₁ π A') fun m => n' (hw _ (h_step_hyp_35734 m))
    exact ne ((mvpoly_poly_tot_deg_ne_zero_lem_12 π y A').trans (z y ⟨hy, v ((val_iff_lem_160 A₀).2 dvd_rfl)⟩))
  obtain ⟨y, hy, -⟩ := d' 1 ((Ideal.ne_top_iff_one q).1 qp.ne_top)
  exact ⟨⟨y, hy⟩, fun P Q z => (qp.mem_or_mem (hq _ z)).imp (fun m x hx => sub x hx m) fun m x hx => sub x hx m⟩
end PolynomialRingsNs1080.PolynomialRingsNs1456
