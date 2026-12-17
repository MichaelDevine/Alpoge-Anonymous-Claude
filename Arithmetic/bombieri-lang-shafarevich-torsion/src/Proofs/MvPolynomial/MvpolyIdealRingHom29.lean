import Proofs.MvPolynomial.MvpolyPolyLinearMap
import Proofs.MvPolynomial.MvpolyIdealAlgHomLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_4970.AuxNs4226
open MvPolynomial Filter aux_sym_10601.A

theorem aux_sym_9101 (aux_sym_9338 : aux_sym_3208) (cut : AuxNs4361) (cm : aux_sym_10601.aux_sym_7528.idealComplexFrequentlyDef) : complexEvalDef_4 := fun ι _ b Z ⟨r, _, a, _, ⟨π, B, p1, aux_sym_9577, _, hB⟩, lt, h⟩ => by
  let I : Ideal (aux_sym_360 ι) := ⨅ y ∈ Z, RingHom.ker (eval y)
  have aux_sym_6346 : ∀ P, P ∈ I ↔ ∀ y ∈ Z, eval y P = 0 := fun P => by simp only [I, Ideal.mem_iInf, RingHom.mem_ker]
  obtain ⟨w, wp, le, hw⟩ := aux_sym_9431 π I fun A m => (mul_eq_zero.1 (MvPolynomial.funext (p := A * B) (q := 0) fun t => by
    rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_right]
    intro n
    obtain ⟨x, hx, rfl⟩ := hB t n
    exact (eval_eq_of_mvpoly_lem_21 π x A).symm.trans ((aux_sym_6346 _).1 m x hx))).resolve_right aux_sym_9577
  obtain ⟨q, h_step_31521, qp, hq, d⟩ := cm.1 ι Z w wp fun P m => le ((aux_sym_6346 P).2 m)
  have d' := (((aux_sym_9338 ι q).1 qp).2.2 Z).2.1 d
  have rel : ∀ π' : Fin (r + 1) → aux_sym_360 ι, (∀ i, (π' i).totalDegree ≤ 1) → ∃ A ≠ 0, A.totalDegree ≤ a ∧ bind₁ π' A ∈ q := fun π' l =>
    (lt π' l).imp fun A ⟨n, t, z⟩ => ⟨n, t, hq _ fun y m => (eval_eq_of_mvpoly_lem_21 π' y A).trans (z y m)⟩
  have var : aux_sym_384 q r := ⟨qp, aux_sym_79 π q (fun A m => hw A (h_step_31521 m)) fun i => (rel _ fun j => by
    cases _root_.finSuccEquiv r j with
    | none => exact (totalDegree_X i).le
    | some k => exact p1 k).imp fun A t => ⟨t.1, t.2.2⟩⟩
  have sub : ∀ x ∈ Z, x ∈ aux_sym_1908 q := fun x hx => by_contra fun n => by
    obtain ⟨π', A₀, l, n0, aux_sym_3308⟩ := cut ι q r var x n
    obtain ⟨A, aux_sym_2105, t, m⟩ := rel π' l
    obtain ⟨A', n', -, z⟩ := (h (bind₁ π' A₀) ((mvpoly_le_of_complex_lem_13 π' l A₀).trans ((mvpoly_le_lem_46 ((aux_sym_3308 A).1 m) aux_sym_2105).trans t))).resolve_left
      (fun z => n0 ((eval_eq_of_mvpoly_lem_21 π' x A₀).symm.trans (z x hx))) π p1
    obtain ⟨y, hy, v, ne⟩ := d' (bind₁ π A') fun m => n' (hw _ (h_step_31521 m))
    exact ne ((eval_eq_of_mvpoly_lem_21 π y A').trans (z y ⟨hy, v ((aux_sym_3308 A₀).2 dvd_rfl)⟩))
  obtain ⟨y, hy, -⟩ := d' 1 ((Ideal.ne_top_iff_one q).1 qp.ne_top)
  exact ⟨⟨y, hy⟩, fun P Q z => (qp.mem_or_mem (hq _ z)).imp (fun m x hx => sub x hx m) fun m x hx => sub x hx m⟩
end aux_sym_4970.AuxNs4226
