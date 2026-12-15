import Mathlib

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.D.PolynomialRingsNs120
open MvPolynomial

theorem matrix_linear_dvd_of_ideal_prime_lem {σ K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring K} (ev : MvPolynomial σ O →+* R)
    {P : Ideal (MvPolynomial σ O)} (polynomialRingsDef_244 : ∀ c : O, ev (C c) = algebraMap K R c) (pr : P.IsPrime)
    (h0 : ∀ f m, f.IsHomogeneous m → ev f = 0 → f ∈ P) (matrix_linear_mem_lem_2048 : ∀ c ∈ IsLocalRing.maximalIdeal O, C c ∈ P)
    (fr : ∃ S : Subring R, ∀ w, w ∈ S ↔ ∃ (f g : MvPolynomial σ O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ g ∉ P ∧
      w = ev f / ev g) {u : R} (u0 : u ≠ 0) {e : ℕ} (cn : ∀ f m, f.IsHomogeneous m → ev f ≠ 0 →
      ∃ (c : K) (f₀ : MvPolynomial σ O), f₀.IsHomogeneous (e + m) ∧ f₀ ∉ P ∧ u * ev f = algebraMap K R c * ev f₀)
    (al : ∀ w, ∃ (f g : MvPolynomial σ O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ ev g ≠ 0 ∧ w = ev f / ev g) :
    ∃ V : ValuationSubring R, V.comap (algebraMap K R) = O ∧ (∀ f g m, f.IsHomogeneous m → g.IsHomogeneous m → g ∉ P →
      ev f / ev g ∈ V ∧ (V.valuation (ev f / ev g) < 1 ↔ f ∈ P)) ∧ ∀ w : R, ∃ (c : K) (f g : MvPolynomial σ O) (m : ℕ),
        f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ f ∉ P ∧ g ∉ P ∧ w = algebraMap K R c * (ev f / ev g) := by
  obtain ⟨S, hS⟩ := fr
  have o : (1 : MvPolynomial σ O) ∉ P := (Ideal.ne_top_iff_one _).1 pr.ne_top
  have sum_exists_of_lin_indep_lem : ∀ w : R, ∃ (c : K) (f g : MvPolynomial σ O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ f ∉ P ∧ g ∉ P ∧
      w = algebraMap K R c * (ev f / ev g) := fun w => by
    obtain ⟨f, g, m, a, b, matrixLinearDef_936, rfl⟩ := al w
    obtain ⟨c', G, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := cn g m b matrixLinearDef_936
    by_cases linear_recurrence_eq_lem_96 : ev f = 0
    · exact ⟨0, G, G, _, mvpoly_poly_eq_lem_1986, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_4406, by rw [linear_recurrence_eq_lem_96, zero_div, map_zero, zero_mul]⟩
    obtain ⟨c, F, a1, a2, a3⟩ := cn f m a linear_recurrence_eq_lem_96
    exact ⟨c / c', F, G, _, a1, mvpoly_poly_eq_lem_1986, a2, polynomial_rings_eq_lem_4406, by rw [map_div₀, div_mul_div_comm, ← a3, ← polynomial_rings_eq_lem_3516, mul_div_mul_left _ _ u0]⟩
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring R, ∀ w, w ∈ V ↔ w ∈ S := ⟨⟨S, fun w => by
    obtain ⟨c, f, g, m, a, b, linear_recurrence_eq_lem_96, matrixLinearDef_936, rfl⟩ := sum_exists_of_lin_indep_lem w
    refine (O.mem_or_inv_mem c).imp (fun h => (hS _).2 ⟨_, g, m, a.C_mul ⟨c, h⟩, b, matrixLinearDef_936, ?_⟩)
      fun h => (hS _).2 ⟨_, f, m, b.C_mul ⟨_, h⟩, a, linear_recurrence_eq_lem_96, ?_⟩
    · rw [map_mul, polynomialRingsDef_244, mul_div_assoc]
    · rw [map_mul, polynomialRingsDef_244, mul_div_assoc, mul_inv, inv_div, map_inv₀]⟩, fun _ => Iff.rfl⟩
  simp only [← hV] at hS
  have lt : ∀ w, V.valuation w < 1 ↔ w = 0 ∨ w⁻¹ ∉ V := fun w => V.mem_nonunits_iff.symm.trans V.mem_nonunits_iff_or
  have polynomial_rings_eq_lem_1228 : ∀ f g m, f.IsHomogeneous m → g.IsHomogeneous m → g ∉ P →
      ev f / ev g ∈ V ∧ (V.valuation (ev f / ev g) < 1 ↔ f ∈ P) := fun f g m a b c => by
    refine ⟨(hS _).2 ⟨f, g, m, a, b, c, rfl⟩, (lt _).trans ⟨fun h => by_contra fun n => h.elim
      (div_ne_zero (mt (h0 f m a) n) (mt (h0 g m b) c)) fun h => h ((hS _).2 ⟨g, f, m, b, a, n, inv_div _ _⟩),
      fun h => or_iff_not_imp_left.2 fun z i => ?_⟩⟩
    obtain ⟨f', g', m', a', b', c', e⟩ := (hS _).1 i
    rw [inv_div, div_eq_div_iff (div_ne_zero_iff.1 z).1 (mt (h0 g' m' b') c'), mul_comm (ev f')] at e
    have := P.add_mem (h0 _ _ ((b.mul b').sub (a.mul a')) (by rw [map_sub, map_mul, map_mul, e, sub_self]))
      (P.mul_mem_right f' h)
    rw [sub_add_cancel] at this
    exact (pr.mem_or_mem this).elim c c'
  have polynomialRingsDef_562 : ∀ c : O, algebraMap K R c ∈ V ∧ (V.valuation (algebraMap K R c) < 1 ↔ C c ∈ P) := fun c => by
    simpa only [polynomialRingsDef_244, map_one, div_one] using polynomial_rings_eq_lem_1228 _ _ 0 (isHomogeneous_C _ c) (isHomogeneous_one _ _) o
  refine ⟨V, le_antisymm (fun c h => by_contra fun n => ?_) fun c h => (polynomialRingsDef_562 ⟨c, h⟩).1, polynomial_rings_eq_lem_1228, sum_exists_of_lin_indep_lem⟩
  have i := (O.mem_or_inv_mem c).resolve_left n
  rcases (lt _).1 ((polynomialRingsDef_562 ⟨_, i⟩).2.2 (matrix_linear_mem_lem_2048 _ ((O.valuation_lt_one_iff _).2 (O.mem_nonunits_iff.1
    (O.mem_nonunits_iff_or.2 (.inr (by rwa [inv_inv]))))))) with z | z
  · exact n (inv_eq_zero.1 ((map_eq_zero _).1 z) ▸ O.zero_mem)
  · exact z (by rwa [map_inv₀, inv_inv])

end ProjectiveVarieties.D.PolynomialRingsNs120
