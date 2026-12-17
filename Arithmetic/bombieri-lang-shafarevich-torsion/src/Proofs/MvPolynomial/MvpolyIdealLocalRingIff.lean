import Mathlib

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.D.AuxNs475
open MvPolynomial

theorem aux_sym_3533 {σ K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring K} (ev : MvPolynomial σ O →+* R)
    {P : Ideal (MvPolynomial σ O)} (aux_sym_2158 : ∀ c : O, ev (C c) = algebraMap K R c) (pr : P.IsPrime)
    (h0 : ∀ f m, f.IsHomogeneous m → ev f = 0 → f ∈ P) (aux_sym_8069 : ∀ c ∈ IsLocalRing.maximalIdeal O, C c ∈ P)
    (fr : ∃ S : Subring R, ∀ w, w ∈ S ↔ ∃ (f g : MvPolynomial σ O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ g ∉ P ∧
      w = ev f / ev g) {u : R} (u0 : u ≠ 0) {e : ℕ} (cn : ∀ f m, f.IsHomogeneous m → ev f ≠ 0 →
      ∃ (c : K) (f₀ : MvPolynomial σ O), f₀.IsHomogeneous (e + m) ∧ f₀ ∉ P ∧ u * ev f = algebraMap K R c * ev f₀)
    (al : ∀ w, ∃ (f g : MvPolynomial σ O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ ev g ≠ 0 ∧ w = ev f / ev g) :
    ∃ V : ValuationSubring R, V.comap (algebraMap K R) = O ∧ (∀ f g m, f.IsHomogeneous m → g.IsHomogeneous m → g ∉ P →
      ev f / ev g ∈ V ∧ (V.valuation (ev f / ev g) < 1 ↔ f ∈ P)) ∧ ∀ w : R, ∃ (c : K) (f g : MvPolynomial σ O) (m : ℕ),
        f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ f ∉ P ∧ g ∉ P ∧ w = algebraMap K R c * (ev f / ev g) := by
  obtain ⟨S, hS⟩ := fr
  have o : (1 : MvPolynomial σ O) ∉ P := (Ideal.ne_top_iff_one _).1 pr.ne_top
  have aux_sym_1319 : ∀ w : R, ∃ (c : K) (f g : MvPolynomial σ O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ f ∉ P ∧ g ∉ P ∧
      w = algebraMap K R c * (ev f / ev g) := fun w => by
    obtain ⟨f, g, m, a, b, aux_sym_6713, rfl⟩ := al w
    obtain ⟨c', G, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := cn g m b aux_sym_6713
    by_cases aux_sym_1305 : ev f = 0
    · exact ⟨0, G, G, _, aux_sym_8407, aux_sym_8407, aux_sym_6691, aux_sym_6691, by rw [aux_sym_1305, zero_div, map_zero, zero_mul]⟩
    obtain ⟨c, F, a1, a2, a3⟩ := cn f m a aux_sym_1305
    exact ⟨c / c', F, G, _, a1, aux_sym_8407, a2, aux_sym_6691, by rw [map_div₀, div_mul_div_comm, ← a3, ← aux_sym_5404, mul_div_mul_left _ _ u0]⟩
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring R, ∀ w, w ∈ V ↔ w ∈ S := ⟨⟨S, fun w => by
    obtain ⟨c, f, g, m, a, b, aux_sym_1305, aux_sym_6713, rfl⟩ := aux_sym_1319 w
    refine (O.mem_or_inv_mem c).imp (fun h => (hS _).2 ⟨_, g, m, a.C_mul ⟨c, h⟩, b, aux_sym_6713, ?_⟩)
      fun h => (hS _).2 ⟨_, f, m, b.C_mul ⟨_, h⟩, a, aux_sym_1305, ?_⟩
    · rw [map_mul, aux_sym_2158, mul_div_assoc]
    · rw [map_mul, aux_sym_2158, mul_div_assoc, mul_inv, inv_div, map_inv₀]⟩, fun _ => Iff.rfl⟩
  simp only [← hV] at hS
  have lt : ∀ w, V.valuation w < 1 ↔ w = 0 ∨ w⁻¹ ∉ V := fun w => V.mem_nonunits_iff.symm.trans V.mem_nonunits_iff_or
  have aux_sym_2124 : ∀ f g m, f.IsHomogeneous m → g.IsHomogeneous m → g ∉ P →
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
  have aux_sym_5049 : ∀ c : O, algebraMap K R c ∈ V ∧ (V.valuation (algebraMap K R c) < 1 ↔ C c ∈ P) := fun c => by
    simpa only [aux_sym_2158, map_one, div_one] using aux_sym_2124 _ _ 0 (isHomogeneous_C _ c) (isHomogeneous_one _ _) o
  refine ⟨V, le_antisymm (fun c h => by_contra fun n => ?_) fun c h => (aux_sym_5049 ⟨c, h⟩).1, aux_sym_2124, aux_sym_1319⟩
  have i := (O.mem_or_inv_mem c).resolve_left n
  rcases (lt _).1 ((aux_sym_5049 ⟨_, i⟩).2.2 (aux_sym_8069 _ ((O.valuation_lt_one_iff _).2 (O.mem_nonunits_iff.1
    (O.mem_nonunits_iff_or.2 (.inr (by rwa [inv_inv]))))))) with z | z
  · exact n (inv_eq_zero.1 ((map_eq_zero _).1 z) ▸ O.zero_mem)
  · exact z (by rwa [map_inv₀, inv_inv])

end aux_sym_7646.D.AuxNs475
