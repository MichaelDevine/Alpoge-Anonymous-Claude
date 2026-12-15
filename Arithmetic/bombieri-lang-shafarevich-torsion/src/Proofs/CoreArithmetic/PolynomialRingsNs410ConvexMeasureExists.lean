import Proofs.MatrixLinear.KArtinGaloisEq

namespace PolynomialRingsNs410

open Complex CoreArithmeticNs1168 CoreArithmeticNs1168.K
namespace CoreArithmeticNs3402

open PolynomialRingsNs1402 Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {F : V n → ℂ} {m : ℕ}

noncomputable def Q (m : ℕ) (β : V n) (F : V n → ℂ) : V n → ℂ :=
  ∑ c : MatrixLinearNs1568 n m, ex (-2 * sym β (polynomial_rings_ne_zero_of_matrix_abs_lem (up c))) • S (up c) F

theorem convex_measure_exists_lem_240 (hm : Even m) (hl : ∀ l, mvpoly_poly_eq_lem_4 1 ((m : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) F = F) {β : V n}
    {u : (n → ℤ) × (n → ℤ)} (hu : (m : ℝ) • β = polynomial_rings_ne_zero_of_matrix_abs_lem u) (c c' : (n → ℤ) × (n → ℤ)) :
    ex (-2 * sym β (polynomial_rings_ne_zero_of_matrix_abs_lem (c + (m : ℤ) • c'))) • S (c + (m : ℤ) • c') F =
      ex (-2 * sym β (polynomial_rings_ne_zero_of_matrix_abs_lem c)) • S c F := by
  rw [matrix_linear_eq_lem_2882 hm hl]
  congr 1
  refine complex_analytic_exists_lem_2 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
  rw [matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, matrix_linear_eq_lem_9632, matrix_linear_eq_lem_7888, ← matrix_linear_eq_lem_5380, Int.cast_natCast, hu,
    matrix_linear_eq_lem_4696]
  push_cast
  ring

theorem witt_subspace_eq_lem_1006 [NeZero m] (h : MatrixLinearNs1282 Ω) (hm : Even m) (hF : ComplexAnalyticNs154 Ω 1 F)
    (hl : ∀ l, mvpoly_poly_eq_lem_4 1 ((m : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) F = F) {β : V n} {u : (n → ℤ) × (n → ℤ)}
    (hu : (m : ℝ) • β = polynomial_rings_ne_zero_of_matrix_abs_lem u) : ∃ c : ℂ, Q m β F = c • mvpoly_poly_eq_lem_4 1 β (CoreArithmeticNs1748 Ω) := by
  have h₁ : ComplexAnalyticNs154 Ω 1 (Q m β F) := Finset.sum_induction _ _ (fun _ _ => ComplexAnalyticNs154.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.mvpoly_poly_eq_lem_4 h _).smul _).smul _
  have h₂ : ∀ l, mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem l) (Q m β F) =
      ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym β (polynomial_rings_ne_zero_of_matrix_abs_lem l)) • Q m β F := by
    intro l
    rw [Q, sum_mem_lem_1646, ← matrix_linear_prop_of_sum_lem_120 (fun c => ex (-2 * sym β (polynomial_rings_ne_zero_of_matrix_abs_lem c)) • S c F) (convex_measure_exists_lem_240 hm hl hu) l,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sum_mem_lem_46, matrix_linear_eq_lem_8520, smul_comm, smul_smul (ex (2 * _)), ← artin_galois_eq_lem_10166, matrix_linear_lt_lem_124, matrix_linear_eq_lem_9632]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.convex_measure_mem_lem_14 (h₁.mvpoly_poly_eq_lem_4 h (-β)) fun l => by
    have e := congrArg (mvpoly_poly_eq_lem_4 1 (-β)) (h₂ l)
    rw [core_arithmetic_eq_of_matrix_lem_796, sum_mem_lem_46, sum_mem_lem_46, artin_galois_ne_zero_lem_124, smul_comm, ← inv_smul_eq_iff₀ (torus_fourier_ne_zero_lem_4 _)] at e
    rw [← e, core_arithmetic_eq_of_matrix_lem_796, add_comm, smul_smul, matrix_linear_eq_zero_lem_214 (polynomial_rings_ne_zero_of_matrix_abs_lem l), matrix_linear_eq_lem_13944]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (torus_fourier_ne_zero_lem_4 _), ← artin_galois_eq_lem_10166]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← sum_mem_lem_46, ← hc, core_arithmetic_eq_of_matrix_lem_796, matrix_linear_eq_lem_13944, matrix_linear_eq_zero_lem_1256, add_neg_cancel, matrix_linear_eq_zero_lem_934]
  simp [torus_fourier_ne_zero_lem]

omit [Fintype n] [DecidableEq n] in
theorem inj_eq_lem_514 : Function.Injective (polynomial_rings_ne_zero_of_matrix_abs_lem (n := n)) := fun _ _ e =>
  Prod.ext (funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd e) i))

omit [Fintype n] [DecidableEq n] in
theorem polynomial_rings_eq_lem_1100 {c c' : MatrixLinearNs1568 n m} {l : (n → ℤ) × (n → ℤ)} (e : up c = up c' + (m : ℤ) • l) :
    c = c' := by
  have k : ∀ (x y : Fin m) (z : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * z → x = y := fun x y z e => by
    have := congrArg (· % (m : ℤ)) e
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt x.2,
      Nat.mod_eq_of_lt y.2, Nat.cast_inj] at this
    exact Fin.ext this
  exact Prod.ext (funext fun i => k _ _ _ (congrFun (congrArg Prod.fst e) i))
    (funext fun i => k _ _ _ (congrFun (congrArg Prod.snd e) i))

end

end CoreArithmeticNs3402

variable {κ N : ℕ} {σ : RingAut ℂ} {τ : ℂ}
end PolynomialRingsNs410
