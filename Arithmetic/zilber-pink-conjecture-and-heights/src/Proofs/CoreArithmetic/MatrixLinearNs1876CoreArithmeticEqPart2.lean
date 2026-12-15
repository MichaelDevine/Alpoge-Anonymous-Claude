import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs1876Sum210
import Proofs.CombinatoricsGraph.MatrixLinearNs1846CombinatoricsGraphNs186

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1876

theorem core_arithmetic_eq_lem_19704 {R R' : ℕ} {x : ℂ} (h : PolynomialRingsNs410 R x) (l : R ≤ R') : PolynomialRingsNs410 R' x := by
  obtain ⟨P, p0, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h
  exact ⟨P, p0, p1.trans l, fun i => (p2 i).trans (by exact_mod_cast l), core_arithmetic_ne_zero_lem_70⟩

theorem core_arithmetic_le_lem_6036 (R : ℕ) : A 1 R ≤ A 3 R := by
  show ack 6 R ≤ ack 6 (ack 6 (ack 6 R))
  exact ack_mono_right 6 ((lt_ack_right 6 R).le.trans (lt_ack_right 6 _).le)

theorem core_arithmetic_eq_lem_2526 : IsFinrankLePred64 := by
  intro R k z _ hf hr hz hH
  haveI := hf
  have l : (Module.finrank ℚ k : ℝ) ≤ Real.exp R :=
    (Nat.cast_le.2 hr).trans (by linarith [Real.add_one_le_exp (R : ℝ)])
  exact core_arithmetic_eq_lem_19704 (PureShimura.MatrixLinearNs1846.P.polynomial_rings_exists_lem_10 (PureShimura.MatrixLinearNs1846.P.deg_ne_lem hH hz l) le_rfl) (core_arithmetic_le_lem_6036 R)

end PureShimuraBounds.MatrixLinearNs1876
