import Proofs.ComplexAnalytic.ZComplexAnalyticLt

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.MatrixLinearNs466
open Matrix MvPolynomial Filter Topology PureShimura.H
open MatrixLinearNs2372.F (AlgebraicNumbers linear_recurrence_le_lem)
open OptimalSubvarieties (ArtinGaloisNs3122)
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560 discrFinrankLogDef_6)
open Module (finrank)
variable (h0 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) {k : AlgClosureLoc10} [NumberField k]
theorem log_height_finrank_log_ne_zero_lem (k : AlgClosureLoc10) [NumberField k] : 0 ≤ discrFinrankLogDef_6 k := div_nonneg (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) (Nat.cast_nonneg _)
include h0
theorem log_height_finrank_ne_zero_lem_2 {κ : Type} [Fintype κ] {w : κ → k} (n : w ≠ 0) : absDef_560 (fun i => (w i : ℂ)) * finrank ℚ k = Height.logHeight w := by
  have d : (finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [((h0.1 κ fun i => (w i : ℂ)).1 (Height.logHeight w / finrank ℚ k)
    ⟨k, ‹_›, w, 1, one_ne_zero, n, fun i => (one_mul _).symm, (div_mul_cancel₀ _ d).symm⟩).1, div_mul_cancel₀ _ d]
theorem val_iff_lem_104 {κ : Type} [Fintype κ] {w : κ → k} {c : κ} (e : w c = 1) (b : κ) :
    Height.logHeight₁ (w b) / finrank ℚ k ≤ absDef_560 fun i => (w i : ℂ) := by
  have d : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  rw [div_le_iff₀ d, log_height_finrank_ne_zero_lem_2 h0 (fun z => one_ne_zero (e.symm.trans (congrFun z c))), Height.logHeight₁_eq_logHeight, ← e]
  exact le_of_eq_of_le (congrArg _ (funext fun i => by fin_cases i <;> rfl)) (Height.logHeight_comp_le ![b, c] w)
theorem mvpoly_poly_coeff_le_lem_2 (linear_recurrence_eq_lem_228 : MatrixLinearNs790.PolynomialRingsNs2176) {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : C.ArtinGaloisNs846 k y) {c₁ : Fin (C.r 3)} (n : C.θ 3 y c₁ ≠ 0) {η : ℝ}
    (val_fld_3528 : 0 ≤ η) (b : absDef_560 (linear_recurrence_le_lem (C.θ 3) c₁ y) * finrank ℚ k ≤ η) : C.PolynomialRingsNs56 k y η := by
  obtain ⟨w, hw⟩ : ∃ w : Fin (C.r 3) → k, linear_recurrence_le_lem (C.θ 3) c₁ y = fun i => (w i : ℂ) := ⟨fun i => ⟨_, h.2.2.2 i c₁⟩, rfl⟩
  have polynomial_rings_lt_lem_158 : w ≠ 0 := fun z => div_ne_zero n n ((congrFun hw c₁).trans (by rw [z]; rfl))
  obtain ⟨s, s0, hs⟩ := linear_recurrence_eq_lem_228 k _ w polynomial_rings_lt_lem_158
  rw [hw, log_height_finrank_ne_zero_lem_2 h0 polynomial_rings_lt_lem_158] at b
  refine ⟨val_fld_3528, s / C.θ 3 y c₁, div_ne_zero (fun z => s0 (Subtype.ext z)) n, fun i => ?_⟩
  have e : s / C.θ 3 y c₁ * C.θ 3 y i = algebraMap k ℂ (s * w i) := by
    rw [map_mul, div_mul_eq_mul_div, mul_div_assoc]
    exact congrArg _ (congrFun hw i)
  rw [e]
  exact ⟨(s * w i).2, map_isIntegral_int _ (hs i).1, fun σ => ((hs i).2 (σ.toRingHom.comp (algebraMap k ℂ))).trans (Real.exp_le_exp.2 b)⟩

end PureShimura.Z.MatrixLinearNs466
