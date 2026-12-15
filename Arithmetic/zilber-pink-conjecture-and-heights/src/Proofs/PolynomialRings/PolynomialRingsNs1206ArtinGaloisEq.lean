import Proofs.ArtinGalois.QMatrixMem52
import Proofs.CombinatoricsGraph.QIdeal46
import Proofs.LinearRecurrence.LinearRecurrenceNs124LinearRecurrenceMvpoly
import Proofs.MatrixLinear.MatrixLinearNs852MvpolyPolySum
import Proofs.CoreArithmetic.PMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948.PolynomialRingsNs1206
open Matrix Complex Asymptotics PureShimura.Z.ConvexMeasureSitesNs PureShimura.MatrixLinearNs1772 PureShimura.MatrixLinearNs1772.Q
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs24)
open W (coreArithmeticDef_224 CoreArithmeticNs86 CombinatoricsGraphNs12 CoreArithmeticNs40 ComplexAnalyticNs64)
open E (AlgClosureLoc10)
variable {D : PolynomialRingsNs280} {κ : Type} [Fintype κ] {B B' : ℝ} {p E N : ℕ}
theorem artin_galois_eq_lem_3634 {A κ : Type} [Fintype κ] {X : Set A} {B B' k a a'} {b : A → κ → ℂ} (h : CombinatoricsGraphNs12 X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : CombinatoricsGraphNs12 X B' k a' b := h.imp fun _ q => ⟨q.1, q.2.1, fun y m => e y m ▸ q.2.2.1 y m, fun σ x t z =>
  (q.2.2.2 σ x t z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 l) (by positivity))⟩
theorem polynomial_rings_ne_zero_lem_172 {z : κ → ℂ} (h : CoreArithmeticNs86 B z) (l : B ≤ B') : CoreArithmeticNs86 B' z := h.imp_right (.imp fun _ a => ⟨a.1, fun i => W.MatrixLinearNs852.mono (a.2 i) l⟩)
theorem core_arithmetic_eq_lem_22044 {r M w Δ : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (h : CoreArithmeticNs40 D M w z Δ) {x} (q : x ∈ D.X) : z x ≠ 0 :=
  (h.core_arithmetic_eq_zero_lem_48 x q).elim fun a h e => h.1 (by rw [e, dotProduct_zero])
theorem exp_le_lem_670 {z : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {Ξ s 𝔇} (h : ComplexAnalyticNs64 D z Ξ B s 𝔇) (l : B ≤ B') : ComplexAnalyticNs64 D z Ξ B' s 𝔇 :=
  ⟨h.1.imp fun _ a => ⟨fun i j => (a.1 i j).trans (Real.exp_le_exp.2 l), a.2⟩, h.2.1.imp fun _ a => ⟨a.1, W.MatrixLinearNs852.mono a.2.1 l,
    fun i => artin_galois_eq_lem_3634 (a.2.2 i) l fun _ _ => rfl⟩, h.2.2.1.trans l, h.2.2.2.1, fun μ => W.MatrixLinearNs852.mono (h.2.2.2.2.1 μ) l, h.2.2.2.2.2⟩
theorem artin_galois_prop_lem_222 {t : ℝ} (h : 2 ≤ t) (a : ℕ) : (a : ℝ) + 1 ≤ t ^ a := by
  linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
theorem matrix_linear_eq_of_matrix_lem_776 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : IsPolynomialRingsEqPred490 c ℝ) :
    coreArithmeticDef_224 (α * β) y = coreArithmeticDef_224 α (coreArithmeticDef_224 β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem matrix_linear_eq_lem_4966 (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : coreArithmeticDef_224 (matrixMatrixDef_106 γ.1) y = arithmeticAction γ y := core_arithmetic_mem_lem_614 γ y
theorem matrix_eq_lem_1324 {n : ℕ} (γ δ : matrixLinearDef_768 n) : matrixMatrixDef_106 (γ * δ).1 = matrixMatrixDef_106 γ.1 * matrixMatrixDef_106 δ.1 := map_mul (matrixMatrixDef_208 n) _ _
theorem matrix_linear_mem_lem_2120 {n : ℕ} (γ : matrixLinearDef_768 n) : matrixMatrixDef_106 γ⁻¹.1 * matrixMatrixDef_106 γ.1 = 1 := mul_eq_one_comm.1 (coprime_exists_lem_22 γ)
theorem matrix_linear_lt_lem_456 {C : D.LinearRecurrenceNs6} {v : ArtinGaloisNs2550 p} {x y} (h : CoreArithmeticNs24 C v E N x y) : 0 < E :=
  let ⟨_, j, _, l, _⟩ := h 0 0 0 ⟨(CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  (pow_pos v.hp.1.pos j).trans_le l
theorem mvpoly_poly_mem_lem_274 {C : D.LinearRecurrenceNs6} {k : AlgClosureLoc10} {y η} (m : y ∈ D.X) (h : C.PolynomialRingsNs56 k y η) : CoreArithmeticNs86 η (C.θ 3 y) :=
  ⟨(polynomial_rings_eq_lem_3516 C).model.ne y m, h.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩
open MvPolynomial in
theorem matrix_linear_mem_lem_2614 {r : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {Ξ B s 𝔇} (h : ComplexAnalyticNs64 D z Ξ B s 𝔇) : (∀ i, CombinatoricsGraphNs12 D.X (B + 2 * r) 1 (s · i) z) ∧
    ∀ y ∈ D.X, ∀ η, CoreArithmeticNs86 η (z y) → CoreArithmeticNs86 (B + 2 * r + η) (s y) := by
  obtain ⟨⟨A, a, e⟩, ⟨d, d0, -, b⟩, -⟩ := h
  have k : ∀ i, CombinatoricsGraphNs12 D.X (B + 2 * r) 1 (s · i) z := fun i => W.ArtinGaloisNs3004.schemes_curves_prop_of_scheme_lem_40 _ _ (r * Real.exp B) 1 1 _ _ {()} (fun _ => 0)
    (fun _ => -∑ j, C (A i j : ℂ) * X j) (fun _ _ => one_pos) (fun _ _ => ⟨(IsHomogeneous.sum _ _ _ fun _ _ =>
      isHomogeneous_C_mul_X _ _).neg, neg_mem (sum_mem fun j _ => mul_mem (W.ArtinGaloisNs3004.witt_subspace_mem_lem_442 (isIntegral_intCast _)) (W.ArtinGaloisNs3004.mvpoly_poly_coeff_mem_lem_62 j))⟩)
    (fun y _ => by simp [e y, mulVec, dotProduct]) (by positivity) (fun σ x _ _ => by
      simp only [map_neg, norm_neg, map_sum, map_mul, map_intCast, eval₂Hom_X', Nat.sub_zero, pow_one]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Real.exp B * ‖x‖) fun j _ => ?_).trans_eq (by
        rw [Finset.card_fin, nsmul_eq_mul, mul_assoc]))
      rw [norm_mul, norm_intCast]
      exact mul_le_mul (a i j) (norm_le_pi_norm x j) (norm_nonneg _) (Real.exp_pos _).le) (by
      rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, ← mul_assoc, Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  refine ⟨k, fun y m η ⟨n, t, t0, q⟩ => ⟨fun o => n (_root_.funext fun i => ?_), t, t0, fun i => by
    simpa only [pow_one, Nat.cast_one, one_mul] using exp_ne_zero_lem_2 (polynomial_rings_prop_lem_1936 (k i) m) q⟩⟩
  have := (polynomial_rings_prop_lem_1936 (b i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : Fin (matrixLinearDef_510 D.L D.y₀ + 1) → ℂ) = 0 from rfl, norm_zero, pow_one, mul_zero] at this
  exact (mul_eq_zero.1 (norm_le_zero_iff.1 this)).resolve_left d0

end PureShimura.CombinatoricsGraphNs948.PolynomialRingsNs1206
