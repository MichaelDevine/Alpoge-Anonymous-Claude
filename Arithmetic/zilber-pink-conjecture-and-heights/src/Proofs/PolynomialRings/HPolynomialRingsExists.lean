import Proofs.MatrixLinear.HDerivCardCoeff
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs1846MatrixLinearNs2566
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.PolynomialRingsNs1004.H
open MvPolynomial Matrix W W.PolynomialRingsNs1122 PolynomialRingsNs1568.A Filter Topology
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
theorem polynomial_rings_exists_lem_280 : PureShimura.MatrixLinearNs1846.MatrixLinearNs1882 := by
  classical
  refine fun e => ⟨((e + 1) ^ (e + 1) + 1) * (e + 2) * 9, fun A κ _ Y z Δ B hB h hs => ?_⟩
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  obtain ⟨d, hδ⟩ : ∃ d, (e + 1) * (Δ * (e + 1) ^ e) = d := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (MatrixLinearNs2886 (Option (Fin (e + 1))) d) = N := ⟨_, rfl⟩
  have d1 : d + 1 ≤ (Δ + 2) ^ (E + 1) := by
    have : E < (Δ + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : ∀ j ≤ e + 2, (d + 1) ^ j ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left d1 _)
  have d3 := (hN ▸ card_abs_le_lem_28 _ d).trans (d2 _ (by simp))
  have core_arithmetic_le_lem_3474 := d2 1 (by omega)
  have combinatorics_graph_eq_lem_3330 := (Nat.pow_le_pow_left (by omega : d - 1 + 1 ≤ d + 1) e).trans (d2 e (by omega))
  have matrix_eq_zero_lem_198 : Δ + 2 ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := Nat.le_self_pow (by positivity) _
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have CoreArithmeticNs646 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have abelianHeightsDef_260 : (Δ + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) :=
    le_self_pow₀ (by linarith) (by positivity)
  have complexAnalyticDef_38 : (((Δ + 2) ^ ((E + 1) * (e + 2)) : ℕ) : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [pow_mul] at h
  rw [pow_mul, pow_mul (_ : ℝ)]
  generalize (Δ + 2) ^ ((E + 1) * (e + 2)) = U at *
  generalize (Δ + Fintype.card κ + B + 2 : ℝ) ^ ((E + 1) * (e + 2)) = W at *
  have wittMvpolyPolyDef_84 : U + U * U ≤ U ^ 9 := le_trans (by nlinarith [Nat.mul_le_mul_right (U * U) (show 2 ≤ U by omega)])
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 9))
  rw [pow_one] at core_arithmetic_le_lem_3474
  have hW := abelian_heights_le_lem_14 N d _ B W (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 hB (le_trans (Nat.cast_le.2 d3) complexAnalyticDef_38)
    (le_trans (Nat.cast_le.2 (by omega : d ≤ U)) complexAnalyticDef_38) (by linarith) (by linarith) (by linarith)
  choose 𝒟 e1 e2 using fun y : Y => show ∃ 𝒟 : MvPolynomial κ ℂ, eval (z y) 𝒟 ≠ 0 ∧ 𝒟.IsHomogeneous (d - 1) ∧
      (∀ μ, CombinatoricsGraphNs186 (W ^ 9) (𝒟.coeff μ)) ∧ ∀ k f i (P Q : MvPolynomial κ ℂ), Int Y Set.univ k f z → P.IsHomogeneous (i + k) →
      Q.IsHomogeneous i → (∃ y ∈ Y, eval (z y) Q ≠ 0) → (∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) 𝒟 = eval (z y) R by
    obtain ⟨Φ, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := hs y y.2
    have : IsDomain (PolynomialRingsNs1660 Y 1 z) := mvpoly_poly_iff_lem_90 h.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 ⟨y, y.2⟩
    rw [← mvpoly_poly_abs_iff_lem, ← p2] at core_arithmetic_iff_lem_736
    obtain ⟨M, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, v, val_fld_5106, val_fld_2816⟩ := matrix_linear_prop_of_matrix_lem h.deg p1 matrix_linear_le_lem_512 core_arithmetic_iff_lem_736 (p2 ▸ core_arithmetic_ne_zero_lem_70) (fun P hP => hP _ ⟨y, y.2, 1, by simp [p2]⟩) hδ hN
    obtain ⟨w, t1, t2, matrix_linear_le_lem_2088⟩ := ExpStruct28 h hB (by omega) M _ m1 hN v val_fld_5106 _ val_fld_2816
    exact ⟨_, by rw [mvpoly_poly_eq_lem_320, ← p2, ← card_norm_sum_le_lem_8]; exact t2, polynomial_rings_eq_of_mvpoly_poly_lem_730 _ (mvpoly_poly_submodule_eq_lem_4 w).pderiv, fun μ => MatrixLinearNs1846.P.mono (matrix_linear_le_lem_2088 μ) (by push_cast; exact hW),
      mvpoly_poly_ne_zero_lem_316 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 (mvpoly_poly_submodule_eq_lem_4 w) t1⟩
  obtain ⟨m, m1, I, ⟨J, mvpolyPolyDef_950⟩, core_arithmetic_eq_lem_9840⟩ := sum_eq_of_lin_indep_lem_2 (fun y q : Y => eval (z y) (𝒟 q)) (Δ * (d - 1 + 1) ^ e) fun r J matrix_eq_zero_lem_168 =>
    h.deg (d - 1) r (fun i => 𝒟 (J i)) (fun i => (e2 (J i)).1) matrix_eq_zero_lem_168
  refine ⟨d - 1, m, 𝒟 ∘ J, le_trans (add_le_add (by omega) (m1.trans (Nat.mul_le_mul (by omega) combinatorics_graph_eq_lem_3330))) wittMvpolyPolyDef_84, fun y hy => ?_,
    fun j => e2 (J j)⟩
  obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_9840 J mvpolyPolyDef_950 ⟨y, hy⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc ⟨y, hy⟩).symm.trans_ne (e1 ⟨y, hy⟩))
  exact ⟨j, right_ne_zero_of_mul hj⟩
end PureShimura.CoreArithmeticNs3740.PolynomialRingsNs1004.H
