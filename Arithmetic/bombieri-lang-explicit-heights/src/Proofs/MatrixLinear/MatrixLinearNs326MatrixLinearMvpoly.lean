module

public import Proofs.PolynomialRings.MatrixLinearNs326MvpolyPolyMatrix

public section

namespace Arithmetic2.AmpleCotangent.MatrixLinearNs326

open MvPolynomial

theorem matrix_linear_prop_of_mvpoly_poly_lem_288 {K : Type} [Field K] {n : ℕ} {α π : Type} {a N₀ m : ℕ}
    (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K) (hω : ∀ e, (ω e).IsHomogeneous m)
    (hl : ∀ p, (l p).IsHomogeneous 1) (A : Fin a → α) (B : Fin N₀ → π) :
    (mvpolyPolyMvpolyDef_72 ω l A B).IsHomogeneous (N₀ + a * m) := by
  have h := (IsHomogeneous.prod Finset.univ (fun i => ω (A i)) (fun _ => m) fun i _ => hω (A i)).mul
    (IsHomogeneous.prod Finset.univ (fun j => l (B j)) (fun _ => 1) fun j _ => hl (B j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [add_comm]
  exact h

theorem matrix_linear_eq_of_mvpoly_poly_lem_442 {K : Type} [Field K] {n : ℕ} {α π : Type} {a N₀ : ℕ} (G : Matrix (Fin n) (Fin n) K)
    (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K) (A : Fin a → α) (B : Fin N₀ → π) :
    mvpolyPolyMvpolyDef_72 (fun e => subst G (ω e)) (fun p => subst G (l p)) A B = subst G (mvpolyPolyMvpolyDef_72 ω l A B) := by
  simp only [mvpolyPolyMvpolyDef_72, subst, map_mul, map_prod]

theorem matrix_linear_le_lem_2476 {V Z Q Q' P R : ℝ} (n e f : ℕ) (hV : 0 ≤ V) (IsConvexMeasureExistsPred82 : 0 ≤ Z) (hQ' : 0 ≤ Q')
    (hP : 0 ≤ P) (h_le_hyp_13840 : Z ≤ Q * P) (hQ : Q' ^ n = Q ^ e) (hB : Q' * V * Z ^ f ≤ R) :
    V ^ n * Z ^ (n * f + e) ≤ R ^ n * P ^ e := by
  have h_ne_zero_hyp_604 : 0 ≤ Q' * V * Z ^ f := by positivity
  calc V ^ n * Z ^ (n * f + e) = V ^ n * (Z ^ f) ^ n * Z ^ e := by rw [pow_add, mul_comm n f, pow_mul]; ring
    _ ≤ V ^ n * (Z ^ f) ^ n * (Q * P) ^ e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ IsConvexMeasureExistsPred82 h_le_hyp_13840 e) (by positivity)
    _ = (Q' * V * Z ^ f) ^ n * P ^ e := by rw [mul_pow Q P, ← hQ]; ring
    _ ≤ R ^ n * P ^ e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_ne_zero_hyp_604 hB n) (by positivity)

theorem matrix_linear_eq_lem_6570 (m N₀ : ℕ) : (m + 1) * (2 * N₀ + 1) - N₀ = N₀ + (2 * N₀ + 1) * m + 1 :=
  Nat.sub_eq_of_eq_add (by ring)

theorem matrix_linear_le_lem_1550 : IsPolynomialRingsEqPred1212 := by
  intro h_step_hyp_48164 h_step_hyp_9044 h_eq_hyp_862 h_step_hyp_46282 h_eq_hyp_8652 h_step_hyp_38680 h_step_hyp_22306 h_step_hyp_26900 F _ _ r ι ρ deg hρ s n N₀ D τ hτ
  have hN : N₀ ≤ (s.m + 1) * (2 * N₀ + 1) := by nlinarith
  obtain ⟨Λ, hΛ, hB⟩ := h_step_hyp_26900 F r ι ρ s n N₀ (2 * N₀ + 1) D τ hN
  refine ⟨Λ, hΛ, ?_⟩
  intro v z y b b₀ IsCoreArithmeticExistsPred526 htan hzb hmax matrix_linear_eq_lem_8968
  obtain ⟨G, c, h_step_hyp_47216, diff_det_eq_of_matrix_lem_6⟩ := h_step_hyp_48164 F v r n z y b matrix_linear_eq_lem_8968 hzb
  obtain ⟨hrank, hconj⟩ := h_step_hyp_38680 F n (N₀ + (2 * N₀ + 1) * s.m) D τ hτ
  have h_eq_hyp_8550 := h_step_hyp_9044 F r ι ρ deg hρ n z y G c htan
  have h_le_hyp_6196 : ∀ j l, v ((fun j => ∑ k, G j k • y k + c j • z) j l) ≤ 1 := by
    intro j l
    simpa [Finset.sum_apply, smul_eq_mul] using h_step_hyp_47216 j l
  obtain ⟨hB₁, hB₂⟩ := hB v z _ b b₀ IsCoreArithmeticExistsPred526 h_eq_hyp_8550 hzb hmax h_le_hyp_6196
  obtain ⟨hdir, matrixLinearDef_1242⟩ := h_eq_hyp_862 F r ι ρ s n z y G c b₀ htan
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ k, (mvpolyPolyMvpolyDef_72 (mvpolyPolyDef_116 s z y b₀) (primeDef_102 z y) (IsCoreArithmeticExistsPred526 k).1 (IsCoreArithmeticExistsPred526 k).2).IsHomogeneous
      (N₀ + (2 * N₀ + 1) * s.m) := fun k =>
    matrix_linear_prop_of_mvpoly_poly_lem_288 _ _ (h_step_hyp_46282 F r ι ρ s n z y b₀) (h_eq_hyp_8652 F r n z y).1 _ _
  have hΔ : (matrixMvpolyPolyDef_12 τ fun k => mvpolyPolyMvpolyDef_72 (mvpolyPolyDef_116 s z (fun j => ∑ k, G j k • y k + c j • z) b₀)
      (primeDef_102 z (fun j => ∑ k, G j k • y k + c j • z)) (IsCoreArithmeticExistsPred526 k).1 (IsCoreArithmeticExistsPred526 k).2).det =
      LinearMap.det (mvpolyPolyDef_306 G.transpose (N₀ + (2 * N₀ + 1) * s.m)) *
        (matrixMvpolyPolyDef_12 τ fun k => mvpolyPolyMvpolyDef_72 (mvpolyPolyDef_116 s z y b₀) (primeDef_102 z y) (IsCoreArithmeticExistsPred526 k).1 (IsCoreArithmeticExistsPred526 k).2).det := by
    rw [← hconj G.transpose _ mvpoly_poly_tot_deg_le_lem_206]
    congr 2
    funext k
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_442]
    congr 1
    · funext e; exact hdir e
    · funext p; exact matrixLinearDef_1242 p
  have deriv_coeff_nat_deg_le_lem_6 : v (LinearMap.det (mvpolyPolyDef_306 G.transpose (N₀ + (2 * N₀ + 1) * s.m))) ^ n =
      v G.det ^ ((N₀ + (2 * N₀ + 1) * s.m) * D) := by
    rw [← map_pow, h_step_hyp_22306 F n _ G.transpose, hrank, Matrix.det_transpose, map_pow]
  have hP : 0 ≤ ⨆ I, v (matrixDetDef_16 z y I) := Real.iSup_nonneg fun I => v.nonneg _
  rw [hΔ, map_mul, matrix_linear_eq_lem_6570] at hB₁ hB₂
  have matrix_linear_eq_lem_5150 : ∀ R : ℝ, (R * v (z b₀) ^ ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) ^ n =
      R ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) := fun R => by
    rw [mul_pow, ← pow_mul, mul_comm _ n]
  refine ⟨?_, fun hna => ?_⟩
  · rw [← matrix_linear_eq_lem_5150]
    exact matrix_linear_le_lem_2476 n _ _ (v.nonneg _) (v.nonneg _) (v.nonneg _) hP diff_det_eq_of_matrix_lem_6 deriv_coeff_nat_deg_le_lem_6 hB₁
  · rw [← matrix_linear_eq_lem_5150]
    exact matrix_linear_le_lem_2476 n _ _ (v.nonneg _) (v.nonneg _) (v.nonneg _) hP diff_det_eq_of_matrix_lem_6 deriv_coeff_nat_deg_le_lem_6 (hB₂ hna)

end Arithmetic2.AmpleCotangent.MatrixLinearNs326
