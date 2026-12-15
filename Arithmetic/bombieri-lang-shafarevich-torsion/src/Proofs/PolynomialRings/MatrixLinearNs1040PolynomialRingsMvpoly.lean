import Proofs.MatrixLinear.MatrixLinearNs1040MatrixLinearNs708
import Proofs.MatrixLinear.MatrixLinearNs1040LocalRingIdeal32
import Proofs.PolynomialRings.MatrixLinearNs1040MvpolyPolyEq
import Proofs.MatrixLinear.MatrixLinearNs1040ProdIffPrime
import Proofs.PolynomialRings.MatrixLinearNs1040DerivSumEq

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting
open scoped Matrix

namespace Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ArtinGaloisNs80 k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_690 (val_fld_4704 : IsMvpolyPolyCompactIffPred) (hS : MatrixLinearNs708 Y₀ Y g d n b₀) (D : CoreArithmeticNs244 Y₀ Y g d b₀)
    (C₀ : Cone (Y.M + 1) n) (G : Fin C₀.count → MvPolynomial (Fin (Y.M + 1)) k)
    (hG : ∀ j, C₀.eqn j = map (algebraMap k ℂ) (G j))
    (h_ne_zero_hyp_1812 : ∀ j, ∃ e, (G j).IsHomogeneous e ∧ aeval Y.x (G j) = 0)
    (hC₀ : IsMvpolyPolyIffPred36 (k := k) Y.x C₀.matrix_linear_nonempty_lem_12) (y : Space2 (Y.M + 1)) (hy : y ∈ C₀.matrix_linear_nonempty_lem_12) :
    (∀ c, C₀.ConvexMeasureConeNs6 y (schemes_curves_prop_lem_8 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c)) ∧
    (Matrix.of fun i a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.θ i a))).rank = n + 1 ∧
    (∀ c, schemes_curves_prop_lem_8 (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c = 0 →
      schemes_curves_prop_lem_8 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = 0) ∧
    (∃ c, schemes_curves_prop_lem_8 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = y ∧
      schemes_curves_prop_lem_8 (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c =
        fun a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.u a))) ∧
    ((∀ V, C₀.ConvexMeasureConeNs6 y V → ∃ c, schemes_curves_prop_lem_8 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = V) ↔
      ∃ l, MvPolynomial.eval y (map (algebraMap k ℂ) (D.B l)) ≠ 0) := by
  have : CharZero k := ⟨fun a c h => by
    have := congrArg (algebraMap k ℂ) h
    simpa only [map_natCast, Nat.cast_inj] using this⟩
  obtain ⟨hy0, hcone⟩ := (hC₀ y).mp hy
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (funext h)
  obtain ⟨A, Q, W, L, Q', hL, hQ, hσ, hθ, hu, h_prod_ne_zero_hyp_6, hind⟩ := matrix_exists_of_mvpoly_poly_lem_2 hS D hcone hb
  have htan : ∀ c, C₀.ConvexMeasureConeNs6 y (schemes_curves_prop_lem_8 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c) :=
    polynomial_rings_prop_of_mvpoly_poly_lem_380 C₀ G hG h_ne_zero_hyp_1812 hcone D.prop_fld_148 D.prop_fld_384
  have h_step_hyp_6530 : ∀ c, schemes_curves_prop_lem_8 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c =
      y b ^ D.e • (c ᵥ* A ᵥ* W) := by
    intro c
    funext l
    simp only [schemes_curves_prop_lem_8, mvpoly_poly_eq_lem_808, hσ, Matrix.vecMul_vecMul, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h_eq_hyp_642 : (Matrix.of fun i a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.θ i a))) =
      y b ^ (D.e + D.kf) • (A * Q) := by
    ext i a
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mvpoly_poly_eq_lem_808, hθ]
  have h_step_hyp_40692 : ∀ c, schemes_curves_prop_lem_8 (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c =
      c ᵥ* (y b ^ (D.e + D.kf) • (A * Q)) := by
    intro c
    rw [← h_eq_hyp_642]
    funext a
    simp [schemes_curves_prop_lem_8, Matrix.vecMul, dotProduct]
  have artin_galois_le_lem_3434 : ∀ i : Fin (n + 1),
      ∃ c, schemes_curves_prop_lem_8 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = W i := by
    intro i
    obtain ⟨c, hc⟩ := matrix_linear_exists_of_matrix_lem_60 hL ((y b ^ D.e)⁻¹ • Pi.single i 1)
    refine ⟨c, ?_⟩
    rw [h_step_hyp_6530, hc, Matrix.smul_vecMul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb), one_smul]
    funext l
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  refine ⟨htan, ?_, ?_, ?_, ?_⟩
  · rw [h_eq_hyp_642]
    exact matrix_linear_eq_of_matrix_lem_714 A Q hL hQ (pow_ne_zero _ hb)
  · intro c hc
    rw [h_step_hyp_40692] at hc
    have h0 := matrix_linear_eq_zero_of_matrix_lem_28 hQ (pow_ne_zero _ hb) hc
    rw [h_step_hyp_6530, h0, Matrix.zero_vecMul, smul_zero]
  · obtain ⟨c, hc⟩ := matrix_linear_exists_of_matrix_lem_60 hL ((y b ^ (D.e - 1))⁻¹ • Pi.single 0 1)
    have hs : y b ^ (D.e - 1) ≠ 0 := pow_ne_zero _ hb
    refine ⟨c, ?_, ?_⟩
    · rw [h_step_hyp_6530, hc]
      funext l
      have he : y b ^ D.e = y b ^ (D.e - 1) * y b := by
        rw [← pow_succ, Nat.sub_add_cancel D.abs_le_lem_1178]
      simp only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        h_prod_ne_zero_hyp_6, he]
      field_simp
    · rw [h_step_hyp_40692, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, hc]
      funext a
      have he : y b ^ (D.e + D.kf) = y b ^ (D.e - 1) * y b ^ (D.kf + 1) := by
        rw [← pow_add]
        congr 1
        have := D.abs_le_lem_1178
        omega
      simp only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        mvpoly_poly_eq_lem_808, hu, he]
      field_simp
  · obtain ⟨-, -, polynomial_rings_eq_lem_148⟩ := val_fld_4704 _ _ C₀
    obtain ⟨-, ⟨V₀, h_step_hyp_53970⟩, h_mem_hyp_2074, -⟩ := polynomial_rings_eq_lem_148 y hy
    have h_prod_eq_hyp_8 : ∀ i, C₀.ConvexMeasureConeNs6 y (W i) := by
      intro i
      obtain ⟨c, hc⟩ := artin_galois_le_lem_3434 i
      rw [← hc]
      exact htan c
    have key := lin_indep_sum_iff_lem (T := C₀.ConvexMeasureConeNs6 y)
      ⟨_, h_step_hyp_53970.2.1, h_step_hyp_53970.2.2⟩ (fun B h_le_hyp_9770 hBi V hV => h_mem_hyp_2074 B ⟨hy, h_le_hyp_9770, hBi⟩ V hV) h_prod_eq_hyp_8
    simp only [mvpoly_poly_eq_lem_808]
    rw [← hind]
    refine Iff.trans ?_ key
    refine forall_congr' fun V => imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨y b ^ D.e • (c ᵥ* A), ?_⟩
      rw [h_step_hyp_6530, ← Matrix.smul_vecMul]
      funext l
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
    · rintro ⟨r, rfl⟩
      obtain ⟨c, hc⟩ := matrix_linear_exists_of_matrix_lem_60 hL ((y b ^ D.e)⁻¹ • r)
      refine ⟨c, ?_⟩
      rw [h_step_hyp_6530, hc, Matrix.smul_vecMul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb), one_smul]
      funext l
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

end Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040
