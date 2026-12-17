import Proofs.MvPolynomial.MvpolySubmoduleAevalDefs
import Proofs.Derivation.DerivationMvpolySubmodule6
import Proofs.MvPolynomial.MvpolyIdealRingHomEq4
import Proofs.Derivation.DerivationMvpolyMatrixIff2
import Proofs.Derivation.DerivationMvpolyMatrixEq11

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956
open scoped Matrix

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : AuxNs400 k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem mvpoly_matrix_iff_of_aeval_lem (aux_sym_7773 : complexDef_582) (hS : AuxNs1802 Y₀ Y g d n b₀) (D : AuxNs484 Y₀ Y g d b₀)
    (C₀ : Cone (Y.M + 1) n) (G : Fin C₀.count → MvPolynomial (Fin (Y.M + 1)) k)
    (hG : ∀ j, C₀.eqn j = map (algebraMap k ℂ) (G j))
    (h_step_48548 : ∀ j, ∃ e, (G j).IsHomogeneous e ∧ aeval Y.x (G j) = 0)
    (hC₀ : mvpolyComplexAevalDef_18 (k := k) Y.x C₀.aux_sym_8060) (y : AuxStruct22 (Y.M + 1)) (hy : y ∈ C₀.aux_sym_8060) :
    (∀ c, C₀.AuxNs410 y (aux_decl_119 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c)) ∧
    (Matrix.of fun i a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.θ i a))).rank = n + 1 ∧
    (∀ c, aux_decl_119 (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c = 0 →
      aux_decl_119 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = 0) ∧
    (∃ c, aux_decl_119 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = y ∧
      aux_decl_119 (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c =
        fun a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.u a))) ∧
    ((∀ V, C₀.AuxNs410 y V → ∃ c, aux_decl_119 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = V) ↔
      ∃ l, MvPolynomial.eval y (map (algebraMap k ℂ) (D.B l)) ≠ 0) := by
  have : CharZero k := ⟨fun a c h => by
    have := congrArg (algebraMap k ℂ) h
    simpa only [map_natCast, Nat.cast_inj] using this⟩
  obtain ⟨hy0, hcone⟩ := (hC₀ y).mp hy
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (funext h)
  obtain ⟨A, Q, W, L, Q', hL, hQ, hσ, hθ, hu, h_step_30850, hind⟩ := matrix_lin_indep_iff_of_mvpoly_lem hS D hcone hb
  have htan : ∀ c, C₀.AuxNs410 y (aux_decl_119 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c) :=
    alg_hom_complex_of_mvpoly_lem_3 C₀ G hG h_step_48548 hcone D.fld_163 D.aeval_fld_3
  have h_step_5706 : ∀ c, aux_decl_119 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c =
      y b ^ D.e • (c ᵥ* A ᵥ* W) := by
    intro c
    funext l
    simp only [aux_decl_119, mvpoly_alg_hom_eq_lem_21, hσ, Matrix.vecMul_vecMul, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h_step_3914 : (Matrix.of fun i a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.θ i a))) =
      y b ^ (D.e + D.kf) • (A * Q) := by
    ext i a
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mvpoly_alg_hom_eq_lem_21, hθ]
  have h_step_35951 : ∀ c, aux_decl_119 (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c =
      c ᵥ* (y b ^ (D.e + D.kf) • (A * Q)) := by
    intro c
    rw [← h_step_3914]
    funext a
    simp [aux_decl_119, Matrix.vecMul, dotProduct]
  have aux_sym_10077 : ∀ i : Fin (n + 1),
      ∃ c, aux_decl_119 (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = W i := by
    intro i
    obtain ⟨c, hc⟩ := eq_of_matrix_complex_lem_296 hL ((y b ^ D.e)⁻¹ • Pi.single i 1)
    refine ⟨c, ?_⟩
    rw [h_step_5706, hc, Matrix.smul_vecMul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb), one_smul]
    funext l
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  refine ⟨htan, ?_, ?_, ?_, ?_⟩
  · rw [h_step_3914]
    exact eq_of_matrix_complex_lem_156 A Q hL hQ (pow_ne_zero _ hb)
  · intro c hc
    rw [h_step_35951] at hc
    have h0 := eq_zero_of_matrix_complex_lem_5 hQ (pow_ne_zero _ hb) hc
    rw [h_step_5706, h0, Matrix.zero_vecMul, smul_zero]
  · obtain ⟨c, hc⟩ := eq_of_matrix_complex_lem_296 hL ((y b ^ (D.e - 1))⁻¹ • Pi.single 0 1)
    have hs : y b ^ (D.e - 1) ≠ 0 := pow_ne_zero _ hb
    refine ⟨c, ?_, ?_⟩
    · rw [h_step_5706, hc]
      funext l
      have he : y b ^ D.e = y b ^ (D.e - 1) * y b := by
        rw [← pow_succ, Nat.sub_add_cancel D.aux_sym_5529]
      simp only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        h_step_30850, he]
      field_simp
    · rw [h_step_35951, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, hc]
      funext a
      have he : y b ^ (D.e + D.kf) = y b ^ (D.e - 1) * y b ^ (D.kf + 1) := by
        rw [← pow_add]
        congr 1
        have := D.aux_sym_5529
        omega
      simp only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        mvpoly_alg_hom_eq_lem_21, hu, he]
      field_simp
  · obtain ⟨-, -, aux_sym_446⟩ := aux_sym_7773 _ _ C₀
    obtain ⟨-, ⟨V₀, h_step_47763⟩, h_step_26873, -⟩ := aux_sym_446 y hy
    have h_step_25290 : ∀ i, C₀.AuxNs410 y (W i) := by
      intro i
      obtain ⟨c, hc⟩ := aux_sym_10077 i
      rw [← hc]
      exact htan c
    have key := lin_indep_complex_iff_lem_2 (T := C₀.AuxNs410 y)
      ⟨_, h_step_47763.2.1, h_step_47763.2.2⟩ (fun B h_step_34827 hBi V hV => h_step_26873 B ⟨hy, h_step_34827, hBi⟩ V hV) h_step_25290
    simp only [mvpoly_alg_hom_eq_lem_21]
    rw [← hind]
    refine Iff.trans ?_ key
    refine forall_congr' fun V => imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨y b ^ D.e • (c ᵥ* A), ?_⟩
      rw [h_step_5706, ← Matrix.smul_vecMul]
      funext l
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
    · rintro ⟨r, rfl⟩
      obtain ⟨c, hc⟩ := eq_of_matrix_complex_lem_296 hL ((y b ^ D.e)⁻¹ • r)
      refine ⟨c, ?_⟩
      rw [h_step_5706, hc, Matrix.smul_vecMul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb), one_smul]
      funext l
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712
