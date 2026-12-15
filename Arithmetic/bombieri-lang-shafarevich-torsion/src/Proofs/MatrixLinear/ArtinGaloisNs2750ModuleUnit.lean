import Proofs.ArtinGalois.UniformBoundsArtinGaloisEq
import Proofs.MatrixLinear.MatrixLinearNs718MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs718PolynomialRingsMatrix
import Proofs.MatrixLinear.ArtinGaloisNs2208DetCardEq
import Proofs.MatrixLinear.ArtinGaloisNs2750PolynomialRings528

set_option autoImplicit false
namespace UniformBounds.ArtinGaloisNs2750
open Submodule Set UniformBounds.ArtinGaloisNs2208
open scoped Pointwise

theorem val {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] {q : ℕ} {C C₁ : R →+ R} (lin : ∀ a b, C (a ^ (q + 1) * b) = a * C b) {u : κ → R} {φ : Ω → R}
    (coreArithmeticDef_1216 : ∀ (c : Ω) (α : κ → Fin (q + 1)), C (c • ∏ i, u i ^ (α i).1) = if ∀ i, (α i).1 + 1 = q + 1 then φ c else 0) (h_step_hyp_41974 : ∀ a b, C₁ (a ^ (q + 1) * b) = a * C₁ b) {ω : R}
    (polynomialRingsDef_244 : ∀ g, C₁ (g * ω) = C g * ω) (polynomial_rings_lt_lem_158 : ω ≠ 0) {P : MvPolynomial κ Ω} (l : P.totalDegree < q + 1) {β : κ →₀ ℕ} (m : β ∈ P.support) (f : R) (c : Ω) :
    C₁ (c • (P.coeff β)⁻¹ • ((f / ω) ^ (q + 1) * (MvPolynomial.aeval u P * (∏ b, u b ^ (q - β b)) * ω))) = φ c * f := by
  rw [smul_smul, ← mul_smul_comm, h_step_hyp_41974, ← smul_mul_assoc, polynomialRingsDef_244, mvpoly_poly_supp_mem_lem_26, map_sum, Finset.sum_eq_single_of_mem β m fun γ m' ne => ?_]
  · rw [Finset.prod_congr rfl fun b _ => congrArg (u b ^ ·) (Nat.add_sub_cancel' (det_norm_le_of_matrix_card_lem l m b)), top coreArithmeticDef_1216, inv_mul_cancel_right₀ (MvPolynomial.mem_support_iff.1 m),
      mul_left_comm, div_mul_cancel₀ _ polynomial_rings_lt_lem_158]
  · obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 ne
    exact IsTensorLiouvilleLtPred lin coreArithmeticDef_1216 _ (fun b => γ b + (q - β b)) b (artin_galois_ne_zero_lem_296 (det_norm_le_of_matrix_card_lem l m' b) (det_norm_le_of_matrix_card_lem l m b) hb)

theorem matrix_linear_eq_lem_9938 : UniformBounds.IsArtinGaloisEqPred298 := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ fr hC M n b l N x s X e h θ d m c a q j J core_arithmetic_eq_lem_4396 tr d0 m0 ha hq matrix_eq_zero_lem_168 hl H
  obtain ⟨C₀, h₀⟩ := MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_536 p k Ω _ _ _ hp f₀
  have polynomial_rings_prop_of_matrix_det_lem_6 := MatrixLinearNs2160.MatrixLinearNs718.polynomial_rings_prop_of_matrix_det_lem_6 p k R _ _ _ hp fr C
  obtain ⟨Q, eq⟩ : ∃ Q, Q = m * (c * a + 1) * j := ⟨_, rfl⟩
  rw [← eq] at hq
  subst hq
  obtain ⟨-, ch, matrix_linear_eq_zero_of_mvpoly_poly_lem_124⟩ := core_arithmetic_eq_lem_4396
  have E : span Ω {θ ^ a} * coreArithmeticDef_62 Ω s * coreArithmeticDef_62 Ω x ^ a ≤ span Ω ({θ ^ a} * range s * range (X ^ (l + 2)) * ((coreArithmeticDef_62 Ω x ^ N :) : Set R)) := by
    rw [← span_mul_span, ← span_mul_span, ← span_mul_span, span_eq, mul_assoc (span Ω {θ ^ a} * span Ω (range s))]
    exact mul_le_mul' le_rfl (ha ▸ matrix_linear_eq_zero_of_mvpoly_poly_lem_124)
  have wittSubspaceDef_836 : ∀ {z}, z ∈ range x → z ∈ coreArithmeticDef_62 Ω x := fun z => subset_span z
  have core_arithmetic_eq_lem_2118 : span Ω {θ} * coreArithmeticDef_62 Ω x ≤ coreArithmeticDef_62 Ω s ^ c := by
    rw [coreArithmeticDef_62, span_mul_span, span_le]
    rintro _ ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩
    exact tr i
  intro f hf
  refine lead hC.lin (fun f m₀ => ?_) f (E hf)
  obtain ⟨_, m₁, v, mv, rfl⟩ := Set.mem_mul.1 m₀
  obtain ⟨_, m₂, _, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.1 m₁
  obtain ⟨_, m₃, _, ⟨z, rfl⟩, rfl⟩ := Set.mem_mul.1 m₂
  rw [mem_singleton_iff.1 m₃]
  obtain ⟨-, mvpolyPolyProdDef_8, polynomial_rings_mem_lem_312, o, s0, mvpolyPolyDef_182, sumZmodDef_10⟩ := ch i
  obtain ⟨P, γ, A, B, mγ, lt, hB, hA, matrix_linear_mem_lem_2048⟩ := H i
  have primeSpectrumIdealPrimeSpectrumDef_10 : MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_128 D (Sum.elim (algebraMap Ω R ∘ t) (h i)) = (Matrix.of fun a c => D (.inr a) (h i c)).det :=
    det_eq_of_matrix_lem_80 (Matrix.of fun a b => D a (Sum.elim (algebraMap Ω R ∘ t) (h i) b)) fun a b => fr.dual a (.inl b)
  have polynomial_rings_lt_lem_158 := (div_ne_zero_iff.1 ((pow_ne_zero_iff m0.ne').1 (right_ne_zero_of_mul (sumZmodDef_10.symm.trans_ne s0)))).1
  obtain ⟨C', hC', polynomialRingsDef_244⟩ := polynomial_rings_prop_of_matrix_det_lem_6 _ hC (primeSpectrumIdealPrimeSpectrumDef_10.trans_ne polynomial_rings_lt_lem_158)
  rw [primeSpectrumIdealPrimeSpectrumDef_10] at polynomialRingsDef_244
  have core_arithmetic_eq_lem_15772 : X i ^ l * ∏ j, e i j ∈ coreArithmeticDef_62 Ω x ^ l := by
    simpa [Finset.prod_mul_distrib] using pm Finset.univ (fun j => X i * e i j) (fun _ => 1) fun j => wittSubspaceDef_836 (polynomial_rings_mem_lem_312 j)
  have coreArithmeticDef_776 : (∏ b, h i b ^ (Q - γ b)) * ∏ b, h i b ^ γ b = (∏ b, h i b) ^ Q := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun b _ => by rw [← pow_add, Nat.sub_add_cancel (det_norm_le_of_matrix_card_lem lt mγ b)]
  exact ⟨_, smul_mem _ (P.coeff γ)⁻¹ (convex_measure_mem_of_norm_lem_2 core_arithmetic_eq_lem_2118 d0 m0 ha eq matrix_eq_zero_lem_168 hl hB hA (subset_span ⟨z, rfl⟩) (wittSubspaceDef_836 mvpolyPolyProdDef_8) core_arithmetic_eq_lem_15772 (wittSubspaceDef_836 (mvpolyPolyDef_182 z)) mv s0 sumZmodDef_10 coreArithmeticDef_776 matrix_linear_mem_lem_2048), fun c =>
    (val hC'.lin (MatrixLinearNs2160.MatrixLinearNs718.coreArithmeticDef_1216 h₀ hC') hC.lin polynomialRingsDef_244 polynomial_rings_lt_lem_158 lt mγ _ c).trans (congrArg (· * _) (top (MatrixLinearNs2160.MatrixLinearNs718.coreArithmeticDef_1216 h₀ hC) c).symm)⟩
end UniformBounds.ArtinGaloisNs2750
