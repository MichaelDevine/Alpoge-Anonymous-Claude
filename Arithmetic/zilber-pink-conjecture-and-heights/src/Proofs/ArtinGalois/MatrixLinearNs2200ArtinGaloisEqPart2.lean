import Proofs.ArtinGalois.MatrixLinearNs2200ArtinGaloisEq
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs2200
open Matrix NumberField Finset
open Module (finrank)
open L (MatrixLinearNs2814 matrixDef_210 matrix_eq_zero_lem_248 matrix_eq_lem_400 matrix_linear_eq_lem_11984)
open E (AlgClosureLoc10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
section
variable {n m : ℕ} {L : MatrixMatrixSumStruct n} {L₁ : MatrixMatrixSumStruct m} {ι κ μ : Type} {F : AlgClosureLoc10}
end
section
variable {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q c₁ C C' q₁ : ℕ} {s : CoreArithmeticNs1540 i c q} {τ : CoreArithmeticNs1994 s} (κ : MatrixLinearNs2634 τ c₁ C C' q₁)
end
theorem artin_galois_eq_lem_9434 [PureShimuraBounds.T.Sc] (artin_galois_eq_lem_918 : IsFinrankLogPrimeExistsPred) (matrix_linear_eq_lem_5310 : PureShimura.CoreArithmeticNs2568.T.IsMatrixLinearMemPred72) (abs_ne_zero_of_mvpoly_poly_lem_22 : IsMvpolyPolyHasDerivEventuallyPred2) (artin_galois_eq_lem_2298 : IsFinrankPrimeNormExistsPred2) (core_arithmetic_eq_lem_20068 : IsContExistsPred12) : PureShimura.CoreArithmeticNs2568.T.matrix_linear_exists_lem_1118 := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := matrix_linear_eq_lem_5310 c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨k, hk⟩ := h₀ C C' hC
  clear h₀
  refine ⟨(k + 11) * (c * c₁), fun D D' i q s τ q₁ κ hf q₂ H a a' ta h_step_hyp_12992 hH hN j hj y hy => ?_⟩
  replace hk := hk D D' i q s τ q₁ κ q₂ a a' ta h_step_hyp_12992
  have IsMvpolyPolyCoeffNeZeroPred := s.IsMvpolyPolyCoeffNeZeroPred.2.1
  have jp := sum_eq_lem_696 κ.b s.det_le_lem_16.1.fa.2.2.1
  have := congrArg (· *ᵥ y) (MatrixLinearNs2798 core_arithmetic_eq_lem_20068 τ (matrix_eq_lem_1686 (matrix_eq_lem_1686 κ.b.rat.2.1 (sum_eq_of_matrix_lem_156 (a * a'⁻¹).1)) κ.b.rat.1) (fun j hj => ?_) j hj)
  · simpa only [← mulVec_mulVec, sum_eq_zero_lem_58 s.R' hy, zero_mulVec] using this
  have ar := fun σ => artin_galois_le_lem_16 κ abs_ne_zero_of_mvpoly_poly_lem_22 (a * a'⁻¹) (mul_mem ta.1 (inv_mem h_step_hyp_12992.1)).1.1.1 σ j
  by_contra ne
  have x0 : IsMvpolyPolyMvpolyLePred2 κ j (a * a'⁻¹) ≠ 0 := fun z => ne (matrix_eq_lem_776 fun y => by
    have e : κ.b.J * s.R'.π j * κ.b.J' * polynomial_rings_eq_of_matrix_lem_166 (a * a'⁻¹).1 * (κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J') = 0 := (ar (.refl ℂ)).2 z
    have := congrArg (fun X => (s.R'.π j * κ.b.J' * X * κ.b.J) *ᵥ (1 - ∑ j, s.R'.π j) *ᵥ y) e
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ κ.b.J' κ.b.J, jp.a, matrix_mem_lem_110 s.R' j jp.e, Matrix.mul_assoc _ s.ε κ.b.J', jp.c,
      Matrix.mul_zero, Matrix.zero_mul, zero_mulVec] at this ⊢
    rwa [← mulVec_mulVec, ← mulVec_mulVec, sum_eq_zero_lem_58 s.R' (matrix_linear_mem_lem_1748 s.R' jp.e (sum_mem_lem_1964 s.R' y)), mulVec_mulVec, Matrix.mul_assoc, jp.b,
      mulVec_mulVec] at this)
  have q0 := κ.b.complexAnalyticDef_134.2.1
  have p0 := ta.2.1
  have := s.IsMvpolyPolyCoeffNeZeroPred.1.pt.2.2.1
  have := IsMvpolyPolyCoeffNeZeroPred.pt.2.2.1
  have := s.fl.1.1
  have : NumberField ↥(s.L ⊔ s.L') := {}
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have h_step_hyp_23696 : ∀ j, IsMatrixMemPred6 (s.L ⊔ s.L' ⊔ i.F) (s.R'.π j) := fun j p r =>
    le_sup_left (a := s.L ⊔ s.L') (le_sup_right (a := s.L) ((IsMvpolyPolyCoeffNeZeroPred.pr j).2.2.1 p r))
  have h_step_hyp_22870 : IsMatrixMemPred6 (s.L ⊔ s.L' ⊔ i.F) κ.b.J := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 p r)
  have h_step_hyp_48402 : IsMatrixMemPred6 (s.L ⊔ s.L' ⊔ i.F) κ.b.J' := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 p r)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ↥(s.L ⊔ s.L' ⊔ i.F), ξ.1 = IsMvpolyPolyMvpolyLePred2 κ j (a * a'⁻¹) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := ⟨⟨_, sum_mem fun p _ =>
    matrix_eq_lem_1686 (matrix_eq_lem_1686 (matrix_eq_lem_1686 (matrix_eq_lem_1686 (matrix_eq_lem_1686 (matrix_eq_lem_1686 (matrix_eq_lem_1686 (h_step_hyp_23696 j) h_step_hyp_48402) (sum_eq_of_matrix_lem_156 _)) h_step_hyp_22870) (matrix_sum_eq_lem_178 h_step_hyp_23696)) h_step_hyp_48402) (sum_eq_of_matrix_lem_156 _)) h_step_hyp_22870 p p⟩ *
      q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4), by push_cast; rfl⟩
  have h_step_hyp_6698 : ∀ σ : ℂ ≃+* ℂ, σ ξ = σ (IsMvpolyPolyMvpolyLePred2 κ j (a * a'⁻¹)) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := fun σ => by simp [hξ]
  have MatrixLinearNs1718 : 1 ≤ q₁ + q₂ + H := by omega
  have := artin_galois_eq_lem_2298 _ ξ τ.N ((q₁ + q₂ + H : ℕ) ^ (k + 11)) (fun z => by
      have := congrArg Subtype.val z
      rw [hξ] at this
      simp [x0, q0.ne', p0.ne'] at this)
    (Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hN)) (fun φ => ?_) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, ?_⟩
  · rw [← pow_mul] at this
    norm_cast at this
    exact hN.not_ge (this.trans (Nat.pow_le_pow_right MatrixLinearNs1718 (Nat.mul_le_mul_left _
      ((IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul s.IsMvpolyPolyCoeffNeZeroPred.2.2 κ.num.2.2.1)))))
  · obtain ⟨σ, e⟩ := polynomial_rings_eq_lem_90 _ φ
    have := (ar σ).1.trans hH
    simp only [← e, h_step_hyp_6698, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ ((q₁ + q₂ + H : ℕ) : ℝ) * (q₁ + q₂ + H : ℕ) ^ k * ((q₁ + q₂ + H : ℕ) ^ 6 * (q₁ + q₂ + H : ℕ) ^ 4) := by
          gcongr
          exacts [this.trans (Nat.cast_le.2 (by omega)), by omega, by omega, by omega]
      _ = _ := by ring
  obtain ⟨l, rfl⟩ : ∃ l' : CoreArithmeticInjNs2, l'.1 = l := ⟨⟨l, Fact.out⟩, rfl⟩
  show ∏ φ : _ →+* ℂ, (τ.v l).ν (φ ξ) ≤ _
  have n1 : ∀ N : ℕ, (τ.v l).ν N ≤ 1 := fun N => (artin_galois_eq_lem_918 2).2.1 _ _ (isIntegral_natCast N)
  rw [Rat.cast_natCast, norm_mem_lem_4]
  split_ifs with hl
  · obtain ⟨S, hS, cS⟩ := s.fl.2.2.2.2.2.1 l (τ.v l)
    obtain ⟨-, -, -, abelianHeightsDef_526, -, rc, -⟩ := τ.pl l hl
    have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (sum_le_lem_8 l)
    have c1 : 0 < c := Module.finrank_pos.trans_le s.IsMvpolyPolyCoeffNeZeroPred.2.2
    refine card_le_of_mvpoly_poly_lem_20 _ _ s.IsMvpolyPolyCoeffNeZeroPred.2.2 hf S hS _ (τ.v l).ν.nonneg ξ A1 (ρ := max (τ.r l) (l.1 ^ τ.a l)⁻¹) (by positivity) ?_ fun σ => ?_
    · obtain e | e := max_choice (τ.r l) (l.1 ^ τ.a l)⁻¹ <;> rw [e]
      exacts [by rwa [← one_div, le_div_iff₀ (by positivity)],
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ A1) (by positivity)]
    have u : (τ.v l).ν (σ ξ) ≤ (τ.v l).ν (σ (IsMvpolyPolyMvpolyLePred2 κ j (a * a'⁻¹)) * q₁ ^ k) := by
      rw [h_step_hyp_6698, map_mul]; exact mul_le_of_le_one_right ((τ.v l).ν.nonneg _) (by exact_mod_cast n1 (q₁ ^ 6 * q₂ ^ 4))
    obtain ⟨u₁, tensorLiouvilleDef_56⟩ := hk j hj l hl σ
    exact ⟨u.trans (u₁.trans_eq (pow_mul' _ _ _)), fun nb => (tensorLiouvilleDef_56 fun ⟨ρ, p, e⟩ => nb ((cS ρ p).imp fun _ w =>
      ⟨w.1, fun z m => (e z m).trans (w.2 z m)⟩)).imp u.trans fun w e => u.trans (w e)⟩
  · refine prod_le_one₀ (fun _ _ => (τ.v l).ν.nonneg _) fun φ _ => ?_
    obtain ⟨σ, e⟩ := polynomial_rings_eq_lem_90 _ φ
    have mvpolyPolyIdealDef_138 : ∀ N : ℕ, 0 < N → 0 < (τ.v l).ν N := fun N p => (τ.v l).ν.pos (Nat.cast_ne_zero.2 p.ne')
    have u₁ := mvpolyPolyIdealDef_138 _ q0
    have tensorLiouvilleDef_56 := mvpolyPolyIdealDef_138 _ p0
    have h_step_hyp_56644 := fun j => matrix_linear_le_of_matrix_lem_40 σ artin_galois_eq_lem_918 (τ.v l).toVal (IsMvpolyPolyCoeffNeZeroPred.pr j).2.1 κ.num.1 q0
    have complexAnalyticDef_86 := matrix_linear_le_of_matrix_lem_40 σ artin_galois_eq_lem_918 (τ.v l).toVal κ.b.rat.2.2.1 dvd_rfl q0
    have h_step_hyp_49806 := matrix_linear_le_of_matrix_lem_40 σ artin_galois_eq_lem_918 (τ.v l).toVal κ.b.rat.2.2.2.1 dvd_rfl q0
    have matrix_linear_eq_lem_4104 := matrix_sum_le_lem_2 ((one_le_inv₀ u₁).2 (n1 _)) h_step_hyp_56644
    have G : ∀ a a', κ.SchemesCurvesNs116 q₂ a → κ.SchemesCurvesNs116 q₂ a' → MatrixLinearNs2280 (τ.v l).toVal (((τ.v l).ν q₂)⁻¹ * ((τ.v l).ν q₂)⁻¹) (polynomial_rings_eq_of_matrix_lem_166 (a * a'⁻¹).1) :=
      fun a a' p p' => by
        rw [← matrix_eq_lem_396 (τ.v l), map_mul, map_inv, matrix_norm_eq_lem_2]
        exact matrix_linear_eq_of_matrix_lem_1138 _ (((p.2.2 l).1 hl).1.mul ((p'.2.2 l).1 hl).2 (by positivity) (by positivity))
    have := norm_le_lem_310 ((((((((h_step_hyp_56644 j).mul h_step_hyp_49806 (by positivity) (by positivity)).mul (G a a' ta h_step_hyp_12992) (by positivity) (by positivity)).mul complexAnalyticDef_86
      (by positivity) (by positivity)).mul matrix_linear_eq_lem_4104 (by positivity) (by positivity)).mul h_step_hyp_49806 (by positivity) (by positivity)).mul
      (G a' a h_step_hyp_12992 ta) (by positivity) (by positivity)).mul complexAnalyticDef_86 (by positivity) (by positivity)) (by positivity)
    rw [← e, h_step_hyp_6698, mul_right_comm, map_mul, map_mul, IsMvpolyPolyMvpolyLePred2, matrix_linear_eq_of_matrix_lem_6, show (a * a'⁻¹)⁻¹ = a' * a⁻¹ by group]
    simp only [complex_analytic_eq_of_matrix_lem_20, matrix_eq_lem_348, matrixSumMatrixDef_20, matrix_sum_mem_lem_10, matrixLinearDef_806, map_mul, map_pow]
    refine mul_le_one₀ ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp)) (by positivity)
      (pow_le_one₀ u₁.le (n1 _))
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs2200
