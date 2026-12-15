import Proofs.CoreArithmetic.TProdEq234
import Proofs.MatrixLinear.MatrixLinearNs1846NormSum14

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.T.H
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.CoreArithmeticNs4000 hiding polynomial_rings_eq_of_matrix_lem_166 artin_galois_iff_lem_86 submoduleDef_248
open MatrixLinearNs1846 (CombinatoricsGraphNs186)
open MatrixLinearNs1846.P MatrixLinearNs1270
open Polynomial (aeval)
theorem polynomial_rings_eq_lem_2418 (R k : ℕ) : CombinatoricsGraphNs186 (k * R) ((R : ℂ) ^ k) := by simpa using int (B := k * R) (R ^ k) (by simpa using exp_le_lem_636 R k)
theorem matrix_linear_eq_lem_11358 {x a : ℝ} {c : ℕ} (core_arithmetic_le_lem_5742 : 2 ≤ x) (h : a ≤ x ^ c) (E : ℕ) : a + E ≤ x ^ (c + E + 1) := by
  have x1 := one_le_two.trans core_arithmetic_le_lem_5742
  have : (E : ℝ) ≤ x ^ E := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two core_arithmetic_le_lem_5742 E)
  rw [pow_succ]
  nlinarith [pow_le_pow_right₀ x1 (Nat.le_add_right c E), pow_le_pow_right₀ x1 (Nat.le_add_left E c), one_le_pow₀ (n := c + E) x1]
theorem det_card_ne_zero_of_matrix_norm_lem {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (β : Matrix ι ι ℤ) {X : ℝ} (b : Matrix κ κ ℂ)
    (h : ∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ X) (hb : spectrum ℂ b ⊆ spectrum ℂ (β.map (Int.cast : ℤ → ℂ))) :
    b.det ≠ 0 ∧ CombinatoricsGraphNs186 (Fintype.card κ * (X + Fintype.card ι)) b.det := by
  have m : ∀ x, x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)) ↔ Polynomial.aeval x β.charpoly = 0 := fun x => by
    rw [mem_spectrum_iff_isRoot_charpoly, ← Polynomial.eval_map_algebraMap, ← charpoly_map]; rfl
  have k : ∀ x ∈ b.charpoly.roots, x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)) := fun x hx =>
    hb (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hx))
  rw [det_eq_prod_roots_charpoly, ← b.charpoly_natDegree_eq_dim, ← IsAlgClosed.card_roots_eq_natDegree]
  generalize b.charpoly.roots = s at k
  induction s using Multiset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem
  | cons a s ih =>
    obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := ih fun x hx => k x (Multiset.mem_cons_of_mem hx)
    have matrixLinearDef_800 := k a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons, Multiset.card_cons, Nat.cast_succ, add_one_mul, add_comm]
    have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    obtain ⟨L, l1, -, sqrtNormIntegralDef⟩ := MatrixLinearNs1846.combinatorics_graph_eq_lem_1490.matrix_linear_exists_of_poly_lem (y := Fintype.card ι) (β.charpoly_monic.map (algebraMap ℤ ℂ)).ne_zero
      (fun i => by rw [Polynomial.coeff_map]; exact intCast_mem _ _) ((Polynomial.eval_map_algebraMap _ _).trans ((m a).1 matrixLinearDef_800)) (by
        rw [β.charpoly_monic.natDegree_map, charpoly_natDegree_eq_dim]; linarith [MatrixLinearNs1846.core_arithmetic_eq_zero_lem_780 (Fintype.card ι)])
    exact ⟨mul_ne_zero (h a matrixLinearDef_800).1 core_arithmetic_le_lem_4728, mul (.convexMeasureDef_16 ⟨⟨_, β.charpoly_monic, (m a).1 matrixLinearDef_800⟩, fun σ => (h (σ a) ((m _).2
      ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom a _).trans (by rw [(m a).1 matrixLinearDef_800, map_zero])))).2.trans (by
        linarith [MatrixLinearNs1846.core_arithmetic_eq_zero_lem_780 (X + Fintype.card ι)])⟩ l1 sqrtNormIntegralDef (by
          linarith [MatrixLinearNs1846.core_arithmetic_eq_zero_lem_780 (X + Fintype.card ι), (norm_nonneg a).trans (h a matrixLinearDef_800).2])) core_arithmetic_le_lem_2850⟩
theorem prime_spectrum_ideal_norm_ideal_le_lem_2 : MatrixLinearNs1846.IsDetExistsPred2 → IsPolyCoeffNatDegExistsPred10 → MatrixLinearNs1846.CardStruct2 := fun mvpolyPolyDef_720 cf g => by
  obtain ⟨c₀, r, abelianHeightsDef_526, cf⟩ := cf (g + g)
  obtain ⟨M₀, m0, mvpolyPolyDef_720⟩ := mvpolyPolyDef_720 (g * r)
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨c₁, mvpolyPolyDef_720⟩ := mvpolyPolyDef_720 M hM hd
  refine ⟨g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3) + (r * (g * (g + g)) + 2 + r) + 1,
    fun τ hτ τ' hτ' φ N B Λ hB ⟨schemesCurvesDef_408, ⟨q₀, q0, h_step_hyp_17726, hq⟩, convexMeasureDef_652, val_fld_1126⟩ hΛ
    ⟨n0, s, s0, hs⟩ => ?_⟩
  let ε : Fin (g * r) ≃ Fin g × Fin r := finProdFinEquiv.symm
  obtain ⟨F, hF : combinatoricsGraphDef_32 F = _⟩ := clear hq
  obtain ⟨F', hF'⟩ : ∃ F', F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ) := ⟨_, rfl⟩
  obtain ⟨h1, W, h2⟩ := core_arithmetic_eq_lem_16664 hτ.1 hτ'.1 (X := CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 F) (Λ := (q₀ : ℂ) • Λ) (by
    rw [← combinatorics_graph_exists_lem_160, hF, matrix_eq_lem_2880, Matrix.mul_smul, hΛ, Matrix.smul_mul, Rat.cast_natCast])
  rw [← Matrix.map_J _ (Int.castRingHom ℂ)] at h1
  replace h1 : CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 F' * matrixDef_106 τ' = matrixDef_106 τ * ((q₀ : ℂ) • Λ)ᵀ := by rw [hF', map_neg, map_mul, map_mul]; exact h1
  have sp : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x.im = 0 ∧ 0 < x.re ∧ x.re ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨-, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -⟩ := (matrix_linear_eq_lem_7998 g).1 τ hτ
    obtain ⟨-, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -⟩ := (matrix_linear_eq_lem_7998 g).1 τ' hτ'
    have c1 : CoreArithmeticNs4000.artin_galois_iff_lem_86 F * artinGaloisDef_132 τ = artinGaloisDef_132 τ' * CoreArithmeticNs4000.artin_galois_iff_lem_86 F := by rw [← matrix_linear_eq_lem_7458, hF, matrix_linear_eq_zero_lem_526, smul_mul_assoc, mul_smul_comm, val_fld_1126]
    have c2 : matrixMatrixDef_250 τ * CoreArithmeticNs4000.artin_galois_iff_lem_86 (F' * F) = (CoreArithmeticNs4000.artin_galois_iff_lem_86 F)ᴴ * matrixMatrixDef_250 τ' * CoreArithmeticNs4000.artin_galois_iff_lem_86 F := by
      rw [matrixMatrixDef_250, matrixMatrixDef_250, ← eq_neg_of_add_eq_zero_left core_arithmetic_le_lem_4728, ← eq_neg_of_add_eq_zero_left mvpolyPolyDef_950, conjTranspose_eq_transpose_of_trivial,
        ← mul_assoc, ← transpose_mul, ← c1, transpose_mul, hF', map_mul, map_neg, map_mul, map_mul, abs_lt_lem_494, matrix_eq_lem_1882]
      simp only [mul_assoc, neg_mul, mul_neg, ← mul_assoc (J (Fin g) ℝ) (J _ _), J_squared, neg_neg, one_mul]
    have linear_recurrence_eq_lem_96 : (CoreArithmeticNs4000.artin_galois_iff_lem_86 F).det ≠ 0 := by
      rw [← matrix_linear_eq_lem_7458, hF, matrix_linear_eq_zero_lem_526, det_smul, show (toR φ).det = φ.det from ((Rat.castHom ℝ).map_det φ).symm]
      simp [schemesCurvesDef_408, q0.ne']
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := spec core_arithmetic_le_lem_2850 (c2 ▸ core_arithmetic_eq_lem_9840.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 linear_recurrence_eq_lem_96.isUnit))) x (by convert hx using 2; exact matrix_eq_lem_2388 _)
    refine ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320.trans ?_⟩
    have : (combinatoricsGraphDef_32 (F' * F)).trace = q₀ ^ 2 * matrixDef_582 φ := by
      rw [hF', neg_mul, ← neg_one_smul ℤ, matrix_eq_lem_1510, matrix_eq_lem_772, matrix_eq_lem_772, matrix_eq_lem_772, core_arithmetic_eq_lem_12340, abs_lt_lem_476, hF, matrixDef_582]
      simp
      ring
    rw [← matrix_linear_eq_lem_7458, MatrixLinearNs1854.T.matrix_linear_mem_lem_1104, this]
    have : (q₀ : ℚ) ^ 2 * matrixDef_582 φ ≤ N ^ 2 * N := (mul_le_mul_of_nonneg_left convexMeasureDef_652 (by positivity)).trans (by gcongr)
    exact_mod_cast this
  have linear_recurrence_exists_of_matrix_lem_4 : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := sp x hx
    exact ⟨fun h => by simp [h] at linear_recurrence_eq_lem_500, by rwa [← abs_re_eq_norm.2 linear_recurrence_eq_lem_486, abs_of_pos linear_recurrence_eq_lem_500]⟩
  obtain ⟨d1, -, d2⟩ := matrix_det_eq_lem_378 _ _ linear_recurrence_exists_of_matrix_lem_4 subset_rfl
  obtain ⟨e1, e2⟩ := det_card_ne_zero_of_matrix_norm_lem _ (((q₀ : ℂ) • Λ)ᵀ * W) linear_recurrence_exists_of_matrix_lem_4 fun x hx => by
    obtain ⟨v, v0, core_arithmetic_eq_lem_15176⟩ := norm_le_of_matrix_abs_lem_2.1 hx
    refine norm_le_of_matrix_abs_lem_2.2 ⟨matrixDef_106 τ *ᵥ v, fun h => v0 (funext fun i => by simpa [matrixDef_106] using congrFun h (.inr i)), ?_⟩
    change CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 (F' * F) *ᵥ _ = _
    rw [mulVec_mulVec, map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← mulVec_mulVec, core_arithmetic_eq_lem_15176, mulVec_smul]
  replace d2 := d2 (RingEquiv.refl ℂ)
  rw [← Int.cast_det, det_mul] at d1 d2
  have d3 : F'.det.natAbs ≤ (N ^ 3) ^ (g + g) := by
    refine (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right _ F.det) (by exact_mod_cast d1)).trans ?_
    rw [RingEquiv.refl_apply, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, Fintype.card_sum, Fintype.card_fin] at d2
    exact_mod_cast d2
  have d0 : F'.det ≠ 0 := fun h => d1 (by simp [h])
  let ρ := reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := g) (n := g))
  obtain ⟨T, q, hq, qc, t1, -, t2⟩ := cf (ρ (F' * F)) (N ^ 3) fun x hx =>
    sp x (AlgHom.spectrum_apply_subset (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))) _ hx)
  obtain ⟨α, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := matrix_linear_prop_of_matrix_lem ε F F' hF' d0 h1 h2 e1 T hq t1 (by
    ext1 k l
    have := congrFun (congrFun t2 k) l
    rw [map_apply, Polynomial.aeval_algHom_apply, diagonal_apply] at this
    refine ρ.injective (this.trans ?_)
    rw [diagonal_apply]
    split_ifs
    exacts [(map_nsmul _ _ _).symm, (map_zero _).symm])
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 n0
  have dg : ∀ σ ∈ absDef_314 g, ∀ i : MatrixLinearNs1568 g M, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (matrixDef_2 ε ℂ σ) (fun j => i (complexAnalyticDef_42 ε j).1) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ i ^ r := fun σ h i => by
    rw [matrix_prod_eq_lem_6 ε h, ← Fin.prod_const]
    exact Finset.prod_congr rfl fun k _ => congrArg _ (funext fun j => by simp [core_arithmetic_eq_lem_154])
  obtain ⟨-, t, t0, ht⟩ := (mvpolyPolyDef_720 _ (matrix_det_prod_exists_lem_2 ε hτ).1 (r * B) _ (by positivity) (Nat.mul_pos hq (Int.natAbs_pos.2 d0))
    ⟨Function.ne_iff.2 ⟨_, (dg τ hτ i₀).trans_ne (pow_ne_zero r hi)⟩, s ^ r, pow_ne_zero r s0, fun c => by
      simpa [matrix_prod_eq_lem_6 ε hτ, Finset.prod_mul_distrib] using
        sum_prod_mem_of_mvpoly_poly_lem Finset.univ _ (fun _ => B) fun k _ => hs (core_arithmetic_eq_lem_154 (complexAnalyticDef_42 ε) c k)⟩).2 α a1 a2
  rw [a3] at ht
  generalize ((polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₁ * matrixDef_2 ε ℂ τ + (polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₂).det = Δ at polynomial_rings_le_lem_1128 ht
  rw [det_transpose, det_smul, Fintype.card_fin] at polynomial_rings_le_lem_1128
  have MatrixLinearNs996 : (0 : ℝ) ≤ N := N.cast_nonneg
  have core_arithmetic_le_lem_5742 : 2 ≤ B + N + 2 := by linarith
  have x1 := one_le_two.trans core_arithmetic_le_lem_5742
  have h_val_hyp_172 : (N : ℝ) ^ 3 + 2 ≤ (B + N + 2) ^ 3 := le_trans (by nlinarith [sq_nonneg (N : ℝ)])
    (pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ B + N + 2 by linarith) 3)
  have IsMvpolyPolyCardExistsPred10 : (g * r : ℕ) * (N ^ 3 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁ ≤
      (B + N + 2) ^ (g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3)) := by
    have matrix_linear_mem_lem_1776 : ((q * F'.det.natAbs : ℕ) : ℝ) ≤ (B + N + 2) ^ (3 * c₀ + 3 * (g + g) + 1) := by
      refine le_trans (by exact_mod_cast Nat.mul_le_mul qc d3) (le_trans (b := (B + N + 2) ^ (3 * c₀ + 3 * (g + g))) ?_
        (pow_le_pow_right₀ x1 (Nat.le_succ _))) (b := ((N : ℝ) ^ 3 + 2) ^ c₀ * (N ^ 3) ^ (g + g))
      rw [pow_add _ (3 * c₀), pow_mul, pow_mul]
      gcongr
      linarith
    have matrix_linear_ne_zero_lem_38 := le_self_pow₀ x1 (n := 3 * c₀ + 3 * (g + g) + 1) (by omega)
    have matrix_linear_mem_lem_616 : r * B + (q * F'.det.natAbs : ℕ) + 2 ≤ (B + N + 2) ^ (r + 2 + (3 * c₀ + 3 * (g + g) + 1)) := by
      refine le_trans ?_ (witt_subspace_eq_of_mvpoly_poly_lem _ _ core_arithmetic_le_lem_5742)
      rw [Nat.cast_add, Nat.cast_two]
      nlinarith [mul_le_mul_of_nonneg_left (show B ≤ _ from le_trans (by linarith) matrix_linear_ne_zero_lem_38) (r.cast_nonneg (α := ℝ))]
    have polynomialRingsDef_754 := (pow_le_pow_left₀ (by positivity) matrix_linear_mem_lem_616 c₁).trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ 3)))
    have h_step_hyp_15942 := h_val_hyp_172.trans (pow_le_pow_right₀ x1 (Nat.le_add_left 3 ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁)))
    refine le_trans ?_ (witt_subspace_eq_of_mvpoly_poly_lem _ _ core_arithmetic_le_lem_5742)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.cast_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) polynomialRingsDef_754
  obtain ⟨s', hs'⟩ := IsAlgClosed.exists_pow_nat_eq (t * Δ * q₀ ^ (g * r)) abelianHeightsDef_526
  have h_ne_zero_hyp_52 : Δ ≠ 0 := fun h => pow_ne_zero r e1 (by rw [← polynomial_rings_le_lem_1128, h]; simp)
  refine ⟨Function.ne_iff.2 ⟨.inl i₀, pow_ne_zero 2 hi⟩, s', fun h => ?_, fun i => mono (abs_eq_lem_22 (B := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ) +
    (2 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁) abelianHeightsDef_526 (by positivity) ?_) (le_of_eq_of_le (by push_cast; ring) (matrix_linear_eq_lem_11358 core_arithmetic_le_lem_5742 IsMvpolyPolyCardExistsPred10 _))⟩
  · rw [h, zero_pow abelianHeightsDef_526.ne'] at hs'
    exact absurd hs'.symm (by simp [t0, h_ne_zero_hyp_52, q0.ne'])
  rw [mul_pow, hs']
  obtain i | i := i
  · convert mul (mono (B' := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ) + (2 : ℕ))
      (polynomial_rings_eq_lem_2418 q₀ (g * r)) ?_) (ht (.inr fun j => i (complexAnalyticDef_42 ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ hτ]
      ring
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by
        exact_mod_cast h_step_hyp_17726.trans (Nat.le_self_pow three_ne_zero N)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · convert mul (abs_eq_lem_22 (B := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ)) two_pos (by positivity)
      (polynomial_rings_le_lem_1128.symm ▸ mono (pow e2 r) ?_))
      (ht (.inl fun j => i (complexAnalyticDef_42 ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ' hτ']
      ring
    · simp only [Fintype.card_sum, Fintype.card_fin]
      exact le_of_eq (by push_cast; ring)
end PureShimura.CoreArithmeticNs3740.T.H
