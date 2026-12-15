import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic538
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixExists182

namespace CoreArithmeticNs2522

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 ArtinGaloisNs2628

open private matrix_exists_lem_182 core_arithmetic_mem_lem_374 from Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixExists182

theorem ncard_abs_exists_of_finrank_lem {t : ℕ} {K : SchemesCurvesGaloisNs4.AlgClosureLoc10} [NumberField K] (A : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K)
    (ht : SchemesCurvesGaloisNs4.dim A + finrank ℚ K ≤ t) : ∃ (Γ : _) (X : PolynomialRingsNs1366 (8 * SchemesCurvesGaloisNs4.dim A) 1 Γ), Γ.index ≠ 0 ∧
      Γ.index ≤ coreArithmeticDef_2448 t ∧
        {P : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 A | IsOfFinAddOrder P ∧ ∀ s : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K, s • P = P}.encard ≤ X.finrank_abs_zmod_ne_zero_lem.encard := by
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  obtain ⟨_, _, X, π, k⟩ := schemes_curves_exists_lem_18 (g := SchemesCurvesGaloisNs4.dim A) (IsNormLePred22 A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := matrix_exists_lem_182 (n := Fin (8 * SchemesCurvesGaloisNs4.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, logDef_28, -⟩ := artin_galois_mem_of_finrank_lem (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have h_dvd_hyp_98 : (8 : ℕ) ≠ 0 := by norm_num
  have fin := PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 (IsNormLePred22 A) h_dvd_hyp_98
  obtain ⟨L, _, le₂, logDef_44, fix⟩ := artin_galois_iff_of_finrank_ncard_lem
    ((DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (SchemesCurvesNs36.CoreArithmeticNs1034 (IsNormLePred22 A))).comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁)) fin
    ((PolynomialRingsNs410.sumDef_10 _ (IsNormLePred22 A) _ h_dvd_hyp_98).2.le.trans (Nat.pow_le_pow_right h_dvd_hyp_98.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht)))) ((PolynomialRingsNs606.core_arithmetic_mem_lem_1274 fin).imp fun S k γ => k (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁ γ))
  obtain ⟨Y, -, hY, -⟩ := z.convexMeasureDef_26 (le₁.trans le₂) fun γ => lift _ ⟨(fix (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, polynomial_rings_ne_zero_of_matrix_abs_lem, IsConvexMeasureExistsPred82⟩ := core_arithmetic_mem_lem_374 Y
  choose! a ha using k.combinatorics_graph_eq_lem_462
  refine ⟨_, Z, finrank_ne_zero_lem_16.1, finrank_ne_zero_lem_16.2.trans (logDef_44.trans (Nat.mul_le_mul_left _ (logDef_28.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P => ψ (a P))
      (fun P hP => IsConvexMeasureExistsPred82 _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, polynomial_rings_ne_zero_of_matrix_abs_lem, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end CoreArithmeticNs2522
