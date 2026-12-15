import Proofs.LinearRecurrence.SearchHeightsLinearRecurrenceNat
import Proofs.PolynomialRings.PolynomialRingsNs616PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs1872MvpolyPolyEq

noncomputable section

namespace Arithmetic2.SearchHeights.PolynomialRingsNs836

open MvPolynomial V.SchemeSetting PolynomialRingsNs616 PolynomialRingsNs1872

theorem _root_.Arithmetic2.SearchHeights.mvpoly_poly_ideal_eq_lem_44 : PolynomialRingsNs836 := by
  intro hC E T hE
  classical
  let J : Ideal (MvPolynomial ℕ ℚ) := Ideal.span
    ((fun c : SearchProcedure => map (algebraMap ℤ ℚ) (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) c)) '' {c | c ∈ E})
  let ρ : MvPolynomial (Fin T.length) ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ := rename fun l => 2 * T.get l
  let M : Submonoid (MvPolynomial ℕ ℚ) := (nonZeroDivisors (MvPolynomial (Fin T.length) ℚ)).map ρ
  by_cases hd : Disjoint (J : Set (MvPolynomial ℕ ℚ)) M
  · exfalso
    obtain ⟨P, hP, hJP, h_eq_hyp_5400⟩ := Ideal.exists_le_prime_disjoint J M hd
    obtain ⟨z, hz⟩ := lin_indep_matrix_eq_lem_10 P
    have h_step_hyp_16344 : coreArithmeticDef_1216 (fun i => z (2 * i)) (fun i => z (2 * i + 1)) = z := by
      funext i
      simp only [coreArithmeticDef_1216]
      split_ifs with h <;> congr 1 <;> omega
    refine hE (fun i => z (2 * i)) ⟨fun i => z (2 * i + 1), fun c hc => ?_⟩ ?_
    · rw [h_step_hyp_16344, matrix_linear_eq_lem_226 hC, ← aeval_map_algebraMap (A := ℚ), hz]
      exact hJP (Ideal.subset_span ⟨c, hc, rfl⟩)
    · rw [ArtinGaloisNs1996, algebraicIndependent_iff]
      intro g hg
      have hρ : ρ g ∈ P := (hz _).1 (by rw [aeval_rename]; exact hg)
      by_contra hg0
      exact Set.disjoint_left.1 h_eq_hyp_5400 hρ
        (Submonoid.mem_map.2 ⟨g, mem_nonZeroDivisors_of_ne_zero hg0, rfl⟩)
  · rw [Set.not_disjoint_iff] at hd
    obtain ⟨a, matrix_eq_zero_lem_168, ha⟩ := hd
    obtain ⟨g, hg0, rfl⟩ := Submonoid.mem_map.1 ha
    obtain ⟨d, core_arithmetic_exists_lem_828, g', hg'⟩ := mvpoly_poly_eq_lem_1260 g
    obtain ⟨D, hD, -⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val g')
    refine ⟨D, ?_, ?_⟩
    · have h_eq_hyp_9734 : (IsCoreArithmeticExistsPred22 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ) ∘
          (Fin.val : Fin T.length → ℕ)) = X ∘ (Fin.val : Fin T.length → ℕ) := by
        funext l
        simp [IsCoreArithmeticExistsPred22, l.2]
      rw [matrix_linear_eq_lem_226 hC, hD, aeval_rename, h_eq_hyp_9734, ← aeval_rename, aeval_X_left_apply]
      intro h
      have h₀ : g' = 0 := rename_injective _ Fin.val_injective (h.trans (map_zero _).symm)
      rw [h₀, map_zero] at hg'
      rcases mul_eq_zero.1 hg'.symm with h | h
      · exact core_arithmetic_exists_lem_828 (by exact_mod_cast C_eq_zero.1 h)
      · exact nonZeroDivisors.ne_zero hg0 h
    · rintro x ⟨y, hy⟩
      have hJ₀ : J ≤ RingHom.ker (aeval (coreArithmeticDef_1216 x y) : MvPolynomial ℕ ℚ →ₐ[ℚ] ℂ).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨c, hc, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          aeval_map_algebraMap]
        rw [← matrix_linear_eq_lem_226 hC]
        exact hy c hc
      have h₁ : aeval (coreArithmeticDef_1216 x y) (ρ g) = 0 := hJ₀ matrix_eq_zero_lem_168
      have h_eq_hyp_9734 : (coreArithmeticDef_1216 x y ∘ fun l : Fin T.length => 2 * T.get l) = fun l => x (T.get l) := by
        funext l
        simp [coreArithmeticDef_1216]
      rw [aeval_rename, h_eq_hyp_9734] at h₁
      have h_eq_hyp_8400 : (IsCoreArithmeticExistsPred22 T x ∘ Fin.val : Fin T.length → ℂ) = fun l => x (T.get l) := by
        funext l
        simp [IsCoreArithmeticExistsPred22]
      rw [matrix_linear_eq_lem_226 hC, hD, aeval_rename, h_eq_hyp_8400, ← aeval_map_algebraMap (A := ℚ), hg', map_mul, h₁,
        mul_zero]

end Arithmetic2.SearchHeights.PolynomialRingsNs836
