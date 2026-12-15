import Proofs.LinearRecurrence.SearchHeightsLinearRecurrenceEqPart3
import Proofs.LinearRecurrence.SearchHeightsLinearRecurrenceEqPart2
import Proofs.LinearRecurrence.SearchHeightsMvpolyPolyEq
import Proofs.LinearRecurrence.SearchHeightsLinearRecurrenceComputable
import Proofs.CombinatoricsGraph.SearchHeightsCombinatoricsGraphEq
import Proofs.PolynomialRings.SearchHeightsPolynomialRingsEqPart2
import Proofs.PolynomialRings.EffectiveFormPolynomialRingsNs54
import Proofs.PolynomialRings.SchemeSettingPolynomialRingsEqPart3
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section

namespace Arithmetic2.EffectiveForm

open MvPolynomial V.SchemeSetting SearchHeights
open MvPolynomial

namespace ArtinGaloisNs490

theorem polynomial_rings_nonempty_lem_2 (K : Type) [Field K] [CharZero K] [Countable K] :
    Nonempty (K →+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis ℚ ℂ
  have h' : Cardinal.mk s' = Cardinal.mk ℂ :=
    (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs'
      Cardinal.mk_le_aleph0 (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm
  have hle : Cardinal.mk s ≤ Cardinal.mk s' := by
    rw [h', Cardinal.mk_complex]
    exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_continuum.le
  obtain ⟨g⟩ := (Cardinal.le_def _ _).1 hle
  let e : MvPolynomial s ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ (Set.range ((↑) : s → K)) := hs.1.aevalEquiv
  let ψ : Algebra.adjoin ℚ (Set.range ((↑) : s → K)) →+* ℂ :=
    (MvPolynomial.aeval fun i => ((g i : s') : ℂ)).toRingHom.comp e.symm.toRingEquiv.toRingHom
  have h₁ : Function.Injective
      (MvPolynomial.aeval fun i => ((g i : s') : ℂ) : MvPolynomial s ℚ →ₐ[ℚ] ℂ) :=
    hs'.1.comp _ g.injective
  have hψ : Function.Injective ψ := h₁.comp e.symm.injective
  let _ : Algebra (Algebra.adjoin ℚ (Set.range ((↑) : s → K))) ℂ := ψ.toAlgebra
  have : Module.IsTorsionFree (Algebra.adjoin ℚ (Set.range ((↑) : s → K))) ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hψ
  have := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : K →ₐ[Algebra.adjoin ℚ (Set.range ((↑) : s → K))] ℂ).toRingHom⟩

theorem lin_indep_matrix_eq_lem_10 {ι : Type} [Countable ι] (P : Ideal (MvPolynomial ι ℚ)) [P.IsPrime] :
    ∃ z : ι → ℂ, ∀ f, aeval z f = 0 ↔ f ∈ P := by
  have : Countable (MvPolynomial ι ℚ) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  have : Countable (MvPolynomial ι ℚ ⧸ P) := Ideal.Quotient.mk_surjective.countable
  have : Countable (FractionRing (MvPolynomial ι ℚ ⧸ P)) :=
    (IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial ι ℚ ⧸ P))).countable
  have : CharZero (MvPolynomial ι ℚ ⧸ P) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  have : CharZero (FractionRing (MvPolynomial ι ℚ ⧸ P)) :=
    charZero_of_injective_algebraMap
      (IsFractionRing.injective (MvPolynomial ι ℚ ⧸ P) (FractionRing (MvPolynomial ι ℚ ⧸ P)))
  obtain ⟨e⟩ := polynomial_rings_nonempty_lem_2 (FractionRing (MvPolynomial ι ℚ ⧸ P))
  let j : MvPolynomial ι ℚ →+* ℂ :=
    (e.comp (algebraMap _ (FractionRing (MvPolynomial ι ℚ ⧸ P)))).comp (Ideal.Quotient.mk P)
  have hj : (aeval fun i => j (X i)).toRingHom = j :=
    MvPolynomial.ringHom_ext (fun r => DFunLike.congr_fun
      (RingHom.ext_rat ((aeval fun i => j (X i)).toRingHom.comp C) (j.comp C)) r) fun i => by simp
  refine ⟨fun i => j (X i), fun f => ?_⟩
  change (aeval fun i => j (X i)).toRingHom f = 0 ↔ _
  rw [hj]
  simp [j, map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]

theorem matrix_linear_eq_lem_226 (hC : IsMvpolyPolyDerivIffPred) {R : Type} [CommRing R] [i : Algebra ℤ R] (x : ℕ → R) (p : SearchProcedure) :
    p.val x = aeval x (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  obtain rfl : i = Ring.toIntAlgebra R := Subsingleton.elim _ _
  exact (hC p p).2.2.2.2.2.1 R x

theorem mvpoly_poly_eq_lem_1260 {σ : Type} (g : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ g' : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) g' = C (d : ℚ) * g := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (S := ℚ) g.coeffs
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  have : C ((b : ℤ) : ℚ) * g ∈ Set.range (map (σ := σ) (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_C_mul]
    by_cases h0 : g.coeff m = 0
    · rw [h0, mul_zero]
      exact ⟨0, map_zero _⟩
    · obtain ⟨y, hy⟩ := hb _ (coeff_mem_coeffs m h0)
      exact ⟨y, by rw [hy, Algebra.smul_def]; rfl⟩
  obtain ⟨g', hg'⟩ := this
  exact ⟨g', hg'⟩

theorem clear : SearchHeights.PolynomialRingsNs836 := by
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

end ArtinGaloisNs490

theorem core_arithmetic_eq_lem_14920 : PolynomialRingsNs54 :=
  have c := polynomial_rings_eq_lem_4126
  have e := linear_recurrence_prop_lem_14
  have k := linear_recurrence_eq_lem_190 c e
  have d := linear_recurrence_eq_lem_932 c k
  have t := polynomial_rings_eq_lem_6710 c k d
  ⟨c, k, e, combinatorics_graph_prop_lem_1476, d, t, linear_recurrence_eq_lem_928 c k e d t (ArtinGaloisNs490.clear c), V.EffectiveForm.combinatorics_graph_eq_lem_6106⟩

end Arithmetic2.EffectiveForm
