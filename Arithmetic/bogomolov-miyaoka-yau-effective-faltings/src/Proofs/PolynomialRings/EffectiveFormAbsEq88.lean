import Proofs.PolynomialRings.PolynomialRingsNs1862PolynomialRingsStruct66
noncomputable section
namespace Arithmetic2.EffectiveForm
open MvPolynomial V.SchemeSetting SearchHeights Encodable PolynomialRingsNs1862
open scoped Classical

theorem abs_eq_lem_88 : IsArtinGaloisEqPred1514 := by
  intro T core_arithmetic_le_lem_1384 IsDetMemPred2 CoreArithmeticNs2082 PB IsMatrixPrimeNormExistsPred4 MatrixLinearTypeclass E r m x hP hL
  rcases PB r m x hL with hpos | h_step_hyp_23802
  · obtain ⟨n, N, h⟩ := hpos
    exact ⟨n, N, Or.inl h⟩
  simp only [ArtinGaloisStruct86, not_forall, not_le] at h_step_hyp_23802
  obtain ⟨L, Ω, iL, h_step_hyp_39318, iA, τ, hB, x', hS, hlt⟩ := h_step_hyp_23802
  have := hB.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have h_sum_hyp_82 : ∀ j, core_arithmetic_prop_lem_2 r x j = 0 ↔ x' j = 0 := fun j => by simpa using hS (X j)
  have hL' : CoreArithmeticNs1740 r x' := by
    obtain ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ := hL
    refine ⟨⟨i, hi, fun h => h1 ?_⟩, ⟨j, hj, fun h => h2 ?_⟩⟩
    · have := (h_sum_hyp_82 (2 * i)).2 h
      simpa [core_arithmetic_prop_lem_2, show 2 * i < 2 * r by omega] using this
    · have := (h_sum_hyp_82 (2 * j + 1)).2 h
      simpa [core_arithmetic_prop_lem_2, show 2 * j + 1 < 2 * r by omega] using this
  obtain ⟨n, N, γ, f, hf, hneg⟩ := IsMatrixPrimeNormExistsPred4 L Ω τ hB r x' hL' hlt
  obtain ⟨w', hw'⟩ := core_arithmetic_le_lem_1384.embed (ℕ ⊕ ℕ ⊕ Bool) Ω
    (Sum.elim x' (Sum.elim (fun i => algebraMap L Ω (γ i)) fun b => cond b τ f))
  obtain ⟨K0, _, φ, ψ, g, hφ, hψ⟩ := PolynomialRingsStruct66 _ w' hw'
  have ha : φ ∘ (fun i => g (.inl i)) = x' := funext fun i => congrFun hφ (.inl i)
  have hg : φ ∘ (fun i => g (.inr (.inl i))) = fun i => algebraMap L Ω (γ i) :=
    funext fun i => congrFun hφ (.inr (.inl i))
  have ht : φ (g (.inr (.inr true))) = τ := congrFun hφ (.inr (.inr true))
  have core_arithmetic_eq_zero_lem_46 : φ (g (.inr (.inr false))) = f := congrFun hφ (.inr (.inr false))
  have hB0 : convexMeasureDef_676 r n N (fun i => g (.inl i)) (fun i => g (.inr (.inl i))) (g (.inr (.inr true)))
      (g (.inr (.inr false))) := by
    rw [← polynomial_rings_iff_lem_478 CoreArithmeticNs2082 φ, ha, hg, ht, core_arithmetic_eq_zero_lem_46]
    exact hneg
  have h_step_hyp_29782 : IsArtinGaloisExistsPred4 r (ψ ∘ fun i => g (.inl i)) n N (ψ ∘ fun i => g (.inr (.inl i))) (ψ (g (.inr (.inr true)))) := by
    refine ⟨ψ (g (.inr (.inr false))), fun h => hf ?_, (polynomial_rings_iff_lem_478 CoreArithmeticNs2082 ψ _ _ _ _ _ _ _).2 hB0⟩
    rw [← core_arithmetic_eq_zero_lem_46, (map_eq_zero ψ).1 h, map_zero]
  have hz : ∀ j, (ψ ∘ fun i => g (.inl i)) j = 0 ↔ x' j = 0 := fun j => by
    rw [← ha]
    simp only [Function.comp_apply, map_eq_zero]
  have hS'' : CombinatoricsGraphNs772 (core_arithmetic_prop_lem_2 r x) (ψ ∘ fun i => g (.inl i)) := fun q => by
    rw [hS q, ← ha, artin_galois_eq_lem_5788, artin_galois_eq_lem_5788, map_eq_zero φ, map_eq_zero ψ]
  obtain ⟨MatrixLinearNs1772, -, h_step_hyp_12922⟩ := MatrixLinearTypeclass.proj
  have hP'' : Proj E r (ψ ∘ fun i => g (.inl i)) := by
    have h1 : IsLinearRecurrenceExistsPred2 (MatrixLinearNs1772 (E, r)) (core_arithmetic_prop_lem_2 r x) := (h_step_hyp_12922 (E, r) _).1 ((polynomial_rings_iff_lem_226 E r x).2 hP)
    exact (h_step_hyp_12922 (E, r) _).2 (core_arithmetic_le_lem_1384.shadow _ _ _ hS'' h1)
  have h_step_hyp_24320 : CoreArithmeticNs1740 r (ψ ∘ fun i => g (.inl i)) := by
    obtain ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ := hL'
    exact ⟨⟨i, hi, fun h => h1 ((hz _).1 h)⟩, ⟨j, hj, fun h => h2 ((hz _).1 h)⟩⟩
  obtain ⟨EN, -, h_le_hyp_8370⟩ := MatrixLinearTypeclass.neg
  obtain ⟨W, -, hW⟩ := IsDetMemPred2
  obtain ⟨p, hpW, ⟨t0, matrix_linear_exists_lem_1318⟩, h_mem_hyp_3830⟩ := hW (EN (E, r, n, N)) (ψ ∘ fun i => g (.inr (.inl i)))
  have core_arithmetic_prop_lem_2620 : IsLinearRecurrenceExistsPred2 (EN (E, r, n, N)) (computable_eq_lem_6 (ψ (g (.inr (.inr true)))) (ψ ∘ fun i => g (.inr (.inl i)))) :=
    (h_le_hyp_8370 (E, r, n, N) _).1 ⟨_, hP'', h_step_hyp_24320, h_step_hyp_29782⟩
  have coeff_ne_zero_of_val_lem : p.val (computable_eq_lem_6 (ψ (g (.inr (.inr true)))) (ψ ∘ fun i => g (.inr (.inl i)))) ≠ 0 := by
    intro h0
    have e1 : p.val (computable_eq_lem_6 (g (.inr (.inr true))) fun i => g (.inr (.inl i))) = 0 := by
      apply (map_eq_zero ψ).1
      rw [artin_galois_eq_lem_8756, mvpoly_poly_lt_lem_28]
      exact h0
    have e2 : (Polynomial.aeval τ).toRingHom (p.val (computable_eq_lem_6 Polynomial.X fun i => Polynomial.C (γ i))) = 0 := by
      have e : (Polynomial.aeval τ).toRingHom (p.val (computable_eq_lem_6 Polynomial.X fun i => Polynomial.C (γ i))) =
          φ (p.val (computable_eq_lem_6 (g (.inr (.inr true))) fun i => g (.inr (.inl i)))) := by
        rw [artin_galois_eq_lem_8756, artin_galois_eq_lem_8756, mvpoly_poly_lt_lem_28, mvpoly_poly_lt_lem_28, ht, hg]
        congr 2
        · simp
        · funext i
          simp
      rw [e, e1, map_zero]
    have matrix_linear_eq_lem_9940 : p.val (computable_eq_lem_6 Polynomial.X fun i => Polynomial.C (γ i)) = 0 := by
      by_contra hP0
      exact hB.trans ⟨_, hP0, e2⟩
    have matrix_linear_eq_lem_662 : p.val (computable_eq_lem_6 Polynomial.X fun i => Polynomial.C (g (.inr (.inl i)))) = 0 := by
      have e : Polynomial.mapRingHom φ (p.val (computable_eq_lem_6 Polynomial.X fun i => Polynomial.C (g (.inr (.inl i))))) =
          Polynomial.mapRingHom (algebraMap L Ω) (p.val (computable_eq_lem_6 Polynomial.X fun i => Polynomial.C (γ i))) := by
        rw [artin_galois_eq_lem_8756, artin_galois_eq_lem_8756, mvpoly_poly_lt_lem_28, mvpoly_poly_lt_lem_28]
        congr 2
        · simp
        · funext i
          simp only [Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
          exact congrArg Polynomial.C (congrFun hg i)
      rw [matrix_linear_eq_lem_9940, map_zero, Polynomial.coe_mapRingHom, Polynomial.map_eq_zero_iff φ.injective] at e
      exact e
    apply matrix_linear_exists_lem_1318
    have matrix_linear_eq_lem_8308 : ((Polynomial.evalRingHom t0).comp (Polynomial.mapRingHom ψ))
        (p.val (computable_eq_lem_6 Polynomial.X fun i => Polynomial.C (g (.inr (.inl i))))) =
          p.val (computable_eq_lem_6 t0 (ψ ∘ fun i => g (.inr (.inl i)))) := by
      rw [artin_galois_eq_lem_8756, mvpoly_poly_lt_lem_28]
      congr 2
      · simp
      · funext i
        simp
    rw [← matrix_linear_eq_lem_8308, matrix_linear_eq_lem_662, map_zero]
  rcases h_mem_hyp_3830 with hA | hB'
  · exact absurd (hA _ core_arithmetic_prop_lem_2620) coeff_ne_zero_of_val_lem
  refine ⟨n, max N (W (encode (EN (E, r, n, N)))), Or.inr ⟨ψ ∘ fun i => g (.inr (.inl i)), p,
    le_max_of_le_right hpW, ⟨t0, matrix_linear_exists_lem_1318⟩, fun s hs => ?_⟩⟩
  have h_coeff_eq_hyp_48 : IsLinearRecurrenceExistsPred2 (EN (E, r, n, N)) (computable_eq_lem_6 s (ψ ∘ fun i => g (.inr (.inl i)))) := by
    by_contra hc
    exact hs (hB' s hc)
  obtain ⟨core_arithmetic_le_lem_5916, h1, h2, h3⟩ := (h_le_hyp_8370 (E, r, n, N) _).2 h_coeff_eq_hyp_48
  exact ⟨core_arithmetic_le_lem_5916, h1, h2, polynomial_rings_prop_lem_1266 CoreArithmeticNs2082 (le_max_left _ _) h3⟩

end Arithmetic2.EffectiveForm
