import Mathlib
import Proofs.PolynomialRings.MatrixLinearNs1428MvpolyPolyEqPart2
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex

variable {g M : ℕ}

private theorem mvpoly_poly_eq_lem_864 {ι : Type} {Q : MvPolynomial ι ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) (a : ℂ) (x : ι → ℂ) :
    MvPolynomial.eval (a • x) Q = a ^ k * MvPolynomial.eval x Q := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = k := by
    have := hQ (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    IsPolyCoeffNatDegLePred6]
  ring

private theorem mvpoly_poly_mem_of_card_lem (core_arithmetic_eq_lem_9840 : CoreArithmeticNs820) (linear_recurrence_eq_lem_360 : PolynomialRingsNs692) {c₀ : MatrixLinearNs1568 g M}
    {T : Finset (MatrixLinearNs1568 g M)} (hcard : T.card = 4 ^ g) {W : Set (ArtinGaloisNs1088 g)}
    (hW : Subvariety (artinGaloisDef_872 M) W) (coeff_ne_zero_of_val_lem : ∃ v ∈ towerBound M c₀ T, sym v ∈ W) :
    (MvPolynomial.vanishingIdeal ℂ (complexAnalyticDef_102 M c₀ T '' {v ∈ towerBound M c₀ T | sym v ∈ W})).IsPrime := by
  obtain ⟨⟨S, -, h_step_hyp_20798⟩, -, hirr⟩ := hW
  rw [Ideal.isPrime_iff]
  refine ⟨?_, fun {f f'} hff' => ?_⟩
  · obtain ⟨v₀, hv₀, h_step_hyp_1708⟩ := coeff_ne_zero_of_val_lem
    rw [Ideal.ne_top_iff_one, MvPolynomial.mem_vanishingIdeal_iff]
    intro h
    simpa using h _ ⟨v₀, ⟨hv₀, h_step_hyp_1708⟩, rfl⟩
  · obtain ⟨F, hF, hFf⟩ := (linear_recurrence_eq_lem_360 g M c₀ T hcard).1 f
    obtain ⟨F', hF', h_step_hyp_53828⟩ := (linear_recurrence_eq_lem_360 g M c₀ T hcard).1 f'
    have hclosed : ∀ G ∈ artinGaloisDef_872 M, Closed2 (artinGaloisDef_872 M) {τ ∈ absDef_314 g | G τ = 0} := fun G hG =>
      ⟨{G}, Set.singleton_subset_iff.2 hG, by ext τ; simp⟩
    have hcover : W ⊆ {τ ∈ absDef_314 g | F τ = 0} ∪ {τ ∈ absDef_314 g | F' τ = 0} := by
      intro τ hτ
      have h_mem_hyp_4058 : τ ∈ absDef_314 g := by rw [h_step_hyp_20798] at hτ; exact hτ.1
      have hsym : sym (mvpolyPolySuppDef_10 τ) = τ := ((core_arithmetic_eq_lem_9840 g).1 τ h_mem_hyp_4058)
      have h_step_hyp_10084 : mvpolyPolySuppDef_10 τ ∈ ArtinGaloisNs2080 g := by show sym (mvpolyPolySuppDef_10 τ) ∈ absDef_314 g; rw [hsym]; exact h_mem_hyp_4058
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hcon
      obtain ⟨h_submodule_mem_hyp_12, hfne⟩ := (hFf _ h_step_hyp_10084).1 (by rw [hsym]; exact hcon.1 h_mem_hyp_4058)
      obtain ⟨-, h_step_hyp_21118⟩ := (h_step_hyp_53828 _ h_step_hyp_10084).1 (by rw [hsym]; exact hcon.2 h_mem_hyp_4058)
      have := (MvPolynomial.mem_vanishingIdeal_iff.1 hff') _
        ⟨mvpolyPolySuppDef_10 τ, ⟨h_submodule_mem_hyp_12, by rw [hsym]; exact hτ⟩, rfl⟩
      rw [map_mul, mul_eq_zero] at this
      exact this.elim hfne h_step_hyp_21118
    have hmem : ∀ (G : ArtinGaloisNs1088 g → ℂ) (p : MvPolynomial (Option (MatrixLinearNs1568 g M)) ℂ),
        (∀ v ∈ ArtinGaloisNs2080 g, (G (sym v) ≠ 0 ↔ v ∈ towerBound M c₀ T ∧ MvPolynomial.eval (complexAnalyticDef_102 M c₀ T v) p ≠ 0)) →
        W ⊆ {τ ∈ absDef_314 g | G τ = 0} →
        p ∈ MvPolynomial.vanishingIdeal ℂ (complexAnalyticDef_102 M c₀ T '' {v ∈ towerBound M c₀ T | sym v ∈ W}) := by
      intro G p h_eq_hyp_2620 h_eq_hyp_5290
      refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
      rintro _ ⟨v, ⟨h_submodule_mem_hyp_12, h_step_hyp_192⟩, rfl⟩
      by_contra h_step_hyp_11710
      exact (h_eq_hyp_2620 v h_submodule_mem_hyp_12.1).2 ⟨h_submodule_mem_hyp_12, h_step_hyp_11710⟩ (h_eq_hyp_5290 h_step_hyp_192).2
    rcases hirr _ _ (hclosed F hF) (hclosed F' hF') hcover with h | h
    · exact Or.inl (hmem F f hFf h)
    · exact Or.inr (hmem F' f' h_step_hyp_53828 h)

private theorem mvpoly_poly_iff_of_card_lem (linear_recurrence_eq_lem_360 : PolynomialRingsNs692) {c₀ : MatrixLinearNs1568 g M} {T : Finset (MatrixLinearNs1568 g M)}
    (hcard : T.card = 4 ^ g) {W : Set (ArtinGaloisNs1088 g)} (hW : Subvariety (artinGaloisDef_872 M) W) {v : complexAnalyticDef_90 g}
    (core_arithmetic_eq_lem_15176 : v ∈ towerBound M c₀ T) :
    complexAnalyticDef_102 M c₀ T v ∈ MvPolynomial.zeroLocus ℂ
            (MvPolynomial.vanishingIdeal ℂ (complexAnalyticDef_102 M c₀ T '' {u ∈ towerBound M c₀ T | sym u ∈ W})) ↔
      sym v ∈ W := by
  refine ⟨fun hx => ?_, fun h_step_hyp_192 => MvPolynomial.zeroLocus_vanishingIdeal_le _ ⟨v, ⟨core_arithmetic_eq_lem_15176, h_step_hyp_192⟩, rfl⟩⟩
  obtain ⟨⟨S, hS, h_step_hyp_20798⟩, -, -⟩ := hW
  have hfP : ∀ F ∈ S, ∀ f : MvPolynomial (Option (MatrixLinearNs1568 g M)) ℂ,
      (∀ u ∈ towerBound M c₀ T, (F (sym u) = 0 ↔ MvPolynomial.eval (complexAnalyticDef_102 M c₀ T u) f = 0)) →
      f ∈ MvPolynomial.vanishingIdeal ℂ (complexAnalyticDef_102 M c₀ T '' {u ∈ towerBound M c₀ T | sym u ∈ W}) := by
    intro F h_mem_hyp_3848 f hf
    refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
    rintro _ ⟨u, ⟨hu, h_mem_hyp_3224⟩, rfl⟩
    rw [h_step_hyp_20798] at h_mem_hyp_3224
    exact (hf u hu).1 (h_mem_hyp_3224.2 F h_mem_hyp_3848)
  rw [h_step_hyp_20798]
  refine ⟨core_arithmetic_eq_lem_15176.1, fun F h_mem_hyp_3848 => ?_⟩
  obtain ⟨f, hf⟩ := (linear_recurrence_eq_lem_360 g M c₀ T hcard).2 F (hS h_mem_hyp_3848)
  exact (hf v core_arithmetic_eq_lem_15176).2 (hx f (hfP F h_mem_hyp_3848 f hf))

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_38 {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (core_arithmetic_eq_lem_9840 : CoreArithmeticNs820)
    (hB : Base g M c 𝒯) {c₀ : MatrixLinearNs1568 g M} {T : Finset (MatrixLinearNs1568 g M)} (hT : T ∈ 𝒯)
    (x : Option (MatrixLinearNs1568 g M) → ℂ)
    (hx : ∀ p : MvPolynomial (Option (MatrixLinearNs1568 g M)) ℂ,
      (∀ v ∈ towerBound M c₀ T, MvPolynomial.eval (complexAnalyticDef_102 M c₀ T v) p = 0) → MvPolynomial.eval x p = 0) :
    x ∈ complexAnalyticDef_102 M c₀ T '' towerBound M c₀ T := by
  have hcard : T.card = 4 ^ g := hB.card T hT
  have h1 : x (some c₀) = 1 := by
    have := hx (MvPolynomial.X (some c₀) - 1) fun v core_arithmetic_eq_lem_15176 => by
      simp [complexAnalyticDef_102, artin_galois_eq_lem_56, core_arithmetic_eq_lem_15176.2.1]
    simpa [sub_eq_zero] using this
  have h2 : x none * ∏ i ∈ T, x (some i) = 1 := by
    have := hx (MvPolynomial.X none * ∏ i ∈ T, MvPolynomial.X (some i) - 1) fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨-, hn, hχ⟩ := core_arithmetic_eq_lem_15176
      unfold polynomial_rings_prop_of_mvpoly_poly_lem_412 at hχ
      simp only [map_sub, map_mul, map_prod, MvPolynomial.eval_X, map_one, complexAnalyticDef_102, Option.elim_none,
        Option.elim_some, artin_galois_eq_lem_56, polynomial_rings_prop_of_mvpoly_poly_lem_412]
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard]
      field_simp
      ring
    simpa [sub_eq_zero] using this
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i ∈ T, x (some i) ≠ 0 := fun h => by
    rw [h, mul_zero] at h2
    exact zero_ne_one h2
  have h_mem_hyp_1406 : ∀ (k : ℕ) (Q : MvPolynomial (MatrixLinearNs1568 g M) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ absDef_314 g, MvPolynomial.eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) Q = 0) →
      MvPolynomial.eval (fun i => x (some i)) Q = 0 := by
    intro k Q hQ witt_subspace_eq_zero_lem_174
    have := hx (MvPolynomial.rename some Q) fun v core_arithmetic_eq_lem_15176 => by
      rw [MvPolynomial.eval_rename]
      have h_eq_hyp_4880 : complexAnalyticDef_102 M c₀ T v ∘ some = (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀)⁻¹ • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) := by
        funext i
        simp [complexAnalyticDef_102, artin_galois_eq_lem_56, div_eq_inv_mul]
      rw [h_eq_hyp_4880, mvpoly_poly_eq_lem_864 hQ, witt_subspace_eq_zero_lem_174 _ core_arithmetic_eq_lem_15176.1, mul_zero]
    rw [MvPolynomial.eval_rename] at this
    exact this
  obtain ⟨τ, hτ, s, hs, core_arithmetic_eq_lem_9086⟩ := hB.image (fun i => x (some i)) ⟨T, hT, mvpoly_poly_tot_deg_le_lem_206⟩ h_mem_hyp_1406
  have hsym : sym (mvpolyPolySuppDef_10 τ) = τ := (core_arithmetic_eq_lem_9840 g).1 τ hτ
  have hyi : ∀ i, x (some i) = s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i := fun i => congrFun core_arithmetic_eq_lem_9086 i
  have hn : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ = s⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← hyi]; exact h1)
  have hχ : ∏ i ∈ T, x (some i) = s ^ 4 ^ g * polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ := by
    simp only [hyi, Finset.prod_mul_distrib, Finset.prod_const, hcard, polynomial_rings_prop_of_mvpoly_poly_lem_412]
  refine ⟨mvpolyPolySuppDef_10 τ, ⟨by show sym (mvpolyPolySuppDef_10 τ) ∈ absDef_314 g; rw [hsym]; exact hτ, ?_, ?_⟩, ?_⟩
  · rw [hsym, hn]
    exact inv_ne_zero hs
  · rw [hsym]
    intro h
    apply mvpoly_poly_tot_deg_le_lem_206
    rw [hχ, h, mul_zero]
  · funext j
    cases j with
    | none =>
      simp only [complexAnalyticDef_102, Option.elim_none, hsym]
      rw [hn, eq_inv_of_mul_eq_one_left h2, hχ, inv_pow, mul_inv, div_eq_mul_inv]
    | some i =>
      simp only [complexAnalyticDef_102, Option.elim_some, artin_galois_eq_lem_56, hsym, hn]
      rw [div_inv_eq_mul, mul_comm, ← hyi]

theorem polynomial_rings_eq_lem_3848 : IsPolynomialRingsEqPred926 := by
  intro core_arithmetic_eq_lem_9840 linear_recurrence_eq_lem_360 g M 𝒯 hL c₀ T hT W hW coeff_ne_zero_of_val_lem
  obtain ⟨-, -, _, _, _, -, -, -, -, -, hB⟩ := hL
  have hcard : T.card = 4 ^ g := hB.card T hT
  refine ⟨MvPolynomial.vanishingIdeal ℂ (complexAnalyticDef_102 M c₀ T '' {v ∈ towerBound M c₀ T | sym v ∈ W}),
    mvpoly_poly_mem_of_card_lem core_arithmetic_eq_lem_9840 linear_recurrence_eq_lem_360 hcard hW coeff_ne_zero_of_val_lem, fun x hx => ?_,
    fun v core_arithmetic_eq_lem_15176 => mvpoly_poly_iff_of_card_lem linear_recurrence_eq_lem_360 hcard hW core_arithmetic_eq_lem_15176⟩
  refine polynomial_rings_mem_of_mvpoly_poly_lem_38 core_arithmetic_eq_lem_9840 hB hT x fun p hp => hx p ?_
  refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
  rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
  exact hp v core_arithmetic_eq_lem_15176.1

end MatrixLinearNs2372.MatrixLinearNs1428
