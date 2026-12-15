import Proofs.ArtinGalois.ArtinGaloisNs3042MatrixLinearNs730

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042.ArtinGaloisNs2428
open MvPolynomial IntermediateField MatrixLinearSysNs
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {m : ℕ} {s s' : Set Ω}

theorem artin_galois_prop_lem_2938 {κ : Type} [Field κ] [Algebra κ Ω] {K : IntermediateField k Ω} {K' : IntermediateField κ Ω}
    (h : ∀ a ∈ K, a ∈ K') {a : Ω} (ha : IsAlgebraic K a) : IsAlgebraic K' a :=
  IsAlgebraic.ringHom_of_comp_eq (f := (algebraMap K Ω).codRestrict K' fun x => h _ x.2) (g := RingHom.id Ω) ha
    (RingHom.injective _) (by ext; rfl)
theorem artin_galois_prop_lem_714 {κ : Type} [Field κ] [Algebra κ Ω] {K : IntermediateField k Ω} {K' : IntermediateField κ Ω}
    (h : ∀ b ∈ K', IsAlgebraic K b) {a : Ω} (ha : IsAlgebraic K' a) : IsAlgebraic K a :=
  (artin_galois_prop_lem_2938 (K' := algebraicClosure K Ω) (fun b hb => mem_algebraicClosure_iff.2 (h b hb)) ha).restrictScalars K
theorem artin_galois_le_lem_648 {K : IntermediateField k Ω} (h : ∀ b ∈ s, IsAlgebraic K b) : ∀ b ∈ adjoin k s, IsAlgebraic K b :=
  fun _ hb => artin_galois_iff_lem_194.1 ((adjoin_le_iff.2 fun a ha => artin_galois_iff_lem_194.2 (h a ha) : adjoin k s ≤ tac_step_34 K) hb)
theorem polynomial_rings_iff_lem_504 {K : IntermediateField k Ω} {a : Ω} (h : a ∈ K) : IsAlgebraic K a :=
  isAlgebraic_algebraMap (⟨a, h⟩ : K)
theorem artin_galois_le_lem_2018 {E E' : IntermediateField k Ω} (h : E ≤ E') (ha : Algebra.IsAlgebraic E Ω) : Algebra.IsAlgebraic E' Ω :=
  ⟨fun a => artin_galois_prop_lem_2938 h (ha.1 a)⟩
theorem artin_galois_le_lem_600 (E : IntermediateField k Ω) (s : Set Ω) : ∀ a ∈ adjoin k s, a ∈ adjoin E s := fun _ ha =>
  (adjoin_le_iff.2 (subset_adjoin E s) : adjoin k s ≤ (adjoin E s).restrictScalars k) ha
theorem mvpoly_poly_iff_lem_72 {t : ι → Ω} {a : Ω} (h : IsIntegral (polynomial_rings_eq_lem_3886 k t) a) : IsAlgebraic (deriv_eq_lem_6 k t) a :=
  isAlgebraic_adjoin_iff.2 h.isAlgebraic
theorem mvpoly_poly_eq_lem_1820 {t : ι → Ω} {a : Ω} : a ∈ polynomial_rings_eq_lem_3886 k t ↔ ∃ P : MvPolynomial ι k, aeval t P = a := by
  rw [polynomial_rings_eq_lem_3886, Algebra.adjoin_range_eq_range_aeval]; rfl
theorem artin_galois_eq_lem_10560 {t : ι → Ω} (h : Algebra.IsAlgebraic (deriv_eq_lem_6 k t) Ω) : Algebra.IsAlgebraic (polynomial_rings_eq_lem_3886 k t) Ω :=
  ⟨fun a => isAlgebraic_adjoin_iff.1 (h.1 a)⟩

theorem artin_galois_eq_lem_5814 (κ K L : Type) [Field κ] [Field K] [Field L] [Algebra κ K] [Algebra K L] [Algebra κ L]
    [IsScalarTower κ K L] [Algebra.IsAlgebraic K L] : Algebra.trdeg κ K = Algebra.trdeg κ L := by
  have := trdeg_add_eq κ K (A := L)
  rwa [trdeg_eq_zero (A := L), add_zero] at this
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem mvpoly_poly_eq_lem_292 (z : ι → Ω) : Algebra.trdeg k (MvPolynomial ι k ⧸ polyIdealPrimeDef k z) = Algebra.trdeg k (polynomial_rings_eq_lem_3886 k z) ∧
    Algebra.trdeg k (polynomial_rings_eq_lem_3886 k z) = mvpoly_poly_eq_lem_4 k (Set.range z) := by
  constructor
  · rw [polynomial_rings_eq_lem_3886, Algebra.adjoin_range_eq_range_aeval]
    exact (Ideal.quotientKerEquivRange (aeval z : MvPolynomial ι k →ₐ[k] Ω)).trdeg_eq
  · have := trdeg_add_eq k (polynomial_rings_eq_lem_3886 k z) (A := deriv_eq_lem_6 k z)
    rwa [trdeg_eq_zero (A := deriv_eq_lem_6 k z), add_zero] at this
theorem artin_galois_le_lem_1308 (h : ∀ a ∈ s, IsAlgebraic (adjoin k s') a) : mvpoly_poly_eq_lem_4 k s ≤ mvpoly_poly_eq_lem_4 k s' :=
  (trdeg_le_of_injective (inclusion (adjoin_le_iff.2 fun a ha => artin_galois_iff_lem_194.2 (h a ha) : adjoin k s ≤ tac_step_34 (adjoin k s')))
    (RingHom.injective _)).trans_eq (artin_galois_eq_lem_5814 k (adjoin k s') (algebraicClosure (adjoin k s') Ω)).symm
theorem mvpoly_poly_exists_lem_264 {w : ι → Ω} (hw : AlgebraicIndependent k w) : mvpoly_poly_eq_lem_4 k (Set.range w) = Cardinal.mk ι := by
  rw [← (mvpoly_poly_eq_lem_292 w).2, ← hw.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id]
theorem sum_exists_lem (k : Type) [Field k] [Algebra k Ω] (s : Set Ω) : ∃ t ⊆ s, AlgebraicIndependent k ((↑) : t → Ω) ∧
    (∀ a ∈ s, IsAlgebraic (adjoin k t) a) ∧ mvpoly_poly_eq_lem_4 k s = Cardinal.mk t := by
  obtain ⟨t, ht⟩ := (AlgebraicIndependent.matroid k Ω).exists_isBasis s (Set.subset_univ _)
  obtain ⟨h1, h2, h3⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 ht
  have h4 : ∀ a ∈ s, IsAlgebraic (adjoin k t) a := fun a ha => isAlgebraic_adjoin_iff.2 (h3 a ha)
  have h5 : AlgebraicIndependent k ((↑) : t → Ω) := h1
  refine ⟨t, h2, h5, h4, ?_⟩
  rw [← mvpoly_poly_exists_lem_264 h5, Subtype.range_coe]
  exact le_antisymm (artin_galois_le_lem_1308 h4) (artin_galois_le_lem_1308 fun a ha => polynomial_rings_iff_lem_504 (subset_adjoin _ _ (h2 ha)))
theorem artin_galois_prop_lem_646 {x : ι → Ω} (h : (m : Cardinal) ≤ mvpoly_poly_eq_lem_4 k (Set.range x)) :
    ∃ u : Fin m → ι, AlgebraicIndependent k (x ∘ u) := by
  obtain ⟨t, h1, h2, -, h3⟩ := sum_exists_lem k (Set.range x)
  rw [h3, ← Cardinal.mk_fin] at h
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 h
  choose u hu using fun a => h1 (f a).2
  exact ⟨u, by rw [show x ∘ u = _ from funext hu]; exact h2.comp f f.injective⟩
theorem artin_galois_prop_lem_2426 {w : Fin m → Ω} (hw : AlgebraicIndependent k w) (h : mvpoly_poly_eq_lem_4 k s = m) (hs : ∀ i, w i ∈ s) {a : Ω}
    (ha : a ∈ s) : IsAlgebraic (deriv_eq_lem_6 k w) a := by
  by_contra hn
  have h1 := mvpoly_poly_exists_lem_264 (AlgebraicIndependent.option_iff.2 ⟨hw, transcendental_adjoin_iff.1 hn⟩)
  have h2 := h1.ge.trans ((artin_galois_le_lem_1308 (s' := s) (by
    rintro _ ⟨_ | i, rfl⟩
    exacts [polynomial_rings_iff_lem_504 (subset_adjoin _ _ ha), polynomial_rings_iff_lem_504 (subset_adjoin _ _ (hs i))])).trans_eq h)
  rw [Cardinal.mk_option, Cardinal.mk_fin] at h2
  have : m + 1 ≤ m := by exact_mod_cast h2
  omega
theorem artin_galois_eq_lem_1426 {w : Fin m → Ω} (h : (m : Cardinal) ≤ mvpoly_poly_eq_lem_4 k (Set.range w)) : AlgebraicIndependent k w := by
  obtain ⟨u, hu⟩ := artin_galois_prop_lem_646 h
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (Finite.injective_iff_surjective.1 hu.injective.of_comp).hasRightInverse
  have := hu.comp v core_arithmetic_eq_lem_15176.injective
  rwa [Function.comp_assoc, core_arithmetic_eq_lem_15176.comp_eq_id] at this

theorem convex_measure_eq_lem_2872 {R L : Type} [CommRing R] [CommRing L] (f : R →+* L) (P : MvPolynomial ι L)
    (h : ∀ α, ∃ r, f r = P.coeff α) : ∃ P₀, MvPolynomial.map f P₀ = P := by
  refine mem_range_map_iff_coeffs_subset.2 fun c hc => ?_
  obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 hc
  exact h α
theorem mvpoly_poly_eq_lem_914 {E : IntermediateField k Ω} {P : MvPolynomial ι Ω} :
    MatrixLinearNs730 P E ↔ ∃ P₀ : MvPolynomial ι E, MvPolynomial.map (algebraMap E Ω) P₀ = P :=
  ⟨fun h => convex_measure_eq_lem_2872 _ P fun α => ⟨⟨_, h α⟩, rfl⟩, by rintro ⟨P, rfl⟩ α; rw [coeff_map]; exact (P.coeff α).2⟩
theorem matrix_linear_iff_of_mvpoly_poly_lem_4 {R : Type} [CommRing R] [Algebra R Ω] (y : ι → Ω) (P : MvPolynomial ι R) :
    eval y (MvPolynomial.map (algebraMap R Ω) P) = aeval y P := by rw [eval_map, aeval_def]
theorem mvpoly_poly_eq_lem_122 (τ : Ω ≃ₐ[k] Ω) (x : ι → Ω) (P : MvPolynomial ι Ω) :
    eval (τ ∘ x) (MvPolynomial.map (τ : Ω →+* Ω) P) = τ (eval x P) :=
  (MvPolynomial.map_eval (τ : Ω →+* Ω) x P).symm

theorem mvpoly_poly_eq_lem_1864 (l : Ω →ₗ[k] k) : ∃ Λ : MvPolynomial ι Ω →+ MvPolynomial ι k, (∀ c, Λ (C c) = C (l c)) ∧
    ∀ a g, Λ (a * MvPolynomial.map (algebraMap k Ω) g) = Λ a * g := by
  classical
  have H : ∀ P : MvPolynomial ι Ω, ∃ Q : MvPolynomial ι k, ∀ α, Q.coeff α = l (P.coeff α) := fun P =>
    ⟨∑ α ∈ P.support, monomial α (l (P.coeff α)), fun α => by
      simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [notMem_support_iff.1 h, map_zero]⟩
  choose Λ hΛ using H
  refine ⟨AddMonoidHom.mk' Λ fun a b => ?_, fun c => ?_, fun a g => ?_⟩ <;> ext α
  · simp [hΛ]
  · simp only [AddMonoidHom.mk'_apply, hΛ, coeff_C]; split_ifs <;> simp
  · simp only [AddMonoidHom.mk'_apply, hΛ, coeff_mul, map_sum, coeff_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

end
end ArtinGaloisNs3042.ArtinGaloisNs2428
