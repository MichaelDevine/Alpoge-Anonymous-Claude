import Proofs.ConvexMeasure.ACoreArithmeticNs146

set_option autoImplicit false
namespace PolynomialRingsNs2250.PolynomialRingsNs2012
open MvPolynomial Filter Topology PolynomialRingsNs2250.A

theorem sum_ne_zero_of_abs_lem {R : Type} [CommRing R] {C : Set (PrimeSpectrum R)} (h : IsConstructible C) (q : PrimeSpectrum R) :
    ∃ r ∉ q.asIdeal, ∀ m : PrimeSpectrum R, q ≤ m → r ∉ m.asIdeal → (m ∈ C ↔ q ∈ C) := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    have deriv_norm_integral_le_lem_2 : ∀ m, q ≤ m → m ∈ U → q ∈ U := fun m le hm => ((PrimeSpectrum.le_iff_specializes q m).1 le).mem_open hU hm
    by_cases c : q ∈ U
    · obtain ⟨_, ⟨r, rfl⟩, hr, sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open c hU
      exact ⟨r, hr, fun m _ hm => iff_of_true (sub hm) c⟩
    · exact ⟨1, (Ideal.ne_top_iff_one _).1 q.2.ne_top, fun m le _ => iff_of_false (fun hm => c (deriv_norm_integral_le_lem_2 m le hm)) c⟩
  | union s _ t _ hs ht =>
    obtain ⟨r, abelianHeightsDef_526, hs⟩ := hs
    obtain ⟨r', submodule_mem_lem_106, ht⟩ := ht
    exact ⟨r * r', fun h => (q.2.mem_or_mem h).elim abelianHeightsDef_526 submodule_mem_lem_106, fun m le hm =>
      or_congr (hs m le fun h => hm (Ideal.mul_mem_right _ _ h)) (ht m le fun h => hm (Ideal.mul_mem_left _ _ h))⟩
  | compl s _ hs => exact hs.imp fun r h => ⟨h.1, fun m le hm => not_congr (h.2 m le hm)⟩

variable {ι κ Ω : Type} [Field Ω] [Algebra ℂ Ω]
theorem prime_iff_lem_40 {y : ι → Ω} {P : CoreArithmeticNs226 ι} : P ∈ ArtinGaloisNs3042.polyIdealPrimeDef ℂ y ↔ aeval y P = 0 := Iff.rfl
theorem prime_eventually_lem (y : ι → Ω) : (ArtinGaloisNs3042.polyIdealPrimeDef ℂ y).IsPrime := RingHom.ker_isPrime (aeval y : CoreArithmeticNs226 ι →ₐ[ℂ] Ω)
theorem polynomial_rings_exists_lem_12 (x : ι → ℂ) (P : CoreArithmeticNs226 ι) : aeval x P = eval x P := by rw [← coe_aeval_eq_eval]; rfl

theorem IsAbsExistsPred156 (convex_measure_eq_lem_6468 : IdealClosedMatrixStruct) [Fintype ι] [Fintype κ] (y : ι → Ω) (θ : κ → CoreArithmeticNs226 ι) : ∃ r ∉ ArtinGaloisNs3042.polyIdealPrimeDef ℂ fun k => aeval y (θ k), ∀ s ∈ IsMvpolyPolyIdealLePred6 (ArtinGaloisNs3042.polyIdealPrimeDef ℂ fun k => aeval y (θ k)),
    eval s r ≠ 0 → ∃ x ∈ IsMvpolyPolyIdealLePred6 (ArtinGaloisNs3042.polyIdealPrimeDef ℂ y), ev θ x = s := by
  have scheme_eq_lem_284 : (bind₁ θ : CoreArithmeticNs226 κ →ₐ[ℂ] CoreArithmeticNs226 ι).toRingHom.FiniteType := RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (CoreArithmeticNs226 κ)) (by
    rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]; exact RingHom.finiteType_algebraMap.2 inferInstance)
  have submoduleDef_248 : IsConstructible (PrimeSpectrum.zeroLocus (ArtinGaloisNs3042.polyIdealPrimeDef ℂ y : Set (CoreArithmeticNs226 ι))) := by
    rw [← isConstructible_compl]
    exact IsRetrocompact.isConstructible (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl fun _ _ _ =>
      TopologicalSpace.NoetherianSpace.isCompact _
  obtain ⟨r, abelianHeightsDef_526, h⟩ := sum_ne_zero_of_abs_lem (PrimeSpectrum.isConstructible_comap_image (RingHom.FinitePresentation.of_finiteType.1 scheme_eq_lem_284) submoduleDef_248) ⟨_, prime_eventually_lem fun k => aeval y (θ k)⟩
  refine ⟨r, abelianHeightsDef_526, fun s hs hr => ?_⟩
  obtain ⟨P, hP, e⟩ := (h ⟨_, prime_eventually_lem s⟩ hs fun c => hr ((polynomial_rings_exists_lem_12 s r).symm.trans c)).2 ⟨⟨_, prime_eventually_lem y⟩, fun _ h => h, PrimeSpectrum.ext (Ideal.ext fun Q => by
    show aeval y (bind₁ θ Q) = 0 ↔ aeval _ Q = 0
    rw [aeval_bind₁])⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∈ IsMvpolyPolyIdealLePred6 P.asIdeal := by_contra fun c =>
    (Ideal.ne_top_iff_one _).1 P.2.ne_top (((convex_measure_eq_lem_6468 ι _).1 P.2).2.1 1 fun x hx => absurd ⟨x, hx⟩ c)
  refine ⟨x, fun Q hQ => hx (hP hQ), funext fun k => ?_⟩
  have m : X k - C (s k) ∈ (PrimeSpectrum.comap (bind₁ θ : CoreArithmeticNs226 κ →ₐ[ℂ] CoreArithmeticNs226 ι).toRingHom P).asIdeal := by
    rw [e]; exact prime_iff_lem_40.2 (by simp)
  have : aeval x (bind₁ θ (X k - C (s k))) = 0 := hx m
  simpa [ev, polynomial_rings_exists_lem_12, sub_eq_zero] using this

theorem clear (a : κ → CoreArithmeticNs226 ι) (g : CoreArithmeticNs226 ι) (P : CoreArithmeticNs226 κ) : ∃ (N : ℕ) (Q : CoreArithmeticNs226 ι), ∀ (L : Type) [Field L] [Algebra ℂ L] (x : ι → L), aeval x g ≠ 0 →
    aeval x Q = aeval x g ^ N * aeval (fun k => aeval x (a k) / aeval x g) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, fun _ _ _ _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨N, Q, h⟩ := hp
    obtain ⟨N', Q', h'⟩ := hq
    exact ⟨N + N', Q * g ^ N' + g ^ N * Q', fun L _ _ x hx => by simp only [map_add, map_mul, map_pow, h L x hx, h' L x hx]; ring⟩
  | mul_X p k hp =>
    obtain ⟨N, Q, h⟩ := hp
    exact ⟨N + 1, Q * a k, fun L _ _ x hx => by simp only [map_mul, h L x hx, aeval_X]; field_simp; ring⟩

theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (convex_measure_eq_lem_6468 : IdealClosedMatrixStruct) : MatrixLinearNs1186 := by
  intro ι κ Ω _ _ _ _ y a g matrixLinearDef_936
  obtain ⟨nb, -, mp⟩ := (convex_measure_eq_lem_6468 ι _).1 (prime_eventually_lem y)
  obtain ⟨-, -, mvpolyPolyMvpolyDef_106⟩ := (convex_measure_eq_lem_6468 κ _).1 (prime_eventually_lem fun k => aeval y (a k) / aeval y g)
  have coreArithmeticDef_570 : ∀ x : ι → ℂ, (eval x g)⁻¹ • ev a x = fun k => aeval x (a k) / aeval x g := fun x => funext fun k => by
    simp only [polynomial_rings_exists_lem_12, ev, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  refine ⟨nb, Filter.ext fun S => ?_⟩
  rw [mem_map, (mp _).1, (mvpolyPolyMvpolyDef_106 _).1]
  constructor
  · rintro ⟨h, h0, hS⟩
    have h1 : aeval y h ≠ 0 := h0
    have e : ∀ (L : Type) [Field L] [Algebra ℂ L] (x : Option ι → L) (P : CoreArithmeticNs226 ι), aeval x (rename some P) = aeval (x ∘ some) P :=
      fun _ _ _ _ _ => aeval_rename _ _ _
    obtain ⟨r, abelianHeightsDef_526, hr⟩ := IsAbsExistsPred156 convex_measure_eq_lem_6468 (fun o : Option ι => o.elim (aeval y (g * h))⁻¹ y) fun k => rename some (a k * h) * X none
    have q : (fun k => aeval (fun o : Option ι => o.elim (aeval y (g * h))⁻¹ y) (rename some (a k * h) * X none)) =
        fun k => aeval y (a k) / aeval y g := funext fun k => by
      rw [map_mul, e, aeval_X]
      show aeval y (a k * h) * (aeval y (g * h))⁻¹ = _
      simp only [map_mul]; field_simp
    rw [q] at abelianHeightsDef_526 hr
    refine ⟨r, abelianHeightsDef_526, fun s hs hs' => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hr s hs hs'
    have u : aeval x (rename some (g * h) * X none - 1) = 0 := hx (prime_iff_lem_40.2 (by
      rw [map_sub, map_mul, e, aeval_X, map_one]
      exact sub_eq_zero.2 (mul_inv_cancel₀ (by rw [map_mul]; exact mul_ne_zero matrixLinearDef_936 h1))))
    rw [map_sub, map_mul, e, aeval_X, map_one, map_mul, sub_eq_zero] at u
    have u1 := left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one u)
    have := hS (x ∘ some) (fun P hP => (e ℂ x P).symm.trans (hx (prime_iff_lem_40.2 ((e Ω _ P).trans hP))))
      (by rw [← polynomial_rings_exists_lem_12]; exact right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one u))
    rw [Set.mem_preimage, coreArithmeticDef_570] at this
    convert this using 2 with k
    rw [ev, ← polynomial_rings_exists_lem_12, map_mul, e, aeval_X, map_mul, eq_div_iff u1]
    linear_combination aeval (x ∘ some) (a k) * u
  · rintro ⟨h, h0, hS⟩
    obtain ⟨N, Q, hQ⟩ := clear a g h
    refine ⟨g * Q, fun c => ?_, fun x hx hx' => ?_⟩
    · rw [prime_iff_lem_40, map_mul, hQ Ω y matrixLinearDef_936] at c
      exact mul_ne_zero matrixLinearDef_936 (mul_ne_zero (pow_ne_zero _ matrixLinearDef_936) h0) c
    rw [← polynomial_rings_exists_lem_12, map_mul] at hx'
    have convexMeasureDef_464 := left_ne_zero_of_mul hx'
    rw [Set.mem_preimage, coreArithmeticDef_570]
    refine hS _ (fun P hP => ?_) (by rw [← polynomial_rings_exists_lem_12]; exact right_ne_zero_of_mul ((hQ ℂ x convexMeasureDef_464).symm.trans_ne (right_ne_zero_of_mul hx')))
    obtain ⟨N', Q', hQ'⟩ := clear a g P
    have : aeval x Q' = 0 := hx (prime_iff_lem_40.2 (by rw [hQ' Ω y matrixLinearDef_936, prime_iff_lem_40.1 hP, mul_zero]))
    exact (mul_eq_zero.1 ((hQ' ℂ x convexMeasureDef_464).symm.trans this)).resolve_left (pow_ne_zero _ convexMeasureDef_464)

end PolynomialRingsNs2250.PolynomialRingsNs2012
