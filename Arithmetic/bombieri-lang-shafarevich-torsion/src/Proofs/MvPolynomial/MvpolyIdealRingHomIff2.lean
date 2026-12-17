import Proofs.Measure.MeasurableMeasureIntegrable7

set_option autoImplicit false
namespace aux_sym_10601.MvpolyIdealNs16
open MvPolynomial Filter Topology aux_sym_10601.A

theorem aux_sym_3679 {R : Type} [CommRing R] {C : Set (PrimeSpectrum R)} (h : IsConstructible C) (q : PrimeSpectrum R) :
    ∃ r ∉ q.asIdeal, ∀ m : PrimeSpectrum R, q ≤ m → r ∉ m.asIdeal → (m ∈ C ↔ q ∈ C) := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    have aux_sym_9054 : ∀ m, q ≤ m → m ∈ U → q ∈ U := fun m le hm => ((PrimeSpectrum.le_iff_specializes q m).1 le).mem_open hU hm
    by_cases c : q ∈ U
    · obtain ⟨_, ⟨r, rfl⟩, hr, sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open c hU
      exact ⟨r, hr, fun m _ hm => iff_of_true (sub hm) c⟩
    · exact ⟨1, (Ideal.ne_top_iff_one _).1 q.2.ne_top, fun m le _ => iff_of_false (fun hm => c (aux_sym_9054 m le hm)) c⟩
  | union s _ t _ hs ht =>
    obtain ⟨r, aux_sym_6612, hs⟩ := hs
    obtain ⟨r', aux_sym_2837, ht⟩ := ht
    exact ⟨r * r', fun h => (q.2.mem_or_mem h).elim aux_sym_6612 aux_sym_2837, fun m le hm =>
      or_congr (hs m le fun h => hm (Ideal.mul_mem_right _ _ h)) (ht m le fun h => hm (Ideal.mul_mem_left _ _ h))⟩
  | compl s _ hs => exact hs.imp fun r h => ⟨h.1, fun m le hm => not_congr (h.2 m le hm)⟩

variable {ι κ Ω : Type} [Field Ω] [Algebra ℂ Ω]
theorem aeval_iff_lem_7 {y : ι → Ω} {P : aux_sym_360 ι} : P ∈ aux_sym_10583.aux_sym_407 ℂ y ↔ aeval y P = 0 := Iff.rfl
theorem aux_decl_50 (y : ι → Ω) : (aux_sym_10583.aux_sym_407 ℂ y).IsPrime := RingHom.ker_isPrime (aeval y : aux_sym_360 ι →ₐ[ℂ] Ω)
theorem aux_decl_338 (x : ι → ℂ) (P : aux_sym_360 ι) : aeval x P = eval x P := by rw [← coe_aeval_eq_eval]; rfl

theorem aux_sym_4418 (aux_sym_9338 : aux_sym_3208) [Fintype ι] [Fintype κ] (y : ι → Ω) (θ : κ → aux_sym_360 ι) : ∃ r ∉ aux_sym_10583.aux_sym_407 ℂ fun k => aeval y (θ k), ∀ s ∈ aux_sym_1908 (aux_sym_10583.aux_sym_407 ℂ fun k => aeval y (θ k)),
    eval s r ≠ 0 → ∃ x ∈ aux_sym_1908 (aux_sym_10583.aux_sym_407 ℂ y), ev θ x = s := by
  have aux_sym_8806 : (bind₁ θ : aux_sym_360 κ →ₐ[ℂ] aux_sym_360 ι).toRingHom.FiniteType := RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (aux_sym_360 κ)) (by
    rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]; exact RingHom.finiteType_algebraMap.2 inferInstance)
  have aux_sym_7755 : IsConstructible (PrimeSpectrum.zeroLocus (aux_sym_10583.aux_sym_407 ℂ y : Set (aux_sym_360 ι))) := by
    rw [← isConstructible_compl]
    exact IsRetrocompact.isConstructible (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl fun _ _ _ =>
      TopologicalSpace.NoetherianSpace.isCompact _
  obtain ⟨r, aux_sym_6612, h⟩ := aux_sym_3679 (PrimeSpectrum.isConstructible_comap_image (RingHom.FinitePresentation.of_finiteType.1 aux_sym_8806) aux_sym_7755) ⟨_, aux_decl_50 fun k => aeval y (θ k)⟩
  refine ⟨r, aux_sym_6612, fun s hs hr => ?_⟩
  obtain ⟨P, hP, e⟩ := (h ⟨_, aux_decl_50 s⟩ hs fun c => hr ((aux_decl_338 s r).symm.trans c)).2 ⟨⟨_, aux_decl_50 y⟩, fun _ h => h, PrimeSpectrum.ext (Ideal.ext fun Q => by
    show aeval y (bind₁ θ Q) = 0 ↔ aeval _ Q = 0
    rw [aeval_bind₁])⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∈ aux_sym_1908 P.asIdeal := by_contra fun c =>
    (Ideal.ne_top_iff_one _).1 P.2.ne_top (((aux_sym_9338 ι _).1 P.2).2.1 1 fun x hx => absurd ⟨x, hx⟩ c)
  refine ⟨x, fun Q hQ => hx (hP hQ), funext fun k => ?_⟩
  have m : X k - C (s k) ∈ (PrimeSpectrum.comap (bind₁ θ : aux_sym_360 κ →ₐ[ℂ] aux_sym_360 ι).toRingHom P).asIdeal := by
    rw [e]; exact aeval_iff_lem_7.2 (by simp)
  have : aeval x (bind₁ θ (X k - C (s k))) = 0 := hx m
  simpa [ev, aux_decl_338, sub_eq_zero] using this

theorem clear (a : κ → aux_sym_360 ι) (g : aux_sym_360 ι) (P : aux_sym_360 κ) : ∃ (N : ℕ) (Q : aux_sym_360 ι), ∀ (L : Type) [Field L] [Algebra ℂ L] (x : ι → L), aeval x g ≠ 0 →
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

theorem aux_sym_94 (aux_sym_9338 : aux_sym_3208) : AuxNs3028 := by
  intro ι κ Ω _ _ _ _ y a g aux_sym_6713
  obtain ⟨nb, -, mp⟩ := (aux_sym_9338 ι _).1 (aux_decl_50 y)
  obtain ⟨-, -, aux_sym_3042⟩ := (aux_sym_9338 κ _).1 (aux_decl_50 fun k => aeval y (a k) / aeval y g)
  have aux_sym_2110 : ∀ x : ι → ℂ, (eval x g)⁻¹ • ev a x = fun k => aeval x (a k) / aeval x g := fun x => funext fun k => by
    simp only [aux_decl_338, ev, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  refine ⟨nb, Filter.ext fun S => ?_⟩
  rw [mem_map, (mp _).1, (aux_sym_3042 _).1]
  constructor
  · rintro ⟨h, h0, hS⟩
    have h1 : aeval y h ≠ 0 := h0
    have e : ∀ (L : Type) [Field L] [Algebra ℂ L] (x : Option ι → L) (P : aux_sym_360 ι), aeval x (rename some P) = aeval (x ∘ some) P :=
      fun _ _ _ _ _ => aeval_rename _ _ _
    obtain ⟨r, aux_sym_6612, hr⟩ := aux_sym_4418 aux_sym_9338 (fun o : Option ι => o.elim (aeval y (g * h))⁻¹ y) fun k => rename some (a k * h) * X none
    have q : (fun k => aeval (fun o : Option ι => o.elim (aeval y (g * h))⁻¹ y) (rename some (a k * h) * X none)) =
        fun k => aeval y (a k) / aeval y g := funext fun k => by
      rw [map_mul, e, aeval_X]
      show aeval y (a k * h) * (aeval y (g * h))⁻¹ = _
      simp only [map_mul]; field_simp
    rw [q] at aux_sym_6612 hr
    refine ⟨r, aux_sym_6612, fun s hs hs' => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hr s hs hs'
    have u : aeval x (rename some (g * h) * X none - 1) = 0 := hx (aeval_iff_lem_7.2 (by
      rw [map_sub, map_mul, e, aeval_X, map_one]
      exact sub_eq_zero.2 (mul_inv_cancel₀ (by rw [map_mul]; exact mul_ne_zero aux_sym_6713 h1))))
    rw [map_sub, map_mul, e, aeval_X, map_one, map_mul, sub_eq_zero] at u
    have u1 := left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one u)
    have := hS (x ∘ some) (fun P hP => (e ℂ x P).symm.trans (hx (aeval_iff_lem_7.2 ((e Ω _ P).trans hP))))
      (by rw [← aux_decl_338]; exact right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one u))
    rw [Set.mem_preimage, aux_sym_2110] at this
    convert this using 2 with k
    rw [ev, ← aux_decl_338, map_mul, e, aeval_X, map_mul, eq_div_iff u1]
    linear_combination aeval (x ∘ some) (a k) * u
  · rintro ⟨h, h0, hS⟩
    obtain ⟨N, Q, hQ⟩ := clear a g h
    refine ⟨g * Q, fun c => ?_, fun x hx hx' => ?_⟩
    · rw [aeval_iff_lem_7, map_mul, hQ Ω y aux_sym_6713] at c
      exact mul_ne_zero aux_sym_6713 (mul_ne_zero (pow_ne_zero _ aux_sym_6713) h0) c
    rw [← aux_decl_338, map_mul] at hx'
    have aux_sym_5889 := left_ne_zero_of_mul hx'
    rw [Set.mem_preimage, aux_sym_2110]
    refine hS _ (fun P hP => ?_) (by rw [← aux_decl_338]; exact right_ne_zero_of_mul ((hQ ℂ x aux_sym_5889).symm.trans_ne (right_ne_zero_of_mul hx')))
    obtain ⟨N', Q', hQ'⟩ := clear a g P
    have : aeval x Q' = 0 := hx (aeval_iff_lem_7.2 (by rw [hQ' Ω y aux_sym_6713, aeval_iff_lem_7.1 hP, mul_zero]))
    exact (mul_eq_zero.1 ((hQ' ℂ x aux_sym_5889).symm.trans this)).resolve_left (pow_ne_zero _ aux_sym_5889)

end aux_sym_10601.MvpolyIdealNs16
