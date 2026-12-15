import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisNs1460
theorem artin_galois_prop_lem_40 {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K) :
    FaithfulSMul A K :=
  (faithfulSMul_iff_algebraMap_injective A K).2 Subtype.val_injective

end ArtinGaloisNs1460

theorem ArtinGaloisNs1460 : IsCoreArithmeticEqPred846 := by
  classical
  intro b sd va F _ _ C x j I hj hI h_integral_hyp_2
  obtain ⟨-, -, hgen, -⟩ := b.words' F C
  have ht : ∃ t, (j t).order = 1 := hj.1
  obtain ⟨sumDef_200, h_step_hyp_55166, h_step_hyp_29756⟩ := b.val_fld_2594 F C.field C.genus j hgen ht
  set n : ℕ := (-(j sumDef_200).order).toNat with hn
  have h_step_hyp_30152 : (j sumDef_200).order = -(n : ℤ) := by omega
  have core_arithmetic_le_lem_1142 : 0 < n := by omega
  obtain ⟨matrix_linear_mem_lem_1702, hfin, polynomial_rings_eq_lem_148⟩ := sd F C.field C.genus j hgen ht sumDef_200 n h_step_hyp_55166 h_step_hyp_30152 core_arithmetic_le_lem_1142
  have hfd : FiniteDimensional (IntermediateField.adjoin F {sumDef_200}) C.field :=
    Module.finite_of_finrank_pos (by omega)
  obtain ⟨-, h_eq_hyp_6606, hden, -⟩ := b.closure F C.field sumDef_200 matrix_linear_mem_lem_1702 hfd
  set A := integralClosure (Algebra.adjoin F {sumDef_200}) C.field with h_step_hyp_60346
  have hA : ∀ f, f ∈ A ↔ Field.IsArtinGaloisExistsPred56 j f := fun f => polynomial_rings_eq_lem_148 f
  have : IsDedekindDomain A := h_eq_hyp_6606
  have : FaithfulSMul A C.field := ArtinGaloisNs1460.artin_galois_prop_lem_40 A
  have hfr : IsFractionRing A C.field := by
    refine IsFractionRing.of_field (R := A) (K := C.field) (surj := fun z => ?_)
    obtain ⟨c, hc, hc0, hcz⟩ := hden z
    have h_step_hyp_61688 : c ∈ A := isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin F {sumDef_200}))
    refine ⟨⟨c * z, hcz⟩, ⟨c, h_step_hyp_61688⟩, ?_⟩
    change z = c * z / c
    field_simp
  have h_eq_hyp_9320 := (b.prime_abs_eq_lem F C.field C.genus j hgen ht).1
  have h_inj_hyp_82 : Function.Injective j := j.toRingHom.injective
  have h_step_hyp_9060 : ∀ s : A, j s.1 ∈ regularOff j := fun s => (h_eq_hyp_9320 _).2 ⟨s.1, (hA _).1 s.2, rfl⟩
  let φ : A →+* regularOff j :=
    { toFun := fun s => ⟨j s.1, h_step_hyp_9060 s⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun s s' => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun s s' => Subtype.ext (by simp) }
  have hφ : ∀ s : A, (φ s).1 = j s.1 := fun s => rfl
  have hsurj : ∀ f (a : regularOff j), j f = a.1 → ∃ s : A, s.1 = f ∧ φ s = a := by
    intro f a h
    obtain ⟨f', hf', h_step_hyp_17364⟩ := (h_eq_hyp_9320 a.1).1 a.2
    have : f' = f := h_inj_hyp_82 (h_step_hyp_17364.trans h.symm)
    subst this
    exact ⟨⟨f', (hA _).2 hf'⟩, rfl, Subtype.ext h_step_hyp_17364⟩
  set J : Ideal A := I.comap φ with h_log_height_sum_hyp_2
  have h_lt_hyp_1466 : J ≠ ⊥ := by
    intro matrix_eq_zero_lem_168
    apply hI
    rw [Submodule.eq_bot_iff] at matrix_eq_zero_lem_168 ⊢
    intro a ha
    obtain ⟨f, hf, matrix_eq_lem_2288⟩ := (h_eq_hyp_9320 a.1).1 a.2
    obtain ⟨s, hs, hsa⟩ := hsurj f a matrix_eq_lem_2288
    have : s ∈ J := by rw [h_log_height_sum_hyp_2, Ideal.mem_comap, hsa]; exact ha
    rw [matrix_eq_zero_lem_168 s this, map_zero] at hsa
    exact hsa.symm
  have h_step_hyp_2362 : J.IsRadical := by
    intro s ⟨m, hm⟩
    rw [h_log_height_sum_hyp_2, Ideal.mem_comap] at hm ⊢
    exact h_integral_hyp_2 ⟨m, by simpa [map_pow] using hm⟩
  have h_iff_hyp_98 : ∀ s : A, s ∈ J ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum A, J ≤ v.asIdeal → s ∈ v.asIdeal := by
    intro s
    refine ⟨fun hs v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176 hs, fun H => h_step_hyp_2362 ?_⟩
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨h_step_hyp_17242, hp⟩
    have hp0 : p ≠ ⊥ := fun e => h_lt_hyp_1466 (le_bot_iff.1 (e ▸ h_step_hyp_17242))
    exact H ⟨p, hp, hp0⟩ h_step_hyp_17242
  have hTfin : {v : IsDedekindDomain.HeightOneSpectrum A | J ≤ v.asIdeal}.Finite := by
    have := Ideal.finite_factors h_lt_hyp_1466
    simpa only [Ideal.dvd_iff_le] using this
  let W : IsDedekindDomain.HeightOneSpectrum A → ValuationSubring C.field :=
    fun v => (v.valuation C.field).valuationSubring
  have h_step_hyp_45492 : ∀ v s, (s : A).1 ∈ W v := fun v s => v.valuation_le_one (K := C.field) s
  have val_fld_1804 : ∀ v, Over F (W v) := fun v c => by
    have : algebraMap F C.field c ∈ A := (hA _).2 (fun P hP _ => hP c)
    exact h_step_hyp_45492 v ⟨_, this⟩
  have hlt : ∀ v (f : C.field), (W v).valuation f < 1 ↔ v.valuation C.field f < 1 := fun v f =>
    ((Valuation.isEquiv_valuation_valuationSubring (v.valuation C.field)).lt_one_iff_lt_one).symm
  have h_ne_hyp_326 : ∀ v, W v ≠ ⊤ := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have h1 : v.valuation C.field s.1 < 1 := (v.valuation_lt_one_iff_mem (K := C.field) s).2 hs
    have h_ne_zero_hyp_1960 : s.1 ≠ 0 := fun e => hs0 (Subtype.ext e)
    have h2 : s.1⁻¹ ∈ W v := core_arithmetic_eq_lem_15176 ▸ ValuationSubring.mem_top _
    rw [Valuation.val_lt_one_iff _ h_ne_zero_hyp_1960] at h1
    exact absurd h2 (not_le.2 h1)
  obtain ⟨-, e, he⟩ := b.val_fld_5968 F C
  let z : IsDedekindDomain.HeightOneSpectrum A → C.X := fun v => e.symm ⟨W v, val_fld_1804 v⟩
  have hloc : ∀ v, (W v).toSubring = localRing (z v) := by
    intro v
    have := (he (z v)).1
    simp only [z, Equiv.apply_symm_apply] at this
    exact this
  have h_mem_hyp_1406 : ∀ v f, VanishesAt (z v) f ↔ v.valuation C.field f < 1 := fun v f =>
    ((va F C (z v) (W v) (hloc v)).1 f).trans (hlt v f)
  have hclosed : ∀ v, IsClosed {z v} := fun v => (va F C (z v) (W v) (hloc v)).2.1.2 (h_ne_hyp_326 v)
  have coeff_ne_zero_of_val_lem : ∀ v, z v ≠ x.polynomial_rings_prop_lem_22 := by
    intro v core_arithmetic_eq_lem_15176
    have h1 : sumDef_200 ∈ localRing (z v) := by
      rw [← hloc v]
      exact h_step_hyp_45492 v ⟨sumDef_200, (hA _).2 h_step_hyp_55166⟩
    rw [core_arithmetic_eq_lem_15176, ← hj.2] at h1
    omega
  have h_card_le_hyp_212 : ∀ f (a : regularOff j), j f = a.1 →
      (a ∈ I ↔ ∀ y ∈ hTfin.toFinset.image z, VanishesAt y f) := by
    intro f a h
    obtain ⟨s, polynomial_rings_eq_of_mvpoly_poly_lem_1140, hsa⟩ := hsurj f a h
    have key : a ∈ I ↔ s ∈ J := by rw [h_log_height_sum_hyp_2, Ideal.mem_comap, hsa]
    rw [key, h_iff_hyp_98, Finset.forall_mem_image]
    refine forall_congr' fun v => ?_
    rw [Set.Finite.mem_toFinset, h_mem_hyp_1406, ← polynomial_rings_eq_of_mvpoly_poly_lem_1140]
    exact imp_congr_right fun _ => (v.valuation_lt_one_iff_mem (K := C.field) s).symm
  refine ⟨hTfin.toFinset.image z, ?_, ?_, h_card_le_hyp_212⟩
  · intro y hy
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
    exact hclosed v
  · intro hx
    obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := Finset.mem_image.1 hx
    exact coeff_ne_zero_of_val_lem v core_arithmetic_eq_lem_15176

end Arithmetic2.SmoothCurve
