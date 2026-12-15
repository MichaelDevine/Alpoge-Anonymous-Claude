import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical
open IntermediateField.algebraAdjoinAdjoin

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private theorem artin_galois_prop_lem_490 {x : F} (hx : Transcendental k x)
    [FiniteDimensional (IntermediateField.adjoin k {x}) F] :
    IsDedekindDomain (integralClosure (Algebra.adjoin k {x}) F) := by
  have : CharZero k := MatrixLinearNs232.val_fld_5046 (k := k) (F := F)
  have : IsPrincipalIdealRing (Algebra.adjoin k {x}) :=
    IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
      (Polynomial.algEquivOfTranscendental k x hx).surjective
  have : CharZero (IntermediateField.adjoin k {x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {x})).injective
  exact integralClosure.isDedekindDomain (Algebra.adjoin k {x}) (IntermediateField.adjoin k {x}) F

private theorem artin_galois_eq_of_ideal_prime_lem_16 {A : Subring F} (p : Ideal A) [p.IsPrime]
    {b : F} (hb : b ∈ (LocalSubring.ofPrime A p).toSubring) :
    ∃ g s : A, s ∉ p ∧ b = (g : F) * (s : F)⁻¹ := by
  obtain ⟨z, rfl⟩ := hb
  obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
  refine ⟨g, s, s.2, ?_⟩
  simp [IsLocalization.lift_mk', IsUnit.coe_liftRight]


private theorem artin_galois_exists_lem_992 (hI : ArtinGaloisStruct410) (hX : ArtinGaloisStruct326)
    (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (hR : ArtinGaloisStruct296) (hV : ArtinGaloisStruct298)
    (P : Place k F) {x : F} (hnc : ∀ c : k, x ≠ algebraMap k F c) (hxP : P.suppSumProdDef 0 x)
    {f : F} (hf : f ∈ P.R) :
    ∃ g ∈ integralClosure (Algebra.adjoin k {x}) F, ∃ h ∈ integralClosure (Algebra.adjoin k {x}) F,
      h ≠ 0 ∧ h⁻¹ ∈ P.R ∧ f = g * h⁻¹ := by
  obtain ⟨hx, hfin⟩ := hX k F x hnc
  have := hfin
  have h_step_hyp_23908 := artin_galois_prop_lem_490 (k := k) hx
  have h_step_hyp_16372 : IsFractionRing (integralClosure (Algebra.adjoin k {x}) F) F :=
    integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin k {x})
      (IntermediateField.adjoin k {x}) F
  have zmodDef_324 : ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, g ∈ P.R := fun g hg =>
    (hR k F P g).2 (((hI k F x g hnc).1 hg) P hxP)
  let LinearRecurrenceNs138 : Subring F := (integralClosure (Algebra.adjoin k {x}) F).toSubring
  have : IsDedekindDomain LinearRecurrenceNs138 := h_step_hyp_23908
  have : IsFractionRing LinearRecurrenceNs138 F := h_step_hyp_16372
  let ψ : LinearRecurrenceNs138 →+* P.R := (LinearRecurrenceNs138.subtype).codRestrict P.R (fun g => zmodDef_324 g.1 g.2)
  let p : Ideal LinearRecurrenceNs138 := (IsLocalRing.maximalIdeal P.R).comap ψ
  have hinv : ∀ g : LinearRecurrenceNs138, g ∉ p → (g : F)⁻¹ ∈ P.R := by
    intro g hg
    have hu : IsUnit (ψ g) := by
      by_contra h
      exact hg ((IsLocalRing.mem_maximalIdeal _).2 h)
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := isUnit_iff_exists_inv.mp hu
    have hv' : (g : F) * (v : F) = 1 := congrArg Subtype.val core_arithmetic_eq_lem_15176
    rw [inv_eq_of_mul_eq_one_right hv']
    exact v.2
  have hpne : p ≠ ⊥ := by
    set y : F := x - algebraMap k F (P.val x) with hy
    have h_step_hyp_36306 : y ∈ LinearRecurrenceNs138 := (hI k F x y hnc).2 fun Q hQ => Q.matrix_linear_eq_lem_4472 hM hA hQ (Q.artin_galois_eq_lem_1500 hC _)
    have hy0 : y ≠ 0 := fun h => hnc (P.val x) (sub_eq_zero.mp h)
    have hy1 : 1 ≤ P.nat_deg_exists_lem y := (P.matrix_linear_iff_lem_570 hy0).1 (P.matrix_linear_prop_lem_254 hV hxP)
    intro hbot
    have hyp : (⟨y, h_step_hyp_36306⟩ : LinearRecurrenceNs138) ∉ p := by
      rw [hbot, Ideal.mem_bot]
      exact fun h => hy0 (congrArg Subtype.val h)
    have hyi := hinv _ hyp
    have h_step_hyp_22812 : (y⁻¹ : F) ≠ 0 := inv_ne_zero hy0
    have h1 := hM k F P y y⁻¹ hy0 h_step_hyp_22812
    rw [mul_inv_cancel₀ hy0, P.artin_galois_eq_zero_lem_10 hM] at h1
    have h2 : 0 ≤ P.nat_deg_exists_lem y⁻¹ := (P.matrix_linear_iff_lem_570 h_step_hyp_22812).1 ((hR k F P _).1 hyi)
    omega
  let B := LocalSubring.ofPrime LinearRecurrenceNs138 p
  have h_eq_hyp_1978 : IsDiscreteValuationRing B.toSubring :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain LinearRecurrenceNs138 hpne B.toSubring
  by_cases core_arithmetic_eq_zero_lem_46 : f = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp, by simp [core_arithmetic_eq_zero_lem_46]⟩
  obtain ⟨matrixLinearDef_936, h0, infPlaceFinPlaceDiscrDef, hfe⟩ := IsFractionRing.div_surjective (A := LinearRecurrenceNs138) f
  have h_step_hyp_4096 : (h0 : F) ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero ⟨h0, infPlaceFinPlaceDiscrDef⟩ (Subtype.ext h)
  have h_step_hyp_19682 : f = (matrixLinearDef_936 : F) / (h0 : F) := hfe.symm
  have h_ne_zero_hyp_436 : (matrixLinearDef_936 : F) ≠ 0 := fun h => core_arithmetic_eq_zero_lem_46 (by rw [h_step_hyp_19682, h, zero_div])
  have hle := LocalSubring.le_ofPrime LinearRecurrenceNs138 p
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (⟨matrixLinearDef_936, hle matrixLinearDef_936.2⟩ : B.toSubring) ⟨h0, hle h0.2⟩
  ·
    have hc' : (matrixLinearDef_936 : F) * (c : F) = h0 := congrArg Subtype.val hc
    obtain ⟨g', s', hs', hcs⟩ := artin_galois_eq_of_ideal_prime_lem_16 p c.2
    have hcf : (c : F) = f⁻¹ := by
      rw [h_step_hyp_19682, inv_div]; field_simp; linear_combination hc'
    have h_eq_hyp_5572 : (g' : F) ≠ 0 := by
      intro h; rw [h, zero_mul, hcf] at hcs; exact inv_ne_zero core_arithmetic_eq_zero_lem_46 hcs
    have h_mvpoly_poly_ne_zero_hyp_22 : (s' : F) ≠ 0 := fun h => hs' (by
      have : s' = 0 := Subtype.ext h
      rw [this]; exact p.zero_mem)
    have hfg : f = (s' : F) * (g' : F)⁻¹ := by
      rw [← inv_inv f, ← hcf, hcs, mul_inv, inv_inv, mul_comm]
    by_cases h_mem_hyp_1460 : g' ∈ p
    · exfalso
      apply hs'
      have : ψ s' = ⟨f, hf⟩ * ψ g' := by
        apply Subtype.ext
        change (s' : F) = f * (g' : F)
        rw [hfg]; field_simp
      change ψ s' ∈ IsLocalRing.maximalIdeal P.R
      rw [this]
      exact Ideal.mul_mem_left _ _ h_mem_hyp_1460
    · exact ⟨s', s'.2, g', g'.2, h_eq_hyp_5572, hinv g' h_mem_hyp_1460, hfg⟩
  ·
    have hc' : (h0 : F) * (c : F) = matrixLinearDef_936 := congrArg Subtype.val hc
    obtain ⟨g', s', hs', hcs⟩ := artin_galois_eq_of_ideal_prime_lem_16 p c.2
    have hcf : (c : F) = f := by
      rw [h_step_hyp_19682]; field_simp; linear_combination hc'
    have h_mvpoly_poly_ne_zero_hyp_22 : (s' : F) ≠ 0 := fun h => hs' (by
      have : s' = 0 := Subtype.ext h
      rw [this]; exact p.zero_mem)
    exact ⟨g', g'.2, s', s'.2, h_mvpoly_poly_ne_zero_hyp_22, hinv s' hs', by rw [← hcf, hcs]⟩

private theorem artin_galois_mem_lem_722 (hX : ArtinGaloisStruct326) {x : F}
    (hnc : ∀ c : k, x ≠ algebraMap k F c) :
    ∃ s : Finset F, (∀ g ∈ s, g ∈ integralClosure (Algebra.adjoin k {x}) F) ∧
      ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, g ∈ Algebra.adjoin k (insert x (s : Set F)) := by
  obtain ⟨hx, hfin⟩ := hX k F x hnc
  have := hfin
  have : CharZero k := MatrixLinearNs232.val_fld_5046 (k := k) (F := F)
  have : IsPrincipalIdealRing (Algebra.adjoin k {x}) :=
    IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
      (Polynomial.algEquivOfTranscendental k x hx).surjective
  have : CharZero (IntermediateField.adjoin k {x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {x})).injective
  have h_finite_hyp_136 : Module.Finite (Algebra.adjoin k {x}) (integralClosure (Algebra.adjoin k {x}) F) :=
    IsIntegralClosure.finite (Algebra.adjoin k {x}) (IntermediateField.adjoin k {x}) F _
  obtain ⟨t, ht⟩ := h_finite_hyp_136.fg_top
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro g hg
    obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp hg
    exact g'.2
  · intro g hg
    have hmem : (⟨g, hg⟩ : integralClosure (Algebra.adjoin k {x}) F) ∈
        Submodule.span (Algebra.adjoin k {x}) (t : Set _) := by
      rw [ht]; trivial
    refine Submodule.span_induction
      (p := fun (y : integralClosure (Algebra.adjoin k {x}) F) _ => (y : F) ∈ Algebra.adjoin k (insert x ((t.image Subtype.val : Finset F) : Set F)))
      ?_ ?_ ?_ ?_ hmem
    · intro y hy
      apply Algebra.subset_adjoin
      apply Set.mem_insert_of_mem
      simp only [Finset.coe_image]
      exact ⟨y, hy, rfl⟩
    · simp
    · intro y z _ _ hy hz
      simpa using add_mem hy hz
    · intro r y _ hy
      change (r : F) * (y : F) ∈ _
      exact mul_mem (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) r.2) hy

theorem artin_galois_eq_lem_5376 : IsArtinGaloisEqPred470 := by
  intro hI hX _ hM hA hC hR hV _ k F _ _ _ _ P a b hab
  obtain ⟨x0, hx0, -⟩ := MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := k) (F := F)
  have h_step_hyp_60284 : ∀ c : k, x0 ≠ algebraMap k F c := fun c h => hx0 (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨x, hnc, hxP⟩ : ∃ x : F, (∀ c : k, x ≠ algebraMap k F c) ∧ P.suppSumProdDef 0 x := by
    rcases P.R.mem_or_inv_mem x0 with h | h
    · exact ⟨x0, h_step_hyp_60284, (hR k F P x0).1 h⟩
    · refine ⟨x0⁻¹, fun c hc => ?_, (hR k F P _).1 h⟩
      apply h_step_hyp_60284 c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
  obtain ⟨s, hsC, hCs⟩ := artin_galois_mem_lem_722 hX hnc
  set c0 : ℤ := (((insert x s).sup fun y => (-(P.nat_deg_exists_lem (a y))).toNat : ℕ) : ℤ) with h_step_hyp_19716
  have hc0 : 0 ≤ c0 := Int.natCast_nonneg _
  have hgen : ∀ y ∈ insert x s, P.suppSumProdDef (-c0) (a y) := by
    intro y hy
    by_cases h0 : a y = 0
    · exact Or.inl h0
    · right
      have h1 := Finset.le_sup (f := fun y => (-(P.nat_deg_exists_lem (a y))).toNat) hy
      have h2 : (-(P.nat_deg_exists_lem (a y))) ≤ ((-(P.nat_deg_exists_lem (a y))).toNat : ℤ) := Int.self_le_toNat _
      have h3 : (((-(P.nat_deg_exists_lem (a y))).toNat : ℕ) : ℤ) ≤ c0 := by rw [h_step_hyp_19716]; exact_mod_cast h1
      omega
  let T : Subalgebra k F :=
    { carrier := {g | P.suppSumProdDef 0 g ∧ P.suppSumProdDef (-c0) (a g)}
      mul_mem' := by
        rintro g h ⟨hg0, hg1⟩ ⟨infPlaceFinPlaceDiscrDef, h_step_hyp_26740⟩
        refine ⟨by simpa using P.matrix_linear_le_lem_176 hM hg0 infPlaceFinPlaceDiscrDef, ?_⟩
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        refine hA k F P _ _ _ ?_ ?_
        · simpa using P.matrix_linear_le_lem_176 hM hg0 h_step_hyp_26740
        · simpa using P.matrix_linear_le_lem_176 hM infPlaceFinPlaceDiscrDef hg1
      add_mem' := by
        rintro g h ⟨hg0, hg1⟩ ⟨infPlaceFinPlaceDiscrDef, h_step_hyp_26740⟩
        exact ⟨hA k F P _ _ _ hg0 infPlaceFinPlaceDiscrDef, by rw [map_add]; exact hA k F P _ _ _ hg1 h_step_hyp_26740⟩
      algebraMap_mem' := by
        intro c
        refine ⟨P.artin_galois_eq_lem_1500 hC c, ?_⟩
        show P.suppSumProdDef (-c0) (a (algebraMap k F c))
        rw [hab c]
        exact P.sum_mem_lem_1812 (by omega) (P.artin_galois_eq_lem_1500 hC (b c)) }
  have hadj : Algebra.adjoin k (insert x (s : Set F)) ≤ T := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    refine ⟨?_, hgen y (by simpa using hy)⟩
    rcases hy with rfl | hy
    · exact hxP
    · exact (hI k F x y hnc).1 (hsC y hy) P hxP
  have h_step_hyp_23234 : ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, P.suppSumProdDef (-c0) (a g) :=
    fun g hg => (hadj (hCs g hg)).2
  refine ⟨c0, fun f hf => ?_⟩
  obtain ⟨g, hg, h, hh, infPlaceFinPlaceDiscrDef, hhi, rfl⟩ :=
    artin_galois_exists_lem_992 hI hX hM hA hC hR hV P hnc hxP ((hR k F P f).2 hf)
  have h_eq_hyp_322 : a (g * h⁻¹) = (a g - g * h⁻¹ * a h) * h⁻¹ := by
    have h1 : a (g * h⁻¹ * h) = a g := by rw [inv_mul_cancel_right₀ infPlaceFinPlaceDiscrDef]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    have h2 : h * a (g * h⁻¹) = a g - g * h⁻¹ * a h := by linear_combination h1
    calc a (g * h⁻¹) = h⁻¹ * (h * a (g * h⁻¹)) := by rw [← mul_assoc, inv_mul_cancel₀ infPlaceFinPlaceDiscrDef, one_mul]
      _ = (a g - g * h⁻¹ * a h) * h⁻¹ := by rw [h2, mul_comm]
  rw [h_eq_hyp_322]
  have h_eq_hyp_1618 : P.suppSumProdDef 0 h⁻¹ := (hR k F P _).1 hhi
  simpa using P.matrix_linear_le_lem_176 hM (P.matrix_linear_eq_lem_4472 hM hA (h_step_hyp_23234 g hg) (by simpa using P.matrix_linear_le_lem_176 hM hf (h_step_hyp_23234 h hh))) h_eq_hyp_1618

end Arithmetic2.CoreArithmeticNs3662
