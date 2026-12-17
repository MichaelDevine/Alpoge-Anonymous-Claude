import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical
open IntermediateField.algebraAdjoinAdjoin

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private theorem of_intermediate_field_lem_11 {x : F} (hx : Transcendental k x)
    [FiniteDimensional (IntermediateField.adjoin k {x}) F] :
    IsDedekindDomain (integralClosure (Algebra.adjoin k {x}) F) := by
  have : CharZero k := AuxNs699.fld_2218 (k := k) (F := F)
  have : IsPrincipalIdealRing (Algebra.adjoin k {x}) :=
    IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
      (Polynomial.algEquivOfTranscendental k x hx).surjective
  have : CharZero (IntermediateField.adjoin k {x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {x})).injective
  exact integralClosure.isDedekindDomain (Algebra.adjoin k {x}) (IntermediateField.adjoin k {x}) F

private theorem eq_of_ideal_subring_lem {A : Subring F} (p : Ideal A) [p.IsPrime]
    {b : F} (hb : b ∈ (LocalSubring.ofPrime A p).toSubring) :
    ∃ g s : A, s ∉ p ∧ b = (g : F) * (s : F)⁻¹ := by
  obtain ⟨z, rfl⟩ := hb
  obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
  refine ⟨g, s, s.2, ?_⟩
  simp [IsLocalization.lift_mk', IsUnit.coe_liftRight]


private theorem ne_zero_of_alg_hom_lem_18 (hI : algHomDef_171) (hX : intermediateFieldAlgHomDef_10)
    (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (hR : auxDef_6227) (hV : algHomDef_121)
    (P : aux_sym_9762 k F) {x : F} (hnc : ∀ c : k, x ≠ algebraMap k F c) (hxP : P.aux_decl_218 0 x)
    {f : F} (hf : f ∈ P.R) :
    ∃ g ∈ integralClosure (Algebra.adjoin k {x}) F, ∃ h ∈ integralClosure (Algebra.adjoin k {x}) F,
      h ≠ 0 ∧ h⁻¹ ∈ P.R ∧ f = g * h⁻¹ := by
  obtain ⟨hx, hfin⟩ := hX k F x hnc
  have := hfin
  have h_step_21187 := of_intermediate_field_lem_11 (k := k) hx
  have h_step_14418 : IsFractionRing (integralClosure (Algebra.adjoin k {x}) F) F :=
    integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin k {x})
      (IntermediateField.adjoin k {x}) F
  have aux_sym_8794 : ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, g ∈ P.R := fun g hg =>
    (hR k F P g).2 (((hI k F x g hnc).1 hg) P hxP)
  let aux_sym_8737 : Subring F := (integralClosure (Algebra.adjoin k {x}) F).toSubring
  have : IsDedekindDomain aux_sym_8737 := h_step_21187
  have : IsFractionRing aux_sym_8737 F := h_step_14418
  let ψ : aux_sym_8737 →+* P.R := (aux_sym_8737.subtype).codRestrict P.R (fun g => aux_sym_8794 g.1 g.2)
  let p : Ideal aux_sym_8737 := (IsLocalRing.maximalIdeal P.R).comap ψ
  have hinv : ∀ g : aux_sym_8737, g ∉ p → (g : F)⁻¹ ∈ P.R := by
    intro g hg
    have hu : IsUnit (ψ g) := by
      by_contra h
      exact hg ((IsLocalRing.mem_maximalIdeal _).2 h)
    obtain ⟨v, aux_sym_6589⟩ := isUnit_iff_exists_inv.mp hu
    have hv' : (g : F) * (v : F) = 1 := congrArg Subtype.val aux_sym_6589
    rw [inv_eq_of_mul_eq_one_right hv']
    exact v.2
  have hpne : p ≠ ⊥ := by
    set y : F := x - algebraMap k F (P.val x) with hy
    have h_step_32025 : y ∈ aux_sym_8737 := (hI k F x y hnc).2 fun Q hQ => Q.aux_sym_3675 hM hA hQ (Q.aux_sym_1816 hC _)
    have hy0 : y ≠ 0 := fun h => hnc (P.val x) (sub_eq_zero.mp h)
    have hy1 : 1 ≤ P.aux_sym_61 y := (P.aux_iff_lem_967 hy0).1 (P.aux_sym_1310 hV hxP)
    intro hbot
    have hyp : (⟨y, h_step_32025⟩ : aux_sym_8737) ∉ p := by
      rw [hbot, Ideal.mem_bot]
      exact fun h => hy0 (congrArg Subtype.val h)
    have hyi := hinv _ hyp
    have h_step_20179 : (y⁻¹ : F) ≠ 0 := inv_ne_zero hy0
    have h1 := hM k F P y y⁻¹ hy0 h_step_20179
    rw [mul_inv_cancel₀ hy0, P.aux_lem_603 hM] at h1
    have h2 : 0 ≤ P.aux_sym_61 y⁻¹ := (P.aux_iff_lem_967 h_step_20179).1 ((hR k F P _).1 hyi)
    omega
  let B := LocalSubring.ofPrime aux_sym_8737 p
  have h_step_11131 : IsDiscreteValuationRing B.toSubring :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain aux_sym_8737 hpne B.toSubring
  by_cases aux_sym_706 : f = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp, by simp [aux_sym_706]⟩
  obtain ⟨aux_sym_6713, h0, aux_sym_8602, hfe⟩ := IsFractionRing.div_surjective (A := aux_sym_8737) f
  have h_step_3607 : (h0 : F) ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero ⟨h0, aux_sym_8602⟩ (Subtype.ext h)
  have h_step_17430 : f = (aux_sym_6713 : F) / (h0 : F) := hfe.symm
  have h_step_12876 : (aux_sym_6713 : F) ≠ 0 := fun h => aux_sym_706 (by rw [h_step_17430, h, zero_div])
  have hle := LocalSubring.le_ofPrime aux_sym_8737 p
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (⟨aux_sym_6713, hle aux_sym_6713.2⟩ : B.toSubring) ⟨h0, hle h0.2⟩
  ·
    have hc' : (aux_sym_6713 : F) * (c : F) = h0 := congrArg Subtype.val hc
    obtain ⟨g', s', hs', hcs⟩ := eq_of_ideal_subring_lem p c.2
    have hcf : (c : F) = f⁻¹ := by
      rw [h_step_17430, inv_div]; field_simp; linear_combination hc'
    have h_step_32055 : (g' : F) ≠ 0 := by
      intro h; rw [h, zero_mul, hcf] at hcs; exact inv_ne_zero aux_sym_706 hcs
    have h_step_44136 : (s' : F) ≠ 0 := fun h => hs' (by
      have : s' = 0 := Subtype.ext h
      rw [this]; exact p.zero_mem)
    have hfg : f = (s' : F) * (g' : F)⁻¹ := by
      rw [← inv_inv f, ← hcf, hcs, mul_inv, inv_inv, mul_comm]
    by_cases h_step_18054 : g' ∈ p
    · exfalso
      apply hs'
      have : ψ s' = ⟨f, hf⟩ * ψ g' := by
        apply Subtype.ext
        change (s' : F) = f * (g' : F)
        rw [hfg]; field_simp
      change ψ s' ∈ IsLocalRing.maximalIdeal P.R
      rw [this]
      exact Ideal.mul_mem_left _ _ h_step_18054
    · exact ⟨s', s'.2, g', g'.2, h_step_32055, hinv g' h_step_18054, hfg⟩
  ·
    have hc' : (h0 : F) * (c : F) = aux_sym_6713 := congrArg Subtype.val hc
    obtain ⟨g', s', hs', hcs⟩ := eq_of_ideal_subring_lem p c.2
    have hcf : (c : F) = f := by
      rw [h_step_17430]; field_simp; linear_combination hc'
    have h_step_44136 : (s' : F) ≠ 0 := fun h => hs' (by
      have : s' = 0 := Subtype.ext h
      rw [this]; exact p.zero_mem)
    exact ⟨g', g'.2, s', s'.2, h_step_44136, hinv s' hs', by rw [← hcf, hcs]⟩

private theorem finset_mem_of_alg_hom_lem_2 (hX : intermediateFieldAlgHomDef_10) {x : F}
    (hnc : ∀ c : k, x ≠ algebraMap k F c) :
    ∃ s : Finset F, (∀ g ∈ s, g ∈ integralClosure (Algebra.adjoin k {x}) F) ∧
      ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, g ∈ Algebra.adjoin k (insert x (s : Set F)) := by
  obtain ⟨hx, hfin⟩ := hX k F x hnc
  have := hfin
  have : CharZero k := AuxNs699.fld_2218 (k := k) (F := F)
  have : IsPrincipalIdealRing (Algebra.adjoin k {x}) :=
    IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
      (Polynomial.algEquivOfTranscendental k x hx).surjective
  have : CharZero (IntermediateField.adjoin k {x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {x})).injective
  have h_step_34767 : Module.Finite (Algebra.adjoin k {x}) (integralClosure (Algebra.adjoin k {x}) F) :=
    IsIntegralClosure.finite (Algebra.adjoin k {x}) (IntermediateField.adjoin k {x}) F _
  obtain ⟨t, ht⟩ := h_step_34767.fg_top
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

theorem aux_lem_17222 : auxDef_2925 := by
  intro hI hX _ hM hA hC hR hV _ k F _ _ _ _ P a b hab
  obtain ⟨x0, hx0, -⟩ := AuxNs699.aux_sym_1031 (k := k) (F := F)
  have h_step_53348 : ∀ c : k, x0 ≠ algebraMap k F c := fun c h => hx0 (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨x, hnc, hxP⟩ : ∃ x : F, (∀ c : k, x ≠ algebraMap k F c) ∧ P.aux_decl_218 0 x := by
    rcases P.R.mem_or_inv_mem x0 with h | h
    · exact ⟨x0, h_step_53348, (hR k F P x0).1 h⟩
    · refine ⟨x0⁻¹, fun c hc => ?_, (hR k F P _).1 h⟩
      apply h_step_53348 c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
  obtain ⟨s, hsC, hCs⟩ := finset_mem_of_alg_hom_lem_2 hX hnc
  set c0 : ℤ := (((insert x s).sup fun y => (-(P.aux_sym_61 (a y))).toNat : ℕ) : ℤ) with h_step_17458
  have hc0 : 0 ≤ c0 := Int.natCast_nonneg _
  have hgen : ∀ y ∈ insert x s, P.aux_decl_218 (-c0) (a y) := by
    intro y hy
    by_cases h0 : a y = 0
    · exact Or.inl h0
    · right
      have h1 := Finset.le_sup (f := fun y => (-(P.aux_sym_61 (a y))).toNat) hy
      have h2 : (-(P.aux_sym_61 (a y))) ≤ ((-(P.aux_sym_61 (a y))).toNat : ℤ) := Int.self_le_toNat _
      have h3 : (((-(P.aux_sym_61 (a y))).toNat : ℕ) : ℤ) ≤ c0 := by rw [h_step_17458]; exact_mod_cast h1
      omega
  let T : Subalgebra k F :=
    { carrier := {g | P.aux_decl_218 0 g ∧ P.aux_decl_218 (-c0) (a g)}
      mul_mem' := by
        rintro g h ⟨hg0, hg1⟩ ⟨aux_sym_8602, h_step_23650⟩
        refine ⟨by simpa using P.aux_sym_1014 hM hg0 aux_sym_8602, ?_⟩
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        refine hA k F P _ _ _ ?_ ?_
        · simpa using P.aux_sym_1014 hM hg0 h_step_23650
        · simpa using P.aux_sym_1014 hM aux_sym_8602 hg1
      add_mem' := by
        rintro g h ⟨hg0, hg1⟩ ⟨aux_sym_8602, h_step_23650⟩
        exact ⟨hA k F P _ _ _ hg0 aux_sym_8602, by rw [map_add]; exact hA k F P _ _ _ hg1 h_step_23650⟩
      algebraMap_mem' := by
        intro c
        refine ⟨P.aux_sym_1816 hC c, ?_⟩
        show P.aux_decl_218 (-c0) (a (algebraMap k F c))
        rw [hab c]
        exact P.aux_lem_27824 (by omega) (P.aux_sym_1816 hC (b c)) }
  have hadj : Algebra.adjoin k (insert x (s : Set F)) ≤ T := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    refine ⟨?_, hgen y (by simpa using hy)⟩
    rcases hy with rfl | hy
    · exact hxP
    · exact (hI k F x y hnc).1 (hsC y hy) P hxP
  have h_step_20556 : ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, P.aux_decl_218 (-c0) (a g) :=
    fun g hg => (hadj (hCs g hg)).2
  refine ⟨c0, fun f hf => ?_⟩
  obtain ⟨g, hg, h, hh, aux_sym_8602, hhi, rfl⟩ :=
    ne_zero_of_alg_hom_lem_18 hI hX hM hA hC hR hV P hnc hxP ((hR k F P f).2 hf)
  have h_step_2030 : a (g * h⁻¹) = (a g - g * h⁻¹ * a h) * h⁻¹ := by
    have h1 : a (g * h⁻¹ * h) = a g := by rw [inv_mul_cancel_right₀ aux_sym_8602]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    have h2 : h * a (g * h⁻¹) = a g - g * h⁻¹ * a h := by linear_combination h1
    calc a (g * h⁻¹) = h⁻¹ * (h * a (g * h⁻¹)) := by rw [← mul_assoc, inv_mul_cancel₀ aux_sym_8602, one_mul]
      _ = (a g - g * h⁻¹ * a h) * h⁻¹ := by rw [h2, mul_comm]
  rw [h_step_2030]
  have h_step_9441 : P.aux_decl_218 0 h⁻¹ := (hR k F P _).1 hhi
  simpa using P.aux_sym_1014 hM (P.aux_sym_3675 hM hA (h_step_20556 g hg) (by simpa using P.aux_sym_1014 hM hf (h_step_20556 h hh))) h_step_9441

end aux_sym_5167.AuxNs6291
