import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisNs634
open IntermediateField Polynomial

theorem artin_galois_mem_lem_1252 {L : Type} [Field L] (W : ValuationSubring L) (y : W) (h : IsUnit y) :
    (y : L)⁻¹ ∈ W := by
  obtain ⟨z, hz⟩ := h.exists_right_inv
  have : (y : L) * z = 1 := by simpa using congrArg Subtype.val hz
  rw [inv_eq_of_mul_eq_one_right this]; exact z.2

theorem artin_galois_prop_lem_216 {L : Type} [Field L] (W : ValuationSubring L) (y : W)
    (h0 : (y : L) ≠ 0) (h : (y : L)⁻¹ ∈ W) : IsUnit y :=
  IsUnit.of_mul_eq_one (a := y) ⟨_, h⟩ (Subtype.ext (by simp [mul_inv_cancel₀ h0]))

theorem artin_galois_prop_of_surj_lem {k E : Type} [Field k] [IsAlgClosed k] [Field E]
    (A : ValuationSubring k) (τ : A →+* E) (hτ : Function.Surjective τ) : IsAlgClosed E := by
  refine IsAlgClosed.of_exists_root _ fun p h_step_hyp_18768 hirr => ?_
  obtain ⟨q, hq, IsPolyCoeffNatDegLePred6, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => hτ _) h_step_hyp_18768
  have hp1 : p.natDegree ≠ 0 := fun h =>
    hirr.not_isUnit (by rw [h_step_hyp_18768.natDegree_eq_zero.1 h]; exact isUnit_one)
  have hd : (q.map A.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective Subtype.val_injective]
    exact Polynomial.degree_ne_of_natDegree_ne (IsPolyCoeffNatDegLePred6 ▸ hp1)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  have hx0 : Polynomial.eval₂ A.subtype x q = 0 := by
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hx; exact hx
  have hint : IsIntegral A x := ⟨q, hqm, hx0⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨τ y, ?_⟩
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_hom]
  have : Polynomial.eval y q = 0 := by
    apply Subtype.val_injective
    have := Polynomial.eval₂_hom A.subtype y (p := q)
    simp only [ValuationSubring.coe_subtype] at this
    rw [← this]; simpa using hx0
  rw [this, map_zero]

theorem coeff_val_exists_lem {F k : Type} [Field F] [Field k] [Algebra F k] (B : ValuationSubring k)
    (a : k) (ha : IsAlgebraic F a) : ∃ p : F[X], (∀ i, algebraMap F k (p.coeff i) ∈ B) ∧
      (∃ i, B.valuation (algebraMap F k (p.coeff i)) = 1) ∧ aeval a p = 0 := by
  obtain ⟨p, hp0, hpa⟩ := ha
  obtain ⟨i, hi, hmax⟩ := p.support.exists_max_image
    (fun j => B.valuation (algebraMap F k (p.coeff j))) (Polynomial.nonempty_support_iff.2 hp0)
  have hc : p.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  have core_arithmetic_eq_lem_15176 : B.valuation (algebraMap F k (p.coeff i)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc
  refine ⟨Polynomial.C (p.coeff i)⁻¹ * p, fun j => ?_, ⟨i, ?_⟩, ?_⟩
  · rw [Polynomial.coeff_C_mul, ← B.valuation_le_one_iff, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hj : j ∈ p.support
    · exact (inv_mul_le_one₀ (zero_lt_iff.2 core_arithmetic_eq_lem_15176)).2 (hmax j hj)
    · rw [Polynomial.notMem_support_iff.1 hj]; simp
  · rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hc]; simp
  · simp [hpa]

theorem val_le_lem_100 {K L : Type} [Field K] [Field L] [Algebra K L] (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, (∀ f ∈ V, algebraMap K L f ∈ W) ∧
      ∀ f ∈ V, (algebraMap K L f)⁻¹ ∈ W → f⁻¹ ∈ V := by
  obtain ⟨W, hle, hloc⟩ := LocalSubring.exists_le_valuationSubring
    (LocalSubring.map (algebraMap K L) V.toLocalSubring)
  refine ⟨W, fun f hf => hle ⟨f, hf, rfl⟩, fun f hf hinv => ?_⟩
  by_cases h0 : f = 0
  · simp [h0]
  let y : (LocalSubring.map (algebraMap K L) V.toLocalSubring).toSubring :=
    ⟨algebraMap K L f, ⟨f, hf, rfl⟩⟩
  have hu : IsUnit (Subring.inclusion hle y) :=
    IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (by simp [y, h0]))
  have hy : IsUnit y := isUnit_of_map_unit _ _ hu
  obtain ⟨z, hz⟩ := hy.exists_right_inv
  obtain ⟨g, hg, h_ne_zero_hyp_186⟩ := z.2
  have hfg : algebraMap K L (f * g) = 1 := by
    rw [map_mul, h_ne_zero_hyp_186]; simpa [y] using congrArg Subtype.val hz
  have : f * g = 1 := (algebraMap K L).injective (by rw [hfg, map_one])
  rw [inv_eq_of_mul_eq_one_right this]; exact hg

end ArtinGaloisNs634

theorem artin_galois_eq_lem_8600 : IsCoreArithmeticEqPred454 := by
  intro hE hFG hEF h_lt_hyp_2162 hDL _
  intro F K k L _ _ _ _ _ _ _ _ _ _ _ _ _ g w hadj hgen h_step_hyp_26672
  obtain ⟨V, κ, h_eq_hyp_7516, _, _, _, IsCoreArithmeticExistsPred468, φ, hV, h_lt_hyp_894, hcon, h_step_hyp_30938, hφ, IsPolyCoeffNatDegLePred6⟩ := h_step_hyp_26672
  have hfin : Finite κ := by
    let D : MilnorWood.Field.MatrixLinearNs112 F K g :=
      { w := w, O := (V.comap (algebraMap F K)).toSubring, V := V, κ := κ, L := h_eq_hyp_7516, ρ := IsCoreArithmeticExistsPred468,
        φ := φ, mem := fun a => ⟨hV a, hV a⟩, combinatorics_graph_eq_lem_462 := h_lt_hyp_894, constants := hcon,
        genus := ⟨hgen, h_step_hyp_30938⟩, regular := ⟨hφ, IsPolyCoeffNatDegLePred6⟩ }
    exact (hE.regular F K g D).1
  have : PerfectField κ := PerfectField.ofFinite
  have h_step_hyp_43632 : IsFunctionField F K := (((hFG F K).1 g).1 hgen).1
  have h_step_hyp_19690 : IsFunctionField κ h_eq_hyp_7516 := (((hFG κ h_eq_hyp_7516).1 g).1 h_step_hyp_30938).1
  have h_step_hyp_12420 : φ.1 ∉ (algebraMap F K).range := by
    rintro ⟨a, ha⟩
    apply hφ
    have : IsCoreArithmeticExistsPred468 φ ∈ ((algebraMap κ h_eq_hyp_7516).range : Set h_eq_hyp_7516) := by
      rw [← hcon]; exact ⟨φ, ⟨a, ha⟩, rfl⟩
    exact this
  have h_eq_hyp_3410 := hgen.2 φ.1 h_step_hyp_12420
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed F
  have : Algebra.IsAlgebraic F k := IsAlgClosure.isAlgebraic
  obtain ⟨h_eq_hyp_6246, h_step_hyp_62416⟩ := (hEF F K k L h_step_hyp_43632 inferInstance hadj).2.2 φ.1 h_eq_hyp_3410.1
  obtain ⟨W, hWV, h_le_hyp_8298⟩ := ArtinGaloisNs634.val_le_lem_100 (L := L) V
  let ι : V →+* W := (algebraMap K L).restrict V W hWV
  have h_step_hyp_22588 : ∀ y : W, IsLocalRing.residue W y = 0 ↔ ¬ IsUnit y := fun y => by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have h_le_hyp_2188 : ∀ a, algebraMap F L a ∈ W ↔ w a ≤ 1 := by
    intro a
    rw [IsScalarTower.algebraMap_apply F K L]
    refine ⟨fun h => ?_, fun h => hWV _ ((hV a).2 h)⟩
    by_contra hw
    have h_supp_subset_hyp_32 : algebraMap F K a ∉ V := fun h' => hw ((hV a).1 h')
    have hinv : (algebraMap F K a)⁻¹ ∈ V := (V.mem_or_inv_mem _).resolve_left h_supp_subset_hyp_32
    exact h_supp_subset_hyp_32 (by simpa using h_le_hyp_8298 _ hinv (by simpa using h))
  have det_exists_lem_30 : RingHom.ker IsCoreArithmeticExistsPred468 ≤ RingHom.ker ((IsLocalRing.residue W).comp ι) := by
    intro v core_arithmetic_eq_lem_15176
    rw [RingHom.mem_ker] at core_arithmetic_eq_lem_15176 ⊢
    rw [RingHom.comp_apply, h_step_hyp_22588]
    intro hu
    have h0 : (v : K) ≠ 0 := by
      intro h0
      have : ι v = 0 := Subtype.ext (by simp [ι, h0])
      exact not_isUnit_zero (this ▸ hu)
    have hvu : IsUnit v := ArtinGaloisNs634.artin_galois_prop_lem_216 V v h0
      (h_le_hyp_8298 v v.2 (ArtinGaloisNs634.artin_galois_mem_lem_1252 W (ι v) hu))
    exact (hvu.map IsCoreArithmeticExistsPred468).ne_zero core_arithmetic_eq_lem_15176
  let ψ : h_eq_hyp_7516 →+* IsLocalRing.ResidueField W := IsCoreArithmeticExistsPred468.liftOfSurjective h_lt_hyp_894 ⟨_, det_exists_lem_30⟩
  have hψ : ∀ v, ψ (IsCoreArithmeticExistsPred468 v) = IsLocalRing.residue W (ι v) := fun v =>
    RingHom.liftOfSurjective_comp_apply IsCoreArithmeticExistsPred468 h_lt_hyp_894 ⟨_, det_exists_lem_30⟩ v
  letI : Algebra h_eq_hyp_7516 (IsLocalRing.ResidueField W) := ψ.toAlgebra
  letI : Algebra κ (IsLocalRing.ResidueField W) := (ψ.comp (algebraMap κ h_eq_hyp_7516)).toAlgebra
  have : IsScalarTower κ h_eq_hyp_7516 (IsLocalRing.ResidueField W) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let SchemesCurvesNs410 := W.comap (algebraMap k L)
  let r : SchemesCurvesNs410 →+* W := (algebraMap k L).restrict SchemesCurvesNs410 W fun _ h => h
  let θ : SchemesCurvesNs410 →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp r
  have h_step_hyp_43118 : ∀ c : κ, algebraMap κ (IsLocalRing.ResidueField W) c ∈ θ.range := by
    intro c
    have hc : algebraMap κ h_eq_hyp_7516 c ∈ IsCoreArithmeticExistsPred468 '' {f | f.1 ∈ (algebraMap F K).range} := by
      rw [hcon]; exact ⟨c, rfl⟩
    obtain ⟨v, ⟨a, ha⟩, core_arithmetic_eq_lem_15176⟩ := hc
    have hka : algebraMap k L (algebraMap F k a) = algebraMap K L v := by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F K L, ha]
    refine ⟨⟨algebraMap F k a, ?_⟩, ?_⟩
    · show algebraMap k L (algebraMap F k a) ∈ W
      rw [hka]; exact hWV _ v.2
    · show IsLocalRing.residue W _ = ψ (algebraMap κ h_eq_hyp_7516 c)
      rw [← core_arithmetic_eq_lem_15176, hψ]; congr 1; exact Subtype.ext hka
  have h_mem_hyp_4032 : ∀ x ∈ θ.range, x⁻¹ ∈ θ.range := by
    rintro _ ⟨a, rfl⟩
    by_cases h : θ a = 0
    · rw [h, inv_zero]; exact zero_mem _
    have hu : IsUnit (r a) := by
      by_contra hn; exact h ((h_step_hyp_22588 _).2 hn)
    have hinv := ArtinGaloisNs634.artin_galois_mem_lem_1252 W _ hu
    have ha0 : (a : k) ≠ 0 := fun h0 => h (by rw [show a = 0 from Subtype.ext h0, map_zero])
    refine ⟨⟨(a : k)⁻¹, ?_⟩, ?_⟩
    · show algebraMap k L (a : k)⁻¹ ∈ W
      rw [map_inv₀]; exact hinv
    · apply eq_inv_of_mul_eq_one_left
      rw [← map_mul]
      convert map_one θ
      exact Subtype.ext (inv_mul_cancel₀ ha0)
  let h_step_hyp_48558 : Subalgebra κ (IsLocalRing.ResidueField W) :=
    { θ.range.toSubsemiring with algebraMap_mem' := h_step_hyp_43118 }
  let h_step_hyp_11540 : IntermediateField κ (IsLocalRing.ResidueField W) := h_step_hyp_48558.toIntermediateField h_mem_hyp_4032
  let τ : SchemesCurvesNs410 →+* h_step_hyp_11540 := θ.codRestrict h_step_hyp_11540 fun a => ⟨a, rfl⟩
  have hτ : Function.Surjective τ := by
    rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩
  have : IsAlgClosed h_step_hyp_11540 := ArtinGaloisNs634.artin_galois_prop_of_surj_lem SchemesCurvesNs410 τ hτ
  let O := V.comap (algebraMap F K)
  let discrDef_12 : O →+* V := (algebraMap F K).restrict O V fun _ h => h
  have h_le_hyp_11494 : ∀ o : O, IsCoreArithmeticExistsPred468 (discrDef_12 o) ∈ (algebraMap κ h_eq_hyp_7516).range := fun o => by
    have : IsCoreArithmeticExistsPred468 (discrDef_12 o) ∈ ((algebraMap κ h_eq_hyp_7516).range : Set h_eq_hyp_7516) := by
      rw [← hcon]; exact ⟨discrDef_12 o, ⟨o, rfl⟩, rfl⟩
    exact this
  let h_step_hyp_62068 : κ ≃+* (algebraMap κ h_eq_hyp_7516).range := RingEquiv.ofBijective (algebraMap κ h_eq_hyp_7516).rangeRestrict
    ⟨fun x y h => (algebraMap κ h_eq_hyp_7516).injective (congrArg Subtype.val h),
      (algebraMap κ h_eq_hyp_7516).rangeRestrict_surjective⟩
  let σ : O →+* κ := h_step_hyp_62068.symm.toRingHom.comp ((IsCoreArithmeticExistsPred468.comp discrDef_12).codRestrict _ h_le_hyp_11494)
  have hσ : ∀ o, algebraMap κ h_eq_hyp_7516 (σ o) = IsCoreArithmeticExistsPred468 (discrDef_12 o) := fun o =>
    congrArg Subtype.val (h_step_hyp_62068.apply_symm_apply ⟨IsCoreArithmeticExistsPred468 (discrDef_12 o), h_le_hyp_11494 o⟩)
  have hγ : ∀ x ∈ O, algebraMap F L x ∈ W := fun x hx => by
    rw [IsScalarTower.algebraMap_apply F K L]; exact hWV _ hx
  let γ : O →+* W := (algebraMap F L).restrict O W hγ
  have h_eq_hyp_8612 : (algebraMap κ (IsLocalRing.ResidueField W)).comp σ =
      (IsLocalRing.residue W).comp γ := by
    ext o
    show ψ (algebraMap κ h_eq_hyp_7516 (σ o)) = _
    rw [hσ, hψ]
    exact congrArg (IsLocalRing.residue W)
      (Subtype.ext (IsScalarTower.algebraMap_apply F K L _).symm)
  have halg : ∀ a : SchemesCurvesNs410, IsAlgebraic κ (θ a) := by
    intro a
    have ha : IsAlgebraic F (algebraMap k L a) :=
      (Algebra.IsAlgebraic.isAlgebraic (a : k)).algHom (IsScalarTower.toAlgHom F k L)
    obtain ⟨p, hpW, ⟨i, hi⟩, hp⟩ := ArtinGaloisNs634.coeff_val_exists_lem W _ ha
    have h_step_hyp_11210 : ∀ j, p.coeff j ∈ O := fun j => (hV _).2 ((h_le_hyp_2188 _).1 (hpW j))
    obtain ⟨P, hP⟩ := (Polynomial.mem_lifts (f := O.subtype) p).1
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun j => ⟨⟨p.coeff j, h_step_hyp_11210 j⟩, rfl⟩)
    have hPc : ∀ j, ((P.coeff j : O) : F) = p.coeff j := fun j => by
      rw [← hP, Polynomial.coeff_map]; rfl
    have zmodDef_48 : W.subtype (Polynomial.eval₂ γ (r a) P) = 0 := by
      rw [Polynomial.hom_eval₂]
      have hsub : W.subtype.comp γ = (algebraMap F L).comp O.subtype := rfl
      rw [hsub, ← Polynomial.eval₂_map, hP]
      show Polynomial.eval₂ (algebraMap F L) (algebraMap k L a) p = 0
      rw [← Polynomial.aeval_def]; exact hp
    refine ⟨P.map σ, fun h0 => ?_, ?_⟩
    · have hc : σ (P.coeff i) = 0 := by rw [← Polynomial.coeff_map, h0, Polynomial.coeff_zero]
      have hu : IsUnit (γ (P.coeff i)) := by
        rw [ValuationSubring.valuation_eq_one_iff]
        show W.valuation (algebraMap F L (P.coeff i : F)) = 1
        rw [hPc]; exact hi
      have := congrArg (algebraMap κ (IsLocalRing.ResidueField W)) hc
      rw [map_zero, ← RingHom.comp_apply, h_eq_hyp_8612, RingHom.comp_apply, h_step_hyp_22588] at this
      exact this hu
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map, h_eq_hyp_8612]
      show Polynomial.eval₂ ((IsLocalRing.residue W).comp γ) (IsLocalRing.residue W (r a)) P = 0
      rw [← Polynomial.hom_eval₂]
      have h0 : Polynomial.eval₂ γ (r a) P = 0 := by
        apply Subtype.val_injective
        show W.subtype _ = 0
        exact zmodDef_48
      rw [h0, map_zero]
  have h_step_hyp_38456 : Algebra.IsAlgebraic κ h_step_hyp_11540 := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, rfl⟩ := hτ x
    rw [IntermediateField.isAlgebraic_iff]
    exact halg a
  let K' : IntermediateField h_step_hyp_11540 (IsLocalRing.ResidueField W) :=
    IntermediateField.adjoin h_step_hyp_11540 (Set.range ψ)
  have h_mem_hyp_2488 : ∀ z, ψ z ∈ K' := fun z => IntermediateField.subset_adjoin _ _ ⟨z, rfl⟩
  letI : Algebra h_eq_hyp_7516 K' := (ψ.codRestrict K' h_mem_hyp_2488).toAlgebra
  have : IsScalarTower κ h_eq_hyp_7516 K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower κ h_step_hyp_11540 K' := inferInstance
  have h_step_hyp_18420 : IntermediateField.adjoin h_step_hyp_11540 (Set.range (algebraMap h_eq_hyp_7516 K')) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have h_le_hyp_9902 : Transcendental κ (IsCoreArithmeticExistsPred468 φ) := (h_step_hyp_30938.2 (IsCoreArithmeticExistsPred468 φ) hφ).1
  obtain ⟨h_step_hyp_27256, h_step_hyp_60516⟩ := (hEF κ h_eq_hyp_7516 h_step_hyp_11540 K' h_step_hyp_19690 h_step_hyp_38456 h_step_hyp_18420).2.2 (IsCoreArithmeticExistsPred468 φ) h_le_hyp_9902
  have h_step_hyp_29170 : Transcendental h_step_hyp_11540 (ψ (IsCoreArithmeticExistsPred468 φ)) :=
    (transcendental_algebraMap_iff (R := h_step_hyp_11540) (S := K') (A := IsLocalRing.ResidueField W)
      Subtype.val_injective).2 h_step_hyp_27256
  have hxy : IsLocalRing.residue W (ι φ) = ψ (IsCoreArithmeticExistsPred468 φ) := (hψ φ).symm
  have hsub : IsLocalRing.residue W '' {f : W | f.1 ∈ (algebraMap k L).range} ⊆
      (algebraMap h_step_hyp_11540 (IsLocalRing.ResidueField W)).range := by
    rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
    refine ⟨τ ⟨a, show algebraMap k L a ∈ W from ha ▸ f.2⟩, ?_⟩
    show θ _ = _
    exact congrArg (IsLocalRing.residue W) (Subtype.ext ha)
  have h_finite_hyp_52 : FiniteDimensional (IntermediateField.adjoin k {(ι φ).1}) L := by
    have : 0 < Module.finrank (IntermediateField.adjoin k {(ι φ).1}) L := by
      have := h_eq_hyp_3410.2.1
      show 0 < Module.finrank (IntermediateField.adjoin k {algebraMap K L φ.1}) L
      rw [h_step_hyp_62416]; exact Module.finrank_pos
    exact Module.finite_of_finrank_pos this
  obtain ⟨h_step_hyp_2754, h_step_hyp_52748⟩ := (hDL k L h_step_hyp_11540 (IsLocalRing.ResidueField W) W (IsLocalRing.residue W)
    (ι φ) IsLocalRing.residue_surjective hsub (hxy ▸ h_step_hyp_29170)).2 h_finite_hyp_52
  rw [hxy] at h_step_hyp_2754 h_step_hyp_52748
  let y' : K' := algebraMap h_eq_hyp_7516 K' (IsCoreArithmeticExistsPred468 φ)
  have h_step_hyp_7354 : IntermediateField.adjoin h_step_hyp_11540 {ψ (IsCoreArithmeticExistsPred468 φ)} ≤ K' :=
    IntermediateField.adjoin_simple_le_iff.2 (h_mem_hyp_2488 _)
  have hrel : (IntermediateField.adjoin h_step_hyp_11540 {ψ (IsCoreArithmeticExistsPred468 φ)}).relfinrank K' =
      Module.finrank (IntermediateField.adjoin h_step_hyp_11540 {y'}) K' := by
    have h1 := IntermediateField.relfinrank_map_map (IntermediateField.adjoin h_step_hyp_11540 {y'}) ⊤ K'.val
    rw [← IntermediateField.relfinrank_top_right, ← h1]
    congr 1
    · exact (IntermediateField.lift_adjoin_simple h_step_hyp_11540 K' y').symm
    · exact (IntermediateField.lift_top h_step_hyp_11540 K').symm
  have hmul := IntermediateField.relfinrank_mul_finrank_top h_step_hyp_7354
  rw [hrel, h_step_hyp_60516, IsPolyCoeffNatDegLePred6] at hmul
  have hN : 0 < Module.finrank (IntermediateField.adjoin F {φ.1}) K := by
    have := h_eq_hyp_3410.2.1; exact Module.finrank_pos
  have hpos : 0 < Module.finrank (IntermediateField.adjoin h_step_hyp_11540 {ψ (IsCoreArithmeticExistsPred468 φ)})
      (IsLocalRing.ResidueField W) := Module.finrank_pos
  have h_sum_hyp_116 : Module.finrank (IntermediateField.adjoin h_step_hyp_11540 {ψ (IsCoreArithmeticExistsPred468 φ)})
      (IsLocalRing.ResidueField W) ≤ Module.finrank (IntermediateField.adjoin F {φ.1}) K :=
    h_step_hyp_52748.trans_eq h_step_hyp_62416
  have hm : Module.finrank K' (IsLocalRing.ResidueField W) = 1 := by
    rcases Nat.lt_trichotomy (Module.finrank K' (IsLocalRing.ResidueField W)) 1 with h | h | h
    · have h0 : Module.finrank K' (IsLocalRing.ResidueField W) = 0 := by omega
      rw [h0, mul_zero] at hmul; omega
    · exact h
    · nlinarith
  have h_step_hyp_43214 : K' = ⊤ := top_le_iff.1 (IntermediateField.relfinrank_eq_one_iff.1
    (by rw [IntermediateField.relfinrank_top_right]; exact hm))
  rw [hm, mul_one] at hmul
  have h_step_hyp_62720 : IsFinrankEventuallyPred h_step_hyp_11540 (IsLocalRing.ResidueField W) g :=
    h_lt_hyp_2162 κ h_eq_hyp_7516 h_step_hyp_11540 (IsLocalRing.ResidueField W) h_step_hyp_19690 h_step_hyp_38456 h_step_hyp_43214 g h_step_hyp_30938
  have h_abs_le_hyp_34 : IntermediateField.adjoin h_step_hyp_11540
      (IsLocalRing.residue W '' {f : W | f.1 ∈ (algebraMap K L).range}) = ⊤ := by
    rw [eq_top_iff, ← h_step_hyp_43214]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨v, rfl⟩ := h_lt_hyp_894 z
    exact IntermediateField.subset_adjoin _ _ ⟨ι v, ⟨v.1, rfl⟩, (hψ v).symm⟩
  refine ⟨h_step_hyp_11540, IsLocalRing.ResidueField W, inferInstance, inferInstance, inferInstance,
    inferInstance, W, IsLocalRing.residue W, τ, ι φ, IsLocalRing.residue_surjective, hτ,
    fun a => rfl, h_le_hyp_2188, h_step_hyp_62720, ⟨φ.1, rfl⟩, hxy ▸ h_step_hyp_29170, ?_, h_abs_le_hyp_34⟩
  rw [hxy, ← hmul]
  exact h_step_hyp_62416.symm

end Arithmetic2.SmoothCurve
