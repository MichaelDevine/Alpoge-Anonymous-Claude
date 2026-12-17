import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs1560
open IntermediateField Polynomial

theorem aux_mem_lem_2486 {L : Type} [Field L] (W : ValuationSubring L) (y : W) (h : IsUnit y) :
    (y : L)⁻¹ ∈ W := by
  obtain ⟨z, hz⟩ := h.exists_right_inv
  have : (y : L) * z = 1 := by simpa using congrArg Subtype.val hz
  rw [inv_eq_of_mul_eq_one_right this]; exact z.2

theorem aux_lem_2440 {L : Type} [Field L] (W : ValuationSubring L) (y : W)
    (h0 : (y : L) ≠ 0) (h : (y : L)⁻¹ ∈ W) : IsUnit y :=
  IsUnit.of_mul_eq_one (a := y) ⟨_, h⟩ (Subtype.ext (by simp [mul_inv_cancel₀ h0]))

theorem of_ring_hom_lem_18 {k E : Type} [Field k] [IsAlgClosed k] [Field E]
    (A : ValuationSubring k) (τ : A →+* E) (hτ : Function.Surjective τ) : IsAlgClosed E := by
  refine IsAlgClosed.of_exists_root _ fun p h_step_16576 hirr => ?_
  obtain ⟨q, hq, aux_sym_8921, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => hτ _) h_step_16576
  have hp1 : p.natDegree ≠ 0 := fun h =>
    hirr.not_isUnit (by rw [h_step_16576.natDegree_eq_zero.1 h]; exact isUnit_one)
  have hd : (q.map A.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective Subtype.val_injective]
    exact Polynomial.degree_ne_of_natDegree_ne (aux_sym_8921 ▸ hp1)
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

theorem poly_alg_hom_eq_zero_lem_5 {F k : Type} [Field F] [Field k] [Algebra F k] (B : ValuationSubring k)
    (a : k) (ha : IsAlgebraic F a) : ∃ p : F[X], (∀ i, algebraMap F k (p.coeff i) ∈ B) ∧
      (∃ i, B.valuation (algebraMap F k (p.coeff i)) = 1) ∧ aeval a p = 0 := by
  obtain ⟨p, hp0, hpa⟩ := ha
  obtain ⟨i, hi, hmax⟩ := p.support.exists_max_image
    (fun j => B.valuation (algebraMap F k (p.coeff j))) (Polynomial.nonempty_support_iff.2 hp0)
  have hc : p.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  have aux_sym_6589 : B.valuation (algebraMap F k (p.coeff i)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc
  refine ⟨Polynomial.C (p.coeff i)⁻¹ * p, fun j => ?_, ⟨i, ?_⟩, ?_⟩
  · rw [Polynomial.coeff_C_mul, ← B.valuation_le_one_iff, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hj : j ∈ p.support
    · exact (inv_mul_le_one₀ (zero_lt_iff.2 aux_sym_6589)).2 (hmax j hj)
    · rw [Polynomial.notMem_support_iff.1 hj]; simp
  · rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hc]; simp
  · simp [hpa]

theorem aux_lem_12667 {K L : Type} [Field K] [Field L] [Algebra K L] (V : ValuationSubring K) :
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
  obtain ⟨g, hg, h_step_5611⟩ := z.2
  have hfg : algebraMap K L (f * g) = 1 := by
    rw [map_mul, h_step_5611]; simpa [y] using congrArg Subtype.val hz
  have : f * g = 1 := (algebraMap K L).injective (by rw [hfg, map_one])
  rw [inv_eq_of_mul_eq_one_right this]; exact hg

end AuxNs1560

theorem aux_lem_27082 : auxDef_2164 := by
  intro hE hFG hEF h_step_52749 hDL _
  intro F K k L _ _ _ _ _ _ _ _ _ _ _ _ _ g w hadj hgen h_step_23599
  obtain ⟨V, κ, h_step_43083, _, _, _, aux_sym_9724, φ, hV, h_step_22640, hcon, h_step_27306, hφ, aux_sym_8921⟩ := h_step_23599
  have hfin : Finite κ := by
    let D : aux_sym_7962.Field.AuxNs353 F K g :=
      { w := w, O := (V.comap (algebraMap F K)).toSubring, V := V, κ := κ, L := h_step_43083, ρ := aux_sym_9724,
        φ := φ, mem := fun a => ⟨hV a, hV a⟩, aux_sym_1139 := h_step_22640, constants := hcon,
        aux_sym_2928 := ⟨hgen, h_step_27306⟩, regular := ⟨hφ, aux_sym_8921⟩ }
    exact (hE.regular F K g D).1
  have : PerfectField κ := PerfectField.ofFinite
  have h_step_38530 : auxDef_3164 F K := (((hFG F K).1 g).1 hgen).1
  have h_step_17439 : auxDef_3164 κ h_step_43083 := (((hFG κ h_step_43083).1 g).1 h_step_27306).1
  have h_step_10959 : φ.1 ∉ (algebraMap F K).range := by
    rintro ⟨a, ha⟩
    apply hφ
    have : aux_sym_9724 φ ∈ ((algebraMap κ h_step_43083).range : Set h_step_43083) := by
      rw [← hcon]; exact ⟨φ, ⟨a, ha⟩, rfl⟩
    exact this
  have h_step_19384 := hgen.2 φ.1 h_step_10959
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed F
  have : Algebra.IsAlgebraic F k := IsAlgClosure.isAlgebraic
  obtain ⟨h_step_35945, h_step_55261⟩ := (hEF F K k L h_step_38530 inferInstance hadj).2.2 φ.1 h_step_19384.1
  obtain ⟨W, hWV, h_step_29740⟩ := AuxNs1560.aux_lem_12667 (L := L) V
  let ι : V →+* W := (algebraMap K L).restrict V W hWV
  have h_step_19977 : ∀ y : W, IsLocalRing.residue W y = 0 ↔ ¬ IsUnit y := fun y => by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have h_step_8023 : ∀ a, algebraMap F L a ∈ W ↔ w a ≤ 1 := by
    intro a
    rw [IsScalarTower.algebraMap_apply F K L]
    refine ⟨fun h => ?_, fun h => hWV _ ((hV a).2 h)⟩
    by_contra hw
    have h_step_49045 : algebraMap F K a ∉ V := fun h' => hw ((hV a).1 h')
    have hinv : (algebraMap F K a)⁻¹ ∈ V := (V.mem_or_inv_mem _).resolve_left h_step_49045
    exact h_step_49045 (by simpa using h_step_29740 _ hinv (by simpa using h))
  have aux_sym_5181 : RingHom.ker aux_sym_9724 ≤ RingHom.ker ((IsLocalRing.residue W).comp ι) := by
    intro v aux_sym_6589
    rw [RingHom.mem_ker] at aux_sym_6589 ⊢
    rw [RingHom.comp_apply, h_step_19977]
    intro hu
    have h0 : (v : K) ≠ 0 := by
      intro h0
      have : ι v = 0 := Subtype.ext (by simp [ι, h0])
      exact not_isUnit_zero (this ▸ hu)
    have hvu : IsUnit v := AuxNs1560.aux_lem_2440 V v h0
      (h_step_29740 v v.2 (AuxNs1560.aux_mem_lem_2486 W (ι v) hu))
    exact (hvu.map aux_sym_9724).ne_zero aux_sym_6589
  let ψ : h_step_43083 →+* IsLocalRing.ResidueField W := aux_sym_9724.liftOfSurjective h_step_22640 ⟨_, aux_sym_5181⟩
  have hψ : ∀ v, ψ (aux_sym_9724 v) = IsLocalRing.residue W (ι v) := fun v =>
    RingHom.liftOfSurjective_comp_apply aux_sym_9724 h_step_22640 ⟨_, aux_sym_5181⟩ v
  letI : Algebra h_step_43083 (IsLocalRing.ResidueField W) := ψ.toAlgebra
  letI : Algebra κ (IsLocalRing.ResidueField W) := (ψ.comp (algebraMap κ h_step_43083)).toAlgebra
  have : IsScalarTower κ h_step_43083 (IsLocalRing.ResidueField W) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let aux_sym_4396 := W.comap (algebraMap k L)
  let r : aux_sym_4396 →+* W := (algebraMap k L).restrict aux_sym_4396 W fun _ h => h
  let θ : aux_sym_4396 →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp r
  have h_step_38075 : ∀ c : κ, algebraMap κ (IsLocalRing.ResidueField W) c ∈ θ.range := by
    intro c
    have hc : algebraMap κ h_step_43083 c ∈ aux_sym_9724 '' {f | f.1 ∈ (algebraMap F K).range} := by
      rw [hcon]; exact ⟨c, rfl⟩
    obtain ⟨v, ⟨a, ha⟩, aux_sym_6589⟩ := hc
    have hka : algebraMap k L (algebraMap F k a) = algebraMap K L v := by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F K L, ha]
    refine ⟨⟨algebraMap F k a, ?_⟩, ?_⟩
    · show algebraMap k L (algebraMap F k a) ∈ W
      rw [hka]; exact hWV _ v.2
    · show IsLocalRing.residue W _ = ψ (algebraMap κ h_step_43083 c)
      rw [← aux_sym_6589, hψ]; congr 1; exact Subtype.ext hka
  have h_step_51881 : ∀ x ∈ θ.range, x⁻¹ ∈ θ.range := by
    rintro _ ⟨a, rfl⟩
    by_cases h : θ a = 0
    · rw [h, inv_zero]; exact zero_mem _
    have hu : IsUnit (r a) := by
      by_contra hn; exact h ((h_step_19977 _).2 hn)
    have hinv := AuxNs1560.aux_mem_lem_2486 W _ hu
    have ha0 : (a : k) ≠ 0 := fun h0 => h (by rw [show a = 0 from Subtype.ext h0, map_zero])
    refine ⟨⟨(a : k)⁻¹, ?_⟩, ?_⟩
    · show algebraMap k L (a : k)⁻¹ ∈ W
      rw [map_inv₀]; exact hinv
    · apply eq_inv_of_mul_eq_one_left
      rw [← map_mul]
      convert map_one θ
      exact Subtype.ext (inv_mul_cancel₀ ha0)
  let h_step_42974 : Subalgebra κ (IsLocalRing.ResidueField W) :=
    { θ.range.toSubsemiring with algebraMap_mem' := h_step_38075 }
  let h_step_10137 : IntermediateField κ (IsLocalRing.ResidueField W) := h_step_42974.toIntermediateField h_step_51881
  let τ : aux_sym_4396 →+* h_step_10137 := θ.codRestrict h_step_10137 fun a => ⟨a, rfl⟩
  have hτ : Function.Surjective τ := by
    rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩
  have : IsAlgClosed h_step_10137 := AuxNs1560.of_ring_hom_lem_18 aux_sym_4396 τ hτ
  let O := V.comap (algebraMap F K)
  let aux_sym_8934 : O →+* V := (algebraMap F K).restrict O V fun _ h => h
  have h_step_41279 : ∀ o : O, aux_sym_9724 (aux_sym_8934 o) ∈ (algebraMap κ h_step_43083).range := fun o => by
    have : aux_sym_9724 (aux_sym_8934 o) ∈ ((algebraMap κ h_step_43083).range : Set h_step_43083) := by
      rw [← hcon]; exact ⟨aux_sym_8934 o, ⟨o, rfl⟩, rfl⟩
    exact this
  let h_step_54949 : κ ≃+* (algebraMap κ h_step_43083).range := RingEquiv.ofBijective (algebraMap κ h_step_43083).rangeRestrict
    ⟨fun x y h => (algebraMap κ h_step_43083).injective (congrArg Subtype.val h),
      (algebraMap κ h_step_43083).rangeRestrict_surjective⟩
  let σ : O →+* κ := h_step_54949.symm.toRingHom.comp ((aux_sym_9724.comp aux_sym_8934).codRestrict _ h_step_41279)
  have hσ : ∀ o, algebraMap κ h_step_43083 (σ o) = aux_sym_9724 (aux_sym_8934 o) := fun o =>
    congrArg Subtype.val (h_step_54949.apply_symm_apply ⟨aux_sym_9724 (aux_sym_8934 o), h_step_41279 o⟩)
  have hγ : ∀ x ∈ O, algebraMap F L x ∈ W := fun x hx => by
    rw [IsScalarTower.algebraMap_apply F K L]; exact hWV _ hx
  let γ : O →+* W := (algebraMap F L).restrict O W hγ
  have h_step_49223 : (algebraMap κ (IsLocalRing.ResidueField W)).comp σ =
      (IsLocalRing.residue W).comp γ := by
    ext o
    show ψ (algebraMap κ h_step_43083 (σ o)) = _
    rw [hσ, hψ]
    exact congrArg (IsLocalRing.residue W)
      (Subtype.ext (IsScalarTower.algebraMap_apply F K L _).symm)
  have halg : ∀ a : aux_sym_4396, IsAlgebraic κ (θ a) := by
    intro a
    have ha : IsAlgebraic F (algebraMap k L a) :=
      (Algebra.IsAlgebraic.isAlgebraic (a : k)).algHom (IsScalarTower.toAlgHom F k L)
    obtain ⟨p, hpW, ⟨i, hi⟩, hp⟩ := AuxNs1560.poly_alg_hom_eq_zero_lem_5 W _ ha
    have h_step_9840 : ∀ j, p.coeff j ∈ O := fun j => (hV _).2 ((h_step_8023 _).1 (hpW j))
    obtain ⟨P, hP⟩ := (Polynomial.mem_lifts (f := O.subtype) p).1
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun j => ⟨⟨p.coeff j, h_step_9840 j⟩, rfl⟩)
    have hPc : ∀ j, ((P.coeff j : O) : F) = p.coeff j := fun j => by
      rw [← hP, Polynomial.coeff_map]; rfl
    have aux_sym_1515 : W.subtype (Polynomial.eval₂ γ (r a) P) = 0 := by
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
      rw [map_zero, ← RingHom.comp_apply, h_step_49223, RingHom.comp_apply, h_step_19977] at this
      exact this hu
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map, h_step_49223]
      show Polynomial.eval₂ ((IsLocalRing.residue W).comp γ) (IsLocalRing.residue W (r a)) P = 0
      rw [← Polynomial.hom_eval₂]
      have h0 : Polynomial.eval₂ γ (r a) P = 0 := by
        apply Subtype.val_injective
        show W.subtype _ = 0
        exact aux_sym_1515
      rw [h0, map_zero]
  have h_step_33959 : Algebra.IsAlgebraic κ h_step_10137 := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, rfl⟩ := hτ x
    rw [IntermediateField.isAlgebraic_iff]
    exact halg a
  let K' : IntermediateField h_step_10137 (IsLocalRing.ResidueField W) :=
    IntermediateField.adjoin h_step_10137 (Set.range ψ)
  have h_step_32152 : ∀ z, ψ z ∈ K' := fun z => IntermediateField.subset_adjoin _ _ ⟨z, rfl⟩
  letI : Algebra h_step_43083 K' := (ψ.codRestrict K' h_step_32152).toAlgebra
  have : IsScalarTower κ h_step_43083 K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower κ h_step_10137 K' := inferInstance
  have h_step_16274 : IntermediateField.adjoin h_step_10137 (Set.range (algebraMap h_step_43083 K')) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have h_step_35349 : Transcendental κ (aux_sym_9724 φ) := (h_step_27306.2 (aux_sym_9724 φ) hφ).1
  obtain ⟨h_step_24102, h_step_53556⟩ := (hEF κ h_step_43083 h_step_10137 K' h_step_17439 h_step_33959 h_step_16274).2.2 (aux_sym_9724 φ) h_step_35349
  have h_step_25779 : Transcendental h_step_10137 (ψ (aux_sym_9724 φ)) :=
    (transcendental_algebraMap_iff (R := h_step_10137) (S := K') (A := IsLocalRing.ResidueField W)
      Subtype.val_injective).2 h_step_24102
  have hxy : IsLocalRing.residue W (ι φ) = ψ (aux_sym_9724 φ) := (hψ φ).symm
  have hsub : IsLocalRing.residue W '' {f : W | f.1 ∈ (algebraMap k L).range} ⊆
      (algebraMap h_step_10137 (IsLocalRing.ResidueField W)).range := by
    rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
    refine ⟨τ ⟨a, show algebraMap k L a ∈ W from ha ▸ f.2⟩, ?_⟩
    show θ _ = _
    exact congrArg (IsLocalRing.residue W) (Subtype.ext ha)
  have h_step_15308 : FiniteDimensional (IntermediateField.adjoin k {(ι φ).1}) L := by
    have : 0 < Module.finrank (IntermediateField.adjoin k {(ι φ).1}) L := by
      have := h_step_19384.2.1
      show 0 < Module.finrank (IntermediateField.adjoin k {algebraMap K L φ.1}) L
      rw [h_step_55261]; exact Module.finrank_pos
    exact Module.finite_of_finrank_pos this
  obtain ⟨h_step_2366, h_step_46706⟩ := (hDL k L h_step_10137 (IsLocalRing.ResidueField W) W (IsLocalRing.residue W)
    (ι φ) IsLocalRing.residue_surjective hsub (hxy ▸ h_step_25779)).2 h_step_15308
  rw [hxy] at h_step_2366 h_step_46706
  let y' : K' := algebraMap h_step_43083 K' (aux_sym_9724 φ)
  have h_step_6449 : IntermediateField.adjoin h_step_10137 {ψ (aux_sym_9724 φ)} ≤ K' :=
    IntermediateField.adjoin_simple_le_iff.2 (h_step_32152 _)
  have hrel : (IntermediateField.adjoin h_step_10137 {ψ (aux_sym_9724 φ)}).relfinrank K' =
      Module.finrank (IntermediateField.adjoin h_step_10137 {y'}) K' := by
    have h1 := IntermediateField.relfinrank_map_map (IntermediateField.adjoin h_step_10137 {y'}) ⊤ K'.val
    rw [← IntermediateField.relfinrank_top_right, ← h1]
    congr 1
    · exact (IntermediateField.lift_adjoin_simple h_step_10137 K' y').symm
    · exact (IntermediateField.lift_top h_step_10137 K').symm
  have hmul := IntermediateField.relfinrank_mul_finrank_top h_step_6449
  rw [hrel, h_step_53556, aux_sym_8921] at hmul
  have hN : 0 < Module.finrank (IntermediateField.adjoin F {φ.1}) K := by
    have := h_step_19384.2.1; exact Module.finrank_pos
  have hpos : 0 < Module.finrank (IntermediateField.adjoin h_step_10137 {ψ (aux_sym_9724 φ)})
      (IsLocalRing.ResidueField W) := Module.finrank_pos
  have h_step_22545 : Module.finrank (IntermediateField.adjoin h_step_10137 {ψ (aux_sym_9724 φ)})
      (IsLocalRing.ResidueField W) ≤ Module.finrank (IntermediateField.adjoin F {φ.1}) K :=
    h_step_46706.trans_eq h_step_55261
  have hm : Module.finrank K' (IsLocalRing.ResidueField W) = 1 := by
    rcases Nat.lt_trichotomy (Module.finrank K' (IsLocalRing.ResidueField W)) 1 with h | h | h
    · have h0 : Module.finrank K' (IsLocalRing.ResidueField W) = 0 := by omega
      rw [h0, mul_zero] at hmul; omega
    · exact h
    · nlinarith
  have h_step_38165 : K' = ⊤ := top_le_iff.1 (IntermediateField.relfinrank_eq_one_iff.1
    (by rw [IntermediateField.relfinrank_top_right]; exact hm))
  rw [hm, mul_one] at hmul
  have h_step_55519 : auxDef_11259 h_step_10137 (IsLocalRing.ResidueField W) g :=
    h_step_52749 κ h_step_43083 h_step_10137 (IsLocalRing.ResidueField W) h_step_17439 h_step_33959 h_step_38165 g h_step_27306
  have h_step_4806 : IntermediateField.adjoin h_step_10137
      (IsLocalRing.residue W '' {f : W | f.1 ∈ (algebraMap K L).range}) = ⊤ := by
    rw [eq_top_iff, ← h_step_38165]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨v, rfl⟩ := h_step_22640 z
    exact IntermediateField.subset_adjoin _ _ ⟨ι v, ⟨v.1, rfl⟩, (hψ v).symm⟩
  refine ⟨h_step_10137, IsLocalRing.ResidueField W, inferInstance, inferInstance, inferInstance,
    inferInstance, W, IsLocalRing.residue W, τ, ι φ, IsLocalRing.residue_surjective, hτ,
    fun a => rfl, h_step_8023, h_step_55519, ⟨φ.1, rfl⟩, hxy ▸ h_step_25779, ?_, h_step_4806⟩
  rw [hxy, ← hmul]
  exact h_step_55261.symm

end aux_sym_5167.AuxNs2369
