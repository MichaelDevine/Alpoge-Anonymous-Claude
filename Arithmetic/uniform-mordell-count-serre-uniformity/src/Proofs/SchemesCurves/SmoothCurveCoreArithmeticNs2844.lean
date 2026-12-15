import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace SchemesCurvesNs268

open CategoryTheory Limits AlgebraicGeometry

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def CoreArithmeticNs2844 (R : Subalgebra O K) (S : Subalgebra F K) : Prop :=
  R ≤ S.restrictScalars O ∧ ∀ x ∈ S, ∃ c : O, c ≠ 0 ∧ algebraMap O K c * x ∈ R

def IsTensorLiouvilleEqPred10 {R : Subalgebra O K} {S : Subalgebra F K} (h : CoreArithmeticNs2844 R S) : R →+* S :=
  (Subalgebra.inclusion h.1).toRingHom

theorem schemes_curves_prop_lem_18 {R : Subalgebra O K} {S : Subalgebra F K} (h : CoreArithmeticNs2844 R S) :
    @IsLocalization R _ (Algebra.algebraMapSubmonoid R (nonZeroDivisors O)) S _
      (IsTensorLiouvilleEqPred10 h).toAlgebra := by
  let _ : Algebra R S := (IsTensorLiouvilleEqPred10 h).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, c, hc, rfl⟩
    have hc0 : (c : F) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hc (Subtype.ext h0)
    refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap F K (c : F)⁻¹, S.algebraMap_mem _⟩, ?_⟩
    apply Subtype.ext
    change algebraMap O K c * algebraMap F K (c : F)⁻¹ = 1
    rw [IsScalarTower.algebraMap_apply O F K, ← map_mul]
    change algebraMap F K ((c : F) * (c : F)⁻¹) = 1
    rw [mul_inv_cancel₀ hc0, map_one]
  · intro z
    obtain ⟨c, hc, hz⟩ := h.2 z z.2
    refine ⟨⟨⟨_, hz⟩, ⟨algebraMap O R c, c, mem_nonZeroDivisors_of_ne_zero hc, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change (z : K) * algebraMap O K c = algebraMap O K c * z
    ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    have : (x : K) = y := congrArg (fun z : S => (z : K)) hxy
    rw [Subtype.ext this]

theorem tower {R : Subalgebra O K} {S : Subalgebra F K} (h : CoreArithmeticNs2844 R S) :
    @IsScalarTower R S K (IsTensorLiouvilleEqPred10 h).toAlgebra.toSMul _ _ :=
  let _ : Algebra R S := (IsTensorLiouvilleEqPred10 h).toAlgebra
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem schemes_curves_prop_lem_10 {R : Subalgebra O K} {S : Subalgebra F K} (h : CoreArithmeticNs2844 R S) :
    IsPullback (spec (IsTensorLiouvilleEqPred10 h)) (spec (algebraMap F S)) (spec (algebraMap O R))
      (spec O.subtype) := by
  let _ : Algebra R S := (IsTensorLiouvilleEqPred10 h).toAlgebra
  have : IsScalarTower O R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := schemes_curves_prop_lem_18 h
  have : Algebra.IsPushout O R F S :=
    Algebra.isPushout_of_isLocalization (nonZeroDivisors O) F R S
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout O R F S)



theorem abs_eq_lem_1024 (ψ : K) : CoreArithmeticNs2844 (Algebra.adjoin O {ψ}) (Algebra.adjoin F {ψ}) := by
  refine ⟨Algebra.adjoin_le (by
    rw [Set.singleton_subset_iff, Subalgebra.coe_restrictScalars]
    exact Algebra.subset_adjoin (Set.mem_singleton ψ)), ?_⟩
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin hy⟩
  | algebraMap f =>
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors O) f
    refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
    have : algebraMap O K b * algebraMap F K f = algebraMap O K a := by
      rw [IsScalarTower.algebraMap_apply O F K, IsScalarTower.algebraMap_apply O F K a, ← map_mul,
        mul_comm, hab]
    rw [this]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : algebraMap O K (c * d) * (x + y) =
        algebraMap O K d * (algebraMap O K c * x) + algebraMap O K c * (algebraMap O K d * y) := by
      rw [map_mul]; ring
    rw [this]
    exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ d) hcx)
      (mul_mem (Subalgebra.algebraMap_mem _ c) hdy)
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : algebraMap O K (c * d) * (x * y) = (algebraMap O K c * x) * (algebraMap O K d * y) := by
      rw [map_mul]; ring
    rw [this]
    exact mul_mem hcx hdy

theorem abs_mem_lem {R : Type} [CommRing R] [Algebra R K] (ψ x : K) :
    x ∈ convex_measure_eq_lem_122 R ψ ↔ IsIntegral (Algebra.adjoin R {ψ}) x := by
  rw [convex_measure_eq_lem_122, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]

theorem schemes_curves_eq_lem_190 (ψ : K) : CoreArithmeticNs2844 (convex_measure_eq_lem_122 O ψ) (convex_measure_eq_lem_122 F ψ) := by
  have hs := abs_eq_lem_1024 (O := O) ψ
  let _ : Algebra (Algebra.adjoin O {ψ}) (Algebra.adjoin F {ψ}) := (IsTensorLiouvilleEqPred10 hs).toAlgebra
  have := tower hs
  have := schemes_curves_prop_lem_18 hs
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [abs_mem_lem] at hx
    change x ∈ convex_measure_eq_lem_122 F ψ
    rw [abs_mem_lem]
    exact hx.tower_top
  · rw [abs_mem_lem] at hx
    obtain ⟨⟨_, c, hc, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Algebra.algebraMapSubmonoid (Algebra.adjoin O {ψ}) (nonZeroDivisors O)) x hx
    refine ⟨c, nonZeroDivisors.ne_zero hc, ?_⟩
    rw [Submonoid.smul_def, Algebra.smul_def] at hm
    rw [abs_mem_lem, IsScalarTower.algebraMap_apply O (Algebra.adjoin O {ψ}) K]
    exact hm

theorem schemes_curves_prop_lem_1500 (hA : MvpolyPolyIdealStruct) (φ : K) (hφ : φ ≠ 0) :
    CoreArithmeticNs2844 (convex_measure_eq_lem_122 O φ ⊔ convex_measure_eq_lem_122 O φ⁻¹) (convex_measure_eq_lem_122 F φ ⊔ convex_measure_eq_lem_122 F φ⁻¹) := by
  have hO := (hA O K φ hφ).1
  have hF := (hA F K φ hφ).1
  have hs := schemes_curves_eq_lem_190 (O := O) φ
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨n, hn⟩ := (hO x).1 hx
    exact (hF x).2 ⟨n, hs.1 hn⟩
  · obtain ⟨n, hn⟩ := (hF x).1 hx
    obtain ⟨c, hc, hcx⟩ := hs.2 _ hn
    refine ⟨c, hc, (hO _).2 ⟨n, ?_⟩⟩
    rwa [mul_left_comm]



theorem schemes_curves_eq_of_scheme_lem_720 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : spec g ≫ spec f = spec (g.comp f) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, CommRingCat.ofHom_comp]

theorem schemes_curves_prop_lem_780 {A : Type} [CommRing A] [Algebra A K] (S₁ S₂ : Subalgebra A K) :
    spec (Subalgebra.inclusion (le_sup_left (a := S₁) (b := S₂))).toRingHom ≫
      spec (algebraMap A S₁) = spec (algebraMap A ↥(S₁ ⊔ S₂)) := by
  rw [schemes_curves_eq_of_scheme_lem_720]; rfl

theorem schemes_curves_prop_lem_346 {A : Type} [CommRing A] [Algebra A K] (S₁ S₂ : Subalgebra A K) :
    spec (Subalgebra.inclusion (le_sup_right (a := S₁) (b := S₂))).toRingHom ≫
      spec (algebraMap A S₂) = spec (algebraMap A ↥(S₁ ⊔ S₂)) := by
  rw [schemes_curves_eq_of_scheme_lem_720]; rfl

theorem schemes_curves_prop_lem_1370 {R₁ R₂ : Subalgebra O K} {S₁ S₂ : Subalgebra F K} (h₁ : CoreArithmeticNs2844 R₁ S₁)
    (hW : CoreArithmeticNs2844 (R₁ ⊔ R₂) (S₁ ⊔ S₂)) :
    spec (Subalgebra.inclusion (le_sup_left (a := S₁) (b := S₂))).toRingHom ≫ spec (IsTensorLiouvilleEqPred10 h₁) =
      spec (IsTensorLiouvilleEqPred10 hW) ≫
        spec (Subalgebra.inclusion (le_sup_left (a := R₁) (b := R₂))).toRingHom := by
  rw [schemes_curves_eq_of_scheme_lem_720, schemes_curves_eq_of_scheme_lem_720]; rfl

theorem schemes_curves_prop_lem_180 {R₁ R₂ : Subalgebra O K} {S₁ S₂ : Subalgebra F K} (h₂ : CoreArithmeticNs2844 R₂ S₂)
    (hW : CoreArithmeticNs2844 (R₁ ⊔ R₂) (S₁ ⊔ S₂)) :
    spec (Subalgebra.inclusion (le_sup_right (a := S₁) (b := S₂))).toRingHom ≫ spec (IsTensorLiouvilleEqPred10 h₂) =
      spec (IsTensorLiouvilleEqPred10 hW) ≫
        spec (Subalgebra.inclusion (le_sup_right (a := R₁) (b := R₂))).toRingHom := by
  rw [schemes_curves_eq_of_scheme_lem_720, schemes_curves_eq_of_scheme_lem_720]; rfl

theorem artin_galois_eq_lem_7100 {X : Scheme.{0}} (t : X ⟶ Spec (.of O)) {R : Subalgebra O K} {S : Subalgebra F K}
    (h : CoreArithmeticNs2844 R S) (c : Spec (.of R) ⟶ X) (hc : c ≫ t = spec (algebraMap O R)) :
    ∃ c' : Spec (.of S) ⟶ pullback t (spec O.subtype),
      IsPullback c' (spec (IsTensorLiouvilleEqPred10 h)) (pullback.fst _ _) c ∧
        c' ≫ pullback.snd _ _ = spec (algebraMap F S) := by
  have hp := schemes_curves_prop_lem_10 h
  refine ⟨pullback.lift (spec (IsTensorLiouvilleEqPred10 h) ≫ c) (spec (algebraMap F S))
    (by rw [Category.assoc, hc]; exact hp.w), ?_, pullback.lift_snd _ _ _⟩
  refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := t) ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback t _).flip
  rw [pullback.lift_snd, hc]
  exact hp.flip

theorem ideal_exists_of_prime_lem (hA : MvpolyPolyIdealStruct) (φ : K) (G : CoreArithmeticNs3992 O φ) (hφ : φ ≠ 0) :
    ∃ (G' : CoreArithmeticNs3992 F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec O.subtype) := by
  have coreArithmeticDef_2880 := schemes_curves_eq_lem_190 (O := O) φ
  have artin_galois_le_lem_508 := schemes_curves_eq_lem_190 (O := O) φ⁻¹
  have core_arithmetic_mem_lem_1062 := schemes_curves_prop_lem_1500 (O := O) hA φ hφ
  obtain ⟨a', ha, ha'⟩ := artin_galois_eq_lem_7100 G.t coreArithmeticDef_2880 G.a G.abs_le_lem_908
  obtain ⟨b', hb, hb'⟩ := artin_galois_eq_lem_7100 G.t artin_galois_le_lem_508 G.b G.prop_fld_1838
  have matrix_linear_eq_lem_7568 := schemes_curves_prop_lem_10 core_arithmetic_mem_lem_1062
  have h_eq_hyp_2774 := IsPullback.of_right (h₁₂ := spec (algebraMap F (convex_measure_eq_lem_122 F φ)))
    (h₂₂ := spec (algebraMap O (convex_measure_eq_lem_122 O φ)))
    (by rw [schemes_curves_prop_lem_780, schemes_curves_prop_lem_780]; exact matrix_linear_eq_lem_7568.flip) (schemes_curves_prop_lem_1370 coreArithmeticDef_2880 core_arithmetic_mem_lem_1062) (schemes_curves_prop_lem_10 coreArithmeticDef_2880).flip
  have convexMeasureDef_696 := h_eq_hyp_2774.paste_vert G.meet
  have hw : spec (Subalgebra.inclusion
        (le_sup_right (a := convex_measure_eq_lem_122 F φ) (b := convex_measure_eq_lem_122 F φ⁻¹))).toRingHom ≫ b' =
      spec (Subalgebra.inclusion
        (le_sup_left (a := convex_measure_eq_lem_122 F φ) (b := convex_measure_eq_lem_122 F φ⁻¹))).toRingHom ≫ a' := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hb.w, ha.w, ← Category.assoc, ← Category.assoc,
        schemes_curves_prop_lem_1370 coreArithmeticDef_2880 core_arithmetic_mem_lem_1062, schemes_curves_prop_lem_180 artin_galois_le_lem_508 core_arithmetic_mem_lem_1062, Category.assoc, Category.assoc, G.meet.w]
    · rw [Category.assoc, Category.assoc, hb', ha', schemes_curves_prop_lem_780, schemes_curves_prop_lem_346]
  have top := IsPullback.of_right (h₁₂ := spec (IsTensorLiouvilleEqPred10 artin_galois_le_lem_508)) (h₂₂ := pullback.fst G.t (spec O.subtype))
    (by rw [schemes_curves_prop_lem_180 artin_galois_le_lem_508 core_arithmetic_mem_lem_1062, ha.w]; exact convexMeasureDef_696.flip) hw hb.flip
  refine ⟨⟨pullback G.t (spec O.subtype), pullback.snd _ _, a', b',
    MorphismProperty.of_isPullback ha.flip G.val_fld_5124,
    MorphismProperty.of_isPullback hb.flip G.val_fld_4572,
    ?_, ha', hb', top.flip⟩, pullback.fst _ _, IsPullback.of_hasPullback _ _⟩
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : pullback.fst G.t (spec O.subtype) x ∈ Set.range G.a ∪ Set.range G.b := by
    rw [G.cover]; trivial
  rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
  · obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback ha x y hy.symm
    exact Or.inl ⟨p, hp⟩
  · obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback hb x y hy.symm
    exact Or.inr ⟨p, hp⟩

end SchemesCurvesNs268

theorem schemes_curves_eq_lem_2602 : IsCoreArithmeticEqPred680 := by
  intro hA F K _ _ _ O φ G hφ
  exact SchemesCurvesNs268.ideal_exists_of_prime_lem hA φ G hφ

end Arithmetic2.SmoothCurve
