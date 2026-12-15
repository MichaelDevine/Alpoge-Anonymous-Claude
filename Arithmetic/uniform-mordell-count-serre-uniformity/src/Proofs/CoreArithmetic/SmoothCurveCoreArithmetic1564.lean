import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

section h_step_hyp_43094

open Polynomial IsLocalRing

def coreArithmeticDef_1564 {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M) : M.O →+* Γ.V where
  toFun c := ⟨algebraMap M.O M.K c, Γ.base c⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

def coreArithmeticDef_908 {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M) {h : M.O[X]} {M' : ArtinGaloisNs80}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) : Γ.V →+* W where
  toFun f := ⟨i (AdjoinRoot.of _ f.1), (hW f.1).2 f.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem core_arithmetic_prop_lem_630 {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M) {h : M.O[X]} {M' : ArtinGaloisNs80}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) :
    IsLocalHom (coreArithmeticDef_908 Γ i W hW) := by
  refine ⟨fun f hf => ?_⟩
  obtain ⟨u, hu⟩ := hf
  let ι : M.K →+* M'.K := i.toRingHom.comp (AdjoinRoot.of (h.map (algebraMap M.O M.K)))
  have h1 : ι f.1 * (u⁻¹ : Wˣ).1.1 = 1 := by
    have := congrArg Subtype.val u.mul_inv
    rw [Subring.coe_mul, hu] at this
    exact this
  have core_arithmetic_eq_zero_lem_46 : f.1 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have h2 : ι f.1⁻¹ ∈ W := by
    rw [map_inv₀, inv_eq_of_mul_eq_one_right h1]
    exact (u⁻¹ : Wˣ).1.2
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, (hW _).1 h2⟩, by ext; simp [core_arithmetic_eq_zero_lem_46]⟩

theorem core_arithmetic_mem_lem_66 {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M) {h : M.O[X]} {M' : ArtinGaloisNs80}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (h_step_hyp_18768 : h.Monic) :
    i (AdjoinRoot.root _) ∈ W := by
  have hint : IsIntegral W (i (AdjoinRoot.root (h.map (algebraMap M.O M.K)))) := by
    refine ⟨h.map ((coreArithmeticDef_908 Γ i W hW).comp (coreArithmeticDef_1564 Γ)), h_step_hyp_18768.map _, ?_⟩
    rw [eval₂_map]
    have e1 := hom_eval₂ h ((AdjoinRoot.of (h.map (algebraMap M.O M.K))).comp
      (algebraMap M.O M.K)) i.toRingHom (AdjoinRoot.root _)
    rw [← eval₂_map, AdjoinRoot.eval₂_root, map_zero] at e1
    exact e1.symm
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

theorem core_arithmetic_mem_lem_1234 {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M) {h : M.O[X]} {M' : ArtinGaloisNs80}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hr : algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _)) (h_step_hyp_18768 : h.Monic)
    (a : M'.O) : algebraMap M'.O M'.K a ∈ W := by
  obtain ⟨b, rfl⟩ := e.surjective a
  induction b using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
    change ((algebraMap M'.O M'.K).comp (e : AdjoinRoot h →+* M'.O)) (eval₂ _ _ p) ∈ W
    rw [hom_eval₂, eval₂_eq_sum_range]
    refine sum_mem fun k _ => mul_mem ?_ (pow_mem ?_ _)
    · change algebraMap _ M'.K (e (AdjoinRoot.of h _)) ∈ W
      rw [he]
      exact (hW _).2 (Γ.base _)
    · change algebraMap _ M'.K (e (AdjoinRoot.root h)) ∈ W
      rw [hr]
      exact core_arithmetic_mem_lem_66 Γ i W hW h_step_hyp_18768

def coreArithmeticDef_594 {M' : ArtinGaloisNs80} (W : ValuationSubring M'.K)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) : M'.O →+* W :=
  (algebraMap M'.O M'.K).codRestrict W hb

end h_step_hyp_43094

section h_step_hyp_62318

open Polynomial IsLocalRing

theorem core_arithmetic_prop_of_ideal_lem_2 {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M) {h : M.O[X]} {M' : ArtinGaloisNs80}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) : IsLocalHom (coreArithmeticDef_594 W hb) := by
  have := core_arithmetic_prop_lem_630 Γ i W hW
  refine ((IsLocalRing.local_hom_TFAE _).out 4 1).mp ?_
  rw [← hmax, Ideal.map_le_iff_le_comap]
  intro m hm
  rw [Ideal.mem_comap, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  have h1 : coreArithmeticDef_594 W hb (((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) m) =
      coreArithmeticDef_908 Γ i W hW (coreArithmeticDef_1564 Γ m) := Subtype.ext (he m)
  rw [h1]
  intro hu
  have h2 := (isUnit_of_map_unit _ _ hu).map Γ.ρ
  have h3 : Γ.ρ (coreArithmeticDef_1564 Γ m) = 0 := by
    rw [show coreArithmeticDef_1564 Γ m = ⟨_, Γ.base m⟩ from rfl, Γ.const,
      (residue_eq_zero_iff _).2 hm, map_zero]
  rw [h3] at h2
  exact not_isUnit_zero h2

theorem core_arithmetic_prop_of_ideal_lem_12 {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M) {h : M.O[X]} {M' : ArtinGaloisNs80}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (h_step_hyp_18768 : h.Monic)
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) [Algebra M'.PolynomialRingsStruct14 (ResidueField W)]
    (halg : ∀ a : M'.O, algebraMap M'.PolynomialRingsStruct14 (ResidueField W) (residue M'.O a) = residue W ⟨_, hb a⟩)
    (z : Γ.V) (matrix_linear_mem_lem_1702 : Transcendental M.PolynomialRingsStruct14 (Γ.ρ z)) :
    Transcendental M'.PolynomialRingsStruct14 (residue W (coreArithmeticDef_908 Γ i W hW z)) := by
  have := core_arithmetic_prop_lem_630 Γ i W hW
  let g : M.O →+* M'.O := (e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)
  have : IsLocalHom g := ((IsLocalRing.local_hom_TFAE g).out 3 1).mp (le_of_eq hmax)
  letI : Algebra M.PolynomialRingsStruct14 M'.PolynomialRingsStruct14 := (ResidueField.map g).toAlgebra
  letI : Algebra M.PolynomialRingsStruct14 (ResidueField W) :=
    ((algebraMap M'.PolynomialRingsStruct14 (ResidueField W)).comp (algebraMap M.PolynomialRingsStruct14 M'.PolynomialRingsStruct14)).toAlgebra
  have : IsScalarTower M.PolynomialRingsStruct14 M'.PolynomialRingsStruct14 (ResidueField W) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht : IsIntegral M.PolynomialRingsStruct14 (residue M'.O (e (AdjoinRoot.root h))) := by
    refine ⟨h.map (residue M.O), h_step_hyp_18768.map _, ?_⟩
    rw [eval₂_map]
    have h1 : (algebraMap M.PolynomialRingsStruct14 M'.PolynomialRingsStruct14).comp (residue M.O) = (residue M'.O).comp g :=
      ResidueField.map_comp_residue g
    rw [h1]
    have h2 := hom_eval₂ h (AdjoinRoot.of h) ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O))
      (AdjoinRoot.root h)
    rw [AdjoinRoot.eval₂_root, map_zero] at h2
    exact h2.symm
  have : Algebra.IsIntegral M.PolynomialRingsStruct14 M'.PolynomialRingsStruct14 := ⟨fun y => by
    obtain ⟨a, rfl⟩ := residue_surjective y
    obtain ⟨b, rfl⟩ := e.surjective a
    induction b using AdjoinRoot.induction_on with
    | ih p =>
      have hmem : residue M'.O (e (AdjoinRoot.mk h p)) ∈
          Algebra.adjoin M.PolynomialRingsStruct14 {residue M'.O (e (AdjoinRoot.root h))} := by
        have h3 := hom_eval₂ p (AdjoinRoot.of h) ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O))
          (AdjoinRoot.root h)
        rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
        change ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O)) (eval₂ _ _ p) ∈ _
        rw [h3]
        have h4 : ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O)).comp (AdjoinRoot.of h) =
            (algebraMap M.PolynomialRingsStruct14 M'.PolynomialRingsStruct14).comp (residue M.O) := (ResidueField.map_comp_residue g).symm
        rw [h4, ← eval₂_map, ← aeval_def]
        exact aeval_mem_adjoin_singleton _ _
      exact adjoin_le_integralClosure ht hmem⟩
  refine Transcendental.extendScalars_of_isIntegral (R := M.PolynomialRingsStruct14) M'.PolynomialRingsStruct14 ?_
  have det_exists_lem_30 : RingHom.ker Γ.ρ ≤ RingHom.ker ((residue W).comp (coreArithmeticDef_908 Γ i W hW)) := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    rw [RingHom.comp_apply, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h5 := (isUnit_of_map_unit _ _ hu).map Γ.ρ
    rw [hf] at h5
    exact not_isUnit_zero h5
  let polynomial_rings_eq_lem_1186 : Γ.L →+* ResidueField W := (Γ.ρ.liftOfSurjective Γ.combinatorics_graph_eq_lem_462) ⟨_, det_exists_lem_30⟩
  have hψ : ∀ f, polynomial_rings_eq_lem_1186 (Γ.ρ f) = residue W (coreArithmeticDef_908 Γ i W hW f) :=
    fun f => RingHom.liftOfSurjective_comp_apply _ Γ.combinatorics_graph_eq_lem_462 ⟨_, det_exists_lem_30⟩ f
  let ψ : Γ.L →ₐ[M.PolynomialRingsStruct14] ResidueField W :=
    { polynomial_rings_eq_lem_1186 with
      commutes' := fun r => by
        obtain ⟨m, rfl⟩ := residue_surjective r
        change polynomial_rings_eq_lem_1186 (algebraMap M.PolynomialRingsStruct14 Γ.L (residue M.O m)) =
          algebraMap M'.PolynomialRingsStruct14 (ResidueField W) (ResidueField.map g (residue M.O m))
        rw [← Γ.const m, hψ, ResidueField.map_residue, halg]
        congr 1
        exact Subtype.ext (he m).symm }
  have core_arithmetic_eq_lem_23628 : residue W (coreArithmeticDef_908 Γ i W hW z) = ψ (Γ.ρ z) := (hψ z).symm
  rw [Transcendental, core_arithmetic_eq_lem_23628, isAlgebraic_algHom_iff ψ polynomial_rings_eq_lem_1186.injective]
  exact matrix_linear_mem_lem_1702

end h_step_hyp_62318

section h_step_hyp_59088

open Polynomial IsLocalRing

def idealDef_160 {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M) {h : M.O[X]} {M' : ArtinGaloisNs80}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hr : algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _)) (h_step_hyp_18768 : h.Monic)
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hch : ∀ c ∈ M.artin_galois_iff_of_mvpoly_poly_lem_72, (Algebra.adjoin M'.O ((fun f => i (AdjoinRoot.of _ f)) '' c.1),
      i (AdjoinRoot.of _ c.2)) ∈ M'.artin_galois_iff_of_mvpoly_poly_lem_72) : CoreArithmeticNs1128 M' :=
  have hb := core_arithmetic_mem_lem_1234 Γ i W hW e he hr h_step_hyp_18768
  have := core_arithmetic_prop_of_ideal_lem_2 Γ i W hW e he hmax hb
  letI : Algebra M'.PolynomialRingsStruct14 (ResidueField W) := (ResidueField.map (coreArithmeticDef_594 W hb)).toAlgebra
  { V := W
    L := ResidueField W
    ρ := residue W
    combinatorics_graph_eq_lem_462 := residue_surjective
    base := hb
    const := fun a => (ResidueField.map_residue (coreArithmeticDef_594 W hb) a).symm
    generic := by
      obtain ⟨c, hc, h_mem_hyp_452, z, hz, matrix_linear_mem_lem_1702⟩ := Γ.generic
      let S : Subalgebra M'.O M'.K := { W.toSubring with algebraMap_mem' := hb }
      refine ⟨_, hch c hc, fun x hx => ?_, coreArithmeticDef_908 Γ i W hW z, ?_,
        core_arithmetic_prop_of_ideal_lem_12 Γ i W hW e he h_step_hyp_18768 hmax hb
          (fun a => ResidueField.map_residue _ a) z matrix_linear_mem_lem_1702⟩
      · refine Algebra.adjoin_le (S := S) ?_ hx
        rintro _ ⟨f, hf, rfl⟩
        exact (hW f).2 (h_mem_hyp_452 hf)
      · change i (AdjoinRoot.of _ z.1) = i (AdjoinRoot.of _ c.2)
        rw [hz] }

end h_step_hyp_59088

theorem core_arithmetic_eq_lem_25834 : IsCoreArithmeticEqPred2376 := by
  intro _ h_step_hyp_41094 h_le_hyp_88 h_step_hyp_19804 M Γ h h_step_hyp_18768 hirr
  obtain ⟨M', e, i, he, hr, hch⟩ := h_le_hyp_88 M h h_step_hyp_18768 hirr
  obtain ⟨_, _, _, h_le_hyp_11478, _⟩ := h_step_hyp_41094 M.O M.F h h_step_hyp_18768 hirr
  have hmax : (IsLocalRing.maximalIdeal M.O).map
      ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) = IsLocalRing.maximalIdeal M'.O := by
    rw [← Ideal.map_map, h_le_hyp_11478,
      ← IsLocalRing.maximalIdeal_comap (e : AdjoinRoot h →+* M'.O)]
    exact Ideal.map_comap_of_surjective _ e.surjective _
  refine ⟨M'.K, inferInstance, i, fun W W' hW hW' => ?_⟩
  have hV := h_step_hyp_19804 M' (idealDef_160 Γ i W hW e he hr h_step_hyp_18768 hmax hch)
    (idealDef_160 Γ i W' hW' e he hr h_step_hyp_18768 hmax hch)
  simpa only [idealDef_160] using hV

end Arithmetic2.SmoothCurve
