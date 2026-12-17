import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

section h_step_38051

open Polynomial IsLocalRing

def ringHomAlgHomDef_44 {M : AuxNs400} (Γ : aux_sym_2892 M) : M.O →+* Γ.V where
  toFun c := ⟨algebraMap M.O M.K c, Γ.base c⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

def polyRingHomAlgHomDef_5 {M : AuxNs400} (Γ : aux_sym_2892 M) {h : M.O[X]} {M' : AuxNs400}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) : Γ.V →+* W where
  toFun f := ⟨i (AdjoinRoot.of _ f.1), (hW f.1).2 f.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem of_poly_ring_hom_lem_10 {M : AuxNs400} (Γ : aux_sym_2892 M) {h : M.O[X]} {M' : AuxNs400}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) :
    IsLocalHom (polyRingHomAlgHomDef_5 Γ i W hW) := by
  refine ⟨fun f hf => ?_⟩
  obtain ⟨u, hu⟩ := hf
  let ι : M.K →+* M'.K := i.toRingHom.comp (AdjoinRoot.of (h.map (algebraMap M.O M.K)))
  have h1 : ι f.1 * (u⁻¹ : Wˣ).1.1 = 1 := by
    have := congrArg Subtype.val u.mul_inv
    rw [Subring.coe_mul, hu] at this
    exact this
  have aux_sym_706 : f.1 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have h2 : ι f.1⁻¹ ∈ W := by
    rw [map_inv₀, inv_eq_of_mul_eq_one_right h1]
    exact (u⁻¹ : Wˣ).1.2
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, (hW _).1 h2⟩, by ext; simp [aux_sym_706]⟩

theorem mem_of_poly_ring_hom_lem {M : AuxNs400} (Γ : aux_sym_2892 M) {h : M.O[X]} {M' : AuxNs400}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (h_step_16576 : h.Monic) :
    i (AdjoinRoot.root _) ∈ W := by
  have hint : IsIntegral W (i (AdjoinRoot.root (h.map (algebraMap M.O M.K)))) := by
    refine ⟨h.map ((polyRingHomAlgHomDef_5 Γ i W hW).comp (ringHomAlgHomDef_44 Γ)), h_step_16576.map _, ?_⟩
    rw [eval₂_map]
    have e1 := hom_eval₂ h ((AdjoinRoot.of (h.map (algebraMap M.O M.K))).comp
      (algebraMap M.O M.K)) i.toRingHom (AdjoinRoot.root _)
    rw [← eval₂_map, AdjoinRoot.eval₂_root, map_zero] at e1
    exact e1.symm
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

theorem alg_hom_mem_of_poly_ring_hom_lem {M : AuxNs400} (Γ : aux_sym_2892 M) {h : M.O[X]} {M' : AuxNs400}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hr : algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _)) (h_step_16576 : h.Monic)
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
      exact mem_of_poly_ring_hom_lem Γ i W hW h_step_16576

def ringHomAlgHomDef_16 {M' : AuxNs400} (W : ValuationSubring M'.K)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) : M'.O →+* W :=
  (algebraMap M'.O M'.K).codRestrict W hb

end h_step_38051

section h_step_55183

open Polynomial IsLocalRing

theorem of_poly_ring_hom_lem_14 {M : AuxNs400} (Γ : aux_sym_2892 M) {h : M.O[X]} {M' : AuxNs400}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) : IsLocalHom (ringHomAlgHomDef_16 W hb) := by
  have := of_poly_ring_hom_lem_10 Γ i W hW
  refine ((IsLocalRing.local_hom_TFAE _).out 4 1).mp ?_
  rw [← hmax, Ideal.map_le_iff_le_comap]
  intro m hm
  rw [Ideal.mem_comap, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  have h1 : ringHomAlgHomDef_16 W hb (((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) m) =
      polyRingHomAlgHomDef_5 Γ i W hW (ringHomAlgHomDef_44 Γ m) := Subtype.ext (he m)
  rw [h1]
  intro hu
  have h2 := (isUnit_of_map_unit _ _ hu).map Γ.ρ
  have h3 : Γ.ρ (ringHomAlgHomDef_44 Γ m) = 0 := by
    rw [show ringHomAlgHomDef_44 Γ m = ⟨_, Γ.base m⟩ from rfl, Γ.const,
      (residue_eq_zero_iff _).2 hm, map_zero]
  rw [h3] at h2
  exact not_isUnit_zero h2

theorem of_poly_ring_hom_lem_28 {M : AuxNs400} (Γ : aux_sym_2892 M) {h : M.O[X]} {M' : AuxNs400}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (h_step_16576 : h.Monic)
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) [Algebra M'.auxDef_206 (ResidueField W)]
    (halg : ∀ a : M'.O, algebraMap M'.auxDef_206 (ResidueField W) (residue M'.O a) = residue W ⟨_, hb a⟩)
    (z : Γ.V) (aux_sym_6778 : Transcendental M.auxDef_206 (Γ.ρ z)) :
    Transcendental M'.auxDef_206 (residue W (polyRingHomAlgHomDef_5 Γ i W hW z)) := by
  have := of_poly_ring_hom_lem_10 Γ i W hW
  let g : M.O →+* M'.O := (e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)
  have : IsLocalHom g := ((IsLocalRing.local_hom_TFAE g).out 3 1).mp (le_of_eq hmax)
  letI : Algebra M.auxDef_206 M'.auxDef_206 := (ResidueField.map g).toAlgebra
  letI : Algebra M.auxDef_206 (ResidueField W) :=
    ((algebraMap M'.auxDef_206 (ResidueField W)).comp (algebraMap M.auxDef_206 M'.auxDef_206)).toAlgebra
  have : IsScalarTower M.auxDef_206 M'.auxDef_206 (ResidueField W) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht : IsIntegral M.auxDef_206 (residue M'.O (e (AdjoinRoot.root h))) := by
    refine ⟨h.map (residue M.O), h_step_16576.map _, ?_⟩
    rw [eval₂_map]
    have h1 : (algebraMap M.auxDef_206 M'.auxDef_206).comp (residue M.O) = (residue M'.O).comp g :=
      ResidueField.map_comp_residue g
    rw [h1]
    have h2 := hom_eval₂ h (AdjoinRoot.of h) ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O))
      (AdjoinRoot.root h)
    rw [AdjoinRoot.eval₂_root, map_zero] at h2
    exact h2.symm
  have : Algebra.IsIntegral M.auxDef_206 M'.auxDef_206 := ⟨fun y => by
    obtain ⟨a, rfl⟩ := residue_surjective y
    obtain ⟨b, rfl⟩ := e.surjective a
    induction b using AdjoinRoot.induction_on with
    | ih p =>
      have hmem : residue M'.O (e (AdjoinRoot.mk h p)) ∈
          Algebra.adjoin M.auxDef_206 {residue M'.O (e (AdjoinRoot.root h))} := by
        have h3 := hom_eval₂ p (AdjoinRoot.of h) ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O))
          (AdjoinRoot.root h)
        rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
        change ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O)) (eval₂ _ _ p) ∈ _
        rw [h3]
        have h4 : ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O)).comp (AdjoinRoot.of h) =
            (algebraMap M.auxDef_206 M'.auxDef_206).comp (residue M.O) := (ResidueField.map_comp_residue g).symm
        rw [h4, ← eval₂_map, ← aeval_def]
        exact aeval_mem_adjoin_singleton _ _
      exact adjoin_le_integralClosure ht hmem⟩
  refine Transcendental.extendScalars_of_isIntegral (R := M.auxDef_206) M'.auxDef_206 ?_
  have aux_sym_5181 : RingHom.ker Γ.ρ ≤ RingHom.ker ((residue W).comp (polyRingHomAlgHomDef_5 Γ i W hW)) := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    rw [RingHom.comp_apply, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h5 := (isUnit_of_map_unit _ _ hu).map Γ.ρ
    rw [hf] at h5
    exact not_isUnit_zero h5
  let aux_sym_2052 : Γ.L →+* ResidueField W := (Γ.ρ.liftOfSurjective Γ.aux_sym_1139) ⟨_, aux_sym_5181⟩
  have hψ : ∀ f, aux_sym_2052 (Γ.ρ f) = residue W (polyRingHomAlgHomDef_5 Γ i W hW f) :=
    fun f => RingHom.liftOfSurjective_comp_apply _ Γ.aux_sym_1139 ⟨_, aux_sym_5181⟩ f
  let ψ : Γ.L →ₐ[M.auxDef_206] ResidueField W :=
    { aux_sym_2052 with
      commutes' := fun r => by
        obtain ⟨m, rfl⟩ := residue_surjective r
        change aux_sym_2052 (algebraMap M.auxDef_206 Γ.L (residue M.O m)) =
          algebraMap M'.auxDef_206 (ResidueField W) (ResidueField.map g (residue M.O m))
        rw [← Γ.const m, hψ, ResidueField.map_residue, halg]
        congr 1
        exact Subtype.ext (he m).symm }
  have aux_sym_10106 : residue W (polyRingHomAlgHomDef_5 Γ i W hW z) = ψ (Γ.ρ z) := (hψ z).symm
  rw [Transcendental, aux_sym_10106, isAlgebraic_algHom_iff ψ aux_sym_2052.injective]
  exact aux_sym_6778

end h_step_55183

section h_step_52289

open Polynomial IsLocalRing

def polyRingHomAlgHomDef_10 {M : AuxNs400} (Γ : aux_sym_2892 M) {h : M.O[X]} {M' : AuxNs400}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hr : algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _)) (h_step_16576 : h.Monic)
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hch : ∀ c ∈ M.aux_sym_10633, (Algebra.adjoin M'.O ((fun f => i (AdjoinRoot.of _ f)) '' c.1),
      i (AdjoinRoot.of _ c.2)) ∈ M'.aux_sym_10633) : aux_sym_2892 M' :=
  have hb := alg_hom_mem_of_poly_ring_hom_lem Γ i W hW e he hr h_step_16576
  have := of_poly_ring_hom_lem_14 Γ i W hW e he hmax hb
  letI : Algebra M'.auxDef_206 (ResidueField W) := (ResidueField.map (ringHomAlgHomDef_16 W hb)).toAlgebra
  { V := W
    L := ResidueField W
    ρ := residue W
    aux_sym_1139 := residue_surjective
    base := hb
    const := fun a => (ResidueField.map_residue (ringHomAlgHomDef_16 W hb) a).symm
    aux_sym_7162 := by
      obtain ⟨c, hc, h_step_5169, z, hz, aux_sym_6778⟩ := Γ.aux_sym_7162
      let S : Subalgebra M'.O M'.K := { W.toSubring with algebraMap_mem' := hb }
      refine ⟨_, hch c hc, fun x hx => ?_, polyRingHomAlgHomDef_5 Γ i W hW z, ?_,
        of_poly_ring_hom_lem_28 Γ i W hW e he h_step_16576 hmax hb
          (fun a => ResidueField.map_residue _ a) z aux_sym_6778⟩
      · refine Algebra.adjoin_le (S := S) ?_ hx
        rintro _ ⟨f, hf, rfl⟩
        exact (hW f).2 (h_step_5169 hf)
      · change i (AdjoinRoot.of _ z.1) = i (AdjoinRoot.of _ c.2)
        rw [hz] }

end h_step_52289

theorem aux_lem_33537 : auxDef_11211 := by
  intro _ h_step_36283 h_step_366 h_step_17529 M Γ h h_step_16576 hirr
  obtain ⟨M', e, i, he, hr, hch⟩ := h_step_366 M h h_step_16576 hirr
  obtain ⟨_, _, _, h_step_41221, _⟩ := h_step_36283 M.O M.F h h_step_16576 hirr
  have hmax : (IsLocalRing.maximalIdeal M.O).map
      ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) = IsLocalRing.maximalIdeal M'.O := by
    rw [← Ideal.map_map, h_step_41221,
      ← IsLocalRing.maximalIdeal_comap (e : AdjoinRoot h →+* M'.O)]
    exact Ideal.map_comap_of_surjective _ e.surjective _
  refine ⟨M'.K, inferInstance, i, fun W W' hW hW' => ?_⟩
  have hV := h_step_17529 M' (polyRingHomAlgHomDef_10 Γ i W hW e he hr h_step_16576 hmax hch)
    (polyRingHomAlgHomDef_10 Γ i W' hW' e he hr h_step_16576 hmax hch)
  simpa only [polyRingHomAlgHomDef_10] using hV

end aux_sym_5167.AuxNs2369
