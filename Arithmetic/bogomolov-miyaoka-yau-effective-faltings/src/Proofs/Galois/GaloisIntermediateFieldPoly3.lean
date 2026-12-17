import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657

namespace GaloisIntermediateFieldNs15

section Group

variable {Ω : Type} (F : Type) [Field Ω] [Field F] [Algebra Ω F] (K : Type) [Field K] [Algebra K Ω]

def ringHomAlgHomSubgroupDef : Subgroup (Ω ≃ₐ[K] Ω) where
  carrier := {τ | aux_sym_57 F τ}
  one_mem' := ⟨RingEquiv.refl F, fun _ => rfl⟩
  mul_mem' := by
    rintro τ₁ τ₂ ⟨j₁, h₁⟩ ⟨j₂, h₂⟩
    exact ⟨j₂.trans j₁, fun c => by simp [h₁, h₂]⟩
  inv_mem' := by
    rintro τ ⟨j, h⟩
    refine ⟨j.symm, fun c => j.injective ?_⟩
    rw [RingEquiv.apply_symm_apply, h]
    simp

end Group

theorem aux_lem_425 {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (M : IntermediateField ℂ Ω) [Algebra.IsAlgebraic M Ω] (i e : Ω →+* Ω')
    (h_step_15621 : ∀ m ∈ M, i m = e m) (z : Ω) : ∃ r, e z = i r := by
  set P := (minpoly M z).map (algebraMap M Ω) with hP
  have hP0 : P ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z))
  have hcomp : i.comp (algebraMap M Ω) = e.comp (algebraMap M Ω) := by
    ext m
    exact h_step_15621 m m.2
  have hz : (P.map i).eval (e z) = 0 := by
    rw [hP, Polynomial.map_map, hcomp, ← Polynomial.map_map, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero]
  rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))] at hz
  simp [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff,
    hP0, sub_eq_zero] at hz
  obtain ⟨a, -, ha⟩ := hz
  exact ⟨a, ha⟩

theorem aux_lem_25115 {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [AuxNs699 Ω F]
    [Algebra.IsAlgebraic (aux_sym_3255 Ω F) Ω] (hC : AuxNs340) (hg : 2 ≤ aux_sym_2928 Ω F) (x : Ω)
    (hx : ∀ τ ∈ ringHomAlgHomSubgroupDef F (aux_sym_3255 Ω F), τ x = x) : x ∈ aux_sym_3255 Ω F := by
  have : IsAlgClosed Ω := AuxNs699.fld_78 F
  intro Ω' F' _ _ _ _ _ i e j j' hi he
  have h_step_43093 : ∀ m ∈ aux_sym_3255 Ω F, i.toRingHom m = e.toRingHom m :=
    fun m hm => hm Ω' F' i e j j' hi he
  choose ρ hρ using aux_lem_425 (aux_sym_3255 Ω F) i.toRingHom e.toRingHom h_step_43093
  choose ρ' h_step_39170 using aux_lem_425 (aux_sym_3255 Ω F) e.toRingHom i.toRingHom fun m hm => (h_step_43093 m hm).symm
  have h_step_17598 : Function.Injective i := i.toRingHom.injective
  have h_step_24987 : Function.Injective e := e.toRingHom.injective
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hρ h_step_39170
  let r : Ω ≃ₐ[aux_sym_3255 Ω F] Ω :=
    { toFun := ρ
      invFun := ρ'
      left_inv := fun z => h_step_24987 (by rw [← h_step_39170, hρ])
      right_inv := fun z => h_step_17598 (by rw [← hρ, h_step_39170])
      map_mul' := fun a b => h_step_17598 (by rw [← hρ, map_mul, map_mul, hρ, hρ])
      map_add' := fun a b => h_step_17598 (by rw [← hρ, map_add, map_add, hρ, hρ])
      commutes' := fun m => h_step_17598 (by rw [← hρ]; exact (h_step_43093 m m.2).symm) }
  have aux_sym_9549 : i.toRingHom.comp r.toRingEquiv.toRingHom = e.toRingHom := by
    ext z
    exact (hρ z).symm
  have hr : r ∈ ringHomAlgHomSubgroupDef F (aux_sym_3255 Ω F) :=
    hC Ω F Ω' F' i.toRingHom j hi hg r.toRingEquiv j' (aux_sym_9549 ▸ he)
  rw [hρ x]
  exact congrArg i (hx r hr).symm

end GaloisIntermediateFieldNs15

open GaloisIntermediateFieldNs15 in
theorem aux_lem_24210 : auxDef_8554 := by
  intro hC hD g Ω F _ _ _ _ hG hg σ hσ
  have := hG.aux_sym_5632
  have : IsAlgClosed Ω := hG.aux_sym_5632.fld_78
  have := hG.alg
  have : IsAlgClosure (aux_sym_3255 Ω F) Ω := ⟨inferInstance, hG.alg⟩
  have : CharZero (aux_sym_3255 Ω F) := charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have : IsGalois (aux_sym_3255 Ω F) Ω := {}
  have hg' : 2 ≤ aux_sym_2928 Ω F := hG.aux_sym_9579 ▸ hg
  obtain ⟨s, hs⟩ := hD Ω F 0
  let K : IntermediateField (aux_sym_3255 Ω F) Ω := IntermediateField.adjoin (aux_sym_3255 Ω F) (s : Set Ω)
  have : FiniteDimensional (aux_sym_3255 Ω F) K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h_step_31753 : K.fixingSubgroup ≤ ringHomAlgHomSubgroupDef F (aux_sym_3255 Ω F) := by
    intro τ hτ
    obtain ⟨j, hj, -⟩ := hs τ.toRingEquiv fun c hc =>
      (mem_fixingSubgroup_iff _).1 hτ c (IntermediateField.subset_adjoin _ _ hc)
    exact ⟨j, hj⟩
  have hopen :=
    Subgroup.isOpen_mono h_step_31753 K.fixingSubgroup_isOpen
  let H : ClosedSubgroup (Ω ≃ₐ[aux_sym_3255 Ω F] Ω) :=
    ⟨ringHomAlgHomSubgroupDef F (aux_sym_3255 Ω F), Subgroup.isClosed_of_isOpen _ hopen⟩
  have hfix : IntermediateField.fixedField H.1 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_bot]
    exact ⟨⟨x, aux_lem_25115 hC hg' x fun τ hτ => hx ⟨τ, hτ⟩⟩, rfl⟩
  have htop : ringHomAlgHomSubgroupDef (Ω := Ω) F (aux_sym_3255 Ω F) = ⊤ := by
    have := InfiniteGalois.fixingSubgroup_fixedField H
    rw [hfix, IntermediateField.fixingSubgroup_bot] at this
    exact this.symm
  let σ' : Ω ≃ₐ[aux_sym_3255 Ω F] Ω := AlgEquiv.ofRingEquiv (f := σ) fun m => hσ m m.2
  have hσ' : σ' ∈ ringHomAlgHomSubgroupDef (Ω := Ω) F (aux_sym_3255 Ω F) := htop ▸ Subgroup.mem_top σ'
  exact hσ'

end aux_sym_5167.AuxNs6291.AuxNs4657
