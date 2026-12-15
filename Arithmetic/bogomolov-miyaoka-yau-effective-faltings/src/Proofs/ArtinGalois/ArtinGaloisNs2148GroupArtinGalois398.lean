import Proofs.PolynomialRings.ArtinGaloisNs2148Flat

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

namespace ArtinGaloisGroupNs2

section Group

variable {Ω : Type} (F : Type) [Field Ω] [Field F] [Algebra Ω F] (K : Type) [Field K] [Algebra K Ω]

def artinGaloisDef_398 : Subgroup (Ω ≃ₐ[K] Ω) where
  carrier := {τ | ConvexMeasureNs16 F τ}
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

theorem artin_galois_eq_lem_84 {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (M : IntermediateField ℂ Ω) [Algebra.IsAlgebraic M Ω] (i e : Ω →+* Ω')
    (h_eq_hyp_2712 : ∀ m ∈ M, i m = e m) (z : Ω) : ∃ r, e z = i r := by
  set P := (minpoly M z).map (algebraMap M Ω) with hP
  have hP0 : P ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z))
  have hcomp : i.comp (algebraMap M Ω) = e.comp (algebraMap M Ω) := by
    ext m
    exact h_eq_hyp_2712 m m.2
  have hz : (P.map i).eval (e z) = 0 := by
    rw [hP, Polynomial.map_map, hcomp, ← Polynomial.map_map, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero]
  rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))] at hz
  simp [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff,
    hP0, sub_eq_zero] at hz
  obtain ⟨a, -, ha⟩ := hz
  exact ⟨a, ha⟩

theorem artin_galois_mem_lem_1044 {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]
    [Algebra.IsAlgebraic (absDef_170 Ω F) Ω] (hC : WittSubspaceNs54) (hg : 2 ≤ genus Ω F) (x : Ω)
    (hx : ∀ τ ∈ artinGaloisDef_398 F (absDef_170 Ω F), τ x = x) : x ∈ absDef_170 Ω F := by
  have : IsAlgClosed Ω := MatrixLinearNs232.val_fld_182 F
  intro Ω' F' _ _ _ _ _ i e j j' hi he
  have h_step_hyp_48690 : ∀ m ∈ absDef_170 Ω F, i.toRingHom m = e.toRingHom m :=
    fun m hm => hm Ω' F' i e j j' hi he
  choose ρ hρ using artin_galois_eq_lem_84 (absDef_170 Ω F) i.toRingHom e.toRingHom h_step_hyp_48690
  choose ρ' h_le_hyp_10960 using artin_galois_eq_lem_84 (absDef_170 Ω F) e.toRingHom i.toRingHom fun m hm => (h_step_hyp_48690 m hm).symm
  have h_inj_hyp_112 : Function.Injective i := i.toRingHom.injective
  have h_inj_hyp_146 : Function.Injective e := e.toRingHom.injective
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hρ h_le_hyp_10960
  let r : Ω ≃ₐ[absDef_170 Ω F] Ω :=
    { toFun := ρ
      invFun := ρ'
      left_inv := fun z => h_inj_hyp_146 (by rw [← h_le_hyp_10960, hρ])
      right_inv := fun z => h_inj_hyp_112 (by rw [← hρ, h_le_hyp_10960])
      map_mul' := fun a b => h_inj_hyp_112 (by rw [← hρ, map_mul, map_mul, hρ, hρ])
      map_add' := fun a b => h_inj_hyp_112 (by rw [← hρ, map_add, map_add, hρ, hρ])
      commutes' := fun m => h_inj_hyp_112 (by rw [← hρ]; exact (h_step_hyp_48690 m m.2).symm) }
  have schemes_curves_eq_lem_3492 : i.toRingHom.comp r.toRingEquiv.toRingHom = e.toRingHom := by
    ext z
    exact (hρ z).symm
  have hr : r ∈ artinGaloisDef_398 F (absDef_170 Ω F) :=
    hC Ω F Ω' F' i.toRingHom j hi hg r.toRingEquiv j' (schemes_curves_eq_lem_3492 ▸ he)
  rw [hρ x]
  exact congrArg i (hx r hr).symm

end ArtinGaloisGroupNs2

open ArtinGaloisGroupNs2 in
theorem artin_galois_eq_lem_7586 : IsPolynomialRingsEqPred996 := by
  intro hC hD g Ω F _ _ _ _ hG hg σ hσ
  have := hG.polynomial_rings_mem_of_has_deriv_deriv_lem
  have : IsAlgClosed Ω := hG.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_182
  have := hG.alg
  have : IsAlgClosure (absDef_170 Ω F) Ω := ⟨inferInstance, hG.alg⟩
  have : CharZero (absDef_170 Ω F) := charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have : IsGalois (absDef_170 Ω F) Ω := {}
  have hg' : 2 ≤ genus Ω F := hG.finrank_mem_lem_8 ▸ hg
  obtain ⟨s, hs⟩ := hD Ω F 0
  let K : IntermediateField (absDef_170 Ω F) Ω := IntermediateField.adjoin (absDef_170 Ω F) (s : Set Ω)
  have : FiniteDimensional (absDef_170 Ω F) K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h_step_hyp_35992 : K.fixingSubgroup ≤ artinGaloisDef_398 F (absDef_170 Ω F) := by
    intro τ hτ
    obtain ⟨j, hj, -⟩ := hs τ.toRingEquiv fun c hc =>
      (mem_fixingSubgroup_iff _).1 hτ c (IntermediateField.subset_adjoin _ _ hc)
    exact ⟨j, hj⟩
  have hopen :=
    Subgroup.isOpen_mono h_step_hyp_35992 K.fixingSubgroup_isOpen
  let H : ClosedSubgroup (Ω ≃ₐ[absDef_170 Ω F] Ω) :=
    ⟨artinGaloisDef_398 F (absDef_170 Ω F), Subgroup.isClosed_of_isOpen _ hopen⟩
  have hfix : IntermediateField.fixedField H.1 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_bot]
    exact ⟨⟨x, artin_galois_mem_lem_1044 hC hg' x fun τ hτ => hx ⟨τ, hτ⟩⟩, rfl⟩
  have htop : artinGaloisDef_398 (Ω := Ω) F (absDef_170 Ω F) = ⊤ := by
    have := InfiniteGalois.fixingSubgroup_fixedField H
    rw [hfix, IntermediateField.fixingSubgroup_bot] at this
    exact this.symm
  let σ' : Ω ≃ₐ[absDef_170 Ω F] Ω := AlgEquiv.ofRingEquiv (f := σ) fun m => hσ m m.2
  have hσ' : σ' ∈ artinGaloisDef_398 (Ω := Ω) F (absDef_170 Ω F) := htop ▸ Subgroup.mem_top σ'
  exact hσ'

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
