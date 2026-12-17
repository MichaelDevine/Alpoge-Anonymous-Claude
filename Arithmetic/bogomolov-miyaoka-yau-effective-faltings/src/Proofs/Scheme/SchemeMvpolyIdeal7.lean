import Proofs.Scheme.SchemeMvpolyAlgHom

namespace AuxNs4536.AuxNs1624

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial AuxNs3019.AuxNs3294

noncomputable section

namespace AuxNs1436

variable {K : aux_decl_563} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : AuxNs1624 K}
  {T : AuxNs3260 ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.aux_sym_3628 R ≃+ Additive (Over.mk (schemeRingHomDef_27 (algebraMap K R)) ⟶ G.X)}
  (hψ : AuxNs5742 T ψ) {j : Fin (r + 1)} (hj : T.AuxStruct170 j)

def aux_sym_391 : K →+* Γ(G.X.left, auxDef_12275 hψ j) :=
  (Spec.preimage ((aux_lem_1582 hj hψ).fromSpec ≫ G.X.hom)).hom

theorem aux_eq_lem_7549 :
    (aux_lem_1582 hj hψ).fromSpec ≫ G.X.hom = schemeRingHomDef_27 (aux_sym_391 hψ hj) :=
  (Spec.map_preimage _).symm

theorem eq_of_scheme_ring_hom_lem_2 {R : Type} [CommRing R] (e : K →+* R) (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = schemeRingHomDef_27 e) (h : ⊤ ≤ P ⁻¹ᵁ auxDef_12275 hψ j) : (aux_sym_6692 h).comp (aux_sym_391 hψ hj) = e := by
  rw [← aux_eq_lem_9008 (aux_lem_1582 hj hψ) h, Category.assoc, aux_eq_lem_7549] at hP
  simp only [schemeRingHomDef_27, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at hP
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hP)

theorem aux_lem_4793 : ∃ x : Fin (r + 1) → Γ(G.X.left, auxDef_12275 hψ j),
    letI := (aux_sym_391 hψ hj).toAlgebra
    T.aux_sym_6738 (auxDef_6660 (ψ := ψ) (aux_lem_1582 hj hψ).fromSpec (aux_eq_lem_7549 hψ hj)) j x := by
  letI := (aux_sym_391 hψ hj).toAlgebra
  refine (aux_iff_lem_2100 hψ _ j).1 ?_
  rw [eq_of_scheme_alg_hom_lem_2, (aux_lem_1582 hj hψ).fromSpec_preimage_self]

def aux_sym_177 : Fin (r + 1) → Γ(G.X.left, auxDef_12275 hψ j) := (aux_lem_4793 hψ hj).choose

theorem aux_sym_6992 : aux_sym_177 hψ hj j = 1 :=
  letI := (aux_sym_391 hψ hj).toAlgebra
  (T.aux_sym_4737 (aux_lem_4793 hψ hj).choose_spec).1

theorem aux_lem_7192 {R : Type} [CommRing R] [Algebra K R] (P : T.aux_sym_3628 R)
    (h : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ auxDef_12275 hψ j) :
    T.aux_sym_6738 P j fun i => aux_sym_42 (ψ R P).toMul.left _ (aux_sym_177 hψ hj i) := by
  letI := (aux_sym_391 hψ hj).toAlgebra
  have e₁ := aux_eq_lem_9008 (aux_lem_1582 hj hψ) h
  have hc := eq_of_scheme_ring_hom_lem_2 hψ hj (algebraMap K R) _ (Over.w (ψ R P).toMul) h
  let eK : Γ(G.X.left, auxDef_12275 hψ j) →ₐ[K] R := { aux_sym_6692 h with commutes' := fun a => congrArg (· a) hc }
  have ht : T.map eK (auxDef_6660 (ψ := ψ) _ (aux_eq_lem_7549 hψ hj)) = P :=
    aux_eq_lem_4812 (ψ := ψ) (by rw [hψ, eq_of_scheme_alg_hom_lem_2]; exact e₁)
  have := T.aux_sym_8828 eK (aux_lem_4793 hψ hj).choose_spec
  rw [ht] at this
  convert this using 2 with i
  exact aux_eq_lem_2738 h _

theorem ideal_aeval_eq_of_mvpoly_lem_8 {R : Type} [CommRing R] [Algebra K R] (x : Fin (r + 1) → R) (h₁ : x j = 1)
    (h : ∀ i, aeval x (ρ i) = 0) (q : MvPolynomial (Fin (r + 1)) K) :
    auxDef_10133 x h₁ h (Ideal.Quotient.mk _ q) = aeval x q :=
  Ideal.Quotient.lift_mk _ _ _

theorem mvpoly_eval_eq_lem_25 (s : Γ(G.X.left, auxDef_12275 hψ j)) :
    ∃ p : MvPolynomial (Fin (r + 1)) K, s = p.eval₂ (aux_sym_391 hψ hj) (aux_sym_177 hψ hj) := by
  letI := (aux_sym_391 hψ hj).toAlgebra
  have hU := aux_lem_1582 hj hψ
  have hat := (aux_lem_4793 hψ hj).choose_spec
  have e₁ := ring_hom_eq_lem_40 hj hψ hat
  rw [eq_of_scheme_alg_hom_lem_2] at e₁
  have e₂ := aux_eq_lem_9008 hU (aux_le_lem_5432 hj hψ)
  rw [← e₂, ← Category.assoc] at e₁
  have e₃ := (cancel_mono hU.fromSpec).1 (e₁.symm.trans (Category.id_comp _).symm)
  simp only [schemeRingHomDef_27, ← Spec.map_comp] at e₃
  rw [← Spec.map_id] at e₃
  have e₄ := congrArg CommRingCat.Hom.hom (Spec.map_injective e₃)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (aux_sym_6692 (aux_le_lem_5432 hj hψ) s)
  refine ⟨p, ?_⟩
  refine (RingHom.congr_fun e₄ s).symm.trans ?_
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rw [← hp, AlgHom.coe_toRingHom, ideal_aeval_eq_of_mvpoly_lem_8]
  rfl

theorem aux_lem_26475 (s : Γ(G.X.left, auxDef_12275 hψ j)) :
    ∃ p : MvPolynomial (Fin (r + 1)) K, ∀ (R : Type) [CommRing R] (e : K →+* R) (P : Spec (.of R) ⟶ G.X.left),
      P ≫ G.X.hom = schemeRingHomDef_27 e → ∀ h : ⊤ ≤ P ⁻¹ᵁ auxDef_12275 hψ j,
        aux_sym_42 P _ s = p.eval₂ e fun i => aux_sym_42 P _ (aux_sym_177 hψ hj i) := by
  obtain ⟨p, rfl⟩ := mvpoly_eval_eq_lem_25 hψ hj s
  refine ⟨p, fun R _ e P hP h => ?_⟩
  rw [aux_eq_lem_2738 h, eval₂_comp_left, eq_of_scheme_ring_hom_lem_2 hψ hj e P hP h]
  congr 1
  funext i
  exact (aux_eq_lem_2738 h _).symm

include hj in
theorem aux_iff_lem_179 {i : Fin (r + 1)} (hi : T.AuxStruct170 i) {R : Type} [CommRing R] [Algebra K R]
    (P : T.aux_sym_3628 R) (h : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ auxDef_12275 hψ j) :
    ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ auxDef_12275 hψ i ↔ IsUnit (aux_sym_42 (ψ R P).toMul.left _ (aux_sym_177 hψ hj i)) := by
  have aux_sym_6589 := aux_lem_7192 hψ hj P h
  rw [aux_iff_lem_2100]
  constructor
  · rintro ⟨y, hy⟩
    have e := congrFun (T.fld_2793 aux_sym_6589 hy) j
    rw [(T.aux_sym_4737 aux_sym_6589).1, Pi.smul_apply, smul_eq_mul] at e
    exact IsUnit.of_mul_eq_one _ e.symm
  · rintro ⟨u, hu⟩
    refine ⟨_, T.smul hi aux_sym_6589 (u := ↑u⁻¹) ?_⟩
    rw [← hu, Units.inv_mul]

end AuxNs1436

end

end AuxNs4536.AuxNs1624
