import Proofs.Scheme.SchemeMvpolyIdeal7
import Proofs.Scheme.SchemeMvpolySubmoduleEq3

namespace AuxNs4536.AuxNs1624

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial AuxNs3019.AuxNs3294

noncomputable section

namespace AuxNs1436

theorem iff_of_scheme_lem_4 {X : Scheme} (x : X) (U : X.Opens) : x ∈ U ↔ ⊤ ≤ X.fromSpecResidueField x ⁻¹ᵁ U := by
  constructor
  · intro h s _
    change (X.fromSpecResidueField x) s ∈ U
    rwa [Scheme.fromSpecResidueField_apply]
  · intro h
    obtain ⟨s⟩ : Nonempty (Spec (X.residueField x)) := inferInstanceAs (Nonempty (PrimeSpectrum _))
    have hs := h (show s ∈ (⊤ : (Spec (X.residueField x)).Opens) from trivial)
    change (X.fromSpecResidueField x) s ∈ U at hs
    rwa [Scheme.fromSpecResidueField_apply] at hs

variable {K : aux_decl_563} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : AuxNs1624 K}
  {T : AuxNs3260 ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.aux_sym_3628 R ≃+ Additive (Over.mk (schemeRingHomDef_27 (algebraMap K R)) ⟶ G.X)}
  (hψ : AuxNs5742 T ψ)

omit hψ in
theorem scheme_alg_hom_iff_lem (x : G.X.left) : ∃ (L : Type) (_ : Field L) (_ : Algebra K L)
    (f : Spec (.of L) ⟶ G.X.left), f ≫ G.X.hom = schemeRingHomDef_27 (algebraMap K L) ∧
      ∀ U : G.X.left.Opens, x ∈ U ↔ ⊤ ≤ f ⁻¹ᵁ U :=
  ⟨G.X.left.residueField x, inferInstance,
    RingHom.toAlgebra (Spec.preimage (G.X.left.fromSpecResidueField x ≫ G.X.hom)).hom,
    G.X.left.fromSpecResidueField x, (Spec.map_preimage _).symm, iff_of_scheme_lem_4 x⟩

theorem i_sup_eq_lem_60 : ⨆ j : {j // T.AuxStruct170 j}, auxDef_12275 hψ j.1 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨L, _, _, f, hK, hmem⟩ := scheme_alg_hom_iff_lem (G := G) x
  have hP := eq_of_scheme_alg_hom_lem_2 (ψ := ψ) f hK
  obtain ⟨j, y, hy⟩ := T.cover (auxDef_6660 (ψ := ψ) f hK)
  have h := (aux_iff_lem_2100 hψ _ j).2 ⟨y, hy⟩
  rw [hP] at h
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨j, T.aux_sym_4741 hy⟩, (hmem _).2 h⟩

variable {j : Fin (r + 1)} (hj : T.AuxStruct170 j)

theorem aux_eq_lem_15438 {i : Fin (r + 1)} (hi : T.AuxStruct170 i) :
    auxDef_12275 hψ j ⊓ auxDef_12275 hψ i = G.X.left.basicOpen (aux_sym_177 hψ hj i) := by
  ext x
  obtain ⟨L, _, _, f, hK, hmem⟩ := scheme_alg_hom_iff_lem (G := G) x
  have hP := eq_of_scheme_alg_hom_lem_2 (ψ := ψ) f hK
  rw [SetLike.mem_coe, SetLike.mem_coe, TopologicalSpace.Opens.mem_inf, hmem, hmem, hmem, ← hP]
  constructor
  · rintro ⟨hxj, hxi⟩
    exact (aux_iff_lem_2090 hxj _).2 ((aux_iff_lem_179 hψ hj hi _ hxj).1 hxi)
  · intro hx
    have hxj : ⊤ ≤ _ ⁻¹ᵁ auxDef_12275 hψ j := 
      hx.trans (Scheme.Hom.preimage_mono _ (G.X.left.basicOpen_le (aux_sym_177 hψ hj i)))
    exact ⟨hxj, (aux_iff_lem_179 hψ hj hi _ hxj).2 ((aux_iff_lem_2090 hxj _).1 hx)⟩

theorem eq_of_scheme_lem_223 {i : Fin (r + 1)} (hi : T.AuxStruct170 i) {R : Type} [CommRing R]
    (P : Spec (.of R) ⟶ G.X.left) (h_i : ⊤ ≤ P ⁻¹ᵁ auxDef_12275 hψ i) (h_step_42108 : ⊤ ≤ P ⁻¹ᵁ auxDef_12275 hψ j)
    (l : Fin (r + 1)) : aux_sym_42 P _ (aux_sym_177 hψ hj l) = aux_sym_42 P _ (aux_sym_177 hψ hj i) * aux_sym_42 P _ (aux_sym_177 hψ hi l) := by
  letI : Algebra K R := (Spec.preimage (P ≫ G.X.hom)).hom.toAlgebra
  have hK : P ≫ G.X.hom = schemeRingHomDef_27 (algebraMap K R) := (Spec.map_preimage _).symm
  have hP := eq_of_scheme_alg_hom_lem_2 (ψ := ψ) P hK
  have h_step_36142 := aux_lem_7192 hψ hj (auxDef_6660 (ψ := ψ) P hK) (by rw [hP]; exact h_step_42108)
  have h_step_55760 := aux_lem_7192 hψ hi (auxDef_6660 (ψ := ψ) P hK) (by rw [hP]; exact h_i)
  rw [hP] at h_step_36142 h_step_55760
  exact congrFun (T.fld_2793 h_step_36142 h_step_55760) l

omit hj in
def aux_sym_10633 : G.AuxNs6103 (r + 1) where
  AuxStruct170 := T.AuxStruct170
  domain j := auxDef_12275 hψ j.1
  ratio j := aux_sym_177 hψ j.2
  affine j := aux_lem_1582 j.2 hψ
  cover := i_sup_eq_lem_60 hψ
  aux_sym_6992 j := aux_sym_6992 hψ j.2
  inf_eq i j := aux_eq_lem_15438 hψ j.2 i.2
  ratio_mul _ _ P i j l hi hj := eq_of_scheme_lem_223 hψ j.2 i.2 P hi hj l
  generate j s := by
    obtain ⟨p, hp⟩ := aux_lem_26475 hψ j.2 s
    exact ⟨p, fun R _ e P h => hp R e P.left (Over.w P) h⟩

omit hj in
theorem aux_sym_6230 (P : T.aux_sym_3628 aux_sym_335) (y : Fin (r + 1) → aux_sym_335) :
    T.AuxNs346 P y ↔ (aux_sym_10633 hψ).AuxNs5668 (ψ aux_sym_335 P).toMul y := by
  constructor
  · rintro ⟨j, hy, hat⟩
    have hj := T.aux_sym_4741 hat
    have h := (aux_iff_lem_2100 hψ P j).2 ⟨_, hat⟩
    refine ⟨⟨j, hj⟩, h, hy, fun i => ?_⟩
    have e := congrFun (T.fld_2793 hat (aux_lem_7192 hψ hj P h)) i
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [inv_mul_cancel₀ hy, _root_.one_mul] at e
    change y i = y j * aux_sym_42 _ _ (aux_sym_177 hψ hj i)
    rw [← e, ← _root_.mul_assoc, mul_inv_cancel₀ hy, _root_.one_mul]
  · rintro ⟨⟨j, hj⟩, h, hy, aux_sym_6589⟩
    refine ⟨j, hy, ?_⟩
    convert aux_lem_7192 hψ hj P h using 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [aux_sym_6589 i, ← _root_.mul_assoc, inv_mul_cancel₀ hy, _root_.one_mul]
    rfl

end AuxNs1436

open AuxNs1436 in
theorem aux_lem_24084 : AuxNs1436 := by
  intro K G r κ ρ T ψ hψ
  exact ⟨⟨aux_sym_10633 hψ, fun _ => Iff.rfl, aux_sym_6230 hψ⟩, mvpoly_aeval_iff_lem_8 hψ⟩

end

end AuxNs4536.AuxNs1624
