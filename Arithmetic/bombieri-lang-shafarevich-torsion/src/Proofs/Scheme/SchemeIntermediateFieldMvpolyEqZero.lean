import Proofs.MvPolynomial.MvpolyRingHomAlgHomDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom12
import Proofs.MvPolynomial.MvpolyPolyFinrank11
import Proofs.Scheme.SchemeMvpolyPolyEqZero
import Proofs.Scheme.SchemeMvpolyRingHomNeZero
import Proofs.Scheme.SchemeMvpolyIdealEq3
import Proofs.MvPolynomial.MvpolyRingHomFinset4
import Proofs.Scheme.SchemeMvpolyRingHom2
import Proofs.MvPolynomial.MvpolyAlgHomFinsetNonempty
import Proofs.Galois.GaloisIntermediateFieldNumberField16

namespace aux_sym_1701

open CategoryTheory AlgebraicGeometry Limits MvPolynomial AuxNs1944 AuxNs372 MonoidalCategory CartesianMonoidalCategory
section
variable {k Ω G ι : Type} [Field k] [Field Ω] {e : k →+* Ω} [AddCommGroup G] {x : G → ι → Ω}
  {X : Over (Spec (.of k))} {c : AuxStruct9 X ι} {θ : (spec e ⟶ X) ≃ G} (h₁ : ∀ P, c.aux_sym_6738 P.left (x (θ P)))
include h₁

end

section
variable {k : AuxStruct297} {G ι : Type} [AddCommGroup G] {x : G → ι → aux_sym_4014} {X : Over (Spec (.of k))}
  {c : AuxStruct9 X ι} {θ : (spec (algebraMap k aux_sym_4014) ⟶ X) ≃ G} (h₁ : ∀ P, c.aux_sym_6738 P.left (x (θ P)))
include h₁

theorem scheme_eq_zero_lem_4 (h0 : x 0 ≠ 0)
    (aux_sym_10448 : ∀ g : AuxNs181 k, ∃ u : aux_sym_4014, u ≠ 0 ∧ (fun i => g.1 (x 0 i)) = u • x 0) :
    ∃ z : 𝟙_ (Over (Spec (.of k))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have m : ∀ i, x 0 i / x 0 j ∈ k := fun i => by
    have := aux_sym_2246.aux_sym_2496 ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    obtain ⟨u, u0, hu⟩ := aux_sym_10448 ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    rw [map_div₀]
    exact (congrArg₂ (· / ·) (congrFun hu i) (congrFun hu j)).trans (mul_div_mul_left _ _ u0)
  have a := h₁ (θ.symm 0)
  rw [Equiv.apply_symm_apply] at a
  obtain ⟨Q, -, hQ⟩ := AuxStruct9.aux_sym_6738.aux_sym_188 c (RingHom.id k) (algebraMap k aux_sym_4014) (P := θ.symm 0)
    (x := fun i => ⟨_, m i⟩) (a.smul.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
      simp [div_eq_inv_mul, Units.smul_def]⟩)
  have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
  refine ⟨Over.homMk Q.left w, ?_⟩
  rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
    Equiv.apply_symm_apply]

end

theorem AuxNs461.aux_decl_447 {k : AuxStruct297} {G ι : Type} [Finite ι] [AddCommGroup G] [DistribMulAction (AuxNs181 k) G]
    {x : G → ι → aux_sym_4014} (h : AuxNs461 k x)
    (law : AuxNs263 (RingHom.id aux_sym_4014) (fun (a : G × G) (j : Fin 2) => x (![a.1, a.2] j))
      fun a => x (a.1 - a.2)) : ∃ (A : AuxNs4256 k) (c : AuxStruct9 A.X ι) (θ : AuxStruct92 A ≃+ G),
      (∀ (g : AuxNs181 k) P, θ (g • P) = g • θ P) ∧ (∀ P, c.aux_sym_6738 P.aux_decl_92 (x (θ P))) ∧
      ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : aux_sym_3628 A e, c.aux_sym_6738 P.aux_decl_92 y) ↔ ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k aux_sym_4014) (x a) p = 0) → eval₂ e y p = 0) := by
  obtain ⟨X, _, _, c, θ, h₁, h₂⟩ := h.scheme_mvpoly_iff_lem_4
  have key : ∀ (P : spec (algebraMap k aux_sym_4014) ⟶ X) a, c.aux_sym_6738 P.left (x a) → θ P = a := fun P a ha => by
    obtain ⟨u, hu⟩ := ha.smul.1 (h₁ P)
    exact h.inj _ _ u hu
  have aux_sym_10448 : ∀ (g : AuxNs181 k) a, ∃ u : aux_sym_4014, u ≠ 0 ∧ (fun i => g.1 (x a i)) = u • x (g • a) :=
    fun g a => (h.smul g a).imp fun u hu => ⟨fun z => h.ne a (funext fun i => by
      simpa [z] using congrFun hu i), hu⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := of_scheme_lem_21 X X
  obtain ⟨_, _⟩ := of_scheme_lem_21 (X ⊗ X) X
  have aux_sym_6281 : ∀ (T : Over (Spec (.of k))) [LocallyOfFiniteType T.hom],
      auxDef_4963 ((·.left) '' (Set.univ : Set (spec (algebraMap k aux_sym_4014) ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact aux_decl_413 _ T
  have aux_sym_11000 := law.aux_sym_188 k fun g a => ⟨(g⁻¹ • a.1, g⁻¹ • a.2), fun j => by
    fin_cases j
    · simpa using aux_sym_10448 g (g⁻¹ • a.1)
    · simpa using aux_sym_10448 g (g⁻¹ • a.2), by
    simpa [← smul_sub] using h.smul g (g⁻¹ • (a.1 - a.2))⟩
  obtain ⟨s, hs⟩ := aux_lem_83 c (aux_sym_6281 (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (le_of_scheme_lem_64 h₁ ![fst X X, snd X X] aux_sym_11000 P.1).imp fun _ a => a.imp fun _ b => ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ := scheme_eq_zero_lem_4 h₁ (h.ne 0) fun g => by simpa using aux_sym_10448 g 0
  obtain ⟨grp, hg⟩ := aux_eq_lem_16407 θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => aux_eq_lem_244 (aux_sym_6281 X) fun P _ => e P) fun f g e => aux_eq_lem_244 (aux_sym_6281 _) fun P _ => e P
  refine ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨θ, hg⟩, fun g P => key _ _ ?_, h₁, h₂⟩
  obtain ⟨u, u0, hu⟩ := aux_sym_10448 g (θ P)
  refine ((h₁ P).map c (g.1 : aux_sym_4014 →+* aux_sym_4014)).smul.2 ⟨(Units.mk0 u u0)⁻¹, ?_⟩
  exact (eq_inv_smul_iff.2 hu.symm)

end aux_sym_1701
