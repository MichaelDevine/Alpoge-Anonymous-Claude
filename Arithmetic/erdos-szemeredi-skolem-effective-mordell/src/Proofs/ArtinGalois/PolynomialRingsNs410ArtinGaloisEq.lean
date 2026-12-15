import Proofs.SchemesCurves.PolynomialRingsNs410SchemesCurvesNs44
import Proofs.ArtinGalois.PolynomialRingsNs410Congr
import Proofs.WittSubspace.PolynomialRingsNs410MatrixLinearEq
import Proofs.SchemesCurves.PolynomialRingsNs410SchemesCurvesEq
import Proofs.SchemesCurves.PolynomialRingsNs410SchemesCurvesNe
import Proofs.SchemesCurves.PolynomialRingsNs410SchemesCurvesEqPart2
import Proofs.WittSubspace.PolynomialRingsNs410CoeffEq6
import Proofs.SchemesCurves.PolynomialRingsNs410SchemeLePred10
import Proofs.SchemesCurves.PolynomialRingsNs410SubmoduleEqMvpoly
import Proofs.ArtinGalois.ArtinGaloisNs674GaloisFinrankExists

namespace PolynomialRingsNs410

open CategoryTheory AlgebraicGeometry Limits MvPolynomial ArtinGaloisNs790 SchemesCurvesNs36 MonoidalCategory CartesianMonoidalCategory
section
variable {k Ω G ι : Type} [Field k] [Field Ω] {e : k →+* Ω} [AddCommGroup G] {x : G → ι → Ω}
  {X : Over (Spec (.of k))} {c : SchemesCurvesNs6 X ι} {θ : (spec e ⟶ X) ≃ G} (h₁ : ∀ P, c.ArtinGaloisNs1958 P.left (x (θ P)))
include h₁

end

section
variable {k : AlgClosureLoc10} {G ι : Type} [AddCommGroup G] {x : G → ι → AlgebraicNumbers} {X : Over (Spec (.of k))}
  {c : SchemesCurvesNs6 X ι} {θ : (spec (algebraMap k AlgebraicNumbers) ⟶ X) ≃ G} (h₁ : ∀ P, c.ArtinGaloisNs1958 P.left (x (θ P)))
include h₁

theorem artin_galois_eq_zero_lem_978 (h0 : x 0 ≠ 0)
    (matrix_linear_le_lem_2338 : ∀ g : CoreArithmeticNs92 k, ∃ u : AlgebraicNumbers, u ≠ 0 ∧ (fun i => g.1 (x 0 i)) = u • x 0) :
    ∃ z : 𝟙_ (Over (Spec (.of k))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have m : ∀ i, x 0 i / x 0 j ∈ k := fun i => by
    have := ArtinGaloisNs674.galois_finrank_exists_lem_2 ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    obtain ⟨u, u0, hu⟩ := matrix_linear_le_lem_2338 ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    rw [map_div₀]
    exact (congrArg₂ (· / ·) (congrFun hu i) (congrFun hu j)).trans (mul_div_mul_left _ _ u0)
  have a := h₁ (θ.symm 0)
  rw [Equiv.apply_symm_apply] at a
  obtain ⟨Q, -, hQ⟩ := SchemesCurvesNs6.ArtinGaloisNs1958.core_arithmetic_prop_lem_28 c (RingHom.id k) (algebraMap k AlgebraicNumbers) (P := θ.symm 0)
    (x := fun i => ⟨_, m i⟩) (a.smul.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
      simp [div_eq_inv_mul, Units.smul_def]⟩)
  have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
  refine ⟨Over.homMk Q.left w, ?_⟩
  rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
    Equiv.apply_symm_apply]

end

theorem SchemesCurvesNs44.artin_galois_exists_lem_20 {k : AlgClosureLoc10} {G ι : Type} [Finite ι] [AddCommGroup G] [DistribMulAction (CoreArithmeticNs92 k) G]
    {x : G → ι → AlgebraicNumbers} (h : SchemesCurvesNs44 k x)
    (law : CoreArithmeticNs134 (RingHom.id AlgebraicNumbers) (fun (a : G × G) (j : Fin 2) => x (![a.1, a.2] j))
      fun a => x (a.1 - a.2)) : ∃ (A : SchemesCurvesNs602 k) (c : SchemesCurvesNs6 A.X ι) (θ : CoreArithmeticNs1034 A ≃+ G),
      (∀ (g : CoreArithmeticNs92 k) P, θ (g • P) = g • θ P) ∧ (∀ P, c.ArtinGaloisNs1958 P.artinGaloisDef_16 (x (θ P))) ∧
      ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : ArtinGaloisNs1088 A e, c.ArtinGaloisNs1958 P.artinGaloisDef_16 y) ↔ ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k AlgebraicNumbers) (x a) p = 0) → eval₂ e y p = 0) := by
  obtain ⟨X, _, _, c, θ, h₁, h₂⟩ := h.mvpoly_poly_iff_lem_128
  have key : ∀ (P : spec (algebraMap k AlgebraicNumbers) ⟶ X) a, c.ArtinGaloisNs1958 P.left (x a) → θ P = a := fun P a ha => by
    obtain ⟨u, hu⟩ := ha.smul.1 (h₁ P)
    exact h.inj _ _ u hu
  have matrix_linear_le_lem_2338 : ∀ (g : CoreArithmeticNs92 k) a, ∃ u : AlgebraicNumbers, u ≠ 0 ∧ (fun i => g.1 (x a i)) = u • x (g • a) :=
    fun g a => (h.smul g a).imp fun u hu => ⟨fun z => h.ne a (funext fun i => by
      simpa [z] using congrFun hu i), hu⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := schemes_curves_finite_lem X X
  obtain ⟨_, _⟩ := schemes_curves_finite_lem (X ⊗ X) X
  have mvpolyPolySumDef_62 : ∀ (T : Over (Spec (.of k))) [LocallyOfFiniteType T.hom],
      IsClosedSchemeExistsPred ((·.left) '' (Set.univ : Set (spec (algebraMap k AlgebraicNumbers) ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact ideal_mem_of_mvpoly_poly_lem _ T
  have matrix_linear_le_lem_2468 := law.core_arithmetic_prop_lem_28 k fun g a => ⟨(g⁻¹ • a.1, g⁻¹ • a.2), fun j => by
    fin_cases j
    · simpa using matrix_linear_le_lem_2338 g (g⁻¹ • a.1)
    · simpa using matrix_linear_le_lem_2338 g (g⁻¹ • a.2), by
    simpa [← smul_sub] using h.smul g (g⁻¹ • (a.1 - a.2))⟩
  obtain ⟨s, hs⟩ := artin_galois_eq_lem_14 c (mvpolyPolySumDef_62 (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (schemes_curves_le_lem_372 h₁ ![fst X X, snd X X] matrix_linear_le_lem_2468 P.1).imp fun _ a => a.imp fun _ b => ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ := artin_galois_eq_zero_lem_978 h₁ (h.ne 0) fun g => by simpa using matrix_linear_le_lem_2338 g 0
  obtain ⟨grp, hg⟩ := schemes_curves_eq_lem_4054 θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => inj_eq_of_mvpoly_poly_lem (mvpolyPolySumDef_62 X) fun P _ => e P) fun f g e => inj_eq_of_mvpoly_poly_lem (mvpolyPolySumDef_62 _) fun P _ => e P
  refine ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨θ, hg⟩, fun g P => key _ _ ?_, h₁, h₂⟩
  obtain ⟨u, u0, hu⟩ := matrix_linear_le_lem_2338 g (θ P)
  refine ((h₁ P).map c (g.1 : AlgebraicNumbers →+* AlgebraicNumbers)).smul.2 ⟨(Units.mk0 u u0)⁻¹, ?_⟩
  exact (eq_inv_smul_iff.2 hu.symm)

end PolynomialRingsNs410
