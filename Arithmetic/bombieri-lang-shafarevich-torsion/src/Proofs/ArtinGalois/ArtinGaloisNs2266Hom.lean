import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.ArtinGalois.CoreArithmeticNs1124ArtinGaloisEqPart2
import Proofs.MatrixLinear.ArtinGaloisNs1562MatrixLinearMvpoly
import Proofs.MatrixLinear.MatrixLinearNs1860IrredStruct2

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.CoreArithmeticNs1124.ArtinGaloisNs2266
open IntermediateField Set GT UniformBounds
open UniformBounds.CoreArithmeticNs1124 (artin_galois_eq_lem_6186 artin_galois_eq_lem_1750)
variable {k Ω R : Type} [Field k] [Field Ω] [Field R]

theorem hom {W : Type} [Field W] [Algebra k W] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] (j : W →ₐ[k] R) (b : PolynomialRingsNs1702 Ω R) (S : Finset W) :
    Nonempty (Algebra.adjoin k (S : Set W) →ₐ[k] Ω) := by
  classical
  obtain ⟨T, t⟩ : ∃ T : Finset R, ∀ s ∈ S, j s ∈ T := ⟨S.image j, fun _ => Finset.mem_image_of_mem j⟩
  obtain ⟨φ⟩ := b T
  have l : Algebra.adjoin k (S : Set W) ≤ ((Algebra.adjoin Ω (T : Set R)).restrictScalars k).comap j := Algebra.adjoin_le fun s h => Algebra.subset_adjoin (R := Ω) (s := (T : Set R)) (t s h)
  obtain ⟨f, e⟩ : ∃ f : Algebra.adjoin k (S : Set W) →+* Algebra.adjoin Ω (T : Set R), ∀ c, f (algebraMap k _ c) = algebraMap Ω _ (algebraMap k Ω c) :=
    ⟨(j.toRingHom.comp (algebraMap _ W)).codRestrict _ fun x => l x.2, fun c => Subtype.ext ((j.commutes c).trans (IsScalarTower.algebraMap_apply k Ω R c))⟩
  exact ⟨⟨φ.toRingHom.comp f, fun c => (congrArg φ (e c)).trans (φ.commutes _)⟩⟩

theorem mvpoly_poly_exists_of_ideal_prime_lem (pow : ArtinGaloisStruct596) (sum_le_lem_864 : IsArtinGaloisExistsPred374) [CharZero k] [CharZero Ω] [Algebra k Ω] [Algebra Ω R]
    (matrixLinearDef_486 : ∀ (W : Type) [Field W] [Algebra k W], GeneralType k W → (∀ S : Finset W, Nonempty (Algebra.adjoin k (S : Set W) →ₐ[k] Ω)) → Algebra.IsAlgebraic k W)
    (b : PolynomialRingsNs1702 Ω R) (g : GeneralType Ω R) : Algebra.IsAlgebraic Ω R := by
  let _ : Algebra k R := ((algebraMap Ω R).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω R := .of_algebraMap_eq' rfl
  obtain ⟨n, h⟩ := sum_le_lem_864 k Ω R (artin_galois_eq_lem_1750 b) g
  obtain ⟨L, _, _, ι, p⟩ := pow.1 Ω R g.1 (Fin (n + 1))
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨W, IsConvexMeasureExistsPred54, al⟩ := h (n + 1) n.le_succ L ι p
  have w := matrixLinearDef_486 W IsConvexMeasureExistsPred54 (hom W.val ((pow.2 Ω R g.1 (artin_galois_eq_lem_1750 b) L _ ι p).2.2.1 b))
  have := isAlgebraic_adjoin (K := Ω) (S := (W : Set L)) fun x m => (((w.1 ⟨x, m⟩).algHom W.val).tower_top Ω).isIntegral
  have := Algebra.IsAlgebraic.trans Ω (adjoin Ω (W : Set L)) L
  exact .of_injective (ι 0) (ι 0).injective

theorem artin_galois_eq_lem_374 (polynomial_rings_eq_lem_4332 : UniformPoints2.IsPolynomialRingsExistsPred454) (lc : UniformPoints2.MatrixLinearNs748) (pow : ArtinGaloisStruct596) (sum_le_lem_864 : IsArtinGaloisExistsPred374) [CharZero Ω] [Algebra Ω R] {E : ℕ → ℕ} (a : UniformPoints2.Lang Ω E) (b : PolynomialRingsNs1702 Ω R) :
    CoreArithmeticNs184 Ω R ∧ ∀ C : IntermediateField Ω R, GeneralType Ω C → C = ⊥ := by
  refine ⟨artin_galois_eq_lem_1750 b, fun C g => eq_bot_iff.2 fun x m => artin_galois_eq_lem_1750 b x (((mvpoly_poly_exists_of_ideal_prime_lem (k := ℚ) pow sum_le_lem_864 (fun W _ i => ?_) (artin_galois_eq_lem_6186 C.val b) g).1 ⟨x, m⟩).algHom C.val)⟩
  have := charZero_of_injective_algebraMap (algebraMap ℚ W).injective
  obtain rfl := Subsingleton.elim i DivisionRing.toRatAlgebra
  exact fun g h => lc E W g (polynomial_rings_eq_lem_4332 E W Ω h a)

theorem _root_.UniformPoints2.CoreArithmeticNs1124.artin_galois_eq_lem_7980 (polynomial_rings_eq_lem_4332 : UniformPoints2.IsPolynomialRingsExistsPred454) (lc : UniformPoints2.MatrixLinearNs748) (pow : UniformBounds.ArtinGaloisStruct596) (sub : UniformBounds.IsMatrixLinearEqPred912) (galois_mem_lem_4 : UniformBounds.CoreArithmeticNs4000) (sum_le_lem_864 : UniformBounds.IsArtinGaloisExistsPred374) : UniformPoints2.IsSubmoduleExistsPred106 := by
  intro E Ω F L _ _ _ _ _ _ _ _ ac pt U hU ν _ ξ top h W gt
  obtain ⟨K, M, _, _, _, _, _, _, j, C, φ, fg, pc, hl, hφ⟩ := MatrixLinearNs1860.ideal_exists_of_prime_lem U hU ξ top h
  obtain ⟨j', h1, h2⟩ := ArtinGaloisNs1562.matrix_linear_eq_of_lin_indep_lem_6 j hl C
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨φ'⟩ : Nonempty (L →ₐ[F] adjoin F (j '' C)) := ⟨φ.codRestrict (adjoin F (j '' C)).toSubalgebra hφ⟩
  have s := artin_galois_eq_lem_374 polynomial_rings_eq_lem_4332 lc pow sum_le_lem_864 pt pc
  have t : adjoin F (range (W.equivMap φ' : W →ₐ[F] W.map φ')) = ⊤ :=
    top_le_iff.1 fun a _ => subset_adjoin F _ ((W.equivMap φ').surjective a)
  have g' : GeneralType F (W.map φ') := sub F F (W.map φ') W _ gt (ArtinGaloisNs1562.matrix_linear_prop_lem_232 _ t gt.1) (ArtinGaloisNs1562.matrix_linear_eq_lem_10552 _ t)
  obtain ⟨C', g, le⟩ := galois_mem_lem_4 Ω F _ C j' ac (ArtinGaloisNs1562.matrix_linear_eq_lem_7468 C fg) s.1 ⟨h1, h2⟩ _ g'
  rw [s.2 C' g] at le
  have b : adjoin F (j' '' (⊥ : IntermediateField Ω C)) ≤ ⊥ := adjoin_le_iff.2 (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, rfl⟩ := mem_bot.1 ha
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply Ω F]
    exact IntermediateField.algebraMap_mem _ _)
  refine le_bot_iff.1 fun w hw => ?_
  obtain ⟨c, e⟩ := mem_bot.1 (b (le ⟨w, hw, rfl⟩))
  exact mem_bot.2 ⟨c, φ'.injective ((φ'.commutes c).trans e)⟩

end UniformPoints2.CoreArithmeticNs1124.ArtinGaloisNs2266
