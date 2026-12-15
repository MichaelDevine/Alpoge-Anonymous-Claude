import Proofs.SchemesCurves.TorsionPointsIntegralExists
import Proofs.SchemesCurves.SchemesCurvesNs254ProdEq2

set_option autoImplicit false
namespace TorsionPoints.P.SchemesCurvesNs254
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative Limits MonoidalCategory
open CoreArithmeticNs2522 (SchemesCurvesNs684 ConvexMeasureNs60 IsInjEqPred4)
variable {K : Ground} {A B : AbelianVariety K} {e : Algebraic2 →+* ℂ} {g g' : ℕ} {F : SchemesCurvesNs684 (IsIntegralExistsPred A) e g} {F' : SchemesCurvesNs684 (IsIntegralExistsPred B) e g'}
  {φ : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A) →+ SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred B)} {a : Matrix (ConvexMeasureNs60 g') (ConvexMeasureNs60 g) ℤ}

theorem inj (A : AbelianVariety K) (e : Algebraic2 →+* ℂ) : Function.Injective (SchemesCurvesGaloisNs4.ArtinGaloisNs1088.map (IsIntegralExistsPred A) e rfl : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A) →+ _) :=
  SchemesCurvesNs36.inj_prop_lem_106 ⟨A.X, A.grp, A.proper, A.integral⟩ e rfl
theorem tor (h : CoreArithmeticNs918 F F' φ a) (n : ℕ+) (m : ConvexMeasureNs60 g → ℤ) : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n :=
  inj B e (by
    rw [h _ (fun i => m i / n) ((F.map_torsion _).trans (by simp)), F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc])
theorem card_eq_lem_12 (h : CoreArithmeticNs918 F F' φ a) {n : ℕ} (i : AbelianHeightsNs216 a n) {P : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A)} (z : φ P = 0) : n • P = 0 := by
  obtain ⟨-, b, hb⟩ := i
  obtain ⟨w, hw⟩ := F.val_fld_6328.surj (SchemesCurvesGaloisNs4.ArtinGaloisNs1088.map (IsIntegralExistsPred A) e rfl P)
  obtain ⟨x, rfl⟩ := F.val_fld_1082.2.2 w
  obtain ⟨m, hm⟩ := (F'.kernel _).1 ((h P x hw.symm).symm.trans (by rw [z, _root_.map_zero]))
  have e1 : IsAbsPropPred2 ℝ a *ᵥ x = fun i => (m i : ℝ) := F'.val_fld_1082.2.1 (hm.trans (by simp))
  have e2 : IsAbsPropPred2 ℝ b * IsAbsPropPred2 ℝ a = n • 1 := by
    have := congrArg (Int.castRingHom ℝ).mapMatrix hb
    rw [map_nsmul, _root_.map_one] at this
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans this
  have matrix_linear_eq_lem_9940 := congrArg (IsAbsPropPred2 ℝ b *ᵥ ·) e1
  simp only [mulVec_mulVec, e2, smul_mulVec, one_mulVec] at matrix_linear_eq_lem_9940
  refine inj A e ?_
  rw [map_nsmul, ← hw, ← map_nsmul, _root_.map_zero, F.kernel]
  refine ⟨b *ᵥ m, (mulVec_smul _ n _).symm.trans (congrArg _ (funext fun i => ?_))⟩
  simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun matrix_linear_eq_lem_9940 i)
theorem schemes_curves_eq_lem_3008 : specMap (RingHom.id Algebraic2) = 𝟙 _ := by simp [specMap]
theorem schemes_curves_eq_lem_290 {X : CategoryTheory.Over (Spec (.of Algebraic2))} (h1 : LocallyOfFiniteType X.hom) (h2 : AlgebraicGeometry.IsReduced X.left) (f f' : X ⟶ (IsPolynomialRingsExistsPred102 B).X)
    (h : ∀ P : CategoryTheory.Over.mk (specMap (RingHom.id Algebraic2)) ⟶ X, P ≫ f = P ≫ f') : f = f' := by
  have := B.proper
  have : IsSeparated (IsPolynomialRingsExistsPred102 B).X.hom := (inferInstance : IsSeparated (pullback.snd B.X.hom (specMap (algebraMap K Algebraic2))))
  exact CategoryTheory.Over.OverMorphism.ext (SchemesCurvesNs36.ArtinGaloisNs1956.schemes_curves_eq_of_scheme_lem_378 X.hom (IsPolynomialRingsExistsPred102 B).X.hom ((CategoryTheory.Over.w f).trans (CategoryTheory.Over.w f').symm) fun s hs =>
    congrArg (fun z : CategoryTheory.Over.mk (specMap (RingHom.id Algebraic2)) ⟶ (IsPolynomialRingsExistsPred102 B).X => z.left) (h (CategoryTheory.Over.homMk s (hs.trans schemes_curves_eq_lem_3008.symm))))
theorem schemes_curves_finite_of_scheme_lem {X S : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ S) (s : Spec (.of k) ⟶ S) (h1 : IsProper f) (h2 : GeometricallyIntegral f) :
    (LocallyOfFiniteType (pullback.snd f s) ∧ AlgebraicGeometry.IsReduced (pullback f s)) ∧
      LocallyOfFiniteType (pullback.fst (pullback.snd f s) (pullback.snd f s) ≫ pullback.snd f s) ∧
        AlgebraicGeometry.IsReduced (pullback (pullback.snd f s) (pullback.snd f s)) := by
  have : AlgebraicGeometry.IsIntegral (pullback f s) := GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have : AlgebraicGeometry.IsIntegral (pullback (pullback.snd f s) (pullback.snd f s)) := inferInstance
  exact ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩
theorem zmodZmodDef (A : AbelianVariety K) : (LocallyOfFiniteType (IsPolynomialRingsExistsPred102 A).X.hom ∧ AlgebraicGeometry.IsReduced (IsPolynomialRingsExistsPred102 A).X.left) ∧
    LocallyOfFiniteType ((IsPolynomialRingsExistsPred102 A).X ⊗ (IsPolynomialRingsExistsPred102 A).X).hom ∧ AlgebraicGeometry.IsReduced ((IsPolynomialRingsExistsPred102 A).X ⊗ (IsPolynomialRingsExistsPred102 A).X).left :=
  schemes_curves_finite_of_scheme_lem A.X.hom (specMap (algebraMap K Algebraic2)) A.proper A.integral
section
variable (u : CoreArithmeticNs1034 A ≃* PolynomialRingsNs1702 (RingHom.id _) (IsPolynomialRingsExistsPred102 A))
noncomputable def matrix_det_eq_lem (P : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A)) : PolynomialRingsNs1702 (RingHom.id _) (IsPolynomialRingsExistsPred102 A) := u P.hom
theorem matrix_linear_eq_of_submodule_lem_124 (P Q : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A)) : matrix_det_eq_lem u (P + Q) = matrix_det_eq_lem u P * matrix_det_eq_lem u Q := _root_.map_mul u P.hom Q.hom
theorem schemes_curves_eq_lem_3076 (n : ℕ) (P : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A)) : matrix_det_eq_lem u (n • P) = matrix_det_eq_lem u P ^ n := _root_.map_pow u P.hom n
theorem bij_eq_lem : matrix_det_eq_lem u 0 = 1 := _root_.map_one u
theorem bij_eq_lem_40 : Function.Bijective (matrix_det_eq_lem u) := u.bijective
theorem schemes_curves_exists_lem_310 (P : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A)) : (matrix_det_eq_lem u P).left ≫ pullback.snd A.X.hom (specMap (algebraMap K Algebraic2)) = 𝟙 _ :=
  (CategoryTheory.Over.w (matrix_det_eq_lem u P)).trans schemes_curves_eq_lem_3008
end
variable {u : CoreArithmeticNs1034 A ≃* PolynomialRingsNs1702 (RingHom.id _) (IsPolynomialRingsExistsPred102 A)} {u' : CoreArithmeticNs1034 B ≃* PolynomialRingsNs1702 (RingHom.id _) (IsPolynomialRingsExistsPred102 B)} (hu : IsSchemesCurvesEqPred360 u) (hu' : IsSchemesCurvesEqPred360 u')
include hu hu'
theorem artinGaloisDef_16 (h : IsInjEqPred4 φ) : ∃ f : IsPolynomialRingsExistsPred102 A ⟶ IsPolynomialRingsExistsPred102 B, ∀ P, matrix_det_eq_lem u P ≫ f.hom.hom = matrix_det_eq_lem u' (φ P) := by
  obtain ⟨m, h1, h2⟩ := h
  obtain ⟨f, hf⟩ : ∃ f : (IsPolynomialRingsExistsPred102 A).X ⟶ (IsPolynomialRingsExistsPred102 B).X, f.left ≫ pullback.fst B.X.hom (specMap (algebraMap K Algebraic2)) = m :=
    ⟨CategoryTheory.Over.homMk (pullback.lift m (pullback.snd _ _) h1) (pullback.lift_snd _ _ _), pullback.lift_fst _ _ _⟩
  subst hf
  have k : ∀ P, matrix_det_eq_lem u P ≫ f = matrix_det_eq_lem u' (φ P) := fun P => CategoryTheory.Over.OverMorphism.ext (pullback.hom_ext
    ((Category.assoc _ _ _).trans ((h2 P (matrix_det_eq_lem u P).left (hu P.hom) (schemes_curves_exists_lem_310 u P)).symm.trans (hu' (φ P).hom).symm))
    ((CategoryTheory.Over.w (matrix_det_eq_lem u P ≫ f)).trans (CategoryTheory.Over.w (matrix_det_eq_lem u' (φ P))).symm))
  obtain ⟨f', rfl⟩ := prod_eq_lem_2 (CategoryTheory.Over.mk (specMap (RingHom.id Algebraic2))) f
    (schemes_curves_eq_lem_290 (inferInstance : LocallyOfFiniteType (𝟙 (Spec (.of Algebraic2)))) (inferInstance : AlgebraicGeometry.IsReduced (Spec (.of Algebraic2))))
    (schemes_curves_eq_lem_290 (zmodZmodDef A).2.1 (zmodZmodDef A).2.2) fun P Q => by
      obtain ⟨P, rfl⟩ := (bij_eq_lem_40 u).2 P
      obtain ⟨Q, rfl⟩ := (bij_eq_lem_40 u).2 Q
      rw [← matrix_linear_eq_of_submodule_lem_124, k, k, k, _root_.map_add, matrix_linear_eq_of_submodule_lem_124]
  exact ⟨f', k⟩
theorem mvpoly_poly_exists_of_ideal_prime_lem (f : IsPolynomialRingsExistsPred102 A ⟶ IsPolynomialRingsExistsPred102 B) : ∃ φ : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A) →+ SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred B), IsInjEqPred4 φ ∧ ∀ P, matrix_det_eq_lem u P ≫ f.hom.hom = matrix_det_eq_lem u' (φ P) := by
  choose ψ k using fun P => (bij_eq_lem_40 u').2 (matrix_det_eq_lem u P ≫ f.hom.hom)
  refine ⟨AddMonoidHom.mk' ψ fun P Q => (bij_eq_lem_40 u').1 (by rw [matrix_linear_eq_of_submodule_lem_124, k, k, k, matrix_linear_eq_of_submodule_lem_124, schemes_curves_eq_lem_22]),
    ⟨f.hom.hom.left ≫ pullback.fst B.X.hom (specMap (algebraMap K Algebraic2)), ?_, fun P s s1 s2 => ?_⟩, fun P => (k P).symm⟩
  · have w : f.hom.hom.left ≫ pullback.snd B.X.hom (specMap (algebraMap K Algebraic2)) =
        pullback.snd A.X.hom (specMap (algebraMap K Algebraic2)) := CategoryTheory.Over.w f.hom.hom
    exact (Category.assoc _ _ _).trans ((whisker_eq _ pullback.condition).trans ((Category.assoc _ _ _).symm.trans (eq_whisker w _)))
  · obtain rfl : s = (matrix_det_eq_lem u P).left := pullback.hom_ext (s1.trans (hu (SchemesCurvesGaloisNs4.ArtinGaloisNs1088.hom (A := IsIntegralExistsPred A) P)).symm) (s2.trans (schemes_curves_exists_lem_310 u P).symm)
    exact (hu' (ψ P).hom).symm.trans ((eq_whisker (congrArg (fun z : PolynomialRingsNs1702 (RingHom.id _) (IsPolynomialRingsExistsPred102 B) => z.left) (k P)) _).trans
      (Category.assoc _ _ _))
end TorsionPoints.P.SchemesCurvesNs254

open CategoryTheory MonObj Matrix Multiplicative TorsionPoints.P.SchemesCurvesNs254 in
theorem TorsionPoints.P.schemes_curves_eq_lem_3080 (lin : TorsionPoints.SumStruct4) : TorsionPoints.IsSchemesCurvesEqPred274 := by
  rintro K _ A B e g g' Φ Φ' u u' ⟨F, j, -, t⟩ ⟨F', j', -, t'⟩ hu hu'
  obtain ⟨l1, sqrtNormIntegralDef⟩ := lin K A B e g g' F F'
  have IsMatrixLinearLePred76 : ∀ {f : IsPolynomialRingsExistsPred102 A ⟶ IsPolynomialRingsExistsPred102 B} {φ : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A) →+ SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred B)} {a}, (∀ P, matrix_det_eq_lem u P ≫ f.hom.hom = matrix_det_eq_lem u' (φ P)) →
      CoreArithmeticNs918 F F' φ a → CombinatoricsGraphNs978 (Φ.up u) (Φ'.up u') f a := fun {f φ a} h r n p => by
    obtain ⟨m, rfl⟩ := (ZMod.intCast_surjective (n := n)).comp_left p
    have : IsAbsPropPred2 (ZMod n) a *ᵥ (fun i => (m i : ZMod n)) = fun i => ((a *ᵥ m) i : ZMod n) := funext fun i => by simp [mulVec, dotProduct]
    show u (Φ.t n (ofAdd fun i => (m i : ZMod n))) ≫ f.hom.hom = u' (Φ'.t n (ofAdd (IsAbsPropPred2 (ZMod n) a *ᵥ fun i => (m i : ZMod n))))
    rw [this, t, t', ← tor r]
    exact h _
  refine ⟨fun f => ?_, fun a m => ?_, fun f f' a h h' => ?_, fun f f' => ?_⟩
  · obtain ⟨φ, p, h⟩ := mvpoly_poly_exists_of_ideal_prime_lem hu hu' f
    obtain ⟨a, c, r⟩ := sqrtNormIntegralDef φ p
    refine ⟨a, ⟨by rw [j, j']; exact c, fun s m => by
      rw [Subgroup.mem_bot.1 m, _root_.map_one, _root_.map_one, Matrix.mul_one, Matrix.one_mul]⟩, IsMatrixLinearLePred76 h r, fun n i P z => ?_⟩
    obtain ⟨P, rfl⟩ := (bij_eq_lem_40 u).2 P
    rw [← schemes_curves_eq_lem_3076, card_eq_lem_12 r i ((bij_eq_lem_40 u').1 (((h P).symm.trans z).trans (bij_eq_lem u').symm)), bij_eq_lem]
  · obtain ⟨φ, p, r⟩ := l1 a (by rw [← j, ← j']; exact m.1)
    obtain ⟨f, h⟩ := artinGaloisDef_16 hu hu' p
    exact ⟨f, IsMatrixLinearLePred76 h r⟩
  · obtain ⟨φ, p, k⟩ := mvpoly_poly_exists_of_ideal_prime_lem hu hu' f
    obtain ⟨φ', p', k'⟩ := mvpoly_poly_exists_of_ideal_prime_lem hu hu' f'
    have q : ∀ P : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A), IsOfFinAddOrder P → φ P = φ' P := fun P o => by
      obtain ⟨n, n0, z⟩ := o.exists_nsmul_eq_zero
      obtain ⟨x, hx⟩ := ((Φ.IsMatrixMatrixExistsPred12 ⟨n, n0⟩).2 P.hom).2 z
      have : u (Φ.t ⟨n, n0⟩ x) ≫ f.hom.hom = u (Φ.t ⟨n, n0⟩ x) ≫ f'.hom.hom := (h ⟨n, n0⟩ x.toAdd).trans (h' ⟨n, n0⟩ x.toAdd).symm
      rw [hx] at this
      exact (bij_eq_lem_40 u').1 ((k P).symm.trans (this.trans (k' P)))
    obtain rfl : φ = φ' := CoreArithmeticNs2522.schemes_curves_eq_lem_598 p p' q
    refine schemes_curves_eq_lem_3492 (schemes_curves_eq_lem_290 (zmodZmodDef A).1.1 (zmodZmodDef A).1.2 _ _ fun P => ?_)
    obtain ⟨P, rfl⟩ := (bij_eq_lem_40 u).2 P
    exact (k P).trans (k' P).symm
  · obtain ⟨φ, p, k⟩ := mvpoly_poly_exists_of_ideal_prime_lem hu hu' f
    obtain ⟨φ', p', k'⟩ := mvpoly_poly_exists_of_ideal_prime_lem hu hu' f'
    obtain ⟨f'', h⟩ := artinGaloisDef_16 hu hu' (φ := φ + φ') (SchemesCurvesNs36.SchemesCurvesNs918.add p p')
    refine ⟨f'', schemes_curves_eq_lem_290 (zmodZmodDef A).1.1 (zmodZmodDef A).1.2 _ _ fun P => ?_⟩
    obtain ⟨P, rfl⟩ := (bij_eq_lem_40 u).2 P
    rw [MonObj.comp_mul, h, k, k', AddMonoidHom.add_apply, matrix_linear_eq_of_submodule_lem_124]
