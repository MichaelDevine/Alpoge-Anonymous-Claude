import Proofs.SchemesCurves.PolynomialRingsNs410SchemesCurvesNs44
import Proofs.ArtinGalois.PolynomialRingsNs410Congr
import Proofs.WittSubspace.PolynomialRingsNs410MatrixLinearEq
import Proofs.SchemesCurves.PolynomialRingsNs410SubmoduleEqMvpoly
import Proofs.SchemesCurves.PolynomialRingsNs410AbelianHeights758
import Proofs.SchemesCurves.PolynomialRingsNs410SurjScheme2
import Proofs.MatrixLinear.KMatrixLinearEq

namespace PolynomialRingsNs410

open CategoryTheory AlgebraicGeometry Limits MvPolynomial ArtinGaloisNs790 SchemesCurvesNs36
section

theorem schemes_curves_eq_zero_of_mvpoly_poly_lem_24 {ι L : Type} [Field L] (ε : AlgebraicNumbers →+* L) (f : MvPolynomial ι L) :
    ∃ T : Set (MvPolynomial ι AlgebraicNumbers), f ∈ Ideal.span (map ε '' T) ∧
      ∀ z : ι → AlgebraicNumbers, eval (ε ∘ z) f = 0 → ∀ q ∈ T, eval z q = 0 := by
  classical
  let _ := ε.toAlgebra
  let b := Module.Basis.ofVectorSpace AlgebraicNumbers L
  let q := fun m => ∑ d ∈ f.support, monomial d (b.repr (f.coeff d) m)
  let M := f.support.biUnion fun d => (b.repr (f.coeff d)).support
  have e : f = ∑ m ∈ M, C (b m) * map ε (q m) := by
    simp only [q, map_sum, map_monomial, Finset.mul_sum, C_mul_monomial]
    rw [Finset.sum_comm]
    refine f.as_sum.trans (Finset.sum_congr rfl fun d hd => ?_)
    rw [← map_sum]
    refine congrArg _ ((b.linearCombination_repr _).symm.trans ?_)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun d => (b.repr (f.coeff d)).support) hd) _ (by simp)]
    exact Finset.sum_congr rfl fun m _ => (Algebra.smul_def _ _).trans (mul_comm _ _)
  refine ⟨q '' M, e ▸ Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨_, ⟨m, hm, rfl⟩, rfl⟩), fun z hz => ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  refine linearIndependent_iff'.1 b.linearIndependent M (fun m => eval z (q m)) ?_ m hm
  rw [← hz, congrArg (eval _) e, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, eval_C, MvPolynomial.eval_map, ← eval₂_comp, Algebra.smul_def, mul_comm]
  rfl

variable {k : AlgClosureLoc10} {G ι : Type} [MulAction (CoreArithmeticNs92 k) G] {x : G → ι → AlgebraicNumbers}

variable (k x) in
noncomputable def IsMvpolyPolyIdealIffPred10 : Ideal (MvPolynomial ι k) :=
  RingHom.ker (RingHom.pi fun z : G × AlgebraicNumbers => eval₂Hom (algebraMap k AlgebraicNumbers) (z.2 • x z.1))

omit [MulAction (CoreArithmeticNs92 k) G] in
theorem schemes_curves_iff_of_mvpoly_poly_lem_8 {p : MvPolynomial ι k} :
    p ∈ IsMvpolyPolyIdealIffPred10 k x ↔ ∀ a (c : AlgebraicNumbers), eval₂ (algebraMap k AlgebraicNumbers) (c • x a) p = 0 :=
  funext_iff.trans Prod.forall

omit [MulAction (CoreArithmeticNs92 k) G] in
theorem schemes_curves_mem_of_mvpoly_poly_lem_26 {p : MvPolynomial ι k} (h : p ∈ IsMvpolyPolyIdealIffPred10 k x) (n : ℕ) :
    homogeneousComponent n p ∈ IsMvpolyPolyIdealIffPred10 k x := by
  refine schemes_curves_iff_of_mvpoly_poly_lem_8.2 fun a c => ?_
  have : (∑ i ∈ Finset.range (p.totalDegree + 1), Polynomial.monomial i
      (eval₂ (algebraMap k AlgebraicNumbers) (x a) (homogeneousComponent i p))) = 0 :=
    Polynomial.funext fun c => by
      rw [Polynomial.eval_zero, ← schemes_curves_iff_of_mvpoly_poly_lem_8.1 h a c, ← congrArg (eval₂ _ _)
        (sum_homogeneousComponent p), eval₂_sum, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [schemes_curves_eq_of_mvpoly_poly_lem_94 (homogeneousComponent_isHomogeneous i p), Polynomial.eval_monomial, mul_comm]
  have := congrArg (Polynomial.coeff · n) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range, Polynomial.coeff_zero] at this
  split_ifs at this with c
  · rw [schemes_curves_eq_of_mvpoly_poly_lem_94 (homogeneousComponent_isHomogeneous n p), this, mul_zero]
  · rw [homogeneousComponent_eq_zero _ _ (by omega), eval₂_zero]

theorem schemes_curves_eq_zero_of_mvpoly_poly_lem_6 (h : SchemesCurvesNs44 k x) {R : Type} [CommRing R] (τ : MvPolynomial ι AlgebraicNumbers →+* R)
    (hτ : ∀ p ∈ IsMvpolyPolyIdealIffPred10 k x, τ (map (algebraMap k AlgebraicNumbers) p) = 0) {f : MvPolynomial ι AlgebraicNumbers}
    (hf : ∀ a (c : AlgebraicNumbers), eval (c • x a) f = 0) : τ f = 0 := by
  obtain ⟨T, h1, h2, h3⟩ := CoreArithmeticNs1168.K.matrix_linear_eq_zero_of_mvpoly_poly_lem_122 k f
  refine (Ideal.span_le (I := RingHom.ker τ)).2 (fun m hm => ?_) h2
  obtain ⟨p, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap k AlgebraicNumbers) (x := m)).2
    fun c hc => by
      obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, h1 m hm d⟩, rfl⟩
  refine hτ p (schemes_curves_iff_of_mvpoly_poly_lem_8.2 fun a c => (MvPolynomial.eval_map _ _ _).symm.trans (h3 _ (fun g => ?_) _ hm))
  obtain ⟨c', e⟩ := h.smul g a
  rw [← hf (g • a) (g.1 c * c'), mul_smul, ← e]
  exact congrArg (eval · f) (funext fun i => map_mul g.1 _ _)

open TensorProduct in
theorem schemes_curves_prop_of_mvpoly_poly_lem_74 (h : SchemesCurvesNs44 k x) {A : Type} [CommRing A] [Algebra k A]
    {π : MvPolynomial ι k →ₐ[k] A} (hπ : Function.Surjective π) (z : ∀ p, π p = 0 ↔ p ∈ IsMvpolyPolyIdealIffPred10 k x)
    (L : Type) [Field L] [Algebra k L] : IsDomain (L ⊗[k] A) := by
  wlog _ : IsAlgClosed L generalizing L with H
  · have := H (AlgebraicClosure L) inferInstance
    exact Function.Injective.isDomain (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k L (AlgebraicClosure L)) (AlgHom.id k A))
      (Module.Flat.rTensor_preserves_injective_linearMap
        (IsScalarTower.toAlgHom k L (AlgebraicClosure L)).toLinearMap (RingHom.injective _))
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic k AlgebraicNumbers := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  let ε : AlgebraicNumbers →ₐ[k] L := IsAlgClosed.lift
  let τ : MvPolynomial ι L →ₐ[L] L ⊗[k] A := aeval fun i => 1 ⊗ₜ π (X i)
  have t1 : ∀ p, τ (map ε.toRingHom (map (algebraMap k AlgebraicNumbers) p)) = 1 ⊗ₜ π p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [map_C, map_C, aeval_C, show ε.toRingHom _ = _ from ε.commutes a,
        ← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
      exact congrArg _ (π.commutes a).symm
    | add p q hp hq => simp only [map_add, hp, hq, tmul_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp, map_mul, map_X, map_X, aeval_X,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have t2 : Function.Surjective τ := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul l a =>
      obtain ⟨p, rfl⟩ := hπ a
      exact ⟨_, (map_smul τ l _).trans ((congrArg _ (t1 p)).trans (by simp [smul_tmul']))⟩
    | add _ _ a b =>
      obtain ⟨f, rfl⟩ := a
      obtain ⟨g, rfl⟩ := b
      exact ⟨f + g, map_add _ _ _⟩
  have matrix_linear_le_lem_2088 : ∀ a (c : AlgebraicNumbers) f, τ f = 0 → eval (ε.toRingHom ∘ (c • x a)) f = 0 := fun a c f hf => by
    let ψ : A →+* L := π.toRingHom.liftOfSurjective hπ ⟨(ε.comp (aeval (c • x a))).toRingHom,
      fun p hp => (congrArg ε (schemes_curves_iff_of_mvpoly_poly_lem_8.1 ((z p).1 hp) a c)).trans (map_zero _)⟩
    have hψ : ∀ p, ψ (π p) = ε (aeval (c • x a) p) := RingHom.liftOfSurjective_comp_apply _ _ _
    let Φ := Algebra.TensorProduct.lift (AlgHom.id k L) ⟨ψ, fun r =>
      (congrArg ψ (π.commutes r).symm).trans ((hψ _).trans ((ε.comp (aeval (c • x a))).commutes r))⟩
      fun _ _ => .all _ _
    rw [← map_zero Φ, ← hf]
    refine RingHom.congr_fun (ringHom_ext (f := eval _) (g := Φ.toRingHom.comp τ.toRingHom)
      (fun l => ?_) fun i => ?_) f
    · simp [Φ, τ]
    · simp [Φ, τ, hψ]
  have matrix_linear_lt_lem_352 : ∀ {f T}, f ∈ Ideal.span (map ε.toRingHom '' T) →
      (∀ q ∈ T, ∀ a (c : AlgebraicNumbers), eval (c • x a) q = 0) → τ f = 0 := fun hf hT =>
    (Ideal.span_le (I := RingHom.ker τ)).2 (by
      rintro _ ⟨q, hq, rfl⟩
      exact schemes_curves_eq_zero_of_mvpoly_poly_lem_6 h (τ.toRingHom.comp (map ε.toRingHom)) (fun p hp => (t1 p).trans (by
        rw [(z p).2 hp, tmul_zero])) (hT q hq)) hf
  have : Nontrivial (L ⊗[k] A) := ⟨1, 0, fun e =>
    h.nonempty.elim fun a => by simpa using matrix_linear_le_lem_2088 a 1 1 ((map_one τ).trans e)⟩
  have : NoZeroDivisors (L ⊗[k] A) := ⟨fun {z w} e => by
    obtain ⟨f, rfl⟩ := t2 z
    obtain ⟨g, rfl⟩ := t2 w
    obtain ⟨T, a1, a2⟩ := schemes_curves_eq_zero_of_mvpoly_poly_lem_24 ε.toRingHom f
    obtain ⟨T', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := schemes_curves_eq_zero_of_mvpoly_poly_lem_24 ε.toRingHom g
    refine or_iff_not_imp_left.2 fun c => matrix_linear_lt_lem_352 mvpoly_poly_eq_lem_1986 fun q' hq' => by_contra fun c' =>
      c (matrix_linear_lt_lem_352 a1 fun q hq => (h.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 q q' fun a c => ?_).resolve_right c')
    have := matrix_linear_le_lem_2088 a c _ ((map_mul τ f g).trans e)
    rw [map_mul, mul_eq_zero] at this ⊢
    exact this.imp (a2 _ · q hq) (polynomial_rings_eq_lem_4406 _ · q' hq')⟩
  exact NoZeroDivisors.to_isDomain _

end

theorem SchemesCurvesNs44.mvpoly_poly_iff_lem_128 {k : AlgClosureLoc10} {G ι : Type} [Finite ι] [MulAction (CoreArithmeticNs92 k) G] {x : G → ι → AlgebraicNumbers}
    (h : SchemesCurvesNs44 k x) : ∃ (X : Over (Spec (.of k))) (_ : IsProper X.hom)
      (_ : GeometricallyIntegral X.hom) (c : SchemesCurvesNs6 X ι) (θ : (spec (algebraMap k AlgebraicNumbers) ⟶ X) ≃ G),
      (∀ P, c.ArtinGaloisNs1958 P.left (x (θ P))) ∧ ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : spec e ⟶ X, c.ArtinGaloisNs1958 P.left y) ↔ ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k AlgebraicNumbers) (x a) p = 0) → eval₂ e y p = 0) := by
  obtain ⟨A, _, _, π, hπ, z⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A)
      (π : MvPolynomial ι k →ₐ[k] A), Function.Surjective π ∧ ∀ p, π p = 0 ↔ p ∈ IsMvpolyPolyIdealIffPred10 k x :=
    ⟨_, _, _, Ideal.Quotient.mkₐ k (IsMvpolyPolyIdealIffPred10 k x), Ideal.Quotient.mkₐ_surjective k _,
      fun p => Ideal.Quotient.eq_zero_iff_mem⟩
  have hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0 := fun p n e =>
    (z _).2 (schemes_curves_mem_of_mvpoly_poly_lem_26 ((z _).1 e) n)
  obtain ⟨_⟩ := submodule_eq_of_mvpoly_poly_lem_2 hπ hk
  have g : ∀ n a, a ∈ (homogeneousSubmodule ι k n).map π.toLinearMap ↔
      ∃ p : MvPolynomial ι k, p.IsHomogeneous n ∧ π p = a := fun _ _ => Iff.rfl
  have : IsDomain A :=
    have := schemes_curves_prop_of_mvpoly_poly_lem_74 h hπ z k
    (Algebra.TensorProduct.lid k _).symm.toMulEquiv.isDomain _
  have : GeometricallyIntegral (specMap (algebraMap k A)) := by
    refine ⟨geometrically_iff_of_commRing.2 fun L _ _ Z a b H => ?_⟩
    have := schemes_curves_prop_of_mvpoly_poly_lem_74 h hπ z L
    exact IsIntegral.of_isIso (H.flip.isoPullback ≪≫ pullbackSpecIso k L _).inv
  have un : ∀ y : ι → AlgebraicNumbers, y ≠ 0 → ∃ j, IsUnit (y j) := fun y hy =>
    (Function.ne_iff.1 hy).imp fun _ => Ne.isUnit
  have matrix_linear_nonempty_lem_12 : ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R), (∃ j, IsUnit (y j)) →
      ((∃ P : spec e ⟶ IsSchemesCurvesLtPred12 _, (surjDef_14 g hπ).ArtinGaloisNs1958 P.left y) ↔ ∀ (p : MvPolynomial ι k) d,
        p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k AlgebraicNumbers) (x a) p = 0) → eval₂ e y p = 0) :=
    fun R _ e y hy => (mvpoly_poly_iff_of_surj_lem_2 g hπ hk e hy).trans (forall₃_congr fun p d hp => imp_congr_left
      ((z p).trans (schemes_curves_iff_of_mvpoly_poly_lem_8.trans ⟨fun H a => by simpa using H a 1, fun H a c => by
        rw [schemes_curves_eq_of_mvpoly_poly_lem_94 hp, H, mul_zero]⟩)))
  choose P hP using fun a => (matrix_linear_nonempty_lem_12 _ (algebraMap k AlgebraicNumbers) (x a) (un _ (h.ne a))).2 fun _ _ _ H => H a
  have bij : Function.Bijective P := ⟨fun a b e => by
    obtain ⟨u, hu⟩ := (SchemesCurvesNs6.ArtinGaloisNs1958.smul _ (hP b)).1 (e ▸ hP a)
    exact h.inj a b u hu, fun Q => by
    obtain ⟨y, hy⟩ := (surjDef_14 g hπ).schemes_curves_exists_lem_120 Q.left
    have core_arithmetic_le_lem_1694 : ∃ j, IsUnit (y j) := hy.imp fun _ H => H.2.1
    have sumDef_200 : y ≠ 0 := fun e => core_arithmetic_le_lem_1694.elim fun j H => H.ne_zero (congrFun e j)
    obtain ⟨a, c, rfl⟩ := h.closed y sumDef_200 fun f hf => schemes_curves_eq_zero_of_mvpoly_poly_lem_6 h (eval y) (fun p hp => by
      rw [MvPolynomial.eval_map, ← sum_homogeneousComponent p, eval₂_sum]
      exact Finset.sum_eq_zero fun n _ => (mvpoly_poly_iff_of_surj_lem_2 g hπ hk _ core_arithmetic_le_lem_1694).1 ⟨Q, hy⟩ _ n
        (homogeneousComponent_isHomogeneous n p) (hk p n ((z p).2 hp))) hf
    exact ⟨a, SchemesCurvesNs6.ArtinGaloisNs1958.ext _ ((SchemesCurvesNs6.ArtinGaloisNs1958.smul _ (hP a)).2
      ⟨Units.mk0 c (left_ne_zero_of_smul sumDef_200), rfl⟩) hy⟩⟩
  obtain ⟨a⟩ := h.nonempty
  obtain ⟨j, hj⟩ := un _ (h.ne a)
  refine ⟨_, schemes_curves_eq_of_surj_lem g hπ, schemes_curves_prop_lem_972 _ (mvpoly_poly_mem_lem_110 g j) fun e => hj.ne_zero ?_,
    surjDef_14 g hπ, (Equiv.ofBijective P bij).symm, fun Q => ?_, matrix_linear_nonempty_lem_12⟩
  · simpa using schemes_curves_iff_of_mvpoly_poly_lem_8.1 ((z _).1 e) a 1
  · obtain ⟨a, rfl⟩ := bij.2 Q
    rw [Equiv.ofBijective_symm_apply_apply]
    exact hP a

end PolynomialRingsNs410
