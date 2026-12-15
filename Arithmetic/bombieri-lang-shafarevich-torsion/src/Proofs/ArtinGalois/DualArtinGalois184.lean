import Proofs.AbelianHeights.DualAbelianHeightsExists
import Proofs.WittSubspace.PolynomialRingsNs410WittSubspaceEq
import Proofs.CoreArithmetic.PolynomialRingsNs410Sum10

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace ArtinGaloisNs2618
open WeierstrassCurve.Projective ArtinGaloisNs790

variable {K : AlgClosureLoc10}

def artinGaloisDef_184 (g : CoreArithmeticNs92 K) : AlgebraicNumbers →ₐ[K] AlgebraicNumbers :=
  { (g.1 : AlgebraicNumbers →+* AlgebraicNumbers) with commutes' := fun r => g.2 _ r.2 }

theorem inj_eq_lem_56 (g : CoreArithmeticNs92 K) : Function.Injective (artinGaloisDef_184 g) := fun _ _ h => g.1.injective h

theorem artin_galois_eq_lem_134 (g : CoreArithmeticNs92 K) {v w : Fin 3 → AlgebraicNumbers} (h : v ≈ w) : artinGaloisDef_184 g ∘ v ≈ artinGaloisDef_184 g ∘ w := by
  obtain ⟨u, hu⟩ := h
  refine ⟨Units.map (artinGaloisDef_184 g : AlgebraicNumbers →* AlgebraicNumbers) u, ?_⟩
  subst hu
  ext i
  simp [Units.smul_def]

theorem mvpoly_poly_eq_lem_864 {p : MvPolynomial (Fin 3) AlgebraicNumbers} {d : ℕ} (hp : p.IsHomogeneous d) (c : AlgebraicNumbers)
    (v : Fin 3 → AlgebraicNumbers) : MvPolynomial.eval (c • v) p = c ^ d * MvPolynomial.eval v p :=
  PolynomialRingsNs410.witt_subspace_eq_of_mvpoly_poly_lem_324 (RingHom.id AlgebraicNumbers) hp c v

theorem artin_galois_prop_lem_372 {R : Type*} [CommRing R] (W : WeierstrassCurve.Projective R) :
    W.polynomial.IsHomogeneous 3 := by
  have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) R).IsHomogeneous 1 :=
    fun i => MvPolynomial.isHomogeneous_X (R := R) (i := i)
  have hC : ∀ a : R, (MvPolynomial.C a : MvPolynomial (Fin 3) R).IsHomogeneous 0 :=
    fun a => MvPolynomial.isHomogeneous_C (σ := Fin 3) (r := a)
  have h3 : ∀ {p : MvPolynomial (Fin 3) R} {n : ℕ}, p.IsHomogeneous n → n = 3 → p.IsHomogeneous 3 :=
    fun h e => e ▸ h
  rw [WeierstrassCurve.Projective.polynomial]
  refine ((((h3 (((hX 1).pow 2).mul (hX 2)) rfl).add (h3 ((((hC _).mul (hX 0)).mul (hX 1)).mul (hX 2)) rfl)).add
    (h3 (((hC _).mul (hX 1)).mul ((hX 2).pow 2)) rfl)).sub ?_)
  exact (((h3 ((hX 0).pow 3) rfl).add (h3 (((hC _).mul ((hX 0).pow 2)).mul (hX 2)) rfl)).add
    (h3 (((hC _).mul (hX 0)).mul ((hX 2).pow 2)) rfl)).add (h3 ((hC _).mul ((hX 2).pow 3)) rfl)

variable {W : WeierstrassCurve.Projective K}

theorem artin_galois_eq_lem_1746 (P : (W.baseChange AlgebraicNumbers).Point) : (W.baseChange AlgebraicNumbers).Nonsingular P.point.out := by
  have h := P.nonsingular
  rw [← Quotient.out_eq P.point, nonsingularLift_iff] at h
  exact h

theorem artin_galois_ne_zero_lem_60 (P : (W.baseChange AlgebraicNumbers).Point) : P.point.out ≠ 0 := by
  intro h
  have hn := (artin_galois_eq_lem_1746 P).2
  rw [h, eval_polynomialX, eval_polynomialY, eval_polynomialZ] at hn
  simp at hn

theorem artin_galois_prop_lem_2988 (g : CoreArithmeticNs92 K) (P : (W.baseChange AlgebraicNumbers).Point) :
    (W.baseChange AlgebraicNumbers).Nonsingular (artinGaloisDef_184 g ∘ P.point.out) :=
  (baseChange_nonsingular W (inj_eq_lem_56 g) _).2 (artin_galois_eq_lem_1746 P)

instance : SMul (CoreArithmeticNs92 K) (W.baseChange AlgebraicNumbers).Point where
  smul g P := ⟨(nonsingularLift_iff _).2 (artin_galois_prop_lem_2988 g P)⟩

theorem artin_galois_eq_lem_2006 (g : CoreArithmeticNs92 K) (P : (W.baseChange AlgebraicNumbers).Point) :
    (g • P).point = ⟦artinGaloisDef_184 g ∘ P.point.out⟧ := rfl

theorem artin_galois_eq_lem_2062 (g : CoreArithmeticNs92 K) (P : (W.baseChange AlgebraicNumbers).Point) {v : Fin 3 → AlgebraicNumbers} (core_arithmetic_eq_lem_15176 : P.point = ⟦v⟧) :
    (g • P).point = ⟦artinGaloisDef_184 g ∘ v⟧ := by
  rw [artin_galois_eq_lem_2006]
  refine Quotient.sound (artin_galois_eq_lem_134 g ?_)
  have h := Quotient.mk_out (s := MulAction.orbitRel AlgebraicNumbersˣ (Fin 3 → AlgebraicNumbers)) v
  rw [← core_arithmetic_eq_lem_15176] at h
  exact h

theorem artin_galois_prop_lem_406 (g : CoreArithmeticNs92 K) (P : (W.baseChange AlgebraicNumbers).Point) :
    (g • P).point.out ≈ artinGaloisDef_184 g ∘ P.point.out :=
  Quotient.mk_out (s := MulAction.orbitRel AlgebraicNumbersˣ (Fin 3 → AlgebraicNumbers)) _

theorem artin_galois_eq_lem_438 (P Q : (W.baseChange AlgebraicNumbers).Point) :
    (P + Q).point = ⟦(W.baseChange AlgebraicNumbers).add P.point.out Q.point.out⟧ := by
  rw [WeierstrassCurve.Projective.Point.add_point, ← addMap_eq, Quotient.out_eq, Quotient.out_eq]

instance : DistribMulAction (CoreArithmeticNs92 K) (W.baseChange AlgebraicNumbers).Point where
  one_smul P := by
    ext1
    exact Quotient.out_eq P.point
  mul_smul g h P := by
    ext1
    rw [artin_galois_eq_lem_2006, artin_galois_eq_lem_2062 g (h • P) (artin_galois_eq_lem_2006 h P)]
    rfl
  smul_zero g := by
    ext1
    rw [artin_galois_eq_lem_2062 g 0 WeierstrassCurve.Projective.Point.zero_point,
      WeierstrassCurve.Projective.Point.zero_point]
    congr 1
    ext i
    fin_cases i <;> simp
  smul_add g P Q := by
    ext1
    rw [artin_galois_eq_lem_2062 g (P + Q) (artin_galois_eq_lem_438 P Q),
      ← baseChange_add (artinGaloisDef_184 g) (artin_galois_eq_lem_1746 P) (artin_galois_eq_lem_1746 Q), artin_galois_eq_lem_438]
    exact Quotient.sound (add_equiv (Setoid.symm (artin_galois_prop_lem_406 g P)) (Setoid.symm (artin_galois_prop_lem_406 g Q)))

theorem artin_galois_dvd_of_mvpoly_poly_lem_6 {σ : Type} {f p : MvPolynomial σ K} (hf : f ≠ 0)
    (h : MvPolynomial.map (algebraMap K AlgebraicNumbers) f ∣ MvPolynomial.map (algebraMap K AlgebraicNumbers) p) : f ∣ p := by
  obtain ⟨Q, hQ⟩ := h
  have hinj : Function.Injective (MvPolynomial.map (σ := σ) (algebraMap K AlgebraicNumbers)) :=
    MvPolynomial.map_injective (f := algebraMap K AlgebraicNumbers) (algebraMap K AlgebraicNumbers).injective
  have hf' : MvPolynomial.map (algebraMap K AlgebraicNumbers) f ≠ 0 := fun h0 => hf (hinj (h0.trans (map_zero _).symm))
  have hfix : ∀ m, Q.coeff m ∈ K := by
    intro m
    have := SchemesCurvesNs36.ArtinGaloisNs674.galois_finrank_exists_lem_2 ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    let g : CoreArithmeticNs92 K := ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    have hc : (artinGaloisDef_184 g : AlgebraicNumbers →+* AlgebraicNumbers).comp (algebraMap K AlgebraicNumbers) = algebraMap K AlgebraicNumbers :=
      RingHom.ext fun r => (artinGaloisDef_184 g).commutes r
    have e := congrArg (MvPolynomial.map (artinGaloisDef_184 g : AlgebraicNumbers →+* AlgebraicNumbers)) hQ
    rw [map_mul, MvPolynomial.map_map, MvPolynomial.map_map, hc] at e
    have hQ' : MvPolynomial.map (artinGaloisDef_184 g : AlgebraicNumbers →+* AlgebraicNumbers) Q = Q := mul_left_cancel₀ hf' (e.symm.trans hQ)
    have := congrArg (fun P => P.coeff m) hQ'
    simp only [MvPolynomial.coeff_map] at this
    exact this
  refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m ⟨Q.coeff m, hfix m⟩, hinj ?_⟩
  rw [hQ, map_mul, map_sum]
  simp only [MvPolynomial.map_monomial]
  congr 1
  exact (MvPolynomial.support_sum_monomial_coeff Q).symm

theorem artin_galois_exists_lem_940 (hsmooth : ∀ y : Fin 3 → AlgebraicNumbers, y ≠ 0 → (W.baseChange AlgebraicNumbers).Equation y →
    (W.baseChange AlgebraicNumbers).Nonsingular y) (y : Fin 3 → AlgebraicNumbers) (hy : (W.baseChange AlgebraicNumbers).Equation y) :
    ∃ (a : (W.baseChange AlgebraicNumbers).Point) (c : AlgebraicNumbers), y = c • a.point.out := by
  by_cases sumDef_200 : y = 0
  · exact ⟨0, 0, by rw [sumDef_200, zero_smul]⟩
  obtain ⟨u, hu⟩ := Quotient.mk_out (s := MulAction.orbitRel AlgebraicNumbersˣ (Fin 3 → AlgebraicNumbers)) y
  change u • y = _ at hu
  refine ⟨⟨(nonsingularLift_iff y).2 (hsmooth y sumDef_200 hy)⟩, ((u⁻¹ : AlgebraicNumbersˣ) : AlgebraicNumbers), ?_⟩
  show y = ((u⁻¹ : AlgebraicNumbersˣ) : AlgebraicNumbers) • (⟦y⟧ : PointClass AlgebraicNumbers).out
  rw [← hu, Units.smul_def, smul_smul, Units.inv_mul, one_smul]

theorem mvpoly_poly_eq_zero_lem_130 (P : (W.baseChange AlgebraicNumbers).Point) (c : AlgebraicNumbers) :
    MvPolynomial.eval (c • P.point.out) (W.baseChange AlgebraicNumbers).polynomial = 0 := by
  rw [mvpoly_poly_eq_lem_864 (artin_galois_prop_lem_372 _), (artin_galois_eq_lem_1746 P).1, mul_zero]

theorem artin_galois_eq_of_mvpoly_poly_lem_130 (hprime : Prime (W.baseChange AlgebraicNumbers).polynomial)
    (h_mem_hyp_1406 : ∀ p : MvPolynomial (Fin 3) AlgebraicNumbers, (∀ y, (W.baseChange AlgebraicNumbers).Equation y → MvPolynomial.eval y p = 0) →
      (W.baseChange AlgebraicNumbers).polynomial ∣ p)
    (hsmooth : ∀ y : Fin 3 → AlgebraicNumbers, y ≠ 0 → (W.baseChange AlgebraicNumbers).Equation y → (W.baseChange AlgebraicNumbers).Nonsingular y) :
    PolynomialRingsNs410.SchemesCurvesNs44 K fun P : (W.baseChange AlgebraicNumbers).Point => P.point.out where
  nonempty := ⟨0⟩
  ne a := artin_galois_ne_zero_lem_60 a
  inj a b c h := by
    have h' : a.point.out = c • b.point.out := h
    have c0 : c ≠ 0 := by
      rintro rfl
      exact artin_galois_ne_zero_lem_60 a (by rw [h', zero_smul])
    ext1
    rw [← Quotient.out_eq a.point, ← Quotient.out_eq b.point]
    refine Quotient.sound ⟨Units.mk0 c c0, ?_⟩
    show Units.mk0 c c0 • b.point.out = a.point.out
    rw [Units.smul_def, Units.val_mk0, ← h']
  smul g a := by
    obtain ⟨u, hu⟩ := artin_galois_prop_lem_406 g a
    change u • _ = _ at hu
    refine ⟨((u⁻¹ : AlgebraicNumbersˣ) : AlgebraicNumbers), ?_⟩
    show artinGaloisDef_184 g ∘ a.point.out = ((u⁻¹ : AlgebraicNumbersˣ) : AlgebraicNumbers) • (g • a).point.out
    rw [← hu, Units.smul_def, smul_smul, Units.inv_mul, one_smul]
  closed y _ h := artin_galois_exists_lem_940 hsmooth y (h _ fun a c => mvpoly_poly_eq_zero_lem_130 a c)
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 p q h := by
    have hd : (W.baseChange AlgebraicNumbers).polynomial ∣ p * q := h_mem_hyp_1406 _ fun y hy => by
      obtain ⟨a, c, rfl⟩ := artin_galois_exists_lem_940 hsmooth y hy
      exact h a c
    refine (hprime.dvd_or_dvd hd).imp (fun ⟨r, hr⟩ a c => ?_) fun ⟨r, hr⟩ a c => ?_
    · rw [hr, map_mul, mvpoly_poly_eq_zero_lem_130, zero_mul]
    · rw [hr, map_mul, mvpoly_poly_eq_zero_lem_130, zero_mul]

theorem artin_galois_eq_of_card_lem (A : SchemesCurvesNs602 K) (θ : SchemesCurvesNs36.CoreArithmeticNs1034 A ≃+ (W.baseChange AlgebraicNumbers).Point)
    (h_eq_hyp_914 : Nat.card {P : (W.baseChange AlgebraicNumbers).Point // 2 • P = 0} = 4) : SchemesCurvesNs36.dim A = 1 := by
  have h2 := (PolynomialRingsNs410.sumDef_10 K A 2 two_ne_zero).2
  have hcard : Nat.card (nsmulAddMonoidHom (α := SchemesCurvesNs36.CoreArithmeticNs1034 A) 2).ker =
      Nat.card {P : (W.baseChange AlgebraicNumbers).Point // 2 • P = 0} := by
    refine Nat.card_congr (θ.toEquiv.subtypeEquiv fun P => ?_)
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
    change 2 • P = 0 ↔ 2 • θ P = 0
    rw [← map_nsmul, AddEquiv.map_eq_zero_iff]
  rw [h2, h_eq_hyp_914] at hcard
  have h_step_hyp_13280 : 2 ^ (2 * SchemesCurvesNs36.dim A) = 2 ^ 2 := by rw [hcard]; norm_num
  have := Nat.pow_right_injective (le_refl 2) h_step_hyp_13280
  omega

theorem mvpoly_poly_prop_lem_108 (hprime : Prime (W.baseChange AlgebraicNumbers).polynomial)
    (h_mem_hyp_1406 : ∀ p : MvPolynomial (Fin 3) AlgebraicNumbers, (∀ y, (W.baseChange AlgebraicNumbers).Equation y → MvPolynomial.eval y p = 0) →
      (W.baseChange AlgebraicNumbers).polynomial ∣ p)
    (hsmooth : ∀ y : Fin 3 → AlgebraicNumbers, y ≠ 0 → (W.baseChange AlgebraicNumbers).Equation y → (W.baseChange AlgebraicNumbers).Nonsingular y)
    {R : Type} [CommRing R] (e : K →+* R) (y : Fin 3 → R) :
    (∀ (p : MvPolynomial (Fin 3) K) d, p.IsHomogeneous d →
      (∀ a : (W.baseChange AlgebraicNumbers).Point, MvPolynomial.eval₂ (algebraMap K AlgebraicNumbers) a.point.out p = 0) →
        MvPolynomial.eval₂ e y p = 0) ↔ MvPolynomial.eval₂ e y W.polynomial = 0 := by
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : (W.baseChange AlgebraicNumbers).polynomial = MvPolynomial.map (algebraMap K AlgebraicNumbers) W.polynomial :=
    map_polynomial W (algebraMap K AlgebraicNumbers)
  constructor
  · intro h
    refine h _ 3 (artin_galois_prop_lem_372 W) fun a => ?_
    rw [← MvPolynomial.eval_map, ← matrix_linear_eq_of_mvpoly_poly_lem_444]
    exact (artin_galois_eq_lem_1746 a).1
  · intro h p d hp hp0
    have mvpoly_poly_coeff_eq_lem_106 : (W.baseChange AlgebraicNumbers).polynomial ∣ MvPolynomial.map (algebraMap K AlgebraicNumbers) p :=
      h_mem_hyp_1406 _ fun y' hy' => by
        obtain ⟨a, c', rfl⟩ := artin_galois_exists_lem_940 hsmooth y' hy'
        rw [MvPolynomial.eval_map, PolynomialRingsNs410.witt_subspace_eq_of_mvpoly_poly_lem_324 _ hp, hp0, mul_zero]
    have h_prod_ne_zero_hyp_6 : W.polynomial ≠ 0 := fun h0 => hprime.ne_zero (by rw [matrix_linear_eq_of_mvpoly_poly_lem_444, h0, map_zero])
    rw [matrix_linear_eq_of_mvpoly_poly_lem_444] at mvpoly_poly_coeff_eq_lem_106
    obtain ⟨q, rfl⟩ := artin_galois_dvd_of_mvpoly_poly_lem_6 h_prod_ne_zero_hyp_6 mvpoly_poly_coeff_eq_lem_106
    rw [MvPolynomial.eval₂_mul, h, zero_mul]

end ArtinGaloisNs2618

open ArtinGaloisNs2618 ArtinGaloisNs790 in
theorem artin_galois_eq_lem_4992 : ArtinGaloisNs2618 := by
  intro h_eq_hyp_9320 h_ideal_norm_ideal_le_hyp_10 K _ W _
  haveI : (W.baseChange AlgebraicNumbers).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map W (algebraMap K AlgebraicNumbers)).IsElliptic
  obtain ⟨hprime, h_mem_hyp_1406, hsmooth, h_eq_hyp_914⟩ := h_ideal_norm_ideal_le_hyp_10 (W.baseChange AlgebraicNumbers)
  obtain ⟨A, c, θ, -, -, hA⟩ :=
    (artin_galois_eq_of_mvpoly_poly_lem_130 hprime h_mem_hyp_1406 hsmooth).artin_galois_exists_lem_20
      (h_eq_hyp_9320 (W.baseChange AlgebraicNumbers) (fun P => P.point.out) fun P => (Quotient.out_eq P.point).symm)
  exact ⟨A, c, artin_galois_eq_of_card_lem A θ h_eq_hyp_914, fun R _ e y hy =>
    (hA R e y hy).trans (mvpoly_poly_prop_lem_108 hprime h_mem_hyp_1406 hsmooth e y)⟩

end Arithmetic2.AbelianHeights.Dual
