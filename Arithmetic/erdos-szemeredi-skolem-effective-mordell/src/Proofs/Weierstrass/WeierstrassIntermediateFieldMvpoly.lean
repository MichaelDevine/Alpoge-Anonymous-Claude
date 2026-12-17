import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly2
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq3
import Proofs.NumberField.NumberFieldMod18

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs5699
open WeierstrassCurve.Projective AuxNs1944

variable {K : AuxStruct297}

def ringHomAlgHomDef_8 (g : AuxNs181 K) : aux_sym_4014 →ₐ[K] aux_sym_4014 :=
  { (g.1 : aux_sym_4014 →+* aux_sym_4014) with commutes' := fun r => g.2 _ r.2 }

theorem aux_injective_lem_44 (g : AuxNs181 K) : Function.Injective (ringHomAlgHomDef_8 g) := fun _ _ h => g.1.injective h

theorem aux_lem_610 (g : AuxNs181 K) {v w : Fin 3 → aux_sym_4014} (h : v ≈ w) : ringHomAlgHomDef_8 g ∘ v ≈ ringHomAlgHomDef_8 g ∘ w := by
  obtain ⟨u, hu⟩ := h
  refine ⟨Units.map (ringHomAlgHomDef_8 g : aux_sym_4014 →* aux_sym_4014) u, ?_⟩
  subst hu
  ext i
  simp [Units.smul_def]

theorem eval_eq_lem_43 {p : MvPolynomial (Fin 3) aux_sym_4014} {d : ℕ} (hp : p.IsHomogeneous d) (c : aux_sym_4014)
    (v : Fin 3 → aux_sym_4014) : MvPolynomial.eval (c • v) p = c ^ d * MvPolynomial.eval v p :=
  aux_sym_1701.eval_eq_of_mvpoly_ring_hom_lem_22 (RingHom.id aux_sym_4014) hp c v

theorem of_weierstrass_lem_5 {R : Type*} [CommRing R] (W : WeierstrassCurve.Projective R) :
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

theorem aux_lem_5638 (P : (W.baseChange aux_sym_4014).Point) : (W.baseChange aux_sym_4014).Nonsingular P.point.out := by
  have h := P.nonsingular
  rw [← Quotient.out_eq P.point, nonsingularLift_iff] at h
  exact h

theorem aux_ne_zero_lem_94 (P : (W.baseChange aux_sym_4014).Point) : P.point.out ≠ 0 := by
  intro h
  have hn := (aux_lem_5638 P).2
  rw [h, eval_polynomialX, eval_polynomialY, eval_polynomialZ] at hn
  simp at hn

theorem aux_lem_32125 (g : AuxNs181 K) (P : (W.baseChange aux_sym_4014).Point) :
    (W.baseChange aux_sym_4014).Nonsingular (ringHomAlgHomDef_8 g ∘ P.point.out) :=
  (baseChange_nonsingular W (aux_injective_lem_44 g) _).2 (aux_lem_5638 P)

instance : SMul (AuxNs181 K) (W.baseChange aux_sym_4014).Point where
  smul g P := ⟨(nonsingularLift_iff _).2 (aux_lem_32125 g P)⟩

theorem aux_eq_lem_3331 (g : AuxNs181 K) (P : (W.baseChange aux_sym_4014).Point) :
    (g • P).point = ⟦ringHomAlgHomDef_8 g ∘ P.point.out⟧ := rfl

theorem aux_eq_lem_3424 (g : AuxNs181 K) (P : (W.baseChange aux_sym_4014).Point) {v : Fin 3 → aux_sym_4014} (aux_sym_6589 : P.point = ⟦v⟧) :
    (g • P).point = ⟦ringHomAlgHomDef_8 g ∘ v⟧ := by
  rw [aux_eq_lem_3331]
  refine Quotient.sound (aux_lem_610 g ?_)
  have h := Quotient.mk_out (s := MulAction.orbitRel aux_sym_4014ˣ (Fin 3 → aux_sym_4014)) v
  rw [← aux_sym_6589] at h
  exact h

theorem aux_lem_4244 (g : AuxNs181 K) (P : (W.baseChange aux_sym_4014).Point) :
    (g • P).point.out ≈ ringHomAlgHomDef_8 g ∘ P.point.out :=
  Quotient.mk_out (s := MulAction.orbitRel aux_sym_4014ˣ (Fin 3 → aux_sym_4014)) _

theorem aux_eq_lem_784 (P Q : (W.baseChange aux_sym_4014).Point) :
    (P + Q).point = ⟦(W.baseChange aux_sym_4014).add P.point.out Q.point.out⟧ := by
  rw [WeierstrassCurve.Projective.Point.add_point, ← addMap_eq, Quotient.out_eq, Quotient.out_eq]

instance : DistribMulAction (AuxNs181 K) (W.baseChange aux_sym_4014).Point where
  one_smul P := by
    ext1
    exact Quotient.out_eq P.point
  mul_smul g h P := by
    ext1
    rw [aux_eq_lem_3331, aux_eq_lem_3424 g (h • P) (aux_eq_lem_3331 h P)]
    rfl
  smul_zero g := by
    ext1
    rw [aux_eq_lem_3424 g 0 WeierstrassCurve.Projective.Point.zero_point,
      WeierstrassCurve.Projective.Point.zero_point]
    congr 1
    ext i
    fin_cases i <;> simp
  smul_add g P Q := by
    ext1
    rw [aux_eq_lem_3424 g (P + Q) (aux_eq_lem_784 P Q),
      ← baseChange_add (ringHomAlgHomDef_8 g) (aux_lem_5638 P) (aux_lem_5638 Q), aux_eq_lem_784]
    exact Quotient.sound (add_equiv (Setoid.symm (aux_lem_4244 g P)) (Setoid.symm (aux_lem_4244 g Q)))

theorem of_mvpoly_alg_hom_lem_18 {σ : Type} {f p : MvPolynomial σ K} (hf : f ≠ 0)
    (h : MvPolynomial.map (algebraMap K aux_sym_4014) f ∣ MvPolynomial.map (algebraMap K aux_sym_4014) p) : f ∣ p := by
  obtain ⟨Q, hQ⟩ := h
  have hinj : Function.Injective (MvPolynomial.map (σ := σ) (algebraMap K aux_sym_4014)) :=
    MvPolynomial.map_injective (f := algebraMap K aux_sym_4014) (algebraMap K aux_sym_4014).injective
  have hf' : MvPolynomial.map (algebraMap K aux_sym_4014) f ≠ 0 := fun h0 => hf (hinj (h0.trans (map_zero _).symm))
  have hfix : ∀ m, Q.coeff m ∈ K := by
    intro m
    have := AuxNs372.aux_sym_2246.aux_sym_2496 ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    let g : AuxNs181 K := ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    have hc : (ringHomAlgHomDef_8 g : aux_sym_4014 →+* aux_sym_4014).comp (algebraMap K aux_sym_4014) = algebraMap K aux_sym_4014 :=
      RingHom.ext fun r => (ringHomAlgHomDef_8 g).commutes r
    have e := congrArg (MvPolynomial.map (ringHomAlgHomDef_8 g : aux_sym_4014 →+* aux_sym_4014)) hQ
    rw [map_mul, MvPolynomial.map_map, MvPolynomial.map_map, hc] at e
    have hQ' : MvPolynomial.map (ringHomAlgHomDef_8 g : aux_sym_4014 →+* aux_sym_4014) Q = Q := mul_left_cancel₀ hf' (e.symm.trans hQ)
    have := congrArg (fun P => P.coeff m) hQ'
    simp only [MvPolynomial.coeff_map] at this
    exact this
  refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m ⟨Q.coeff m, hfix m⟩, hinj ?_⟩
  rw [hQ, map_mul, map_sum]
  simp only [MvPolynomial.map_monomial]
  congr 1
  exact (MvPolynomial.support_sum_monomial_coeff Q).symm

theorem aux_eq_lem_14852 (hsmooth : ∀ y : Fin 3 → aux_sym_4014, y ≠ 0 → (W.baseChange aux_sym_4014).Equation y →
    (W.baseChange aux_sym_4014).Nonsingular y) (y : Fin 3 → aux_sym_4014) (hy : (W.baseChange aux_sym_4014).Equation y) :
    ∃ (a : (W.baseChange aux_sym_4014).Point) (c : aux_sym_4014), y = c • a.point.out := by
  by_cases aux_sym_3129 : y = 0
  · exact ⟨0, 0, by rw [aux_sym_3129, zero_smul]⟩
  obtain ⟨u, hu⟩ := Quotient.mk_out (s := MulAction.orbitRel aux_sym_4014ˣ (Fin 3 → aux_sym_4014)) y
  change u • y = _ at hu
  refine ⟨⟨(nonsingularLift_iff y).2 (hsmooth y aux_sym_3129 hy)⟩, ((u⁻¹ : aux_sym_4014ˣ) : aux_sym_4014), ?_⟩
  show y = ((u⁻¹ : aux_sym_4014ˣ) : aux_sym_4014) • (⟦y⟧ : PointClass aux_sym_4014).out
  rw [← hu, Units.smul_def, smul_smul, Units.inv_mul, one_smul]

theorem mvpoly_eval_eq_zero_lem_3 (P : (W.baseChange aux_sym_4014).Point) (c : aux_sym_4014) :
    MvPolynomial.eval (c • P.point.out) (W.baseChange aux_sym_4014).polynomial = 0 := by
  rw [eval_eq_lem_43 (of_weierstrass_lem_5 _), (aux_lem_5638 P).1, mul_zero]

theorem of_mvpoly_prime_lem_6 (hprime : Prime (W.baseChange aux_sym_4014).polynomial)
    (h_step_17180 : ∀ p : MvPolynomial (Fin 3) aux_sym_4014, (∀ y, (W.baseChange aux_sym_4014).Equation y → MvPolynomial.eval y p = 0) →
      (W.baseChange aux_sym_4014).polynomial ∣ p)
    (hsmooth : ∀ y : Fin 3 → aux_sym_4014, y ≠ 0 → (W.baseChange aux_sym_4014).Equation y → (W.baseChange aux_sym_4014).Nonsingular y) :
    aux_sym_1701.AuxNs461 K fun P : (W.baseChange aux_sym_4014).Point => P.point.out where
  nonempty := ⟨0⟩
  ne a := aux_ne_zero_lem_94 a
  inj a b c h := by
    have h' : a.point.out = c • b.point.out := h
    have c0 : c ≠ 0 := by
      rintro rfl
      exact aux_ne_zero_lem_94 a (by rw [h', zero_smul])
    ext1
    rw [← Quotient.out_eq a.point, ← Quotient.out_eq b.point]
    refine Quotient.sound ⟨Units.mk0 c c0, ?_⟩
    show Units.mk0 c c0 • b.point.out = a.point.out
    rw [Units.smul_def, Units.val_mk0, ← h']
  smul g a := by
    obtain ⟨u, hu⟩ := aux_lem_4244 g a
    change u • _ = _ at hu
    refine ⟨((u⁻¹ : aux_sym_4014ˣ) : aux_sym_4014), ?_⟩
    show ringHomAlgHomDef_8 g ∘ a.point.out = ((u⁻¹ : aux_sym_4014ˣ) : aux_sym_4014) • (g • a).point.out
    rw [← hu, Units.smul_def, smul_smul, Units.inv_mul, one_smul]
  closed y _ h := aux_eq_lem_14852 hsmooth y (h _ fun a c => mvpoly_eval_eq_zero_lem_3 a c)
  aux_sym_4779 p q h := by
    have hd : (W.baseChange aux_sym_4014).polynomial ∣ p * q := h_step_17180 _ fun y hy => by
      obtain ⟨a, c, rfl⟩ := aux_eq_lem_14852 hsmooth y hy
      exact h a c
    refine (hprime.dvd_or_dvd hd).imp (fun ⟨r, hr⟩ a c => ?_) fun ⟨r, hr⟩ a c => ?_
    · rw [hr, map_mul, mvpoly_eval_eq_zero_lem_3, zero_mul]
    · rw [hr, map_mul, mvpoly_eval_eq_zero_lem_3, zero_mul]

theorem eq_of_card_lem_11 (A : AuxNs4256 K) (θ : AuxNs372.AuxStruct92 A ≃+ (W.baseChange aux_sym_4014).Point)
    (h_step_5414 : Nat.card {P : (W.baseChange aux_sym_4014).Point // 2 • P = 0} = 4) : AuxNs372.dim A = 1 := by
  have h2 := (aux_sym_1701.aux_sym_199 K A 2 two_ne_zero).2
  have hcard : Nat.card (nsmulAddMonoidHom (α := AuxNs372.AuxStruct92 A) 2).ker =
      Nat.card {P : (W.baseChange aux_sym_4014).Point // 2 • P = 0} := by
    refine Nat.card_congr (θ.toEquiv.subtypeEquiv fun P => ?_)
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
    change 2 • P = 0 ↔ 2 • θ P = 0
    rw [← map_nsmul, AddEquiv.map_eq_zero_iff]
  rw [h2, h_step_5414] at hcard
  have h_step_11716 : 2 ^ (2 * AuxNs372.dim A) = 2 ^ 2 := by rw [hcard]; norm_num
  have := Nat.pow_right_injective (le_refl 2) h_step_11716
  omega

theorem mvpoly_alg_hom_iff_of_ring_hom_lem (hprime : Prime (W.baseChange aux_sym_4014).polynomial)
    (h_step_17180 : ∀ p : MvPolynomial (Fin 3) aux_sym_4014, (∀ y, (W.baseChange aux_sym_4014).Equation y → MvPolynomial.eval y p = 0) →
      (W.baseChange aux_sym_4014).polynomial ∣ p)
    (hsmooth : ∀ y : Fin 3 → aux_sym_4014, y ≠ 0 → (W.baseChange aux_sym_4014).Equation y → (W.baseChange aux_sym_4014).Nonsingular y)
    {R : Type} [CommRing R] (e : K →+* R) (y : Fin 3 → R) :
    (∀ (p : MvPolynomial (Fin 3) K) d, p.IsHomogeneous d →
      (∀ a : (W.baseChange aux_sym_4014).Point, MvPolynomial.eval₂ (algebraMap K aux_sym_4014) a.point.out p = 0) →
        MvPolynomial.eval₂ e y p = 0) ↔ MvPolynomial.eval₂ e y W.polynomial = 0 := by
  have aux_sym_8159 : (W.baseChange aux_sym_4014).polynomial = MvPolynomial.map (algebraMap K aux_sym_4014) W.polynomial :=
    map_polynomial W (algebraMap K aux_sym_4014)
  constructor
  · intro h
    refine h _ 3 (of_weierstrass_lem_5 W) fun a => ?_
    rw [← MvPolynomial.eval_map, ← aux_sym_8159]
    exact (aux_lem_5638 a).1
  · intro h p d hp hp0
    have aux_sym_5060 : (W.baseChange aux_sym_4014).polynomial ∣ MvPolynomial.map (algebraMap K aux_sym_4014) p :=
      h_step_17180 _ fun y' hy' => by
        obtain ⟨a, c', rfl⟩ := aux_eq_lem_14852 hsmooth y' hy'
        rw [MvPolynomial.eval_map, aux_sym_1701.eval_eq_of_mvpoly_ring_hom_lem_22 _ hp, hp0, mul_zero]
    have h_step_30850 : W.polynomial ≠ 0 := fun h0 => hprime.ne_zero (by rw [aux_sym_8159, h0, map_zero])
    rw [aux_sym_8159] at aux_sym_5060
    obtain ⟨q, rfl⟩ := of_mvpoly_alg_hom_lem_18 h_step_30850 aux_sym_5060
    rw [MvPolynomial.eval₂_mul, h, zero_mul]

end AuxNs5699

open AuxNs5699 AuxNs1944 in
theorem aux_lem_16139 : AuxNs5699 := by
  intro h_step_53332 h_step_30888 K _ W _
  haveI : (W.baseChange aux_sym_4014).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map W (algebraMap K aux_sym_4014)).IsElliptic
  obtain ⟨hprime, h_step_17180, hsmooth, h_step_5414⟩ := h_step_30888 (W.baseChange aux_sym_4014)
  obtain ⟨A, c, θ, -, -, hA⟩ :=
    (of_mvpoly_prime_lem_6 hprime h_step_17180 hsmooth).aux_decl_447
      (h_step_53332 (W.baseChange aux_sym_4014) (fun P => P.point.out) fun P => (Quotient.out_eq P.point).symm)
  exact ⟨A, c, eq_of_card_lem_11 A θ h_step_5414, fun R _ e y hy =>
    (hA R e y hy).trans (mvpoly_alg_hom_iff_of_ring_hom_lem hprime h_step_17180 hsmooth e y)⟩

end aux_sym_5167.aux_sym_6953.Dual
