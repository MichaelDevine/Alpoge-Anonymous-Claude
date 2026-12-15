import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_prop_of_ideal_scheme_lem_30 {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) :=
  hU.preimage Z.subschemeι

private theorem card_eq_lem_634 (m : ℕ) (S : Finset (Fin m)) : Sᶜ.card = m - S.card := by
  rw [Finset.card_compl, Fintype.card_fin]

def cardDef_80 (m : ℕ) (S : Finset (Fin m)) : Fin (m - S.card) ↪o Fin m :=
  Sᶜ.orderEmbOfFin (card_eq_lem_634 m S)

theorem schemes_curves_prop_of_card_lem_2 (m : ℕ) (S : Finset (Fin m)) (i : Fin (m - S.card)) :
    cardDef_80 m S i ∉ S :=
  Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ (card_eq_lem_634 m S) i)

theorem card_eq_lem_482 (m : ℕ) (S : Finset (Fin m)) {j : Fin m} (hj : j ∉ S) :
    ∃ i : Fin (m - S.card), cardDef_80 m S i = j := by
  have hmem : j ∈ (↑(Sᶜ) : Set (Fin m)) := Finset.mem_coe.mpr (Finset.mem_compl.mpr hj)
  rw [← Finset.range_orderEmbOfFin Sᶜ (card_eq_lem_634 m S)] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, hi⟩

def mvpolyPolyIdealDef_56 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    Ideal (MvPolynomial (ULift.{u} (Fin m)) k) :=
  Ideal.span ((fun j : Fin m => MvPolynomial.X (ULift.up.{u} j)) '' (S : Set (Fin m)))

theorem mvpoly_poly_ideal_eq_lem_28 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    mvpolyPolyIdealDef_56 k m S =
      Ideal.span ((fun j : Fin m => MvPolynomial.X (ULift.up.{u} j)) '' (S : Set (Fin m))) :=
  rfl

theorem mvpoly_poly_mem_lem_160 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ S) :
    MvPolynomial.X (ULift.up.{u} j) ∈ mvpolyPolyIdealDef_56 k m S :=
  Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩

def mvpolyPolyCardDef_8 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    MvPolynomial (ULift.{u} (Fin (m - S.card))) k →ₐ[k] MvPolynomial (ULift.{u} (Fin m)) k :=
  MvPolynomial.aeval fun i : ULift.{u} (Fin (m - S.card)) =>
    MvPolynomial.X (ULift.up.{u} (cardDef_80 m S i.down))

@[simp] theorem mvpoly_poly_eq_of_card_lem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (i : Fin (m - S.card)) :
    mvpolyPolyCardDef_8 k m S (MvPolynomial.X (ULift.up.{u} i)) =
      MvPolynomial.X (ULift.up.{u} (cardDef_80 m S i)) :=
  MvPolynomial.aeval_X _ _

theorem mvpoly_poly_eq_lem_984 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (a : k) :
    mvpolyPolyCardDef_8 k m S (MvPolynomial.C a) = MvPolynomial.C a := by
  show MvPolynomial.aeval
      (fun i : ULift.{u} (Fin (m - S.card)) => MvPolynomial.X (ULift.up.{u} (cardDef_80 m S i.down)))
      (MvPolynomial.C a) = MvPolynomial.C a
  simp

private def mvpolyPolyCardDef_2 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (j : ULift.{u} (Fin m)) : MvPolynomial (ULift.{u} (Fin (m - S.card))) k :=
  if h : j.down ∈ S then 0
  else MvPolynomial.X (ULift.up.{u} (Classical.choose (card_eq_lem_482 m S h)))

def mvpolyPolyCardDef_10 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] MvPolynomial (ULift.{u} (Fin (m - S.card))) k :=
  MvPolynomial.aeval (mvpolyPolyCardDef_2 k m S)

theorem mvpoly_poly_eq_zero_lem_196 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ S) : mvpolyPolyCardDef_10 k m S (MvPolynomial.X (ULift.up.{u} j)) = 0 := by
  have h1 : mvpolyPolyCardDef_10 k m S (MvPolynomial.X (ULift.up.{u} j)) = mvpolyPolyCardDef_2 k m S (ULift.up.{u} j) :=
    MvPolynomial.aeval_X _ _
  rw [h1]
  exact dif_pos hj

theorem mvpoly_poly_eq_of_card_lem_2 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (i : Fin (m - S.card)) :
    mvpolyPolyCardDef_10 k m S (MvPolynomial.X (ULift.up.{u} (cardDef_80 m S i))) =
      MvPolynomial.X (ULift.up.{u} i) := by
  have hnot : cardDef_80 m S i ∉ S := schemes_curves_prop_of_card_lem_2 m S i
  have h1 : mvpolyPolyCardDef_10 k m S (MvPolynomial.X (ULift.up.{u} (cardDef_80 m S i)))
      = mvpolyPolyCardDef_2 k m S (ULift.up.{u} (cardDef_80 m S i)) := MvPolynomial.aeval_X _ _
  have h2 : mvpolyPolyCardDef_2 k m S (ULift.up.{u} (cardDef_80 m S i))
      = MvPolynomial.X (ULift.up.{u} (Classical.choose (card_eq_lem_482 m S hnot))) :=
    dif_neg hnot
  have h3 : Classical.choose (card_eq_lem_482 m S hnot) = i :=
    (cardDef_80 m S).injective (Classical.choose_spec (card_eq_lem_482 m S hnot))
  rw [h1, h2, h3]

theorem mvpoly_poly_eq_lem_2516 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (a : k) :
    mvpolyPolyCardDef_10 k m S (MvPolynomial.C a) = MvPolynomial.C a := by
  show MvPolynomial.aeval (mvpolyPolyCardDef_2 k m S) (MvPolynomial.C a) = MvPolynomial.C a
  simp

theorem schemes_curves_eq_zero_of_mvpoly_poly_lem_28 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    {q : MvPolynomial (ULift.{u} (Fin m)) k} (hq : q ∈ mvpolyPolyIdealDef_56 k m S) :
    mvpolyPolyCardDef_10 k m S q = 0 := by
  have det_exists_lem_30 : mvpolyPolyIdealDef_56 k m S ≤ RingHom.ker ((mvpolyPolyCardDef_10 k m S).toRingHom) := by
    rw [mvpoly_poly_ideal_eq_lem_28, Ideal.span_le]
    rintro x ⟨j, hj, rfl⟩
    have hx : (mvpolyPolyCardDef_10 k m S).toRingHom (MvPolynomial.X (ULift.up.{u} j)) = 0 :=
      mvpoly_poly_eq_zero_lem_196 k m S (Finset.mem_coe.mp hj)
    exact RingHom.mem_ker.mpr hx
  have h : q ∈ RingHom.ker ((mvpolyPolyCardDef_10 k m S).toRingHom) := det_exists_lem_30 hq
  have h2 : (mvpolyPolyCardDef_10 k m S).toRingHom q = 0 := RingHom.mem_ker.mp h
  exact h2

open scoped TensorProduct in
theorem ideal_prop_lem_28 {P A : Type u} [CommRing P] [CommRing A] {f : P →+* A}
    (hf : f.Etale) (I : Ideal P) :
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale := by
  let h_step_hyp_43924 : Algebra P A := f.toAlgebra
  have hfA : Algebra.Etale P A := hf
  let instQuot : Algebra (P ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have hqm : ∀ x : P, algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) (Ideal.Quotient.mk I x)
      = Ideal.Quotient.mk (Ideal.map f I) (f x) := by
    intro x
    show Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map (Ideal.Quotient.mk I x) = _
    rw [Ideal.quotientMap_mk]
  have hst : IsScalarTower P (P ⧸ I) (A ⧸ Ideal.map f I) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    show Ideal.Quotient.mk (Ideal.map f I) (f x)
      = algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) (algebraMap P (P ⧸ I) x)
    rw [Ideal.Quotient.algebraMap_eq, hqm x]
  have hcomm : ∀ x : P, (1 : P ⧸ I) ⊗ₜ[P] (f x) = (Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A) := by
    intro x
    have h1 : (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) (f x)
        = algebraMap P ((P ⧸ I) ⊗[P] A) x :=
      AlgHom.commutes (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) x
    have h2 : (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A))
        (Ideal.Quotient.mk I x) = algebraMap P ((P ⧸ I) ⊗[P] A) x :=
      AlgHom.commutes (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A)) x
    have h3 : (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) (f x)
        = (1 : P ⧸ I) ⊗ₜ[P] (f x) := rfl
    have h4 : (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A))
        (Ideal.Quotient.mk I x) = (Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A) := rfl
    rw [← h3, ← h4, h1, h2]
  have hb : ∀ (x : P) (a : A),
      (1 : P ⧸ I) ⊗ₜ[P] (f x * a) = (Ideal.Quotient.mk I x) ⊗ₜ[P] a := by
    intro x a
    have e1 : ((1 : P ⧸ I) ⊗ₜ[P] (f x)) * ((1 : P ⧸ I) ⊗ₜ[P] a)
        = (1 : P ⧸ I) ⊗ₜ[P] (f x * a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have e2 : ((Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A)) * ((1 : P ⧸ I) ⊗ₜ[P] a)
        = (Ideal.Quotient.mk I x) ⊗ₜ[P] a := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← e1, ← e2, hcomm]
  obtain ⟨φ, hφ⟩ : ∃ φ : ((P ⧸ I) ⊗[P] A) →ₐ[P ⧸ I] (A ⧸ Ideal.map f I),
      ∀ (q : P ⧸ I) (a : A), φ (q ⊗ₜ[P] a)
        = algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) q * Ideal.Quotient.mk (Ideal.map f I) a :=
    ⟨Algebra.TensorProduct.lift (Algebra.ofId (P ⧸ I) (A ⧸ Ideal.map f I))
        (Ideal.Quotient.mkₐ P (Ideal.map f I)) (fun _ _ => Commute.all _ _),
      fun q a => by
        simp [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk]⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (A ⧸ Ideal.map f I) →+* ((P ⧸ I) ⊗[P] A),
      ∀ a : A, ψ (Ideal.Quotient.mk (Ideal.map f I) a) = (1 : P ⧸ I) ⊗ₜ[P] a := by
    have witt_subspace_eq_zero_lem_174 : ∀ a ∈ Ideal.map f I,
        (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom a = 0 := by
      have hle : Ideal.map f I ≤ RingHom.ker
          (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, RingHom.mem_ker]
        show (1 : P ⧸ I) ⊗ₜ[P] (f x) = 0
        rw [hcomm, Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.zero_tmul]
      intro a ha
      exact RingHom.mem_ker.mp (hle ha)
    exact ⟨Ideal.Quotient.lift (Ideal.map f I)
      (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom witt_subspace_eq_zero_lem_174,
      fun _ => rfl⟩
  have hleft : ∀ t : ((P ⧸ I) ⊗[P] A), ψ (φ t) = t := by
    intro t
    refine TensorProduct.induction_on (motive := fun t => ψ (φ t) = t) t ?_ ?_ ?_
    · simp
    · intro q a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [hφ, hqm, ← map_mul (Ideal.Quotient.mk (Ideal.map f I)), hψ]
      exact hb x a
    · intro u v hu core_arithmetic_eq_lem_15176
      rw [map_add, map_add, hu, core_arithmetic_eq_lem_15176]
  have hsurj : Function.Surjective φ := by
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨(1 : P ⧸ I) ⊗ₜ[P] a, by rw [hφ, map_one, one_mul]⟩
  have e : ((P ⧸ I) ⊗[P] A) ≃ₐ[P ⧸ I] (A ⧸ Ideal.map f I) :=
    AlgEquiv.ofBijective φ ⟨Function.LeftInverse.injective hleft, hsurj⟩
  have hbc : Algebra.Etale (P ⧸ I) ((P ⧸ I) ⊗[P] A) := inferInstance
  have hfe : Algebra.FormallyEtale (P ⧸ I) ((P ⧸ I) ⊗[P] A) := hbc.formallyEtale
  have hfp : Algebra.FinitePresentation (P ⧸ I) ((P ⧸ I) ⊗[P] A) := hbc.finitePresentation
  show Algebra.Etale (P ⧸ I) (A ⧸ Ideal.map f I)
  exact ⟨Algebra.FormallyEtale.of_equiv e, hfp.equiv e⟩

private theorem schemes_curves_eq_of_mvpoly_poly_lem_84 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (q : MvPolynomial (ULift.{u} (Fin (m - S.card))) k) :
    mvpolyPolyCardDef_10 k m S (mvpolyPolyCardDef_8 k m S q) = q := by
  have h : (mvpolyPolyCardDef_10 k m S).comp (mvpolyPolyCardDef_8 k m S) = AlgHom.id k _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    obtain ⟨i⟩ := i
    rw [AlgHom.comp_apply, mvpoly_poly_eq_of_card_lem, mvpoly_poly_eq_of_card_lem_2, AlgHom.id_apply]
  exact DFunLike.congr_fun h q

private theorem ideal_eq_of_mvpoly_poly_lem_92 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (p : MvPolynomial (ULift.{u} (Fin m)) k) :
    Ideal.Quotient.mk (mvpolyPolyIdealDef_56 k m S) (mvpolyPolyCardDef_8 k m S (mvpolyPolyCardDef_10 k m S p))
      = Ideal.Quotient.mk (mvpolyPolyIdealDef_56 k m S) p := by
  have h : (Ideal.Quotient.mkₐ k (mvpolyPolyIdealDef_56 k m S)).comp
        ((mvpolyPolyCardDef_8 k m S).comp (mvpolyPolyCardDef_10 k m S))
      = Ideal.Quotient.mkₐ k (mvpolyPolyIdealDef_56 k m S) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    obtain ⟨j⟩ := j
    by_cases hj : j ∈ S
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, mvpoly_poly_eq_zero_lem_196 k m S hj, map_zero, map_zero]
      symm
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact mvpoly_poly_mem_lem_160 k m S hj
    · obtain ⟨i, rfl⟩ := card_eq_lem_482 m S hj
      rw [AlgHom.comp_apply, AlgHom.comp_apply, mvpoly_poly_eq_of_card_lem_2, mvpoly_poly_eq_of_card_lem]
  exact DFunLike.congr_fun h p

private theorem ideal_bij_prop_lem (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) :
    Function.Bijective
      ((Ideal.Quotient.mk (mvpolyPolyIdealDef_56 k m S)).comp (mvpolyPolyCardDef_8 k m S).toRingHom) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    have hq' : mvpolyPolyCardDef_8 k m S q ∈ mvpolyPolyIdealDef_56 k m S :=
      (Ideal.Quotient.eq_zero_iff_mem).1 hq
    have h0 := schemes_curves_eq_zero_of_mvpoly_poly_lem_28 k m S hq'
    rwa [schemes_curves_eq_of_mvpoly_poly_lem_84] at h0
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨mvpolyPolyCardDef_10 k m S p, ?_⟩
    show Ideal.Quotient.mk (mvpolyPolyIdealDef_56 k m S) (mvpolyPolyCardDef_8 k m S (mvpolyPolyCardDef_10 k m S p))
        = Ideal.Quotient.mk (mvpolyPolyIdealDef_56 k m S) p
    exact ideal_eq_of_mvpoly_poly_lem_92 k m S p

theorem ideal_prop_of_mvpoly_poly_lem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    {A : Type u} [CommRing A] (f : MvPolynomial (ULift.{u} (Fin m)) k →+* A)
    (hf : f.Etale) (J : Ideal A) (matrix_eq_zero_lem_168 : J = Ideal.map f (mvpolyPolyIdealDef_56 k m S)) :
    (((Ideal.Quotient.mk J).comp f).comp (mvpolyPolyCardDef_8 k m S).toRingHom).Etale := by
  subst matrix_eq_zero_lem_168
  have hcomp : ((Ideal.Quotient.mk (Ideal.map f (mvpolyPolyIdealDef_56 k m S))).comp f).comp
        (mvpolyPolyCardDef_8 k m S).toRingHom
      = (Ideal.quotientMap (Ideal.map f (mvpolyPolyIdealDef_56 k m S)) f Ideal.le_comap_map).comp
        ((Ideal.Quotient.mk (mvpolyPolyIdealDef_56 k m S)).comp (mvpolyPolyCardDef_8 k m S).toRingHom) :=
    RingHom.ext fun q => by
      simp only [RingHom.comp_apply, Ideal.quotientMap_mk]
  rw [hcomp]
  apply RingHom.Etale.stableUnderComposition
  · apply RingHom.Etale.of_bijective
    exact ideal_bij_prop_lem k m S
  · exact ideal_prop_lem_28 hf (mvpolyPolyIdealDef_56 k m S)

private theorem schemes_curves_prop_of_mvpoly_poly_lem_104 {k : Type u} [Field k] {n : ℕ}
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : MvPolynomial (ULift.{u} (Fin n)) k →+* A)
    (hfe : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) A _ _ f.toAlgebra)
    (ρ : A →+* B) (D : Derivation k A A) (D' : Derivation k B B)
    (hC : ∀ a : k, f (MvPolynomial.C a) = algebraMap k A a)
    (h_step_hyp_47754 : ∀ a : k, ρ (algebraMap k A a) = algebraMap k B a)
    (hX : ∀ j : ULift.{u} (Fin n),
      ρ (D (f (MvPolynomial.X j))) = D' (ρ (f (MvPolynomial.X j))))
    (x : A) : ρ (D x) = D' (ρ x) := by
  let h_step_hyp_43924 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) A := f.toAlgebra
  let h_step_hyp_23712 : Algebra A B := ρ.toAlgebra
  let h_step_hyp_60366 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) B := (ρ.comp f).toAlgebra
  have hst : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) A B :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_hyp_19682 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) A := hfe
  have hfu : Algebra.FormallyUnramified (MvPolynomial (ULift.{u} (Fin n)) k) A := inferInstance
  have hsub : Subsingleton (KaehlerDifferential (MvPolynomial (ULift.{u} (Fin n)) k) A) :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential ..
  have key : ∀ a y : A, ρ (D (a * y)) - D' (ρ (a * y))
      = ρ a * (ρ (D y) - D' (ρ y)) + ρ y * (ρ (D a) - D' (ρ a)) := by
    intro a y
    simp only [Derivation.leibniz, map_mul, map_add, smul_eq_mul]
    ring
  have hP : ∀ q : MvPolynomial (ULift.{u} (Fin n)) k, ρ (D (f q)) = D' (ρ (f q)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [hC a, h_step_hyp_47754 a]
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q j hq =>
        have hk := key (f q) (f (MvPolynomial.X j))
        rw [hq, hX j, sub_self, sub_self, mul_zero, mul_zero, add_zero, ← map_mul f] at hk
        exact sub_eq_zero.mp hk
  let G : Derivation (MvPolynomial (ULift.{u} (Fin n)) k) A B :=
    { toFun := fun y => ρ (D y) - D' (ρ y)
      map_add' := by
        intro a b
        show ρ (D (a + b)) - D' (ρ (a + b))
            = (ρ (D a) - D' (ρ a)) + (ρ (D b) - D' (ρ b))
        simp only [map_add]
        ring
      map_smul' := by
        intro r y
        show ρ (D (r • y)) - D' (ρ (r • y)) = r • (ρ (D y) - D' (ρ y))
        have hsA : r • y = f r * y := rfl
        have hsB : ∀ b : B, r • b = ρ (f r) * b := fun _ => rfl
        rw [hsA, hsB, key, hP r]
        ring
      map_one_eq_zero' := by
        show ρ (D 1) - D' (ρ 1) = 0
        simp
      leibniz' := by
        intro a b
        show ρ (D (a * b)) - D' (ρ (a * b))
            = a • (ρ (D b) - D' (ρ b)) + b • (ρ (D a) - D' (ρ a))
        have hsA : ∀ (a : A) (b : B), a • b = ρ a * b := fun _ _ => rfl
        rw [hsA, hsA]
        exact key a b }
  have hfin : ρ (D x) - D' (ρ x) = 0 := by
    have h_mvpoly_poly_eq_zero_hyp_2 : (KaehlerDifferential.D (MvPolynomial (ULift.{u} (Fin n)) k) A) x = 0 :=
      Subsingleton.elim _ _
    have h2 : G.liftKaehlerDifferential
        ((KaehlerDifferential.D (MvPolynomial (ULift.{u} (Fin n)) k) A) x) = G x :=
      Derivation.liftKaehlerDifferential_comp_D G x
    rw [h_mvpoly_poly_eq_zero_hyp_2, map_zero] at h2
    exact h2.symm
  exact sub_eq_zero.mp hfin

theorem SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_524 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U V : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    (hVU : V ≤ U) (j : Fin m) :
    (c.core_arithmetic_prop_of_inj_lem hVU).artinGaloisDef_50 j = (X.presheaf.map (homOfLE hVU).op).hom (c.artinGaloisDef_50 j) := by
  have key : ∀ {A B C D : (Opens ↥X)ᵒᵖ} {R : CommRingCat.{u}} (f : R ⟶ X.presheaf.obj A)
      (α : A ⟶ B) (β : B ⟶ D) (γ : A ⟶ C) (δ : C ⟶ D) (z : R),
      (X.presheaf.map β).hom ((f ≫ X.presheaf.map α).hom z)
        = (X.presheaf.map δ).hom ((X.presheaf.map γ).hom (f.hom z)) := by
    intro A B C D R f α β γ δ z
    have h : X.presheaf.map α ≫ X.presheaf.map β = X.presheaf.map γ ≫ X.presheaf.map δ :=
      (X.presheaf.map_comp α β).symm.trans
        ((congrArg X.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
          (X.presheaf.map_comp γ δ))
    exact congrArg (fun g : X.presheaf.obj A ⟶ X.presheaf.obj D => g.hom (f.hom z)) h
  simp [SchemesCurvesNs632.core_arithmetic_prop_of_inj_lem, SchemesCurvesNs632.artinGaloisDef_50]
  all_goals
    first
      | rfl
      | exact key _ _ _ _ _ _

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem SchemesCurvesNs632.ideal_eq_lem_350 (c : SchemesCurvesNs632 p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) :
    Ideal.map c.idealDef_158 (mvpolyPolyIdealDef_56 k m S) = Z.ideal ⟨U, hU⟩ := by
  have h_eq_hyp_9734 : (fun j : Fin m => c.idealDef_158 (MvPolynomial.X (ULift.up.{u} j))) = c.artinGaloisDef_50 :=
    funext fun j => c.mvpoly_poly_eq_lem_468 j
  rw [c.ideal_eq_lem_158 hU Z S h, mvpoly_poly_ideal_eq_lem_28, Ideal.map_span]
  congr 1
  rw [Set.image_image]
  exact congrArg (fun g => g '' (S : Set (Fin m))) h_eq_hyp_9734

def SchemesCurvesNs632.schemeIdealCardDef (c : SchemesCurvesNs632 p U m) (Z : X.IdealSheafData)
    (S : Finset (Fin m)) (i : ULift.{u} (Fin (m - S.card))) :
    Γ((Z.subschemeι ⁻¹ᵁ U).toScheme, ⊤) :=
  (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
    ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.artinGaloisDef_50 (cardDef_80 m S i.down)))

private theorem scheme_eq_lem_70 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)) :
    ((f ≫ g).appTop).hom x = (f.appTop).hom ((g.appTop).hom x) := rfl

private theorem schemes_curves_eq_lem_2304 {A B : CommRingCat.{u}} (e : A ≅ B) (x : A) :
    e.inv.hom (e.hom.hom x) = x := by
  simp

private theorem schemes_curves_eq_lem_3962 {A B : CommRingCat.{u}} (e : A ≅ B) (x : B) :
    e.hom.hom (e.inv.hom x) = x := by
  simp

private theorem bij_prop_lem_18 {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Bijective e.inv.hom := by
  constructor
  · intro x y hxy
    have h := congrArg e.hom.hom hxy
    rwa [schemes_curves_eq_lem_3962, schemes_curves_eq_lem_3962] at h
  · intro x
    exact ⟨e.hom.hom x, schemes_curves_eq_lem_2304 e x⟩

private theorem schemes_curves_eq_of_scheme_lem_384 {A B : Scheme.{u}} (e : A ≅ B) (x : Γ(A, ⊤)) :
    (e.hom.appTop).hom ((e.inv.appTop).hom x) = x := by
  have h1 : ((e.hom ≫ e.inv).appTop).hom x
      = ((CategoryTheory.CategoryStruct.id A : A ⟶ A).appTop).hom x := by rw [e.hom_inv_id]
  rw [scheme_eq_lem_70] at h1
  rw [h1]
  simp

private theorem mvpoly_poly_scheme_eq_lem_16 (K : Type u) [Field K] (n : ℕ)
    (x : MvPolynomial (ULift.{u} (Fin n)) K) :
    mvpolyPolyDef_404 K n x =
      ((AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom.appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv.hom x) :=
  rfl

private theorem mvpoly_poly_eq_lem_692 (K : Type u) [Field K] (n : ℕ) (i : ULift.{u} (Fin n)) :
    mvpolyPolyDef_404 K n (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of K)) i := by
  have h := AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of K) i
  rw [mvpoly_poly_scheme_eq_lem_16, ← h]
  exact schemes_curves_eq_of_scheme_lem_384
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)) _

private theorem mvpoly_poly_scheme_eq_lem_12 (K : Type u) [Field K] (n : ℕ) (a : K) :
    mvpolyPolyDef_404 K n (MvPolynomial.C a) =
      ((schemesCurvesDef_378 K n).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) := by
  have h_mem_hyp_1504 : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv ≫
      schemesCurvesDef_378 K n =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) :=
    AffineSpace.SpecIso_inv_over ..
  have h_eq_hyp_5218 : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom ≫
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))
      = schemesCurvesDef_378 K n := by
    rw [← h_mem_hyp_1504, Iso.hom_inv_id_assoc]
  have h1 : ((Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom (MvPolynomial.C a)
      = ((Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) := by
    have log_height_abs_le_lem := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))
    show ((CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom a = _
    conv_lhs => rw [log_height_abs_le_lem]
    rfl
  rw [mvpoly_poly_scheme_eq_lem_16, h1, ← scheme_eq_lem_70, h_eq_hyp_5218]

private theorem schemes_curves_prop_lem_34 {R T : CommRingCat.{u}} (φ : R ⟶ T) (hφ : φ.hom.Etale) :
    Etale (Spec.map φ) := by
  rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale)]
  exact hφ

private theorem schemes_curves_prop_of_mvpoly_poly_lem_34 {h_scheme_hyp_10 : Scheme.{u}} [IsAffine h_scheme_hyp_10]
    {K : Type u} [Field K]
    {n : ℕ} (q : h_scheme_hyp_10 ⟶ Spec (CommRingCat.of K)) (v : ULift.{u} (Fin n) → Γ(h_scheme_hyp_10, ⊤))
    (core_arithmetic_eq_lem_15176 : (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
      (AffineSpace.homOfVector q v ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom).Etale) :
    Etale (AffineSpace.homOfVector q v) := by
  set f := AffineSpace.homOfVector q v
  set e := AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)
  set φ := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
      (f ≫ e.hom).appTop with hφ
  have h_step_hyp_4032 : φ.hom.Etale := core_arithmetic_eq_lem_15176
  have nat : (f ≫ e.hom) ≫
      (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).toSpecΓ
      = h_scheme_hyp_10.toSpecΓ ≫ Spec.map (f ≫ e.hom).appTop := Scheme.toSpecΓ_naturality _
  have key : f = h_scheme_hyp_10.toSpecΓ ≫ Spec.map φ ≫ e.inv := by
    rw [hφ, Spec.map_comp]
    calc f = ((f ≫ e.hom) ≫
        (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).toSpecΓ) ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫ e.inv := by simp
      _ = (h_scheme_hyp_10.toSpecΓ ≫ Spec.map (f ≫ e.hom).appTop) ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫ e.inv := by rw [nat]
      _ = h_scheme_hyp_10.toSpecΓ ≫ (Spec.map (f ≫ e.hom).appTop ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv) ≫ e.inv := by
            simp [Category.assoc]
  have : Etale (Spec.map φ) := schemes_curves_prop_lem_34 φ h_step_hyp_4032
  rw [key]
  infer_instance

private theorem mvpoly_poly_scheme_eq_lem_18 {h_scheme_hyp_10 : Scheme.{u}} {K : Type u} [Field K] {n : ℕ}
    (F : h_scheme_hyp_10 ⟶ schemeDef_144 K n) (x : MvPolynomial (ULift.{u} (Fin n)) K) :
    (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
        (F ≫ (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom) x
      = (F.appTop).hom (mvpolyPolyDef_404 K n x) := by
  rw [mvpoly_poly_scheme_eq_lem_16]
  show ((F ≫ (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv.hom x) = _
  rw [scheme_eq_lem_70]

private theorem ideal_eq_lem_74 (MatrixLinearNs2588 : X.IdealSheafData) (IsAbsEqPred44 : X.Opens)
    (hUo : IsAffineOpen IsAbsEqPred44) (z : Γ(X, IsAbsEqPred44)) :
    (MatrixLinearNs2588.subschemeι.appLE IsAbsEqPred44 (MatrixLinearNs2588.subschemeι ⁻¹ᵁ IsAbsEqPred44) le_rfl).hom z
      = (MatrixLinearNs2588.subschemeObjIso ⟨IsAbsEqPred44, hUo⟩).inv.hom
          (Ideal.Quotient.mk (MatrixLinearNs2588.ideal ⟨IsAbsEqPred44, hUo⟩) z) := by
  have hh : MatrixLinearNs2588.subschemeι.app IsAbsEqPred44
      = CommRingCat.ofHom (Ideal.Quotient.mk (MatrixLinearNs2588.ideal ⟨IsAbsEqPred44, hUo⟩)) ≫
        (MatrixLinearNs2588.subschemeObjIso ⟨IsAbsEqPred44, hUo⟩).inv :=
    Scheme.IdealSheafData.subschemeι_app MatrixLinearNs2588 ⟨IsAbsEqPred44, hUo⟩
  have h2 : MatrixLinearNs2588.subschemeι.appLE IsAbsEqPred44 (MatrixLinearNs2588.subschemeι ⁻¹ᵁ IsAbsEqPred44) le_rfl = MatrixLinearNs2588.subschemeι.app IsAbsEqPred44 := by
    simp [Scheme.Hom.appLE]
  rw [h2]
  conv_lhs => rw [hh]
  rfl

private theorem schemes_curves_eq_of_mvpoly_poly_lem_108 (c : SchemesCurvesNs632 p U m)
    (x : MvPolynomial (ULift.{u} (Fin m)) k) :
    c.idealDef_158 x = U.topIso.hom.hom (c.map.appTop.hom (mvpolyPolyDef_404 k m x)) :=
  rfl

private theorem schemes_curves_eq_of_ideal_scheme_lem_1002 {h_scheme_hyp_10 h_scheme_hyp_32 : Scheme.{u}} (q : h_scheme_hyp_10 ⟶ h_scheme_hyp_32)
    (MatrixLinearNs2588 : h_scheme_hyp_10.IdealSheafData) (IsAbsEqPred44 : h_scheme_hyp_10.Opens) (x : Γ(h_scheme_hyp_32, ⊤)) :
    (MatrixLinearNs2588.subschemeι ⁻¹ᵁ IsAbsEqPred44).topIso.inv.hom
        ((MatrixLinearNs2588.subschemeι.appLE IsAbsEqPred44 (MatrixLinearNs2588.subschemeι ⁻¹ᵁ IsAbsEqPred44) le_rfl).hom
          (IsAbsEqPred44.topIso.hom.hom (((IsAbsEqPred44.ι ≫ q).appTop).hom x)))
      = (((MatrixLinearNs2588.subschemeι ⁻¹ᵁ IsAbsEqPred44).ι ≫ (MatrixLinearNs2588.subschemeι ≫ q)).appTop).hom x := by
  have h_step_hyp_21644 : q ⁻¹ᵁ (⊤ : h_scheme_hyp_32.Opens) = ⊤ := by simp
  have h_eq_hyp_8274 : (MatrixLinearNs2588.subschemeι ≫ q) ⁻¹ᵁ (⊤ : h_scheme_hyp_32.Opens) = ⊤ := by simp
  have e1 : IsAbsEqPred44 ≤ q ⁻¹ᵁ (⊤ : h_scheme_hyp_32.Opens) := le_top.trans h_step_hyp_21644.ge
  have e2 : (MatrixLinearNs2588.subschemeι ⁻¹ᵁ IsAbsEqPred44) ≤ (MatrixLinearNs2588.subschemeι ≫ q) ⁻¹ᵁ (⊤ : h_scheme_hyp_32.Opens) :=
    le_top.trans h_eq_hyp_8274.ge
  have hq : (IsAbsEqPred44.ι ≫ q).appTop = q.appLE ⊤ IsAbsEqPred44 e1 ≫ IsAbsEqPred44.topIso.inv :=
    (schemes_curves_eq_of_scheme_lem_108 q IsAbsEqPred44 e1).symm
  have norm_le_lem_540 : (MatrixLinearNs2588.subschemeι ≫ q).appLE ⊤ (MatrixLinearNs2588.subschemeι ⁻¹ᵁ IsAbsEqPred44) e2 ≫
        (MatrixLinearNs2588.subschemeι ⁻¹ᵁ IsAbsEqPred44).topIso.inv
      = ((MatrixLinearNs2588.subschemeι ⁻¹ᵁ IsAbsEqPred44).ι ≫ (MatrixLinearNs2588.subschemeι ≫ q)).appTop :=
    schemes_curves_eq_of_scheme_lem_108 (MatrixLinearNs2588.subschemeι ≫ q) (MatrixLinearNs2588.subschemeι ⁻¹ᵁ IsAbsEqPred44) e2
  have key : (IsAbsEqPred44.ι ≫ q).appTop ≫ IsAbsEqPred44.topIso.hom ≫
        MatrixLinearNs2588.subschemeι.appLE IsAbsEqPred44 (MatrixLinearNs2588.subschemeι ⁻¹ᵁ IsAbsEqPred44) le_rfl ≫
          (MatrixLinearNs2588.subschemeι ⁻¹ᵁ IsAbsEqPred44).topIso.inv
      = ((MatrixLinearNs2588.subschemeι ⁻¹ᵁ IsAbsEqPred44).ι ≫ (MatrixLinearNs2588.subschemeι ≫ q)).appTop := by
    rw [hq, ← norm_le_lem_540, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  show ((IsAbsEqPred44.ι ≫ q).appTop ≫ IsAbsEqPred44.topIso.hom ≫
      MatrixLinearNs2588.subschemeι.appLE IsAbsEqPred44 (MatrixLinearNs2588.subschemeι ⁻¹ᵁ IsAbsEqPred44) le_rfl ≫
        (MatrixLinearNs2588.subschemeι ⁻¹ᵁ IsAbsEqPred44).topIso.inv).hom x = _
  rw [key]

private theorem mvpoly_poly_eq_of_ideal_lem_4 (c : SchemesCurvesNs632 p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m)) :
    (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin (m - S.card))) k))).inv ≫
        (AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
            (c.schemeIdealCardDef Z S) ≫
          (AffineSpace.SpecIso (ULift.{u} (Fin (m - S.card)))
            (CommRingCat.of k)).hom).appTop).hom)
      = ((((Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom).comp
            ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom)).comp
          (((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)).comp c.idealDef_158).comp
            (mvpolyPolyCardDef_8 k m S).toRingHom)) := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · have val_fld_1804 : AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.schemeIdealCardDef Z S) ≫ schemesCurvesDef_378 k (m - S.card)
        = (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p) := AffineSpace.homOfVector_over ..
    rw [mvpoly_poly_scheme_eq_lem_18, mvpoly_poly_scheme_eq_lem_12, ← scheme_eq_lem_70, val_fld_1804]
    show _ = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
      ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom
        (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)
          (c.idealDef_158 (mvpolyPolyCardDef_8 k m S (MvPolynomial.C a)))))
    rw [mvpoly_poly_eq_lem_984, schemes_curves_eq_of_mvpoly_poly_lem_108, mvpoly_poly_scheme_eq_lem_12, ← scheme_eq_lem_70,
      c.val_fld_5964, ← ideal_eq_lem_74 Z U hU, schemes_curves_eq_of_ideal_scheme_lem_1002]
  · obtain ⟨i⟩ := i
    rw [mvpoly_poly_scheme_eq_lem_18, mvpoly_poly_eq_lem_692, AffineSpace.homOfVector_appTop_coord]
    show (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.artinGaloisDef_50 (cardDef_80 m S i)))
      = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom
          (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)
            (c.idealDef_158 (mvpolyPolyCardDef_8 k m S (MvPolynomial.X (ULift.up.{u} i))))))
    rw [mvpoly_poly_eq_of_card_lem, SchemesCurvesNs632.mvpoly_poly_eq_lem_468, ← ideal_eq_lem_74 Z U hU]

theorem SchemesCurvesNs632.schemes_curves_prop_of_ideal_lem_128 (c : SchemesCurvesNs632 p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) :
    Etale (AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
      (c.schemeIdealCardDef Z S)) := by
  have polynomial_rings_le_lem_1622 : IsAffine (Z.subschemeι ⁻¹ᵁ U).toScheme := schemes_curves_prop_of_ideal_scheme_lem_30 Z hU
  refine schemes_curves_prop_of_mvpoly_poly_lem_34 _ _ ?_
  rw [mvpoly_poly_eq_of_ideal_lem_4 c hU Z S]
  apply RingHom.Etale.stableUnderComposition
  · exact ideal_prop_of_mvpoly_poly_lem k m S c.idealDef_158 (c.schemes_curves_prop_lem_92 hU) (Z.ideal ⟨U, hU⟩)
      (c.ideal_eq_lem_350 hU Z S h).symm
  · apply RingHom.Etale.of_bijective
    exact (bij_prop_lem_18 (Z.subschemeι ⁻¹ᵁ U).topIso).comp
      (bij_prop_lem_18 (Z.subschemeObjIso ⟨U, hU⟩))

def SchemesCurvesNs632.cardIdealDef (c : SchemesCurvesNs632 p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) :
    SchemesCurvesNs632 (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U) (m - S.card) :=
  SchemesCurvesNs632.matrixLinearDef_706 (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U) (c.schemeIdealCardDef Z S)
    (c.schemes_curves_prop_of_ideal_lem_128 hU Z S h)

theorem SchemesCurvesNs632.schemes_curves_eq_of_ideal_card_lem (c : SchemesCurvesNs632 p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (i : Fin (m - S.card)) :
    (c.cardIdealDef hU Z S h).artinGaloisDef_50 i =
      (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.artinGaloisDef_50 (cardDef_80 m S i)) := by
  have h_step_hyp_57948 : (c.cardIdealDef hU Z S h).map =
      AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.schemeIdealCardDef Z S) :=
    SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_584 (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U)
      (c.schemeIdealCardDef Z S) (c.schemes_curves_prop_of_ideal_lem_128 hU Z S h)
  have h_step_hyp_46074 : ((c.cardIdealDef hU Z S h).map.appTop).hom
      (AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up i : ULift.{u} (Fin (m - S.card))))
      = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
          ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
            (c.artinGaloisDef_50 (cardDef_80 m S i))) := by
    rw [h_step_hyp_57948]
    apply AffineSpace.homOfVector_appTop_coord
  rw [SchemesCurvesNs632.schemes_curves_eq_lem_2450 (c.cardIdealDef hU Z S h) i, h_step_hyp_46074]
  exact schemes_curves_eq_lem_3962 _ _

private theorem schemes_curves_eq_of_mvpoly_poly_lem_166 (c : SchemesCurvesNs632 p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (x : MvPolynomial (ULift.{u} (Fin (m - S.card))) k) :
    (c.cardIdealDef hU Z S h).idealDef_158 x
      = (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (c.idealDef_158 (mvpolyPolyCardDef_8 k m S x)) := by
  have h_step_hyp_57948 : (c.cardIdealDef hU Z S h).map =
      AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.schemeIdealCardDef Z S) :=
    SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_584 (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U)
      (c.schemeIdealCardDef Z S) (c.schemes_curves_prop_of_ideal_lem_128 hU Z S h)
  have hψ := DFunLike.congr_fun (mvpoly_poly_eq_of_ideal_lem_4 c hU Z S) x
  simp only [RingHom.comp_apply] at hψ
  rw [schemes_curves_eq_of_mvpoly_poly_lem_108 (c.cardIdealDef hU Z S h) x, h_step_hyp_57948, ← mvpoly_poly_scheme_eq_lem_18, hψ,
    schemes_curves_eq_lem_3962]
  exact (ideal_eq_lem_74 Z U hU _).symm

private theorem schemes_curves_eq_lem_2142 {W : Scheme.{u}} {A B C : (Opens ↥W)ᵒᵖ}
    (α : A ⟶ B) (β : B ⟶ C) (γ : A ⟶ C) :
    W.presheaf.map α ≫ W.presheaf.map β = W.presheaf.map γ :=
  (W.presheaf.map_comp α β).symm.trans
    (congrArg W.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

private theorem schemes_curves_eq_of_scheme_lem_1060 {W : Scheme.{u}} (V : W.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp [Scheme.Hom.appLE]
  exact schemes_curves_eq_lem_2142 _ _ _

private theorem schemes_curves_eq_of_ideal_card_lem_2 (c : SchemesCurvesNs632 p U m)
    (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (i : Fin (m - S.card)) :
    ((c.cardIdealDef hU Z S h).map.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
      (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.artinGaloisDef_50 (cardDef_80 m S i))) := by
  simp [SchemesCurvesNs632.cardIdealDef, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_584,
    SchemesCurvesNs632.schemeIdealCardDef]

theorem SchemesCurvesNs632.schemes_curves_eq_of_ideal_card_lem_6 (c : SchemesCurvesNs632 p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (i : Fin (m - S.card)) (E : X.IdealSheafData)
    (hE : idealSchemeIdealDef_4 E U = c.mvpolyPolyIdealDef_54 {cardDef_80 m S i}) :
    idealSchemeIdealDef_4 (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U) =
      (c.cardIdealDef hU Z S h).mvpolyPolyIdealDef_54 {i} := by
  have h_step_hyp_28078 : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) := schemes_curves_prop_of_ideal_scheme_lem_30 Z hU
  have polynomial_rings_le_lem_1622 : IsAffine (Z.subschemeι ⁻¹ᵁ U).toScheme := h_step_hyp_28078
  have hAa : IsAffine (schemeDef_144 k (m - S.card)) := inferInstance
  have e1 : (⊤ : ((Z.subschemeι ⁻¹ᵁ U).toScheme).Opens) ≤
      (Z.subschemeι ⁻¹ᵁ U).ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U) := by simp
  have val_fld_5668 : (idealSchemeIdealDef_4 (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).ideal
        ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map ((Z.subschemeι ⁻¹ᵁ U).ι.appLE (Z.subschemeι ⁻¹ᵁ U) ⊤ e1).hom
        ((E.comap Z.subschemeι).ideal ⟨Z.subschemeι ⁻¹ᵁ U, h_step_hyp_28078⟩) :=
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 (E.comap Z.subschemeι)
      (Z.subschemeι ⁻¹ᵁ U).ι ⟨Z.subschemeι ⁻¹ᵁ U, h_step_hyp_28078⟩ ⟨⊤, isAffineOpen_top _⟩ e1
  have hL2 : (E.comap Z.subschemeι).ideal ⟨Z.subschemeι ⁻¹ᵁ U, h_step_hyp_28078⟩ =
      Ideal.map (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (E.ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 E Z.subschemeι ⟨U, hU⟩
      ⟨Z.subschemeι ⁻¹ᵁ U, h_step_hyp_28078⟩ le_rfl
  have val_fld_4420 : E.ideal ⟨U, hU⟩ = Ideal.span {c.artinGaloisDef_50 (cardDef_80 m S i)} := by
    rw [c.ideal_eq_lem_158 hU E {cardDef_80 m S i} hE, Finset.coe_singleton,
      Set.image_singleton]
  have hR1 : ((c.cardIdealDef hU Z S h).mvpolyPolyIdealDef_54 {i}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map ((c.cardIdealDef hU Z S h).map.appTop).hom
        ((idealDef_246 k (m - S.card) {i}).ideal ⟨⊤, isAffineOpen_top _⟩) := by
    rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210]
    exact Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_418 _ _
  have h_le_hyp_668 : (idealDef_246 k (m - S.card) {i}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)} := by
    rw [ideal_scheme_eq_lem_48, Scheme.IdealSheafData.ideal_scheme_eq_lem_24, Finset.coe_singleton,
      Set.image_singleton]
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  show (idealSchemeIdealDef_4 (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).ideal
      ⟨⊤, isAffineOpen_top _⟩ =
    ((c.cardIdealDef hU Z S h).mvpolyPolyIdealDef_54 {i}).ideal ⟨⊤, isAffineOpen_top _⟩
  rw [val_fld_5668, hL2, val_fld_4420, hR1, h_le_hyp_668]
  simp only [Ideal.map_span, Set.image_singleton]
  rw [schemes_curves_eq_of_ideal_card_lem_2, schemes_curves_eq_of_scheme_lem_1060]

theorem schemes_curves_eq_of_ideal_scheme_lem_526 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (U : X.Opens) (E : X.IdealSheafData) (hE : idealSchemeIdealDef_4 E U = ⊤) :
    idealSchemeIdealDef_4 (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U) = ⊤ := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_962] at hE
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι Z.subschemeι U, Scheme.IdealSheafData.comap_comp, hE,
    Scheme.IdealSheafData.comap_top]

theorem surj_prop_of_ideal_scheme_lem_2 {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Function.Surjective (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom := by
  intro y
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := Z.ideal ⟨U, hU⟩)
    ((Z.subschemeObjIso ⟨U, hU⟩).hom.hom y)
  refine ⟨z, ?_⟩
  rw [ideal_eq_lem_74 Z U hU, hz]
  exact schemes_curves_eq_lem_2304 _ y

theorem SchemesCurvesNs632.schemes_curves_eq_lem_1916 [Algebra k Γ(X, U)]
    (halg : (algebraMap k Γ(X, U)) = schemeDef_282 k p U)
    (c : SchemesCurvesNs632 p U m) (hU : IsAffineOpen U) :
    ∃ B : Module.Basis (Fin m) Γ(X, U) (Derivation k Γ(X, U) Γ(X, U)),
      ∀ i j : Fin m, B i (c.artinGaloisDef_50 j) = if j = i then 1 else 0 := by
  classical
  let h_step_hyp_11218 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have hst : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    rw [halg, MvPolynomial.algebraMap_eq]
    exact (SchemesCurvesNs632.mvpoly_poly_eq_lem_2418 c x).symm
  have hfe : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.mvpoly_poly_prop_lem_322 hU
  refine ⟨(SchemesCurvesNs228.schemesCurvesDef_68 k (ULift.{u} (Fin m)) Γ(X, U)).reindex
      (Equiv.ulift), fun i j => ?_⟩
  have hB : ((SchemesCurvesNs228.schemesCurvesDef_68 k (ULift.{u} (Fin m)) Γ(X, U)).reindex
        (Equiv.ulift)) i
      = SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up i) := by
    rw [Module.Basis.reindex_apply, SchemesCurvesNs228.schemes_curves_eq_lem_3584]
    rfl
  have h_step_hyp_46074 : c.artinGaloisDef_50 j
      = SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) :=
    (SchemesCurvesNs632.schemes_curves_eq_lem_2532 c j).symm
  rw [hB, h_step_hyp_46074, SchemesCurvesNs228.schemes_curves_eq_lem_1696]
  by_cases hij : j = i
  · subst hij
    simp
  · rw [if_neg (fun hh : (ULift.up i : ULift.{u} (Fin m)) = ULift.up j =>
      hij (congrArg ULift.down hh).symm), if_neg hij]

theorem SchemesCurvesNs632.schemes_curves_prop_of_ideal_card_lem_2 (c : SchemesCurvesNs632 p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) [Algebra k Γ(X, U)]
    [Algebra k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)]
    (halg : (algebraMap k Γ(X, U)) = schemeDef_282 k p U)
    (h_step_hyp_4280 : (algebraMap k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)) =
      schemeDef_282 k (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U))
    (i : Fin (m - S.card))
    (D : Derivation k Γ(X, U) Γ(X, U))
    (D' : Derivation k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)
      Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U))
    (hD : ∀ j : Fin m, D (c.artinGaloisDef_50 j) = if j = cardDef_80 m S i then 1 else 0)
    (hD' : ∀ j : Fin (m - S.card),
      D' ((c.cardIdealDef hU Z S h).artinGaloisDef_50 j) = if j = i then 1 else 0)
    (x : Γ(X, U)) :
    (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (D x) =
      D' ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom x) := by
  classical
  have h_step_hyp_46074 : ∀ j : Fin m,
      (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (D (c.artinGaloisDef_50 j))
        = D' ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.artinGaloisDef_50 j)) := by
    intro j
    by_cases hj : j ∈ S
    · have h_step_hyp_44910 : c.artinGaloisDef_50 j ∈ Z.ideal ⟨U, hU⟩ := by
        rw [c.ideal_eq_lem_158 hU Z S h]
        exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
      have witt_subspace_eq_zero_lem_174 : (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.artinGaloisDef_50 j) = 0 := by
        rw [ideal_eq_lem_74 Z U hU, Ideal.Quotient.eq_zero_iff_mem.mpr h_step_hyp_44910, map_zero]
      have coeff_ne_zero_of_val_lem : j ≠ cardDef_80 m S i := fun hh => schemes_curves_prop_of_card_lem_2 m S i (hh ▸ hj)
      rw [hD j, if_neg coeff_ne_zero_of_val_lem, witt_subspace_eq_zero_lem_174]
      simp
    · obtain ⟨l, rfl⟩ := card_eq_lem_482 m S hj
      have polynomial_rings_eq_lem_148 : (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (c.artinGaloisDef_50 (cardDef_80 m S l)) = (c.cardIdealDef hU Z S h).artinGaloisDef_50 l :=
        (SchemesCurvesNs632.schemes_curves_eq_of_ideal_card_lem c hU Z S h l).symm
      rw [hD (cardDef_80 m S l), polynomial_rings_eq_lem_148, hD' l]
      by_cases hli : l = i
      · subst hli
        simp
      · rw [if_neg hli, if_neg (fun hh : cardDef_80 m S l = cardDef_80 m S i =>
          hli ((cardDef_80 m S).injective hh))]
        exact map_zero _
  refine schemes_curves_prop_of_mvpoly_poly_lem_104 c.idealDef_158 (c.mvpoly_poly_prop_lem_322 hU)
    (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom D D' ?_ ?_ ?_ x
  · intro a
    rw [halg]
    exact c.mvpoly_poly_eq_lem_2418 a
  · intro a
    rw [halg, h_step_hyp_4280, ← SchemesCurvesNs632.mvpoly_poly_eq_lem_2418 c a,
      ← SchemesCurvesNs632.mvpoly_poly_eq_lem_2418 (c.cardIdealDef hU Z S h) a,
      schemes_curves_eq_of_mvpoly_poly_lem_166 c hU Z S h, mvpoly_poly_eq_lem_984]
  · rintro ⟨j⟩
    rw [SchemesCurvesNs632.mvpoly_poly_eq_lem_468]
    exact h_step_hyp_46074 j

end SchemesCurvesNs936
