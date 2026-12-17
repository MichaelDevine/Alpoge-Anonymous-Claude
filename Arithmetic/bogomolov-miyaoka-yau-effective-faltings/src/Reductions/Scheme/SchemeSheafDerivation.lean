import Mathlib
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem of_scheme_sheaf_lem_20 {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) :=
  hU.preimage Z.subschemeι

private theorem card_eq_of_finset_lem_24 (m : ℕ) (S : Finset (Fin m)) : Sᶜ.card = m - S.card := by
  rw [Finset.card_compl, Fintype.card_fin]

def finsetCardDef_60 (m : ℕ) (S : Finset (Fin m)) : Fin (m - S.card) ↪o Fin m :=
  Sᶜ.orderEmbOfFin (card_eq_of_finset_lem_24 m S)

theorem of_finset_card_lem_5 (m : ℕ) (S : Finset (Fin m)) (i : Fin (m - S.card)) :
    finsetCardDef_60 m S i ∉ S :=
  Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ (card_eq_of_finset_lem_24 m S) i)

theorem card_eq_of_finset_lem_15 (m : ℕ) (S : Finset (Fin m)) {j : Fin m} (hj : j ∉ S) :
    ∃ i : Fin (m - S.card), finsetCardDef_60 m S i = j := by
  have hmem : j ∈ (↑(Sᶜ) : Set (Fin m)) := Finset.mem_coe.mpr (Finset.mem_compl.mpr hj)
  rw [← Finset.range_orderEmbOfFin Sᶜ (card_eq_of_finset_lem_24 m S)] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, hi⟩

def mvpolyIdealFinsetDef_5 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    Ideal (MvPolynomial (ULift.{u} (Fin m)) k) :=
  Ideal.span ((fun j : Fin m => MvPolynomial.X (ULift.up.{u} j)) '' (S : Set (Fin m)))

theorem mvpoly_ideal_of_finset_lem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    mvpolyIdealFinsetDef_5 k m S =
      Ideal.span ((fun j : Fin m => MvPolynomial.X (ULift.up.{u} j)) '' (S : Set (Fin m))) :=
  rfl

theorem mvpoly_mem_of_finset_lem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ S) :
    MvPolynomial.X (ULift.up.{u} j) ∈ mvpolyIdealFinsetDef_5 k m S :=
  Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩

def mvpolyAlgHomFinsetDef_3 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    MvPolynomial (ULift.{u} (Fin (m - S.card))) k →ₐ[k] MvPolynomial (ULift.{u} (Fin m)) k :=
  MvPolynomial.aeval fun i : ULift.{u} (Fin (m - S.card)) =>
    MvPolynomial.X (ULift.up.{u} (finsetCardDef_60 m S i.down))

@[simp] theorem mvpoly_of_finset_card_lem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (i : Fin (m - S.card)) :
    mvpolyAlgHomFinsetDef_3 k m S (MvPolynomial.X (ULift.up.{u} i)) =
      MvPolynomial.X (ULift.up.{u} (finsetCardDef_60 m S i)) :=
  MvPolynomial.aeval_X _ _

theorem mvpoly_eq_of_finset_lem_6 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (a : k) :
    mvpolyAlgHomFinsetDef_3 k m S (MvPolynomial.C a) = MvPolynomial.C a := by
  show MvPolynomial.aeval
      (fun i : ULift.{u} (Fin (m - S.card)) => MvPolynomial.X (ULift.up.{u} (finsetCardDef_60 m S i.down)))
      (MvPolynomial.C a) = MvPolynomial.C a
  simp

private def mvpolyFinsetCardDef (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (j : ULift.{u} (Fin m)) : MvPolynomial (ULift.{u} (Fin (m - S.card))) k :=
  if h : j.down ∈ S then 0
  else MvPolynomial.X (ULift.up.{u} (Classical.choose (card_eq_of_finset_lem_15 m S h)))

def mvpolyAlgHomFinsetDef_4 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] MvPolynomial (ULift.{u} (Fin (m - S.card))) k :=
  MvPolynomial.aeval (mvpolyFinsetCardDef k m S)

theorem mvpoly_eq_zero_of_finset_lem_3 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ S) : mvpolyAlgHomFinsetDef_4 k m S (MvPolynomial.X (ULift.up.{u} j)) = 0 := by
  have h1 : mvpolyAlgHomFinsetDef_4 k m S (MvPolynomial.X (ULift.up.{u} j)) = mvpolyFinsetCardDef k m S (ULift.up.{u} j) :=
    MvPolynomial.aeval_X _ _
  rw [h1]
  exact dif_pos hj

theorem mvpoly_of_finset_card_lem_2 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (i : Fin (m - S.card)) :
    mvpolyAlgHomFinsetDef_4 k m S (MvPolynomial.X (ULift.up.{u} (finsetCardDef_60 m S i))) =
      MvPolynomial.X (ULift.up.{u} i) := by
  have hnot : finsetCardDef_60 m S i ∉ S := of_finset_card_lem_5 m S i
  have h1 : mvpolyAlgHomFinsetDef_4 k m S (MvPolynomial.X (ULift.up.{u} (finsetCardDef_60 m S i)))
      = mvpolyFinsetCardDef k m S (ULift.up.{u} (finsetCardDef_60 m S i)) := MvPolynomial.aeval_X _ _
  have h2 : mvpolyFinsetCardDef k m S (ULift.up.{u} (finsetCardDef_60 m S i))
      = MvPolynomial.X (ULift.up.{u} (Classical.choose (card_eq_of_finset_lem_15 m S hnot))) :=
    dif_neg hnot
  have h3 : Classical.choose (card_eq_of_finset_lem_15 m S hnot) = i :=
    (finsetCardDef_60 m S).injective (Classical.choose_spec (card_eq_of_finset_lem_15 m S hnot))
  rw [h1, h2, h3]

theorem mvpoly_eq_of_finset_lem_15 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (a : k) :
    mvpolyAlgHomFinsetDef_4 k m S (MvPolynomial.C a) = MvPolynomial.C a := by
  show MvPolynomial.aeval (mvpolyFinsetCardDef k m S) (MvPolynomial.C a) = MvPolynomial.C a
  simp

theorem eq_zero_of_mvpoly_finset_lem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    {q : MvPolynomial (ULift.{u} (Fin m)) k} (hq : q ∈ mvpolyIdealFinsetDef_5 k m S) :
    mvpolyAlgHomFinsetDef_4 k m S q = 0 := by
  have aux_sym_5181 : mvpolyIdealFinsetDef_5 k m S ≤ RingHom.ker ((mvpolyAlgHomFinsetDef_4 k m S).toRingHom) := by
    rw [mvpoly_ideal_of_finset_lem, Ideal.span_le]
    rintro x ⟨j, hj, rfl⟩
    have hx : (mvpolyAlgHomFinsetDef_4 k m S).toRingHom (MvPolynomial.X (ULift.up.{u} j)) = 0 :=
      mvpoly_eq_zero_of_finset_lem_3 k m S (Finset.mem_coe.mp hj)
    exact RingHom.mem_ker.mpr hx
  have h : q ∈ RingHom.ker ((mvpolyAlgHomFinsetDef_4 k m S).toRingHom) := aux_sym_5181 hq
  have h2 : (mvpolyAlgHomFinsetDef_4 k m S).toRingHom q = 0 := RingHom.mem_ker.mp h
  exact h2

open scoped TensorProduct in
theorem ideal_of_ring_hom_lem {P A : Type u} [CommRing P] [CommRing A] {f : P →+* A}
    (hf : f.Etale) (I : Ideal P) :
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale := by
  let h_step_38804 : Algebra P A := f.toAlgebra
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
    have aux_sym_6647 : ∀ a ∈ Ideal.map f I,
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
      (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom aux_sym_6647,
      fun _ => rfl⟩
  have hleft : ∀ t : ((P ⧸ I) ⊗[P] A), ψ (φ t) = t := by
    intro t
    refine TensorProduct.induction_on (motive := fun t => ψ (φ t) = t) t ?_ ?_ ?_
    · simp
    · intro q a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [hφ, hqm, ← map_mul (Ideal.Quotient.mk (Ideal.map f I)), hψ]
      exact hb x a
    · intro u v hu aux_sym_6589
      rw [map_add, map_add, hu, aux_sym_6589]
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

private theorem eq_of_mvpoly_finset_lem_3 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (q : MvPolynomial (ULift.{u} (Fin (m - S.card))) k) :
    mvpolyAlgHomFinsetDef_4 k m S (mvpolyAlgHomFinsetDef_3 k m S q) = q := by
  have h : (mvpolyAlgHomFinsetDef_4 k m S).comp (mvpolyAlgHomFinsetDef_3 k m S) = AlgHom.id k _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    obtain ⟨i⟩ := i
    rw [AlgHom.comp_apply, mvpoly_of_finset_card_lem, mvpoly_of_finset_card_lem_2, AlgHom.id_apply]
  exact DFunLike.congr_fun h q

private theorem ideal_eq_of_mvpoly_finset_lem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (p : MvPolynomial (ULift.{u} (Fin m)) k) :
    Ideal.Quotient.mk (mvpolyIdealFinsetDef_5 k m S) (mvpolyAlgHomFinsetDef_3 k m S (mvpolyAlgHomFinsetDef_4 k m S p))
      = Ideal.Quotient.mk (mvpolyIdealFinsetDef_5 k m S) p := by
  have h : (Ideal.Quotient.mkₐ k (mvpolyIdealFinsetDef_5 k m S)).comp
        ((mvpolyAlgHomFinsetDef_3 k m S).comp (mvpolyAlgHomFinsetDef_4 k m S))
      = Ideal.Quotient.mkₐ k (mvpolyIdealFinsetDef_5 k m S) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    obtain ⟨j⟩ := j
    by_cases hj : j ∈ S
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, mvpoly_eq_zero_of_finset_lem_3 k m S hj, map_zero, map_zero]
      symm
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact mvpoly_mem_of_finset_lem k m S hj
    · obtain ⟨i, rfl⟩ := card_eq_of_finset_lem_15 m S hj
      rw [AlgHom.comp_apply, AlgHom.comp_apply, mvpoly_of_finset_card_lem_2, mvpoly_of_finset_card_lem]
  exact DFunLike.congr_fun h p

private theorem ideal_bijective_of_finset_lem (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) :
    Function.Bijective
      ((Ideal.Quotient.mk (mvpolyIdealFinsetDef_5 k m S)).comp (mvpolyAlgHomFinsetDef_3 k m S).toRingHom) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    have hq' : mvpolyAlgHomFinsetDef_3 k m S q ∈ mvpolyIdealFinsetDef_5 k m S :=
      (Ideal.Quotient.eq_zero_iff_mem).1 hq
    have h0 := eq_zero_of_mvpoly_finset_lem k m S hq'
    rwa [eq_of_mvpoly_finset_lem_3] at h0
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨mvpolyAlgHomFinsetDef_4 k m S p, ?_⟩
    show Ideal.Quotient.mk (mvpolyIdealFinsetDef_5 k m S) (mvpolyAlgHomFinsetDef_3 k m S (mvpolyAlgHomFinsetDef_4 k m S p))
        = Ideal.Quotient.mk (mvpolyIdealFinsetDef_5 k m S) p
    exact ideal_eq_of_mvpoly_finset_lem k m S p

theorem ideal_of_mvpoly_ring_hom_lem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    {A : Type u} [CommRing A] (f : MvPolynomial (ULift.{u} (Fin m)) k →+* A)
    (hf : f.Etale) (J : Ideal A) (aux_sym_5952 : J = Ideal.map f (mvpolyIdealFinsetDef_5 k m S)) :
    (((Ideal.Quotient.mk J).comp f).comp (mvpolyAlgHomFinsetDef_3 k m S).toRingHom).Etale := by
  subst aux_sym_5952
  have hcomp : ((Ideal.Quotient.mk (Ideal.map f (mvpolyIdealFinsetDef_5 k m S))).comp f).comp
        (mvpolyAlgHomFinsetDef_3 k m S).toRingHom
      = (Ideal.quotientMap (Ideal.map f (mvpolyIdealFinsetDef_5 k m S)) f Ideal.le_comap_map).comp
        ((Ideal.Quotient.mk (mvpolyIdealFinsetDef_5 k m S)).comp (mvpolyAlgHomFinsetDef_3 k m S).toRingHom) :=
    RingHom.ext fun q => by
      simp only [RingHom.comp_apply, Ideal.quotientMap_mk]
  rw [hcomp]
  apply RingHom.Etale.stableUnderComposition
  · apply RingHom.Etale.of_bijective
    exact ideal_bijective_of_finset_lem k m S
  · exact ideal_of_ring_hom_lem hf (mvpolyIdealFinsetDef_5 k m S)

private theorem eq_of_derivation_mvpoly_lem_14 {k : Type u} [Field k] {n : ℕ}
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : MvPolynomial (ULift.{u} (Fin n)) k →+* A)
    (hfe : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) A _ _ f.toAlgebra)
    (ρ : A →+* B) (D : Derivation k A A) (D' : Derivation k B B)
    (hC : ∀ a : k, f (MvPolynomial.C a) = algebraMap k A a)
    (h_step_42259 : ∀ a : k, ρ (algebraMap k A a) = algebraMap k B a)
    (hX : ∀ j : ULift.{u} (Fin n),
      ρ (D (f (MvPolynomial.X j))) = D' (ρ (f (MvPolynomial.X j))))
    (x : A) : ρ (D x) = D' (ρ x) := by
  let h_step_38804 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) A := f.toAlgebra
  let h_step_21003 : Algebra A B := ρ.toAlgebra
  let h_step_53423 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) B := (ρ.comp f).toAlgebra
  have hst : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) A B :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_17430 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) A := hfe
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
    | C a => simp [hC a, h_step_42259 a]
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
    have h_step_3472 : (KaehlerDifferential.D (MvPolynomial (ULift.{u} (Fin n)) k) A) x = 0 :=
      Subsingleton.elim _ _
    have h2 : G.liftKaehlerDifferential
        ((KaehlerDifferential.D (MvPolynomial (ULift.{u} (Fin n)) k) A) x) = G x :=
      Derivation.liftKaehlerDifferential_comp_D G x
    rw [h_step_3472, map_zero] at h2
    exact h2.symm
  exact sub_eq_zero.mp hfin

theorem AuxNs4495.eq_of_scheme_lem_239 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U V : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    (hVU : V ≤ U) (j : Fin m) :
    (c.aux_decl_105 hVU).aux_sym_271 j = (X.presheaf.map (homOfLE hVU).op).hom (c.aux_sym_271 j) := by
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
  simp [AuxNs4495.aux_decl_105, AuxNs4495.aux_sym_271]
  all_goals
    first
      | rfl
      | exact key _ _ _ _ _ _

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem AuxNs4495.ideal_eq_of_sheaf_finset_lem_2 (c : AuxNs4495 p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) :
    Ideal.map c.ringHomDef_81 (mvpolyIdealFinsetDef_5 k m S) = Z.ideal ⟨U, hU⟩ := by
  have h_step_55675 : (fun j : Fin m => c.ringHomDef_81 (MvPolynomial.X (ULift.up.{u} j))) = c.aux_sym_271 :=
    funext fun j => c.mvpoly_eq_lem_43 j
  rw [c.ideal_eq_of_sheaf_finset_lem hU Z S h, mvpoly_ideal_of_finset_lem, Ideal.map_span]
  congr 1
  rw [Set.image_image]
  exact congrArg (fun g => g '' (S : Set (Fin m))) h_step_55675

def AuxNs4495.sheafFinsetCardDef_3 (c : AuxNs4495 p U m) (Z : X.IdealSheafData)
    (S : Finset (Fin m)) (i : ULift.{u} (Fin (m - S.card))) :
    Γ((Z.subschemeι ⁻¹ᵁ U).toScheme, ⊤) :=
  (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
    ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.aux_sym_271 (finsetCardDef_60 m S i.down)))

private theorem eq_of_scheme_lem_103 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)) :
    ((f ≫ g).appTop).hom x = (f.appTop).hom ((g.appTop).hom x) := rfl

private theorem aux_eq_lem_9287 {A B : CommRingCat.{u}} (e : A ≅ B) (x : A) :
    e.inv.hom (e.hom.hom x) = x := by
  simp

private theorem aux_eq_lem_16143 {A B : CommRingCat.{u}} (e : A ≅ B) (x : B) :
    e.hom.hom (e.inv.hom x) = x := by
  simp

private theorem aux_bijective_lem_18 {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Bijective e.inv.hom := by
  constructor
  · intro x y hxy
    have h := congrArg e.hom.hom hxy
    rwa [aux_eq_lem_16143, aux_eq_lem_16143] at h
  · intro x
    exact ⟨e.hom.hom x, aux_eq_lem_9287 e x⟩

private theorem eq_of_scheme_lem_180 {A B : Scheme.{u}} (e : A ≅ B) (x : Γ(A, ⊤)) :
    (e.hom.appTop).hom ((e.inv.appTop).hom x) = x := by
  have h1 : ((e.hom ≫ e.inv).appTop).hom x
      = ((CategoryTheory.CategoryStruct.id A : A ⟶ A).appTop).hom x := by rw [e.hom_inv_id]
  rw [eq_of_scheme_lem_103] at h1
  rw [h1]
  simp

private theorem scheme_mvpoly_lem_11 (K : Type u) [Field K] (n : ℕ)
    (x : MvPolynomial (ULift.{u} (Fin n)) K) :
    schemeMvpolyRingHomDef_2 K n x =
      ((AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom.appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv.hom x) :=
  rfl

private theorem scheme_mvpoly_lem_9 (K : Type u) [Field K] (n : ℕ) (i : ULift.{u} (Fin n)) :
    schemeMvpolyRingHomDef_2 K n (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of K)) i := by
  have h := AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of K) i
  rw [scheme_mvpoly_lem_11, ← h]
  exact eq_of_scheme_lem_180
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)) _

private theorem scheme_mvpoly_lem_8 (K : Type u) [Field K] (n : ℕ) (a : K) :
    schemeMvpolyRingHomDef_2 K n (MvPolynomial.C a) =
      ((schemeDef_107 K n).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) := by
  have h_step_18509 : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv ≫
      schemeDef_107 K n =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) :=
    AffineSpace.SpecIso_inv_over ..
  have h_step_30233 : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom ≫
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))
      = schemeDef_107 K n := by
    rw [← h_step_18509, Iso.hom_inv_id_assoc]
  have h1 : ((Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom (MvPolynomial.C a)
      = ((Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) := by
    have aux_sym_1276 := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))
    show ((CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom a = _
    conv_lhs => rw [aux_sym_1276]
    rfl
  rw [scheme_mvpoly_lem_11, h1, ← eq_of_scheme_lem_103, h_step_30233]

private theorem scheme_lem {R T : CommRingCat.{u}} (φ : R ⟶ T) (hφ : φ.hom.Etale) :
    Etale (Spec.map φ) := by
  rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale)]
  exact hφ

private theorem of_scheme_mvpoly_lem_2 {h_step_10625 : Scheme.{u}} [IsAffine h_step_10625]
    {K : Type u} [Field K]
    {n : ℕ} (q : h_step_10625 ⟶ Spec (CommRingCat.of K)) (v : ULift.{u} (Fin n) → Γ(h_step_10625, ⊤))
    (aux_sym_6589 : (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
      (AffineSpace.homOfVector q v ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom).Etale) :
    Etale (AffineSpace.homOfVector q v) := by
  set f := AffineSpace.homOfVector q v
  set e := AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)
  set φ := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
      (f ≫ e.hom).appTop with hφ
  have h_step_3547 : φ.hom.Etale := aux_sym_6589
  have nat : (f ≫ e.hom) ≫
      (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).toSpecΓ
      = h_step_10625.toSpecΓ ≫ Spec.map (f ≫ e.hom).appTop := Scheme.toSpecΓ_naturality _
  have key : f = h_step_10625.toSpecΓ ≫ Spec.map φ ≫ e.inv := by
    rw [hφ, Spec.map_comp]
    calc f = ((f ≫ e.hom) ≫
        (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).toSpecΓ) ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫ e.inv := by simp
      _ = (h_step_10625.toSpecΓ ≫ Spec.map (f ≫ e.hom).appTop) ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫ e.inv := by rw [nat]
      _ = h_step_10625.toSpecΓ ≫ (Spec.map (f ≫ e.hom).appTop ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv) ≫ e.inv := by
            simp [Category.assoc]
  have : Etale (Spec.map φ) := scheme_lem φ h_step_3547
  rw [key]
  infer_instance

private theorem scheme_mvpoly_eq_lem_4 {h_step_10625 : Scheme.{u}} {K : Type u} [Field K] {n : ℕ}
    (F : h_step_10625 ⟶ schemeDef_157 K n) (x : MvPolynomial (ULift.{u} (Fin n)) K) :
    (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
        (F ≫ (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom) x
      = (F.appTop).hom (schemeMvpolyRingHomDef_2 K n x) := by
  rw [scheme_mvpoly_lem_11]
  show ((F ≫ (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv.hom x) = _
  rw [eq_of_scheme_lem_103]

private theorem ideal_eq_of_sheaf_lem (aux_sym_9732 : X.IdealSheafData) (aux_sym_8452 : X.Opens)
    (hUo : IsAffineOpen aux_sym_8452) (z : Γ(X, aux_sym_8452)) :
    (aux_sym_9732.subschemeι.appLE aux_sym_8452 (aux_sym_9732.subschemeι ⁻¹ᵁ aux_sym_8452) le_rfl).hom z
      = (aux_sym_9732.subschemeObjIso ⟨aux_sym_8452, hUo⟩).inv.hom
          (Ideal.Quotient.mk (aux_sym_9732.ideal ⟨aux_sym_8452, hUo⟩) z) := by
  have hh : aux_sym_9732.subschemeι.app aux_sym_8452
      = CommRingCat.ofHom (Ideal.Quotient.mk (aux_sym_9732.ideal ⟨aux_sym_8452, hUo⟩)) ≫
        (aux_sym_9732.subschemeObjIso ⟨aux_sym_8452, hUo⟩).inv :=
    Scheme.IdealSheafData.subschemeι_app aux_sym_9732 ⟨aux_sym_8452, hUo⟩
  have h2 : aux_sym_9732.subschemeι.appLE aux_sym_8452 (aux_sym_9732.subschemeι ⁻¹ᵁ aux_sym_8452) le_rfl = aux_sym_9732.subschemeι.app aux_sym_8452 := by
    simp [Scheme.Hom.appLE]
  rw [h2]
  conv_lhs => rw [hh]
  rfl

private theorem eq_of_mvpoly_lem_213 (c : AuxNs4495 p U m)
    (x : MvPolynomial (ULift.{u} (Fin m)) k) :
    c.ringHomDef_81 x = U.topIso.hom.hom (c.map.appTop.hom (schemeMvpolyRingHomDef_2 k m x)) :=
  rfl

private theorem eq_of_scheme_sheaf_lem_345 {h_step_10625 h_step_33789 : Scheme.{u}} (q : h_step_10625 ⟶ h_step_33789)
    (aux_sym_9732 : h_step_10625.IdealSheafData) (aux_sym_8452 : h_step_10625.Opens) (x : Γ(h_step_33789, ⊤)) :
    (aux_sym_9732.subschemeι ⁻¹ᵁ aux_sym_8452).topIso.inv.hom
        ((aux_sym_9732.subschemeι.appLE aux_sym_8452 (aux_sym_9732.subschemeι ⁻¹ᵁ aux_sym_8452) le_rfl).hom
          (aux_sym_8452.topIso.hom.hom (((aux_sym_8452.ι ≫ q).appTop).hom x)))
      = (((aux_sym_9732.subschemeι ⁻¹ᵁ aux_sym_8452).ι ≫ (aux_sym_9732.subschemeι ≫ q)).appTop).hom x := by
  have h_step_19147 : q ⁻¹ᵁ (⊤ : h_step_33789.Opens) = ⊤ := by simp
  have h_step_47489 : (aux_sym_9732.subschemeι ≫ q) ⁻¹ᵁ (⊤ : h_step_33789.Opens) = ⊤ := by simp
  have e1 : aux_sym_8452 ≤ q ⁻¹ᵁ (⊤ : h_step_33789.Opens) := le_top.trans h_step_19147.ge
  have e2 : (aux_sym_9732.subschemeι ⁻¹ᵁ aux_sym_8452) ≤ (aux_sym_9732.subschemeι ≫ q) ⁻¹ᵁ (⊤ : h_step_33789.Opens) :=
    le_top.trans h_step_47489.ge
  have hq : (aux_sym_8452.ι ≫ q).appTop = q.appLE ⊤ aux_sym_8452 e1 ≫ aux_sym_8452.topIso.inv :=
    (eq_of_scheme_lem_57 q aux_sym_8452 e1).symm
  have aux_sym_5010 : (aux_sym_9732.subschemeι ≫ q).appLE ⊤ (aux_sym_9732.subschemeι ⁻¹ᵁ aux_sym_8452) e2 ≫
        (aux_sym_9732.subschemeι ⁻¹ᵁ aux_sym_8452).topIso.inv
      = ((aux_sym_9732.subschemeι ⁻¹ᵁ aux_sym_8452).ι ≫ (aux_sym_9732.subschemeι ≫ q)).appTop :=
    eq_of_scheme_lem_57 (aux_sym_9732.subschemeι ≫ q) (aux_sym_9732.subschemeι ⁻¹ᵁ aux_sym_8452) e2
  have key : (aux_sym_8452.ι ≫ q).appTop ≫ aux_sym_8452.topIso.hom ≫
        aux_sym_9732.subschemeι.appLE aux_sym_8452 (aux_sym_9732.subschemeι ⁻¹ᵁ aux_sym_8452) le_rfl ≫
          (aux_sym_9732.subschemeι ⁻¹ᵁ aux_sym_8452).topIso.inv
      = ((aux_sym_9732.subschemeι ⁻¹ᵁ aux_sym_8452).ι ≫ (aux_sym_9732.subschemeι ≫ q)).appTop := by
    rw [hq, ← aux_sym_5010, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  show ((aux_sym_8452.ι ≫ q).appTop ≫ aux_sym_8452.topIso.hom ≫
      aux_sym_9732.subschemeι.appLE aux_sym_8452 (aux_sym_9732.subschemeι ⁻¹ᵁ aux_sym_8452) le_rfl ≫
        (aux_sym_9732.subschemeι ⁻¹ᵁ aux_sym_8452).topIso.inv).hom x = _
  rw [key]

private theorem scheme_mvpoly_eq_of_sheaf_lem (c : AuxNs4495 p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m)) :
    (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin (m - S.card))) k))).inv ≫
        (AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
            (c.sheafFinsetCardDef_3 Z S) ≫
          (AffineSpace.SpecIso (ULift.{u} (Fin (m - S.card)))
            (CommRingCat.of k)).hom).appTop).hom)
      = ((((Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom).comp
            ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom)).comp
          (((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)).comp c.ringHomDef_81).comp
            (mvpolyAlgHomFinsetDef_3 k m S).toRingHom)) := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · have aux_sym_3171 : AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.sheafFinsetCardDef_3 Z S) ≫ schemeDef_107 k (m - S.card)
        = (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p) := AffineSpace.homOfVector_over ..
    rw [scheme_mvpoly_eq_lem_4, scheme_mvpoly_lem_8, ← eq_of_scheme_lem_103, aux_sym_3171]
    show _ = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
      ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom
        (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)
          (c.ringHomDef_81 (mvpolyAlgHomFinsetDef_3 k m S (MvPolynomial.C a)))))
    rw [mvpoly_eq_of_finset_lem_6, eq_of_mvpoly_lem_213, scheme_mvpoly_lem_8, ← eq_of_scheme_lem_103,
      c.fld_2632, ← ideal_eq_of_sheaf_lem Z U hU, eq_of_scheme_sheaf_lem_345]
  · obtain ⟨i⟩ := i
    rw [scheme_mvpoly_eq_lem_4, scheme_mvpoly_lem_9, AffineSpace.homOfVector_appTop_coord]
    show (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.aux_sym_271 (finsetCardDef_60 m S i)))
      = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom
          (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)
            (c.ringHomDef_81 (mvpolyAlgHomFinsetDef_3 k m S (MvPolynomial.X (ULift.up.{u} i))))))
    rw [mvpoly_of_finset_card_lem, AuxNs4495.mvpoly_eq_lem_43, ← ideal_eq_of_sheaf_lem Z U hU]

theorem AuxNs4495.of_sheaf_finset_lem_3 (c : AuxNs4495 p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) :
    Etale (AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
      (c.sheafFinsetCardDef_3 Z S)) := by
  have aux_sym_9141 : IsAffine (Z.subschemeι ⁻¹ᵁ U).toScheme := of_scheme_sheaf_lem_20 Z hU
  refine of_scheme_mvpoly_lem_2 _ _ ?_
  rw [scheme_mvpoly_eq_of_sheaf_lem c hU Z S]
  apply RingHom.Etale.stableUnderComposition
  · exact ideal_of_mvpoly_ring_hom_lem k m S c.ringHomDef_81 (c.aux_lem_1957 hU) (Z.ideal ⟨U, hU⟩)
      (c.ideal_eq_of_sheaf_finset_lem_2 hU Z S h).symm
  · apply RingHom.Etale.of_bijective
    exact (aux_bijective_lem_18 (Z.subschemeι ⁻¹ᵁ U).topIso).comp
      (aux_bijective_lem_18 (Z.subschemeObjIso ⟨U, hU⟩))

def AuxNs4495.sheafFinsetCardDef_2 (c : AuxNs4495 p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) :
    AuxNs4495 (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U) (m - S.card) :=
  AuxNs4495.auxDef_6349 (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U) (c.sheafFinsetCardDef_3 Z S)
    (c.of_sheaf_finset_lem_3 hU Z S h)

theorem AuxNs4495.of_sheaf_finset_lem_2 (c : AuxNs4495 p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : schemeSheafComapDef_13 Z U = c.finsetDef_119 S)
    (i : Fin (m - S.card)) :
    (c.sheafFinsetCardDef_2 hU Z S h).aux_sym_271 i =
      (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.aux_sym_271 (finsetCardDef_60 m S i)) := by
  have h_step_51265 : (c.sheafFinsetCardDef_2 hU Z S h).map =
      AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.sheafFinsetCardDef_3 Z S) :=
    AuxNs4495.eq_of_scheme_lem_270 (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U)
      (c.sheafFinsetCardDef_3 Z S) (c.of_sheaf_finset_lem_3 hU Z S h)
  have h_step_40667 : ((c.sheafFinsetCardDef_2 hU Z S h).map.appTop).hom
      (AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up i : ULift.{u} (Fin (m - S.card))))
      = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
          ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
            (c.aux_sym_271 (finsetCardDef_60 m S i))) := by
    rw [h_step_51265]
    apply AffineSpace.homOfVector_appTop_coord
  rw [AuxNs4495.aux_lem_19845 (c.sheafFinsetCardDef_2 hU Z S h) i, h_step_40667]
  exact aux_eq_lem_16143 _ _

private theorem eq_of_sheaf_mvpoly_lem_3 (c : AuxNs4495 p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : schemeSheafComapDef_13 Z U = c.finsetDef_119 S)
    (x : MvPolynomial (ULift.{u} (Fin (m - S.card))) k) :
    (c.sheafFinsetCardDef_2 hU Z S h).ringHomDef_81 x
      = (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (c.ringHomDef_81 (mvpolyAlgHomFinsetDef_3 k m S x)) := by
  have h_step_51265 : (c.sheafFinsetCardDef_2 hU Z S h).map =
      AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.sheafFinsetCardDef_3 Z S) :=
    AuxNs4495.eq_of_scheme_lem_270 (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U)
      (c.sheafFinsetCardDef_3 Z S) (c.of_sheaf_finset_lem_3 hU Z S h)
  have hψ := DFunLike.congr_fun (scheme_mvpoly_eq_of_sheaf_lem c hU Z S) x
  simp only [RingHom.comp_apply] at hψ
  rw [eq_of_mvpoly_lem_213 (c.sheafFinsetCardDef_2 hU Z S h) x, h_step_51265, ← scheme_mvpoly_eq_lem_4, hψ,
    aux_eq_lem_16143]
  exact (ideal_eq_of_sheaf_lem Z U hU _).symm

private theorem aux_eq_lem_8603 {W : Scheme.{u}} {A B C : (Opens ↥W)ᵒᵖ}
    (α : A ⟶ B) (β : B ⟶ C) (γ : A ⟶ C) :
    W.presheaf.map α ≫ W.presheaf.map β = W.presheaf.map γ :=
  (W.presheaf.map_comp α β).symm.trans
    (congrArg W.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

private theorem eq_of_scheme_lem_473 {W : Scheme.{u}} (V : W.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp [Scheme.Hom.appLE]
  exact aux_eq_lem_8603 _ _ _

private theorem scheme_of_sheaf_finset_lem (c : AuxNs4495 p U m)
    (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : schemeSheafComapDef_13 Z U = c.finsetDef_119 S)
    (i : Fin (m - S.card)) :
    ((c.sheafFinsetCardDef_2 hU Z S h).map.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
      (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.aux_sym_271 (finsetCardDef_60 m S i))) := by
  simp [AuxNs4495.sheafFinsetCardDef_2, AuxNs4495.eq_of_scheme_lem_270,
    AuxNs4495.sheafFinsetCardDef_3]

theorem AuxNs4495.comap_of_sheaf_finset_lem_2 (c : AuxNs4495 p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (i : Fin (m - S.card)) (E : X.IdealSheafData)
    (hE : schemeSheafComapDef_13 E U = c.finsetDef_119 {finsetCardDef_60 m S i}) :
    schemeSheafComapDef_13 (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U) =
      (c.sheafFinsetCardDef_2 hU Z S h).finsetDef_119 {i} := by
  have h_step_24819 : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) := of_scheme_sheaf_lem_20 Z hU
  have aux_sym_9141 : IsAffine (Z.subschemeι ⁻¹ᵁ U).toScheme := h_step_24819
  have hAa : IsAffine (schemeDef_157 k (m - S.card)) := inferInstance
  have e1 : (⊤ : ((Z.subschemeι ⁻¹ᵁ U).toScheme).Opens) ≤
      (Z.subschemeι ⁻¹ᵁ U).ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U) := by simp
  have aux_sym_9303 : (schemeSheafComapDef_13 (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).ideal
        ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map ((Z.subschemeι ⁻¹ᵁ U).ι.appLE (Z.subschemeι ⁻¹ᵁ U) ⊤ e1).hom
        ((E.comap Z.subschemeι).ideal ⟨Z.subschemeι ⁻¹ᵁ U, h_step_24819⟩) :=
    Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 (E.comap Z.subschemeι)
      (Z.subschemeι ⁻¹ᵁ U).ι ⟨Z.subschemeι ⁻¹ᵁ U, h_step_24819⟩ ⟨⊤, isAffineOpen_top _⟩ e1
  have hL2 : (E.comap Z.subschemeι).ideal ⟨Z.subschemeι ⁻¹ᵁ U, h_step_24819⟩ =
      Ideal.map (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (E.ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 E Z.subschemeι ⟨U, hU⟩
      ⟨Z.subschemeι ⁻¹ᵁ U, h_step_24819⟩ le_rfl
  have aux_sym_7299 : E.ideal ⟨U, hU⟩ = Ideal.span {c.aux_sym_271 (finsetCardDef_60 m S i)} := by
    rw [c.ideal_eq_of_sheaf_finset_lem hU E {finsetCardDef_60 m S i} hE, Finset.coe_singleton,
      Set.image_singleton]
  have hR1 : ((c.sheafFinsetCardDef_2 hU Z S h).finsetDef_119 {i}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map ((c.sheafFinsetCardDef_2 hU Z S h).map.appTop).hom
        ((schemeSheafIdealDef k (m - S.card) {i}).ideal ⟨⊤, isAffineOpen_top _⟩) := by
    rw [AuxNs4495.comap_eq_of_scheme_finset_lem_2]
    exact Scheme.IdealSheafData.comap_of_sheaf_lem_17 _ _
  have h_step_2433 : (schemeSheafIdealDef k (m - S.card) {i}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)} := by
    rw [scheme_sheaf_of_finset_lem, Scheme.IdealSheafData.eq_of_scheme_ideal_lem_7, Finset.coe_singleton,
      Set.image_singleton]
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  show (schemeSheafComapDef_13 (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).ideal
      ⟨⊤, isAffineOpen_top _⟩ =
    ((c.sheafFinsetCardDef_2 hU Z S h).finsetDef_119 {i}).ideal ⟨⊤, isAffineOpen_top _⟩
  rw [aux_sym_9303, hL2, aux_sym_7299, hR1, h_step_2433]
  simp only [Ideal.map_span, Set.image_singleton]
  rw [scheme_of_sheaf_finset_lem, eq_of_scheme_lem_473]

theorem comap_eq_of_scheme_sheaf_lem_105 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (U : X.Opens) (E : X.IdealSheafData) (hE : schemeSheafComapDef_13 E U = ⊤) :
    schemeSheafComapDef_13 (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U) = ⊤ := by
  rw [comap_eq_of_scheme_sheaf_lem_196] at hE
  rw [comap_eq_of_scheme_sheaf_lem_196, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι Z.subschemeι U, Scheme.IdealSheafData.comap_comp, hE,
    Scheme.IdealSheafData.comap_top]

theorem surjective_of_scheme_sheaf_lem_3 {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Function.Surjective (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom := by
  intro y
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := Z.ideal ⟨U, hU⟩)
    ((Z.subschemeObjIso ⟨U, hU⟩).hom.hom y)
  refine ⟨z, ?_⟩
  rw [ideal_eq_of_sheaf_lem Z U hU, hz]
  exact aux_eq_lem_9287 _ y

theorem AuxNs4495.derivation_lem_5 [Algebra k Γ(X, U)]
    (halg : (algebraMap k Γ(X, U)) = schemeRingHomDef_31 k p U)
    (c : AuxNs4495 p U m) (hU : IsAffineOpen U) :
    ∃ B : Module.Basis (Fin m) Γ(X, U) (Derivation k Γ(X, U) Γ(X, U)),
      ∀ i j : Fin m, B i (c.aux_sym_271 j) = if j = i then 1 else 0 := by
  classical
  let h_step_9852 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have hst : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    rw [halg, MvPolynomial.algebraMap_eq]
    exact (AuxNs4495.mvpoly_eq_lem_214 c x).symm
  have hfe : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.mvpoly_lem_263 hU
  refine ⟨(AuxNs1605.derivationDef_8 k (ULift.{u} (Fin m)) Γ(X, U)).reindex
      (Equiv.ulift), fun i j => ?_⟩
  have hB : ((AuxNs1605.derivationDef_8 k (ULift.{u} (Fin m)) Γ(X, U)).reindex
        (Equiv.ulift)) i
      = AuxNs1605.derivationDef_29 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up i) := by
    rw [Module.Basis.reindex_apply, AuxNs1605.aux_eq_lem_14602]
    rfl
  have h_step_40667 : c.aux_sym_271 j
      = AuxNs1605.aux_sym_271 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) :=
    (AuxNs4495.aux_eq_lem_10288 c j).symm
  rw [hB, h_step_40667, AuxNs1605.aux_eq_lem_6856]
  by_cases hij : j = i
  · subst hij
    simp
  · rw [if_neg (fun hh : (ULift.up i : ULift.{u} (Fin m)) = ULift.up j =>
      hij (congrArg ULift.down hh).symm), if_neg hij]

theorem AuxNs4495.of_sheaf_derivation_lem (c : AuxNs4495 p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) [Algebra k Γ(X, U)]
    [Algebra k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)]
    (halg : (algebraMap k Γ(X, U)) = schemeRingHomDef_31 k p U)
    (h_step_3772 : (algebraMap k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)) =
      schemeRingHomDef_31 k (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U))
    (i : Fin (m - S.card))
    (D : Derivation k Γ(X, U) Γ(X, U))
    (D' : Derivation k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)
      Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U))
    (hD : ∀ j : Fin m, D (c.aux_sym_271 j) = if j = finsetCardDef_60 m S i then 1 else 0)
    (hD' : ∀ j : Fin (m - S.card),
      D' ((c.sheafFinsetCardDef_2 hU Z S h).aux_sym_271 j) = if j = i then 1 else 0)
    (x : Γ(X, U)) :
    (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (D x) =
      D' ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom x) := by
  classical
  have h_step_40667 : ∀ j : Fin m,
      (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (D (c.aux_sym_271 j))
        = D' ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.aux_sym_271 j)) := by
    intro j
    by_cases hj : j ∈ S
    · have h_step_39648 : c.aux_sym_271 j ∈ Z.ideal ⟨U, hU⟩ := by
        rw [c.ideal_eq_of_sheaf_finset_lem hU Z S h]
        exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
      have aux_sym_6647 : (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.aux_sym_271 j) = 0 := by
        rw [ideal_eq_of_sheaf_lem Z U hU, Ideal.Quotient.eq_zero_iff_mem.mpr h_step_39648, map_zero]
      have aux_sym_8036 : j ≠ finsetCardDef_60 m S i := fun hh => of_finset_card_lem_5 m S i (hh ▸ hj)
      rw [hD j, if_neg aux_sym_8036, aux_sym_6647]
      simp
    · obtain ⟨l, rfl⟩ := card_eq_of_finset_lem_15 m S hj
      have aux_sym_446 : (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (c.aux_sym_271 (finsetCardDef_60 m S l)) = (c.sheafFinsetCardDef_2 hU Z S h).aux_sym_271 l :=
        (AuxNs4495.of_sheaf_finset_lem_2 c hU Z S h l).symm
      rw [hD (finsetCardDef_60 m S l), aux_sym_446, hD' l]
      by_cases hli : l = i
      · subst hli
        simp
      · rw [if_neg hli, if_neg (fun hh : finsetCardDef_60 m S l = finsetCardDef_60 m S i =>
          hli ((finsetCardDef_60 m S).injective hh))]
        exact map_zero _
  refine eq_of_derivation_mvpoly_lem_14 c.ringHomDef_81 (c.mvpoly_lem_263 hU)
    (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom D D' ?_ ?_ ?_ x
  · intro a
    rw [halg]
    exact c.mvpoly_eq_lem_214 a
  · intro a
    rw [halg, h_step_3772, ← AuxNs4495.mvpoly_eq_lem_214 c a,
      ← AuxNs4495.mvpoly_eq_lem_214 (c.sheafFinsetCardDef_2 hU Z S h) a,
      eq_of_sheaf_mvpoly_lem_3 c hU Z S h, mvpoly_eq_of_finset_lem_6]
  · rintro ⟨j⟩
    rw [AuxNs4495.mvpoly_eq_lem_43]
    exact h_step_40667 j

end AuxNs6572
