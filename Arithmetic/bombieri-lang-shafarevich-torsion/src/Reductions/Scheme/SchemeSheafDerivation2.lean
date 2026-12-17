import Mathlib
import Reductions.Derivation.DerivationKaehlerMvpolyMem
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafDerivation
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Kaehler.KaehlerMvpolyMatrixLe
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationEq2
import Reductions.Scheme.SchemeSheafMvpolyEq6
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem of_scheme_alg_hom_lem_5 {X₁ : Scheme.{u}} {k₁ : Type u} [Field k₁]
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {U₁ : X₁.Opens} {m₁ : ℕ}
    [Algebra k₁ Γ(X₁, U₁)]
    (hk : algebraMap k₁ Γ(X₁, U₁) = schemeRingHomDef_31 k₁ p₁ U₁)
    (hU : IsAffineOpen U₁) (c : AuxNs4495 p₁ U₁ m₁) :
    Algebra.FormallySmooth k₁ Γ(X₁, U₁) := by
  let h_step_35840 : Algebra (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) := c.algebra
  have instT : IsScalarTower k₁ (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [hk, MvPolynomial.algebraMap_eq]
      exact (c.mvpoly_eq_lem_214 a).symm
  have h_step_34294 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) :=
    c.mvpoly_lem_263 hU
  exact Algebra.FormallySmooth.comp k₁ (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁)

private theorem scheme_lem_76 {Y : Scheme.{u}} {V₁ W₁ : Y.Opens} (h : W₁ ≤ V₁) :
    Scheme.Hom.appTop (Y.homOfLE h) ≫ W₁.topIso.hom =
      V₁.topIso.hom ≫ Y.presheaf.map (homOfLE h).op := by
  have h_step_54194 : ∀ {A B : (Y.Opens)ᵒᵖ} (g₁ g₂ : A ⟶ B),
      Y.presheaf.map g₁ = Y.presheaf.map g₂ := fun g₁ g₂ =>
    AlgebraicGeometry.Scheme.eq_of_scheme_lem_463 ..
  simp
  exact (Y.presheaf.map_comp _ _).symm.trans
    ((h_step_54194 _ _).trans (Y.presheaf.map_comp _ _))

private theorem of_scheme_sheaf_lem_238 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {U : Y.Opens} (h : schemeSheafComapDef_13 I U = ⊤) {y : Y} (hyU : y ∈ U) : y ∉ I.support := by
  intro hy
  have h1 : (⟨y, hyU⟩ : ↥U) ∈ (I.comap U.ι).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    exact hy
  rw [← comap_eq_of_scheme_sheaf_lem_196, h, AlgebraicGeometry.Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨y, hyU⟩ : ↥U) ∈ ((⊥ : TopologicalSpace.Closeds ↥U) : Set ↥U) := h1
  simp at h2

private theorem eq_of_ideal_lem_39 {R : Type*} [CommRing R] {y z : R}
    (hy : y ∈ nonZeroDivisors R) (aux_sym_2720 : Ideal.span {z} = Ideal.span {y}) :
    ∃ u : R, IsUnit u ∧ z = u * y := by
  have hz : z ∈ Ideal.span {y} := by
    rw [← aux_sym_2720]
    exact Ideal.mem_span_singleton_self z
  have hy' : y ∈ Ideal.span {z} := by
    rw [aux_sym_2720]
    exact Ideal.mem_span_singleton_self y
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hy'
  have hsub : (b * u - 1) * y = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hu, hb, sub_self]
  have h_step_36715 : ∀ w : R, w * y = 0 → w = 0 := (mem_nonZeroDivisors_iff.mp hy).2
  have h1 : b * u - 1 = 0 := h_step_36715 _ hsub
  have h2 : b * u = 1 := by
    rw [sub_eq_zero] at h1
    exact h1
  have h3 : u * b = 1 := by
    rw [mul_comm]
    exact h2
  exact ⟨u, ⟨⟨u, b, h3, h2⟩, rfl⟩, hu.symm⟩

private theorem sum_eq_lem_585 {ι₀ : Type*} [Fintype ι₀]
    {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis ι₀ R M) (cc : ι₀ → R) (i : ι₀) :
    b.repr (∑ j : ι₀, cc j • b j) i = cc i := by
  rw [Module.Basis.repr_sum_self]

private theorem kaehler_alg_hom_eq_of_mvpoly_lem_2 (k₀ : Type*) [CommRing k₀] (ι₀ : Type*) [Fintype ι₀]
    [DecidableEq ι₀] (S : Type*) [CommRing S] (S' : Type*) [CommRing S']
    [Algebra k₀ S] [Algebra k₀ S'] [Algebra (MvPolynomial ι₀ k₀) S]
    [Algebra (MvPolynomial ι₀ k₀) S'] [Algebra S S']
    [IsScalarTower k₀ (MvPolynomial ι₀ k₀) S] [IsScalarTower k₀ (MvPolynomial ι₀ k₀) S']
    [IsScalarTower k₀ S S'] [IsScalarTower (MvPolynomial ι₀ k₀) S S']
    [Algebra.FormallyEtale (MvPolynomial ι₀ k₀) S]
    [Algebra.FormallyEtale (MvPolynomial ι₀ k₀) S']
    (ω : KaehlerDifferential k₀ S) (i : ι₀) :
    (AuxNs1605.kaehlerDef k₀ ι₀ S').repr (KaehlerDifferential.map k₀ k₀ S S' ω) i
      = algebraMap S S' ((AuxNs1605.kaehlerDef k₀ ι₀ S).repr ω i) := by
  have hb : ∀ j : ι₀,
      KaehlerDifferential.map k₀ k₀ S S' (AuxNs1605.kaehlerDef k₀ ι₀ S j)
        = AuxNs1605.kaehlerDef k₀ ι₀ S' j := by
    intro j
    simp only [AuxNs1605.kaehler_eq_lem_10, KaehlerDifferential.map_D,
      AuxNs1605.alg_hom_eq_lem_205]
  have hω : ω = ∑ j : ι₀, (AuxNs1605.kaehlerDef k₀ ι₀ S).repr ω j •
      AuxNs1605.kaehlerDef k₀ ι₀ S j :=
    ((AuxNs1605.kaehlerDef k₀ ι₀ S).sum_repr ω).symm
  have key : KaehlerDifferential.map k₀ k₀ S S' ω
      = ∑ j : ι₀, algebraMap S S' ((AuxNs1605.kaehlerDef k₀ ι₀ S).repr ω j) •
        AuxNs1605.kaehlerDef k₀ ι₀ S' j := by
    conv_lhs => rw [hω]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [map_smul, hb j]
    exact algebra_compatible_smul S' ((AuxNs1605.kaehlerDef k₀ ι₀ S).repr ω j)
      (AuxNs1605.kaehlerDef k₀ ι₀ S' j)
  rw [key]
  exact sum_eq_lem_585 (AuxNs1605.kaehlerDef k₀ ι₀ S')
    (fun j => algebraMap S S' ((AuxNs1605.kaehlerDef k₀ ι₀ S).repr ω j)) i

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  [AlgebraicGeometry.Smooth p] {V : X.Opens} {n : ℕ}

theorem aux_lem_5381 (hV : IsAffineOpen V)
    (c : AuxNs4495 p V n) (w : ULift.{u} (Fin n) → Γ(X, V)) :
    letI : Algebra k Γ(X, V) := schemeDef_172 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.aux_lem_406
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.mvpoly_lem_263 hV
    IsUnit ((AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) →
      ∃ c' : AuxNs4495 p V n, ∀ j : Fin n, c'.aux_sym_271 j = w (ULift.up j) := by
  intro h_step_5008
  let h_step_13350 : Algebra k Γ(X, V) := schemeDef_172 k p V
  let h_step_35840 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.aux_lem_406
  have h_step_34294 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_lem_263 hV
  have hk : algebraMap k Γ(X, V) = schemeRingHomDef_31 k p V := alg_hom_eq_of_scheme_lem_2 k p V
  have h_step_11365 : Algebra.FormallySmooth k Γ(X, V) := of_scheme_alg_hom_lem_5 hk hV c
  have aux_sym_6395 : IsUnit ((AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) := h_step_5008
  obtain ⟨f, hfC, hfX, h_step_32699⟩ :
      ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, V),
        (∀ a : k, f (MvPolynomial.C a) = schemeRingHomDef_31 k p V a) ∧
        (∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) = w i) ∧
        @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) _ _
          f.toAlgebra := by
    refine ⟨(MvPolynomial.aeval (R := k) w).toRingHom, fun a => ?_, fun i => ?_, ?_⟩
    · show MvPolynomial.aeval w (MvPolynomial.C a) = schemeRingHomDef_31 k p V a
      rw [MvPolynomial.aeval_C, hk]
    · show MvPolynomial.aeval w (MvPolynomial.X i) = w i
      rw [MvPolynomial.aeval_X]
    · exact AuxNs1605.mvpoly_of_kaehler_det_lem_2
        (AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, V)) w aux_sym_6395
  exact eq_of_scheme_mvpoly_lem p hV w f hfC hfX
    (of_scheme_mvpoly_lem_3 p hV f hfC h_step_32699)

theorem aux_lem_33496
    (hV : IsAffineOpen V) (c : AuxNs4495 p V n) {x : X} (hx : x ∈ V)
    (w : ULift.{u} (Fin n) → Γ(X, V)) :
    letI : Algebra k Γ(X, V) := schemeDef_172 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.aux_lem_406
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.mvpoly_lem_263 hV
    ((AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal →
      ∃ (V' : X.Opens) (_ : IsAffineOpen V') (h_step_29783 : V' ≤ V) (_ : x ∈ V')
        (c' : AuxNs4495 p V' n),
        ∀ j : Fin n,
          c'.aux_sym_271 j = (X.presheaf.map (homOfLE h_step_29783).op).hom (w (ULift.up j)) := by
  intro hg0
  let h_step_13350 : Algebra k Γ(X, V) := schemeDef_172 k p V
  let h_step_35840 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.aux_lem_406
  have h_step_34294 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_lem_263 hV
  obtain ⟨g, hgd⟩ : ∃ g : Γ(X, V),
      g = (AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i) := ⟨_, rfl⟩
  have hg : g ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [hgd]
    exact hg0
  have hle : X.basicOpen g ≤ V := X.basicOpen_le g
  have h_step_7513 : IsAffineOpen (X.basicOpen g) := hV.basicOpen g
  have hxg : x ∈ X.basicOpen g := mem_of_scheme_lem_10 hV hx g hg
  let h_step_13525 : Algebra k Γ(X, X.basicOpen g) := schemeDef_172 k p (X.basicOpen g)
  let h_step_33530 : Algebra Γ(X, V) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE hle).op).hom.toAlgebra
  have halg : ∀ z : Γ(X, V),
      algebraMap Γ(X, V) Γ(X, X.basicOpen g) z =
        (X.presheaf.map (homOfLE hle).op).hom z := fun _ => rfl
  have h_step_44874 : IsScalarTower k Γ(X, V) Γ(X, X.basicOpen g) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg]
      exact (AuxNs6572.of_scheme_lem_215 k p hle a).symm
  have h_step_26072 : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) :=
    hV.isLocalization_basicOpen g
  have hunit : IsUnit (algebraMap Γ(X, V) Γ(X, X.basicOpen g)
      ((AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i))) := by
    rw [← hgd]
    exact IsLocalization.map_units (M := Submonoid.powers g) Γ(X, X.basicOpen g)
      ⟨g, Submonoid.mem_powers g⟩
  obtain ⟨e, he⟩ := kaehler_det_exists_of_mvpoly_lem (k := k)
    (S' := Γ(X, X.basicOpen g)) (Submonoid.powers g) w hunit
  have h_step_11365 : Algebra.FormallySmooth k Γ(X, X.basicOpen g) :=
    of_scheme_alg_hom_lem_5 (alg_hom_eq_of_scheme_lem_2 k p (X.basicOpen g)) h_step_7513
      (c.aux_decl_105 hle)
  obtain ⟨f, hfC, hfX, h_step_32699⟩ :
      ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, X.basicOpen g),
        (∀ a : k, f (MvPolynomial.C a) = schemeRingHomDef_31 k p (X.basicOpen g) a) ∧
        (∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) =
          algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) ∧
        @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen g) _ _
          f.toAlgebra := by
    refine ⟨(MvPolynomial.aeval (R := k)
      (fun i : ULift.{u} (Fin n) =>
        algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))).toRingHom,
      fun a => ?_, fun i => ?_, ?_⟩
    · show MvPolynomial.aeval
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))
        (MvPolynomial.C a) = schemeRingHomDef_31 k p (X.basicOpen g) a
      rw [MvPolynomial.aeval_C, alg_hom_eq_of_scheme_lem_2 k p (X.basicOpen g)]
    · show MvPolynomial.aeval
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))
        (MvPolynomial.X i) = algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)
      rw [MvPolynomial.aeval_X]
    · exact AuxNs1605.mvpoly_of_kaehler_det_lem_2 e
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) he
  obtain ⟨c', hc'⟩ := eq_of_scheme_mvpoly_lem p h_step_7513
    (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) f hfC hfX
    (of_scheme_mvpoly_lem_3 p h_step_7513 f hfC h_step_32699)
  exact ⟨X.basicOpen g, h_step_7513, hle, hxg, c', fun j => (hc' j).trans (halg _)⟩

theorem aux_ne_lem_188 (hV : IsAffineOpen V) (c : AuxNs4495 p V n)
    (j₁ j₂ : Fin n) (hj : j₁ ≠ j₂) (t : k) :
    ∃ c' : AuxNs4495 p V n,
      c'.aux_sym_271 j₂ = c.aux_sym_271 j₂ + schemeRingHomDef_31 k p V t * c.aux_sym_271 j₁ ∧
        ∀ j : Fin n, j ≠ j₂ → c'.aux_sym_271 j = c.aux_sym_271 j := by
  let h_step_13350 : Algebra k Γ(X, V) := schemeDef_172 k p V
  let h_step_35840 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.aux_lem_406
  have h_step_34294 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_lem_263 hV
  have hk : algebraMap k Γ(X, V) = schemeRingHomDef_31 k p V := alg_hom_eq_of_scheme_lem_2 k p V
  have h_step_36781 : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) = c.ringHomDef_81 :=
    c.mvpoly_alg_hom_eq_lem_12
  have h_step_40667 : ∀ j : Fin n,
      AuxNs1605.aux_sym_271 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) = c.aux_sym_271 j :=
    fun j => c.aux_eq_lem_10288 j
  have h1 : AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.aux_sym_271 j₂) = 1 := by
    rw [← h_step_40667 j₂]
    exact AuxNs1605.aux_eq_lem_8308 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
  have h2 : AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.aux_sym_271 j₁) = 0 := by
    rw [← h_step_40667 j₁]
    refine AuxNs1605.aux_eq_zero_lem_1106 k (ULift.{u} (Fin n)) Γ(X, V)
      (ULift.up j₂) (ULift.up j₁) ?_
    intro hcon
    exact hj (congrArg ULift.down hcon).symm
  have h3 : AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (schemeRingHomDef_31 k p V t) = 0 := by
    rw [← hk]
    simp
  have hpd : AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.aux_sym_271 j₂ + schemeRingHomDef_31 k p V t * c.aux_sym_271 j₁) = 1 := by
    simp [Derivation.leibniz, h1, h2, h3]
  obtain ⟨w, h_step_10780, h_step_15790, h_step_25385⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, V),
      w (ULift.up j₂) = c.aux_sym_271 j₂ + schemeRingHomDef_31 k p V t * c.aux_sym_271 j₁ ∧
      (∀ j : Fin n, j ≠ j₂ → w (ULift.up j) = c.aux_sym_271 j) ∧
      (fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) =
        Function.update (⇑(AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, V)))
          (ULift.up j₂)
          (KaehlerDifferential.D k Γ(X, V)
            (c.aux_sym_271 j₂ + schemeRingHomDef_31 k p V t * c.aux_sym_271 j₁)) := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin n) => c.aux_sym_271 i.down) (ULift.up j₂)
      (c.aux_sym_271 j₂ + schemeRingHomDef_31 k p V t * c.aux_sym_271 j₁), ?_, fun j h_step_40439 => ?_, ?_⟩
    · rw [Function.update_apply]
      exact if_pos rfl
    · rw [Function.update_apply]
      exact if_neg (fun hcon : ULift.up j = ULift.up j₂ => h_step_40439 (congrArg ULift.down hcon))
    · funext i
      rw [Function.update_apply, Function.update_apply]
      by_cases hi : i = ULift.up j₂
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi]
        exact (kaehler_of_scheme_mvpoly_lem c hk h_step_36781 i.down).symm
  have aux_sym_6395 : IsUnit ((AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) := by
    rw [h_step_25385, det_eq_lem_21, ← AuxNs1605.kaehler_eq_lem_6, hpd]
    exact isUnit_one
  obtain ⟨c', hc'⟩ := aux_lem_5381 hV c w aux_sym_6395
  refine ⟨c', ?_, fun j h_step_40439 => ?_⟩
  · rw [hc' j₂, h_step_10780]
  · rw [hc' j, h_step_15790 j h_step_40439]

theorem aux_lem_15170
    (hV : IsAffineOpen V) (c : AuxNs4495 p V n) {x : X} (hx : x ∈ V) (j₁ : Fin n)
    (x' : Γ(X, V)) :
    letI : Algebra k Γ(X, V) := schemeDef_172 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.aux_lem_406
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.mvpoly_lem_263 hV
    AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₁) x' ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal →
      ∃ (V' : X.Opens) (_ : IsAffineOpen V') (h_step_29783 : V' ≤ V) (_ : x ∈ V')
        (c' : AuxNs4495 p V' n),
        c'.aux_sym_271 j₁ = (X.presheaf.map (homOfLE h_step_29783).op).hom x' ∧
          ∀ j : Fin n, j ≠ j₁ →
            c'.aux_sym_271 j = (X.presheaf.map (homOfLE h_step_29783).op).hom (c.aux_sym_271 j) := by
  intro h_step_23459
  let h_step_13350 : Algebra k Γ(X, V) := schemeDef_172 k p V
  let h_step_35840 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.aux_lem_406
  have h_step_34294 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_lem_263 hV
  have hpd : AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₁) x' ∉
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal := h_step_23459
  have hk : algebraMap k Γ(X, V) = schemeRingHomDef_31 k p V := alg_hom_eq_of_scheme_lem_2 k p V
  have h_step_36781 : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) = c.ringHomDef_81 :=
    c.mvpoly_alg_hom_eq_lem_12
  obtain ⟨w, h_step_10780, h_step_15790, h_step_25385⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, V),
      w (ULift.up j₁) = x' ∧
      (∀ j : Fin n, j ≠ j₁ → w (ULift.up j) = c.aux_sym_271 j) ∧
      (fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) =
        Function.update (⇑(AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, V)))
          (ULift.up j₁) (KaehlerDifferential.D k Γ(X, V) x') := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin n) => c.aux_sym_271 i.down) (ULift.up j₁) x',
      ?_, fun j h_step_40439 => ?_, ?_⟩
    · rw [Function.update_apply]
      exact if_pos rfl
    · rw [Function.update_apply]
      exact if_neg (fun hcon : ULift.up j = ULift.up j₁ => h_step_40439 (congrArg ULift.down hcon))
    · funext i
      rw [Function.update_apply, Function.update_apply]
      by_cases hi : i = ULift.up j₁
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi]
        exact (kaehler_of_scheme_mvpoly_lem c hk h_step_36781 i.down).symm
  have aux_sym_6395 : ((AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [h_step_25385, det_eq_lem_21, ← AuxNs1605.kaehler_eq_lem_6]
    exact hpd
  obtain ⟨V', h_step_19233, hle, h_step_4201, c', hc'⟩ :=
    aux_lem_33496 hV c hx w aux_sym_6395
  refine ⟨V', h_step_19233, hle, h_step_4201, c', ?_, fun j h_step_40439 => ?_⟩
  · rw [hc' j₁, h_step_10780]
  · rw [hc' j, h_step_15790 j h_step_40439]

def mvpolyDef_235 (hV : IsAffineOpen V) (c : AuxNs4495 p V n) (j : Fin n)
    (f : Γ(X, V)) : Γ(X, V) :=
  letI h_step_41778 : Algebra k Γ(X, V) := schemeDef_172 k p V
  letI h_step_17014 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  haveI h_step_20763 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.aux_lem_406
  haveI h_step_28812 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_lem_263 hV
  AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) f

omit [AlgebraicGeometry.Smooth p] in
theorem aux_lem_24257 (hV : IsAffineOpen V) (c : AuxNs4495 p V n) (j : Fin n)
    (f : Γ(X, V)) :
    letI : Algebra k Γ(X, V) := schemeDef_172 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.aux_lem_406
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.mvpoly_lem_263 hV
    mvpolyDef_235 hV c j f =
      AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) f :=
  rfl

private theorem sum_eq_of_derivation_lem_6 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (D : ι → Derivation R A A) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      simp [ih]

omit [AlgebraicGeometry.Smooth p] in
private theorem sum_lem_150 {W : X.Opens} (hW : IsAffineOpen W) {n₁ n₂ : ℕ}
    (c₁ : AuxNs4495 p W n₁) (c₂ : AuxNs4495 p W n₂) (j : Fin n₂) (f : Γ(X, W)) :
    mvpolyDef_235 hW c₂ j f =
      ∑ i : Fin n₁, mvpolyDef_235 hW c₂ j (c₁.aux_sym_271 i) * mvpolyDef_235 hW c₁ i f := by
  classical
  let h_step_13350 : Algebra k Γ(X, W) := schemeDef_172 k p W
  obtain ⟨D, hD⟩ : ∃ D : Derivation k Γ(X, W) Γ(X, W),
      ∀ z : Γ(X, W), D z = mvpolyDef_235 hW c₂ j z := by
    let h_step_20620 : Algebra (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) := c₂.algebra
    have h_step_20420 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) :=
      c₂.aux_lem_406
    have h_step_43516 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) :=
      c₂.mvpoly_lem_263 hW
    exact ⟨AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n₂)) Γ(X, W) (ULift.up j),
      fun _ => rfl⟩
  let h_step_32203 : Algebra (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) := c₁.algebra
  have h_step_40979 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) :=
    c₁.aux_lem_406
  have h_step_5557 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) :=
    c₁.mvpoly_lem_263 hW
  have h_step_40667 : ∀ i : ULift.{u} (Fin n₁),
      AuxNs1605.aux_sym_271 k (ULift.{u} (Fin n₁)) Γ(X, W) i = c₁.aux_sym_271 i.down := by
    rintro ⟨i⟩
    exact c₁.aux_eq_lem_10288 i
  have hpd : ∀ i : ULift.{u} (Fin n₁),
      AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n₁)) Γ(X, W) i f =
        mvpolyDef_235 hW c₁ i.down f := by
    rintro ⟨i⟩
    rfl
  have hsum := AuxNs1605.sum_eq_of_derivation_lem_4 k (ULift.{u} (Fin n₁)) Γ(X, W) D
  have happ : D f = ∑ i : ULift.{u} (Fin n₁),
      D (AuxNs1605.aux_sym_271 k (ULift.{u} (Fin n₁)) Γ(X, W) i) *
        AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n₁)) Γ(X, W) i f := by
    conv_lhs => rw [hsum]
    rw [sum_eq_of_derivation_lem_6]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hbij : Function.Bijective (fun i : ULift.{u} (Fin n₁) => i.down) := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ hab
      exact congrArg ULift.up hab
    · intro b
      exact ⟨ULift.up b, rfl⟩
  rw [← hD f, happ]
  refine Fintype.sum_bijective (fun i : ULift.{u} (Fin n₁) => i.down) hbij _ _ ?_
  intro i
  rw [h_step_40667 i, hpd i, hD]

omit [AlgebraicGeometry.Smooth p] in
private theorem aux_eq_lem_9881 (hV : IsAffineOpen V) (c : AuxNs4495 p V n)
    (j : Fin n) : mvpolyDef_235 hV c j (c.aux_sym_271 j) = 1 := by
  let h_step_13350 : Algebra k Γ(X, V) := schemeDef_172 k p V
  let h_step_35840 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.aux_lem_406
  have h_step_34294 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_lem_263 hV
  have h_step_40667 : AuxNs1605.aux_sym_271 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) = c.aux_sym_271 j :=
    c.aux_eq_lem_10288 j
  show AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (c.aux_sym_271 j) = 1
  rw [← h_step_40667]
  exact AuxNs1605.aux_eq_lem_8308 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)

omit [AlgebraicGeometry.Smooth p] in
private theorem aux_eq_zero_lem_1295 (hV : IsAffineOpen V) (c : AuxNs4495 p V n)
    (j i : Fin n) (h : j ≠ i) : mvpolyDef_235 hV c j (c.aux_sym_271 i) = 0 := by
  let h_step_13350 : Algebra k Γ(X, V) := schemeDef_172 k p V
  let h_step_35840 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.aux_lem_406
  have h_step_34294 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_lem_263 hV
  have h_step_40667 : AuxNs1605.aux_sym_271 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up i) = c.aux_sym_271 i :=
    c.aux_eq_lem_10288 i
  show AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (c.aux_sym_271 i) = 0
  rw [← h_step_40667]
  refine AuxNs1605.aux_eq_zero_lem_1106 k (ULift.{u} (Fin n)) Γ(X, V)
    (ULift.up j) (ULift.up i) ?_
  intro hcon
  exact h (congrArg ULift.down hcon)

omit [AlgebraicGeometry.Smooth p] in
private theorem aux_eq_lem_3358 (hV : IsAffineOpen V) (c : AuxNs4495 p V n)
    (j i : Fin n) :
    mvpolyDef_235 hV c j (c.aux_sym_271 i) = if i = j then (1 : Γ(X, V)) else 0 := by
  by_cases h : i = j
  · rw [if_pos h, ← h]
    exact aux_eq_lem_9881 hV c i
  · rw [if_neg h]
    exact aux_eq_zero_lem_1295 hV c j i (fun hc => h hc.symm)

omit [AlgebraicGeometry.Smooth p] in
private theorem aux_lem_29154 (hV : IsAffineOpen V) (c : AuxNs4495 p V n)
    (j : Fin n) (a b : Γ(X, V)) (t : k) :
    mvpolyDef_235 hV c j (a + schemeRingHomDef_31 k p V t * b) =
      mvpolyDef_235 hV c j a + schemeRingHomDef_31 k p V t * mvpolyDef_235 hV c j b := by
  let h_step_13350 : Algebra k Γ(X, V) := schemeDef_172 k p V
  let h_step_35840 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.aux_lem_406
  have h_step_34294 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_lem_263 hV
  have hk : algebraMap k Γ(X, V) = schemeRingHomDef_31 k p V := alg_hom_eq_of_scheme_lem_2 k p V
  have h3 : AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)
      (schemeRingHomDef_31 k p V t) = 0 := by
    rw [← hk]
    simp
  show AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)
      (a + schemeRingHomDef_31 k p V t * b)
    = AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) a
      + schemeRingHomDef_31 k p V t *
        AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) b
  simp [Derivation.leibniz, h3]

omit [AlgebraicGeometry.Smooth p] in
private theorem aux_lem_20785 (hV : IsAffineOpen V) (c : AuxNs4495 p V n) (j : Fin n)
    (a b : Γ(X, V)) :
    mvpolyDef_235 hV c j (a * b) =
      a * mvpolyDef_235 hV c j b + b * mvpolyDef_235 hV c j a := by
  let h_step_13350 : Algebra k Γ(X, V) := schemeDef_172 k p V
  let h_step_35840 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.aux_lem_406
  have h_step_34294 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_lem_263 hV
  show AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (a * b)
    = a * AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) b
      + b * AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) a
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

omit [AlgebraicGeometry.Smooth p] in
private theorem sum_lem_16 (hV : IsAffineOpen V)
    (c c' : AuxNs4495 p V n) (j : Fin n) (f : Γ(X, V)) :
    mvpolyDef_235 hV c' j f =
      ∑ i : Fin n, mvpolyDef_235 hV c' j (c.aux_sym_271 i) * mvpolyDef_235 hV c i f :=
  sum_lem_150 hV c c' j f

theorem aux_ne_lem_164 (hV : IsAffineOpen V)
    (c : AuxNs4495 p V n) (j₁ j₂ : Fin n) (hj : j₁ ≠ j₂) (t : k) :
    ∃ c' : AuxNs4495 p V n,
      c'.aux_sym_271 j₂ = c.aux_sym_271 j₂ + schemeRingHomDef_31 k p V t * c.aux_sym_271 j₁ ∧
      (∀ j : Fin n, j ≠ j₂ → c'.aux_sym_271 j = c.aux_sym_271 j) ∧
      (∀ f : Γ(X, V),
        mvpolyDef_235 hV c' j₁ f =
          mvpolyDef_235 hV c j₁ f -
            schemeRingHomDef_31 k p V t * mvpolyDef_235 hV c j₂ f) ∧
      (∀ (j : Fin n) (f : Γ(X, V)), j ≠ j₁ →
        mvpolyDef_235 hV c' j f = mvpolyDef_235 hV c j f) := by
  classical
  obtain ⟨c', h1, h2⟩ := aux_ne_lem_188 hV c j₁ j₂ hj t
  have hc1 : c'.aux_sym_271 j₁ = c.aux_sym_271 j₁ := h2 j₁ hj
  have hB : ∀ j : Fin n, mvpolyDef_235 hV c' j (c.aux_sym_271 j₂) =
      mvpolyDef_235 hV c' j (c'.aux_sym_271 j₂) -
        schemeRingHomDef_31 k p V t * mvpolyDef_235 hV c' j (c.aux_sym_271 j₁) := by
    intro j
    have happ : mvpolyDef_235 hV c' j (c'.aux_sym_271 j₂) =
        mvpolyDef_235 hV c' j (c.aux_sym_271 j₂) +
          schemeRingHomDef_31 k p V t * mvpolyDef_235 hV c' j (c.aux_sym_271 j₁) := by
      rw [h1]
      exact aux_lem_29154 hV c' j (c.aux_sym_271 j₂) (c.aux_sym_271 j₁) t
    exact eq_sub_of_add_eq happ.symm
  have hgen : ∀ j i : Fin n, mvpolyDef_235 hV c' j (c.aux_sym_271 i) =
      (if i = j then (1 : Γ(X, V)) else 0) -
        (if i = j₂ then (if j = j₁ then schemeRingHomDef_31 k p V t else 0) else 0) := by
    intro j i
    by_cases hi : i = j₂
    · rw [hi, hB j, ← hc1, aux_eq_lem_3358 hV c' j j₂, aux_eq_lem_3358 hV c' j j₁]
      by_cases h_step_34372 : j = j₁
      · simp [h_step_34372]
      · simp [h_step_34372, Ne.symm h_step_34372]
    · rw [← h2 i hi, aux_eq_lem_3358 hV c' j i, if_neg hi, sub_zero]
  refine ⟨c', h1, h2, ?_, ?_⟩
  · intro f
    rw [sum_lem_16 hV c c' j₁ f]
    have h_step_12338 : ∀ i : Fin n,
        mvpolyDef_235 hV c' j₁ (c.aux_sym_271 i) * mvpolyDef_235 hV c i f =
          (if i = j₁ then mvpolyDef_235 hV c j₁ f else 0) +
            (if i = j₂ then
              -(schemeRingHomDef_31 k p V t * mvpolyDef_235 hV c j₂ f) else 0) := by
      intro i
      rw [hgen j₁ i]
      by_cases hi1 : i = j₁
      · simp [hi1, hj]
      · by_cases aux_sym_3241 : i = j₂
        · simp [aux_sym_3241, Ne.symm hj]
        · simp [hi1, aux_sym_3241]
    simp only [h_step_12338]
    simp [Finset.sum_add_distrib, sub_eq_add_neg]
  · intro j f h_step_40439
    rw [sum_lem_16 hV c c' j f]
    have h_step_12338 : ∀ i : Fin n,
        mvpolyDef_235 hV c' j (c.aux_sym_271 i) * mvpolyDef_235 hV c i f =
          (if i = j then mvpolyDef_235 hV c j f else 0) := by
      intro i
      rw [hgen j i, if_neg h_step_40439, ite_self, sub_zero]
      by_cases hi : i = j
      · simp [hi]
      · simp [hi]
    simp only [h_step_12338]
    simp

omit [AlgebraicGeometry.Smooth p] in
private theorem aux_lem_23303 (c : AuxNs4495 p V n) {W : X.Opens}
    (hWV : W ≤ V) :
    (c.aux_decl_105 hWV).ringHomDef_81 =
      ((X.presheaf.map (homOfLE hWV).op).hom).comp c.ringHomDef_81 := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · rw [RingHom.comp_apply, AuxNs4495.mvpoly_eq_lem_214, AuxNs4495.mvpoly_eq_lem_214,
      AuxNs6572.of_scheme_lem_215]
  · obtain ⟨i⟩ := i
    rw [RingHom.comp_apply, AuxNs4495.mvpoly_eq_lem_43, AuxNs4495.mvpoly_eq_lem_43]
    exact AuxNs6572.AuxNs4495.eq_of_scheme_lem_239 c hWV i

omit [AlgebraicGeometry.Smooth p] in
private theorem aux_eq_lem_14427 (hV : IsAffineOpen V) (c : AuxNs4495 p V n)
    {W : X.Opens} (hW : IsAffineOpen W) (hWV : W ≤ V) (j : Fin n) (f : Γ(X, V)) :
    (X.presheaf.map (homOfLE hWV).op).hom (mvpolyDef_235 hV c j f)
      = mvpolyDef_235 hW (c.aux_decl_105 hWV) j
          ((X.presheaf.map (homOfLE hWV).op).hom f) := by
  let h_step_16368 : Algebra k Γ(X, V) := schemeDef_172 k p V
  let h_step_47691 : Algebra k Γ(X, W) := schemeDef_172 k p W
  let h_step_11386 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  let h_step_36629 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.aux_decl_105 hWV).algebra
  let h_step_37238 : Algebra Γ(X, V) Γ(X, W) :=
    (X.presheaf.map (homOfLE hWV).op).hom.toAlgebra
  have h_step_37244 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.aux_lem_406
  have h_step_7073 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.aux_decl_105 hWV).aux_lem_406
  have h_step_24296 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_lem_263 hV
  have h_step_52630 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.aux_decl_105 hWV).mvpoly_lem_263 hW
  have halg : ∀ z : Γ(X, V),
      algebraMap Γ(X, V) Γ(X, W) z = (X.presheaf.map (homOfLE hWV).op).hom z := fun _ => rfl
  have h_step_49775 : IsScalarTower k Γ(X, V) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg]
      exact (AuxNs6572.of_scheme_lem_215 k p hWV a).symm
  have h_step_15779 : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun z => by
      rw [halg]
      show (c.aux_decl_105 hWV).ringHomDef_81 z
        = (X.presheaf.map (homOfLE hWV).op).hom (c.ringHomDef_81 z)
      rw [aux_lem_23303 c hWV]
      rfl
  have key : algebraMap Γ(X, V) Γ(X, W)
      ((AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, V)).repr
        (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j))
      = (AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, W)).repr
        (KaehlerDifferential.D k Γ(X, W) (algebraMap Γ(X, V) Γ(X, W) f)) (ULift.up j) := by
    rw [← KaehlerDifferential.map_D k k Γ(X, V) Γ(X, W)]
    exact (kaehler_alg_hom_eq_of_mvpoly_lem_2 k (ULift.{u} (Fin n)) Γ(X, V) Γ(X, W)
      (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j)).symm
  have hl : mvpolyDef_235 hV c j f
      = (AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, V)).repr
        (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j) := rfl
  have hr : mvpolyDef_235 hW (c.aux_decl_105 hWV) j
      ((X.presheaf.map (homOfLE hWV).op).hom f)
      = (AuxNs1605.kaehlerDef k (ULift.{u} (Fin n)) Γ(X, W)).repr
        (KaehlerDifferential.D k Γ(X, W) ((X.presheaf.map (homOfLE hWV).op).hom f))
        (ULift.up j) := rfl
  rw [hl, hr, ← halg]
  exact key

private theorem aux_mem_lem_825 {V₁ W₁ : X.Opens} (hV₁ : IsAffineOpen V₁)
    (hW₁ : IsAffineOpen W₁) (hle : W₁ ≤ V₁) {y : X} (hyV : y ∈ V₁) (h_step_4077 : y ∈ W₁)
    (f : Γ(X, V₁)) (hf : f ∈ (hV₁.primeIdealOf ⟨y, hyV⟩).asIdeal) :
    (X.presheaf.map (homOfLE hle).op).hom f ∈ (hW₁.primeIdealOf ⟨y, h_step_4077⟩).asIdeal := by
  by_contra hcon
  have h1 : y ∈ X.basicOpen ((X.presheaf.map (homOfLE hle).op).hom f) :=
    mem_of_scheme_lem_10 hW₁ h_step_4077 _ hcon
  have h_step_41252 : (X.presheaf.germ W₁ y h_step_4077).hom ((X.presheaf.map (homOfLE hle).op).hom f)
      = (X.presheaf.germ V₁ y hyV).hom f := by
    simp
  have h2 : y ∈ X.basicOpen f := by
    rw [X.mem_basicOpen f y hyV, ← h_step_41252]
    exact (X.mem_basicOpen _ y h_step_4077).mp h1
  exact of_scheme_lem_311 hV₁ hyV f hf h2

omit [AlgebraicGeometry.Smooth p] in
theorem of_sheaf_ideal_lem
    (hV : IsAffineOpen V) (c : AuxNs4495 p V n) {x : X} (hx : x ∈ V)
    (N : List X.IdealSheafData) (γ : ℕ → Option (Fin n)) (H : X.IdealSheafData)
    (g : Γ(X, V)) (hγ : schemeSheafListDef_40 c γ N) (h_step_3659 : optionDef_7 γ N.length)
    (h_step_52795 : AuxNs6368 p (H :: N) x) (hg : H.ideal ⟨V, hV⟩ = Ideal.span {g})
    (hxH : x ∈ H.support)
    (h_step_14239 : ∀ i : ℕ, ∀ hi : i < N.length, ∀ j : Fin n,
      γ i = some j → x ∈ (N[i]'hi).support) :
    letI : Algebra k Γ(X, V) := schemeDef_172 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.aux_lem_406
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.mvpoly_lem_263 hV
    ∃ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) ∧
      AuxNs1605.derivationDef_29 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) g ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  classical
  show ∃ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) ∧
      mvpolyDef_235 hV c j g ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  by_contra hcon
  have aux_sym_3246 : ∀ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) →
      mvpolyDef_235 hV c j g ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    by_contra hm
    exact hcon ⟨j, hj, hm⟩
  obtain ⟨U, hxU, m, c₂, h_step_54046, hainj, h_step_12369, h_step_10605⟩ := h_step_52795.aux_lem_7012
  have hlen0 : 0 < (H :: N).length := by
    rw [List.length_cons]
    omega
  have h_step_15247 : (H :: N)[0]'hlen0 = H := rfl
  obtain ⟨t, hat⟩ : ∃ t : Fin m, h_step_54046 0 = some t := by
    rcases h_step_45595 : h_step_54046 0 with _ | t
    · exfalso
      have htop : schemeSheafComapDef_13 ((H :: N)[0]'hlen0) U = ⊤ := h_step_12369 0 hlen0 h_step_45595
      rw [h_step_15247] at htop
      exact (of_scheme_sheaf_lem_238 H htop hxU) hxH
    · exact ⟨t, rfl⟩
  have h_step_5967 : schemeSheafComapDef_13 H U = c₂.finsetDef_119 {t} := by
    have h1 := h_step_10605 0 hlen0 t hat
    rwa [h_step_15247] at h1
  have h_step_42978 : x ∈ (U ⊓ V : X.Opens) := ⟨hxU, hx⟩
  obtain ⟨h_step_11895, h_step_35463, h_step_3310⟩ := hV.exists_basicOpen_le (⟨x, h_step_42978⟩ : (U ⊓ V : X.Opens)) hx
  obtain ⟨W, h_step_45073, hWV, hWU, hxW⟩ :
      ∃ W : X.Opens, IsAffineOpen W ∧ W ≤ V ∧ W ≤ U ∧ x ∈ W :=
    ⟨X.basicOpen h_step_11895, hV.basicOpen h_step_11895, X.basicOpen_le h_step_11895,
      le_trans h_step_35463 inf_le_left, h_step_3310⟩
  have h_step_29359 : schemeSheafComapDef_13 H W = (c₂.aux_decl_105 hWU).finsetDef_119 {t} :=
    eq_of_sheaf_finset_lem_3 hWU c₂ H {t} h_step_5967
  have h_step_23634 : H.ideal ⟨W, h_step_45073⟩ = Ideal.span {(c₂.aux_decl_105 hWU).aux_sym_271 t} := by
    have h1 := (c₂.aux_decl_105 hWU).ideal_eq_of_sheaf_finset_lem h_step_45073 H {t} h_step_29359
    rwa [Finset.coe_singleton, Set.image_singleton] at h1
  have h_step_11129 : H.ideal ⟨W, h_step_45073⟩
      = Ideal.span {(X.presheaf.map (homOfLE hWV).op).hom g} := by
    have h1 := ideal_eq_of_scheme_sheaf_lem_8 H hV h_step_45073 hWV {g} hg
    rwa [Set.image_singleton] at h1
  obtain ⟨u, hu, hgu⟩ := eq_of_ideal_lem_39
    (aux_mem_lem_652 h_step_45073 (c₂.aux_decl_105 hWU) t) (h_step_11129.symm.trans h_step_23634)
  have aux_sym_4921 : (c₂.aux_decl_105 hWU).aux_sym_271 t ∈ (h_step_45073.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    refine le_of_scheme_sheaf_lem_61 H h_step_45073 hxW hxH ?_
    rw [h_step_23634]
    exact Ideal.mem_span_singleton_self _
  have h_step_55146 : ∀ j : Fin n, (∃ i : ℕ, i < N.length ∧ γ i = some j) →
      mvpolyDef_235 h_step_45073 (c₂.aux_decl_105 hWU) t ((c.aux_decl_105 hWV).aux_sym_271 j) ∈
        (h_step_45073.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    rintro j ⟨i, hi, h_step_10321⟩
    have h_step_44478 : schemeSheafComapDef_13 (N[i]'hi) V = c.finsetDef_119 {j} := (hγ i hi).2 j h_step_10321
    have h_step_27826 : schemeSheafComapDef_13 (N[i]'hi) W = (c.aux_decl_105 hWV).finsetDef_119 {j} :=
      eq_of_sheaf_finset_lem_3 hWV c (N[i]'hi) {j} h_step_44478
    have h_step_35021 : (N[i]'hi).ideal ⟨W, h_step_45073⟩
        = Ideal.span {(c.aux_decl_105 hWV).aux_sym_271 j} := by
      have h1 := (c.aux_decl_105 hWV).ideal_eq_of_sheaf_finset_lem h_step_45073 (N[i]'hi) {j} h_step_27826
      rwa [Finset.coe_singleton, Set.image_singleton] at h1
    have h_step_12922 : i + 1 < (H :: N).length := by
      rw [List.length_cons]
      omega
    have h_step_10579 : (H :: N)[i + 1]'h_step_12922 = N[i]'hi := rfl
    obtain ⟨s, aux_sym_10975⟩ : ∃ s : Fin m, h_step_54046 (i + 1) = some s := by
      rcases h_step_45595 : h_step_54046 (i + 1) with _ | s
      · exfalso
        have htop := h_step_12369 (i + 1) h_step_12922 h_step_45595
        rw [h_step_10579] at htop
        exact (of_scheme_sheaf_lem_238 (N[i]'hi) htop hxU) (h_step_14239 i hi j h_step_10321)
      · exact ⟨s, rfl⟩
    have hst : s ≠ t := by
      intro heq
      have h0 : (0 : ℕ) = i + 1 :=
        hainj 0 hlen0 (i + 1) h_step_12922 t hat (by rw [aux_sym_10975, heq])
      omega
    have h_step_38269 : schemeSheafComapDef_13 (N[i]'hi) U = c₂.finsetDef_119 {s} := by
      have h1 := h_step_10605 (i + 1) h_step_12922 s aux_sym_10975
      rwa [h_step_10579] at h1
    have h_step_3995 : schemeSheafComapDef_13 (N[i]'hi) W = (c₂.aux_decl_105 hWU).finsetDef_119 {s} :=
      eq_of_sheaf_finset_lem_3 hWU c₂ (N[i]'hi) {s} h_step_38269
    have h_step_12268 : (N[i]'hi).ideal ⟨W, h_step_45073⟩
        = Ideal.span {(c₂.aux_decl_105 hWU).aux_sym_271 s} := by
      have h1 := (c₂.aux_decl_105 hWU).ideal_eq_of_sheaf_finset_lem h_step_45073 (N[i]'hi) {s} h_step_3995
      rwa [Finset.coe_singleton, Set.image_singleton] at h1
    obtain ⟨v, _, h_step_20349⟩ := eq_of_ideal_lem_39
      (aux_mem_lem_652 h_step_45073 (c₂.aux_decl_105 hWU) s) (h_step_35021.symm.trans h_step_12268)
    have hsq : (c₂.aux_decl_105 hWU).aux_sym_271 s ∈ (h_step_45073.primeIdealOf ⟨x, hxW⟩).asIdeal := by
      refine le_of_scheme_sheaf_lem_61 (N[i]'hi) h_step_45073 hxW (h_step_14239 i hi j h_step_10321) ?_
      rw [h_step_12268]
      exact Ideal.mem_span_singleton_self _
    rw [h_step_20349, aux_lem_20785,
      aux_eq_zero_lem_1295 h_step_45073 (c₂.aux_decl_105 hWU) t s (Ne.symm hst),
      mul_zero, zero_add]
    exact Ideal.mul_mem_right _ _ hsq
  have h_step_15478 := sum_lem_150 h_step_45073 (c.aux_decl_105 hWV) (c₂.aux_decl_105 hWU) t
    ((X.presheaf.map (homOfLE hWV).op).hom g)
  have hsum : mvpolyDef_235 h_step_45073 (c₂.aux_decl_105 hWU) t
      ((X.presheaf.map (homOfLE hWV).op).hom g)
      ∈ (h_step_45073.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    rw [h_step_15478]
    refine Ideal.sum_mem _ fun i _ => ?_
    by_cases aux_sym_9320 : ∃ l : ℕ, l < N.length ∧ γ l = some i
    · exact Ideal.mul_mem_right _ _ (h_step_55146 i aux_sym_9320)
    · refine Ideal.mul_mem_left _ _ ?_
      have h_step_43470 : ∀ l : ℕ, l < N.length → γ l ≠ some i := by
        intro l hl h_step_34150
        exact aux_sym_9320 ⟨l, hl, h_step_34150⟩
      have h1 := aux_sym_3246 i h_step_43470
      have h2 := aux_mem_lem_825 hV h_step_45073 hWV hx hxW _ h1
      rw [aux_eq_lem_14427 hV c h_step_45073 hWV i g] at h2
      exact h2
  have hgt : mvpolyDef_235 h_step_45073 (c₂.aux_decl_105 hWU) t
      ((X.presheaf.map (homOfLE hWV).op).hom g)
      = u * 1 + (c₂.aux_decl_105 hWU).aux_sym_271 t *
        mvpolyDef_235 h_step_45073 (c₂.aux_decl_105 hWU) t u := by
    rw [hgu, aux_lem_20785, aux_eq_lem_9881]
  rw [hgt] at hsum
  have h_step_39948 : u ∈ (h_step_45073.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    have h2 : (c₂.aux_decl_105 hWU).aux_sym_271 t *
        mvpolyDef_235 h_step_45073 (c₂.aux_decl_105 hWU) t u
        ∈ (h_step_45073.primeIdealOf ⟨x, hxW⟩).asIdeal := Ideal.mul_mem_right _ _ aux_sym_4921
    have h3 := Ideal.sub_mem _ hsum h2
    rwa [add_sub_cancel_right, mul_one] at h3
  exact (h_step_45073.primeIdealOf ⟨x, hxW⟩).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ h_step_39948 hu)

end AuxNs6572
