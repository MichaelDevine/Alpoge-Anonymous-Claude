import Mathlib

namespace SchemesCurvesNs936
namespace SchemesCurvesNs228

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]

section Coord

variable [Algebra (MvPolynomial ι k) S]

noncomputable def artinGaloisDef_50 (i : ι) : S := algebraMap (MvPolynomial ι k) S (MvPolynomial.X i)

theorem schemes_curves_eq_lem_2450 (i : ι) :
    artinGaloisDef_50 k ι S i = algebraMap (MvPolynomial ι k) S (MvPolynomial.X i) := rfl

end Coord

section Main

variable [Algebra (MvPolynomial ι k) S] [Algebra k S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]

include ι

private theorem schemes_curves_eq_lem_3224 :
    ∃ b : Module.Basis ι S (KaehlerDifferential k S),
      ∀ i : ι, b i = KaehlerDifferential.D k S (artinGaloisDef_50 k ι S i) := by
  have h : IsBaseChange S (KaehlerDifferential.map k k (MvPolynomial ι k) S) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale k (MvPolynomial ι k) S
  refine ⟨(Algebra.TensorProduct.basis S
    (KaehlerDifferential.mvPolynomialBasis k ι)).map h.equiv, fun i => ?_⟩
  simp only [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, IsBaseChange.equiv_tmul, one_smul,
    KaehlerDifferential.map_D]
  rfl

noncomputable def schemesCurvesDef_34 : Module.Basis ι S (KaehlerDifferential k S) :=
  (schemes_curves_eq_lem_3224 k ι S).choose

@[simp] theorem schemes_curves_eq_lem_2342 (i : ι) :
    schemesCurvesDef_34 k ι S i = KaehlerDifferential.D k S (artinGaloisDef_50 k ι S i) :=
  (schemes_curves_eq_lem_3224 k ι S).choose_spec i

theorem schemes_curves_eq_lem_428 : Module.Free S (KaehlerDifferential k S) :=
  Module.Free.of_basis (schemesCurvesDef_34 k ι S)

theorem schemes_curves_eq_lem_3344 [Finite ι] : Module.Finite S (KaehlerDifferential k S) :=
  Module.Finite.of_basis (schemesCurvesDef_34 k ι S)

theorem schemes_curves_finite_lem_20 [Finite ι] :
    Module.FinitePresentation S (KaehlerDifferential k S) := by
  have : Module.Free S (KaehlerDifferential k S) := schemes_curves_eq_lem_428 k ι S
  have : Module.Finite S (KaehlerDifferential k S) := schemes_curves_eq_lem_3344 k ι S
  apply Module.finitePresentation_of_projective

private noncomputable def IsSchemesCurvesEqPred302 (i : ι) (s : S) : S :=
  (schemesCurvesDef_34 k ι S).repr (KaehlerDifferential.D k S s) i

private theorem schemes_curves_eq_lem_3094 (i : ι) :
    ∀ x y : S, IsSchemesCurvesEqPred302 k ι S i (x + y) = IsSchemesCurvesEqPred302 k ι S i x + IsSchemesCurvesEqPred302 k ι S i y := by
  intro x y
  show (schemesCurvesDef_34 k ι S).repr (KaehlerDifferential.D k S (x + y)) i
      = (schemesCurvesDef_34 k ι S).repr (KaehlerDifferential.D k S x) i
        + (schemesCurvesDef_34 k ι S).repr (KaehlerDifferential.D k S y) i
  rw [map_add, map_add, Finsupp.add_apply]

private theorem schemes_curves_eq_lem_1372 (i : ι) :
    ∀ (c : k) (x : S),
      IsSchemesCurvesEqPred302 k ι S i (c • x) = (RingHom.id k) c • IsSchemesCurvesEqPred302 k ι S i x := by
  intro c x
  have h1 : c • x = algebraMap k S c * x := Algebra.smul_def c x
  have h2 : KaehlerDifferential.D k S (c • x)
      = algebraMap k S c • KaehlerDifferential.D k S x := by
    rw [h1, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
  show (schemesCurvesDef_34 k ι S).repr (KaehlerDifferential.D k S (c • x)) i
      = c • (schemesCurvesDef_34 k ι S).repr (KaehlerDifferential.D k S x) i
  rw [h2, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, ← Algebra.smul_def]

private noncomputable def schemesCurvesDef_688 (i : ι) : S →ₗ[k] S where
  toFun := IsSchemesCurvesEqPred302 k ι S i
  map_add' := schemes_curves_eq_lem_3094 k ι S i
  map_smul' := schemes_curves_eq_lem_1372 k ι S i

private theorem schemes_curves_eq_lem_2180 (i : ι) :
    ∀ a b : S, schemesCurvesDef_688 k ι S i (a * b)
      = a • schemesCurvesDef_688 k ι S i b + b • schemesCurvesDef_688 k ι S i a := by
  intro a b
  have h : KaehlerDifferential.D k S (a * b)
      = a • KaehlerDifferential.D k S b + b • KaehlerDifferential.D k S a :=
    (KaehlerDifferential.D k S).leibniz a b
  have h2 : (schemesCurvesDef_34 k ι S).repr (KaehlerDifferential.D k S (a * b)) i
      = a * (schemesCurvesDef_34 k ι S).repr (KaehlerDifferential.D k S b) i
        + b * (schemesCurvesDef_34 k ι S).repr (KaehlerDifferential.D k S a) i := by
    rw [h, map_add, Finsupp.add_apply, LinearEquiv.map_smul, LinearEquiv.map_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact h2

noncomputable def schemesCurvesDef_188 (i : ι) : Derivation k S S :=
  Derivation.mk' (schemesCurvesDef_688 k ι S i) (schemes_curves_eq_lem_2180 k ι S i)

theorem schemes_curves_eq_lem_1416 (i : ι) (s : S) :
    schemesCurvesDef_188 k ι S i s = (schemesCurvesDef_34 k ι S).repr (KaehlerDifferential.D k S s) i := rfl

@[simp] theorem schemes_curves_eq_lem_1696 [DecidableEq ι] (i j : ι) :
    schemesCurvesDef_188 k ι S i (artinGaloisDef_50 k ι S j) = if i = j then (1 : S) else 0 := by
  rw [schemes_curves_eq_lem_1416, ← schemes_curves_eq_lem_2342 k ι S j, Module.Basis.repr_self,
    Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

theorem schemes_curves_eq_lem_2056 (i : ι) :
    schemesCurvesDef_188 k ι S i (artinGaloisDef_50 k ι S i) = 1 := by
  rw [schemes_curves_eq_lem_1416, ← schemes_curves_eq_lem_2342 k ι S i, Module.Basis.repr_self,
    Finsupp.single_eq_same]

theorem schemes_curves_eq_zero_lem_90 (i j : ι) (h : i ≠ j) :
    schemesCurvesDef_188 k ι S i (artinGaloisDef_50 k ι S j) = 0 := by
  classical
  rw [schemes_curves_eq_lem_1696 k ι S i j, if_neg h]

omit [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S] in
private theorem sum_eq_lem_1534 (c : ι → S) (f : ι → Derivation k S S)
    (s : S) (t : Finset ι) :
    (∑ i ∈ t, c i • f i) s = ∑ i ∈ t, c i * f i s := by
  induction t using Finset.cons_induction_on
  · simp
  · rename_i a u hu ih
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    rfl

theorem submodule_eq_lem_246 [Finite ι] :
    Submodule.span S (Set.range (schemesCurvesDef_188 k ι S)) = (⊤ : Submodule S (Derivation k S S)) := by
  obtain ⟨hι⟩ := nonempty_fintype ι
  refine Submodule.eq_top_iff'.mpr fun D => ?_
  have key : D = ∑ i : ι, D (artinGaloisDef_50 k ι S i) • schemesCurvesDef_188 k ι S i := by
    ext s
    have h1 : ∑ i : ι, schemesCurvesDef_188 k ι S i s • KaehlerDifferential.D k S (artinGaloisDef_50 k ι S i)
        = KaehlerDifferential.D k S s := by
      rw [← Module.Basis.sum_repr (schemesCurvesDef_34 k ι S) (KaehlerDifferential.D k S s)]
      exact Finset.sum_congr rfl fun i _ => by rw [schemes_curves_eq_lem_2342, schemes_curves_eq_lem_1416]
    have h2 : D.liftKaehlerDifferential
        (∑ i : ι, schemesCurvesDef_188 k ι S i s • KaehlerDifferential.D k S (artinGaloisDef_50 k ι S i))
        = D.liftKaehlerDifferential (KaehlerDifferential.D k S s) := by rw [h1]
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D] at h2
    rw [sum_eq_lem_1534, ← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  rw [key]
  exact sum_mem fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem schemes_curves_prop_of_sum_lem_6 [Fintype ι] (D : Derivation k S S) :
    D = ∑ i : ι, D (artinGaloisDef_50 k ι S i) • schemesCurvesDef_188 k ι S i := by
  ext s
  have hsum : (∑ i : ι, D (artinGaloisDef_50 k ι S i) • schemesCurvesDef_188 k ι S i) s
      = ∑ i : ι, D (artinGaloisDef_50 k ι S i) * schemesCurvesDef_188 k ι S i s :=
    sum_eq_lem_1534 k ι S (fun i => D (artinGaloisDef_50 k ι S i))
      (schemesCurvesDef_188 k ι S) s Finset.univ
  rw [hsum]
  have h1 : D s = D.liftKaehlerDifferential (KaehlerDifferential.D k S s) := by
    rw [Derivation.liftKaehlerDifferential_comp_D]
  have h2 : KaehlerDifferential.D k S s
      = ∑ i : ι, (schemesCurvesDef_34 k ι S).repr (KaehlerDifferential.D k S s) i
          • schemesCurvesDef_34 k ι S i :=
    ((schemesCurvesDef_34 k ι S).sum_repr (KaehlerDifferential.D k S s)).symm
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, schemes_curves_eq_lem_2342, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul,
    ← schemes_curves_eq_lem_1416]
  exact mul_comm _ _

private theorem schemes_curves_eq_lem_3092 [Fintype ι] [DecidableEq ι] :
    ∃ b : Module.Basis ι S (Derivation k S S), ∀ i : ι, b i = schemesCurvesDef_188 k ι S i := by
  have hli : LinearIndependent S (schemesCurvesDef_188 k ι S) := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    have h0 : (∑ i ∈ s, g i • schemesCurvesDef_188 k ι S i) (artinGaloisDef_50 k ι S j) = 0 := by
      rw [hg]
      simp
    rw [sum_eq_lem_1534 k ι S g (schemesCurvesDef_188 k ι S)
      (artinGaloisDef_50 k ι S j) s] at h0
    have key : ∑ i ∈ s, g i * schemesCurvesDef_188 k ι S i (artinGaloisDef_50 k ι S j)
        = g j * schemesCurvesDef_188 k ι S j (artinGaloisDef_50 k ι S j) := by
      refine Finset.sum_eq_single j ?_ ?_
      · intro i _ hij
        rw [schemes_curves_eq_zero_lem_90 k ι S i j hij, mul_zero]
      · intro hj'
        exact absurd hj hj'
    rw [key, schemes_curves_eq_lem_2056, mul_one] at h0
    exact h0
  have mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ Submodule.span S (Set.range (schemesCurvesDef_188 k ι S)) :=
    (submodule_eq_lem_246 k ι S).ge
  exact ⟨Module.Basis.mk hli mvpoly_poly_submodule_exists_lem_6, fun i => Module.Basis.mk_apply hli mvpoly_poly_submodule_exists_lem_6 i⟩

noncomputable def schemesCurvesDef_68 [Fintype ι] [DecidableEq ι] :
    Module.Basis ι S (Derivation k S S) :=
  (schemes_curves_eq_lem_3092 k ι S).choose

@[simp] theorem schemes_curves_eq_lem_3584 [Fintype ι] [DecidableEq ι] (i : ι) :
    schemesCurvesDef_68 k ι S i = schemesCurvesDef_188 k ι S i :=
  (schemes_curves_eq_lem_3092 k ι S).choose_spec i

theorem schemes_curves_eq_lem_2326 [Fintype ι] [DecidableEq ι] (D : Derivation k S S) (i : ι) :
    (schemesCurvesDef_68 k ι S).repr D i = D (artinGaloisDef_50 k ι S i) := by
  have hD : D = ∑ j : ι, D (artinGaloisDef_50 k ι S j) • schemesCurvesDef_68 k ι S j := by
    simp only [schemes_curves_eq_lem_3584]
    exact schemes_curves_prop_of_sum_lem_6 k ι S D
  conv_lhs => rw [hD]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Main

end SchemesCurvesNs228
end SchemesCurvesNs936
