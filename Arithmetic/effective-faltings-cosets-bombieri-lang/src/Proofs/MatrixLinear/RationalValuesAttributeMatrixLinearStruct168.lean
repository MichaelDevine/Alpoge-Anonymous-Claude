module

public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section

namespace Arithmetic2.Deduction.RationalValues

open Polynomial
open scoped Differential

namespace MatrixLinearAttributeNs

abbrev MatrixLinearStruct168 : Type := FractionRing ℚ[X]

def schemesCurvesDef_36 : ℚ[X] →+* TrivSqZeroExt MatrixLinearStruct168 MatrixLinearStruct168 where
  toFun p := TrivSqZeroExt.inl (algebraMap ℚ[X] MatrixLinearStruct168 p) +
    TrivSqZeroExt.inr (algebraMap ℚ[X] MatrixLinearStruct168 (derivative p))
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' p q := TrivSqZeroExt.ext
    (by simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, map_mul])
    (by simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      add_zero, zero_add, derivative_mul, map_add, map_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' p q := TrivSqZeroExt.ext
    (by simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, map_add,
      add_zero])
    (by simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      map_add, zero_add])

theorem deriv_eq_lem_354 (p : ℚ[X]) : (schemesCurvesDef_36 p).fst = algebraMap ℚ[X] MatrixLinearStruct168 p := by
  change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : TrivSqZeroExt MatrixLinearStruct168 MatrixLinearStruct168).fst = _
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

theorem deriv_eq_lem_708 (p : ℚ[X]) : (schemesCurvesDef_36 p).snd = algebraMap ℚ[X] MatrixLinearStruct168 (derivative p) := by
  change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : TrivSqZeroExt MatrixLinearStruct168 MatrixLinearStruct168).snd = _
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

theorem matrix_linear_eq_lem_13252 (y : nonZeroDivisors ℚ[X]) : IsUnit (schemesCurvesDef_36 y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, deriv_eq_lem_354]
  exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2).isUnit

def matrixLinearDef_128 : MatrixLinearStruct168 →+* TrivSqZeroExt MatrixLinearStruct168 MatrixLinearStruct168 := IsLocalization.lift matrix_linear_eq_lem_13252

theorem matrix_linear_eq_lem_2932 (p : ℚ[X]) : matrixLinearDef_128 (algebraMap ℚ[X] MatrixLinearStruct168 p) = schemesCurvesDef_36 p :=
  IsLocalization.lift_eq _ p

theorem matrix_linear_eq_lem_4644 (z : MatrixLinearStruct168) : (matrixLinearDef_128 z).fst = z := by
  let fst : TrivSqZeroExt MatrixLinearStruct168 MatrixLinearStruct168 →+* MatrixLinearStruct168 :=
    { toFun := fun w => w.fst
      map_one' := rfl
      map_mul' := fun v w => TrivSqZeroExt.fst_mul v w
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h : fst.comp matrixLinearDef_128 = RingHom.id _ :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X]) (RingHom.ext fun p => by
      change (matrixLinearDef_128 (algebraMap ℚ[X] MatrixLinearStruct168 p)).fst = algebraMap ℚ[X] MatrixLinearStruct168 p
      rw [matrix_linear_eq_lem_2932, deriv_eq_lem_354])
  exact RingHom.congr_fun h z

@[instance_reducible]
def matrixLinearDef_596 : Differential MatrixLinearStruct168 :=
  letI : Algebra ℤ MatrixLinearStruct168 := Ring.toIntAlgebra MatrixLinearStruct168
  { deriv :=
    { toFun := fun z => (matrixLinearDef_128 z).snd
      map_add' := fun a b => by simp
      map_smul' := fun n z => by
        simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, matrix_linear_eq_lem_4644]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        change (matrixLinearDef_128 (a * b)).snd = a * (matrixLinearDef_128 b).snd + b * (matrixLinearDef_128 a).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, matrix_linear_eq_lem_4644, matrix_linear_eq_lem_4644, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        ring } }

theorem deriv_eq_lem_14 (p : ℚ[X]) :
    matrixLinearDef_596.deriv (algebraMap ℚ[X] MatrixLinearStruct168 p) = algebraMap ℚ[X] MatrixLinearStruct168 (derivative p) := by
  change (matrixLinearDef_128 (algebraMap ℚ[X] MatrixLinearStruct168 p)).snd = _
  rw [matrix_linear_eq_lem_2932, deriv_eq_lem_708]

def derivDef_102 : MatrixLinearStruct168 := algebraMap ℚ[X] MatrixLinearStruct168 X

theorem deriv_eq_zero_lem_136 : matrixLinearDef_596.deriv derivDef_102 = 1 := by
  rw [derivDef_102, deriv_eq_lem_14, derivative_X, map_one]

theorem deriv_eq_zero_lem_72 (q : ℚ) : matrixLinearDef_596.deriv (algebraMap ℚ MatrixLinearStruct168 q) = 0 := by
  rw [RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ MatrixLinearStruct168) ((algebraMap ℚ[X] MatrixLinearStruct168).comp C)) q,
    RingHom.comp_apply, deriv_eq_lem_14, derivative_C, map_zero]

def schemesCurvesDef_632 {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℤ K K)
    (hD : ∀ q : ℚ, D (algebraMap ℚ K q) = 0) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun q z => by simp [Algebra.smul_def, D.leibniz, hD] }
    fun a b => D.leibniz a b

theorem matrix_linear_eq_lem_3096 {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℤ K K)
    (hD : ∀ q : ℚ, D (algebraMap ℚ K q) = 0) (z : K) : schemesCurvesDef_632 D hD z = D z := rfl

theorem poly_deriv_supp_eq_lem_6 (g : BinaryPolynomial) (n : ℕ) : (mvpoly_poly_tot_deg_le_lem g).coeff n = derivative (g.coeff n) := by
  classical
  simp only [mvpoly_poly_tot_deg_le_lem, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.mp h]

theorem artin_galois_eq_lem_5928 (g h : BinaryPolynomial) : mvpoly_poly_tot_deg_le_lem (g + h) = mvpoly_poly_tot_deg_le_lem g + mvpoly_poly_tot_deg_le_lem h := by
  ext1 n; simp [poly_deriv_supp_eq_lem_6]

theorem artin_galois_eq_lem_2598 (g h : BinaryPolynomial) : mvpoly_poly_tot_deg_le_lem (g - h) = mvpoly_poly_tot_deg_le_lem g - mvpoly_poly_tot_deg_le_lem h := by
  ext1 n; simp [poly_deriv_supp_eq_lem_6]

theorem deriv_coeff_lt_lem_2 (n : ℕ) (p : ℚ[X]) : mvpoly_poly_tot_deg_le_lem (monomial n p) = monomial n (derivative p) := by
  ext1 m; simp only [poly_deriv_supp_eq_lem_6, coeff_monomial]; split_ifs <;> simp

theorem deriv_coeff_eq_zero_lem_8 (a : ℚ) : mvpoly_poly_tot_deg_le_lem (C (C a)) = 0 := by
  ext1 n; simp only [poly_deriv_supp_eq_lem_6, coeff_C]; split_ifs <;> simp

theorem deriv_eq_lem_588 {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℚ K K)
    (x y : K) (g : BinaryPolynomial) :
    D (aevalAeval x y g) = aevalAeval x y (mvpoly_poly_tot_deg_le_lem g) * D x + aevalAeval x y (derivative g) * D y := by
  have mono : ∀ (m : ℕ) (q : ℚ[X]), aevalAeval x y (monomial m q) = aeval x q * y ^ m := by
    intro m q; simp
  induction g using Polynomial.induction_on' with
  | add g h hg hh => simp only [map_add, artin_galois_eq_lem_5928, hg, hh]; ring
  | monomial n p =>
    rw [deriv_coeff_lt_lem_2, derivative_monomial, mono, mono, mono, D.leibniz, D.leibniz_pow, D.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

def matrixLinearDef_1428 (g : BinaryPolynomial) : MatrixLinearStruct168[X][X] := g.map (mapRingHom (algebraMap ℚ MatrixLinearStruct168))

theorem matrix_linear_eq_lem_12514 {K : Type*} [CommRing K] [Algebra ℚ K] (φ : MatrixLinearStruct168[X][X] →+* K) (g : BinaryPolynomial) :
    φ (matrixLinearDef_1428 g) = aevalAeval (φ (C X)) (φ X) g := by
  set F := φ.comp (mapRingHom (mapRingHom (algebraMap ℚ MatrixLinearStruct168)))
  set G := (aevalAeval (R := ℚ) (φ (C X)) (φ X)).toRingHom
  have h₀ : (F.comp C).comp C = (G.comp C).comp C := RingHom.ext_rat _ _
  have h₁ : F.comp C = G.comp C :=
    Polynomial.ringHom_ext (fun c => RingHom.congr_fun h₀ c) (by simp [F, G])
  have h₂ : F = G := Polynomial.ringHom_ext (fun p => RingHom.congr_fun h₁ p) (by simp [F, G])
  exact RingHom.congr_fun h₂ g

theorem submodule_eq_of_lin_indep_sum_lem (f : BinaryPolynomial) :
    Ideal.span {matrixLinearDef_1428 (mvpoly_poly_tot_deg_le_lem f), matrixLinearDef_1428 (derivative f), matrixLinearDef_1428 f - C (C derivDef_102)} = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
  let : Field (MatrixLinearStruct168[X][X] ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType MatrixLinearStruct168 (MatrixLinearStruct168[X][X] ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ MatrixLinearStruct168 m)
      (Ideal.Quotient.mkₐ_surjective MatrixLinearStruct168 m)
  have : FiniteDimensional MatrixLinearStruct168 (MatrixLinearStruct168[X][X] ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing MatrixLinearStruct168 _
  let : Differential MatrixLinearStruct168 := matrixLinearDef_596
  let := Differential.differentialFiniteDimensional MatrixLinearStruct168 (MatrixLinearStruct168[X][X] ⧸ m)
  have := Differential.differentialAlgebraFiniteDimensional (F := MatrixLinearStruct168) (K := MatrixLinearStruct168[X][X] ⧸ m)
  have hL : ∀ l : MatrixLinearStruct168, (algebraMap MatrixLinearStruct168 (MatrixLinearStruct168[X][X] ⧸ m) l)′ = algebraMap MatrixLinearStruct168 _ l′ :=
    fun l => DifferentialAlgebra.deriv_algebraMap l
  have hQ : ∀ q : ℚ, (algebraMap ℚ (MatrixLinearStruct168[X][X] ⧸ m) q)′ = 0 := by
    intro q
    rw [show algebraMap ℚ (MatrixLinearStruct168[X][X] ⧸ m) q = algebraMap MatrixLinearStruct168 _ (algebraMap ℚ MatrixLinearStruct168 q) from
      RingHom.congr_fun (RingHom.ext_rat _ ((algebraMap MatrixLinearStruct168 _).comp (algebraMap ℚ MatrixLinearStruct168))) q,
      hL, deriv_eq_zero_lem_72, map_zero]
  have mem : ∀ g ∈ ({matrixLinearDef_1428 (mvpoly_poly_tot_deg_le_lem f), matrixLinearDef_1428 (derivative f), matrixLinearDef_1428 f - C (C derivDef_102)} : Set _),
      Ideal.Quotient.mk m g = 0 :=
    fun g hg => Ideal.Quotient.eq_zero_iff_mem.mpr (hIm (Ideal.subset_span hg))
  have h1 := mem _ (Set.mem_insert _ _)
  have h2 := mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h3 := mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  rw [map_sub, sub_eq_zero] at h3
  have key := deriv_eq_lem_588 (schemesCurvesDef_632 _ hQ) (Ideal.Quotient.mk m (C X))
    (Ideal.Quotient.mk m X) f
  rw [← matrix_linear_eq_lem_12514, ← matrix_linear_eq_lem_12514, ← matrix_linear_eq_lem_12514, h1, h2, h3] at key
  have ht : Ideal.Quotient.mk m (C (C derivDef_102)) = algebraMap MatrixLinearStruct168 _ derivDef_102 := rfl
  rw [ht, matrix_linear_eq_lem_3096] at key
  rw [hL, deriv_eq_zero_lem_136, map_one] at key
  simp at key

def polynomialRingsDef_384 (g : BinaryPolynomial) : ℚ[X][X][X] := g.map (mapRingHom C)

section
attribute [local instance] Polynomial.algebra

theorem ideal_deriv_ne_zero_lem (f : BinaryPolynomial) : ∃ w : ℚ[X], w ≠ 0 ∧
    C (C w) ∈ Ideal.span {polynomialRingsDef_384 (mvpoly_poly_tot_deg_le_lem f), polynomialRingsDef_384 (derivative f), polynomialRingsDef_384 f - C (C X)} := by
  have : IsLocalization ((nonZeroDivisors ℚ[X]).map C) MatrixLinearStruct168[X] := Polynomial.isLocalization _ _
  have : IsLocalization (((nonZeroDivisors ℚ[X]).map C).map C) MatrixLinearStruct168[X][X] :=
    Polynomial.isLocalization _ _
  have mvpoly_poly_coeff_eq_lem_106 : ∀ g, algebraMap ℚ[X][X][X] MatrixLinearStruct168[X][X] (polynomialRingsDef_384 g) = matrixLinearDef_1428 g := by
    intro g
    rw [Polynomial.algebraMap_def, Polynomial.algebraMap_def, coe_mapRingHom, polynomialRingsDef_384, matrixLinearDef_1428,
      Polynomial.map_map, mapRingHom_comp, RingHom.ext_rat ((algebraMap ℚ[X] MatrixLinearStruct168).comp C)]
  have hX : algebraMap ℚ[X][X][X] MatrixLinearStruct168[X][X] (C (C X)) = C (C derivDef_102) := by
    simp [Polynomial.algebraMap_def, derivDef_102]
  have htop : Ideal.map (algebraMap ℚ[X][X][X] MatrixLinearStruct168[X][X])
      (Ideal.span {polynomialRingsDef_384 (mvpoly_poly_tot_deg_le_lem f), polynomialRingsDef_384 (derivative f), polynomialRingsDef_384 f - C (C X)}) = ⊤ := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, mvpoly_poly_coeff_eq_lem_106, mvpoly_poly_coeff_eq_lem_106,
      map_sub, mvpoly_poly_coeff_eq_lem_106, hX]
    exact submodule_eq_of_lin_indep_sum_lem f
  have h1 : (1 : MatrixLinearStruct168[X][X]) ∈ Ideal.map (algebraMap ℚ[X][X][X] MatrixLinearStruct168[X][X])
      (Ideal.span {polynomialRingsDef_384 (mvpoly_poly_tot_deg_le_lem f), polynomialRingsDef_384 (derivative f), polynomialRingsDef_384 f - C (C X)}) := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨⟨⟨j, hj⟩, ⟨s, hs⟩⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff
    (((nonZeroDivisors ℚ[X]).map C).map C) MatrixLinearStruct168[X][X]).mp h1
  have inj : Function.Injective (algebraMap ℚ[X][X][X] MatrixLinearStruct168[X][X]) := by
    rw [Polynomial.algebraMap_def, Polynomial.algebraMap_def, coe_mapRingHom]
    exact map_injective _ (by
      rw [coe_mapRingHom]; exact map_injective _ (IsFractionRing.injective ℚ[X] MatrixLinearStruct168))
  rw [one_mul] at h
  obtain ⟨s', hs', rfl⟩ := Submonoid.mem_map.mp hs
  obtain ⟨w, hw, rfl⟩ := Submonoid.mem_map.mp hs'
  refine ⟨w, nonZeroDivisors.ne_zero hw, ?_⟩
  have hsj : C (C w) = j := inj h
  rw [hsj]
  exact hj

end

end MatrixLinearAttributeNs

open MatrixLinearAttributeNs in
theorem matrix_linear_eq_lem_10988 : MatrixLinearAttributeNs := by
  intro f
  obtain ⟨w, hw, hmem⟩ := ideal_deriv_ne_zero_lem f
  refine (Polynomial.finite_setOfPred_isRoot hw).subset fun a ha => ?_
  by_contra witt_subspace_prop_of_mvpoly_poly_lem_138
  apply ha
  obtain ⟨p, z, hz, hsum⟩ := Ideal.mem_span_insert.mp hmem
  obtain ⟨q, z', hz', rfl⟩ := Ideal.mem_span_insert.mp hz
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz'
  let σ : ℚ[X][X][X] →+* BinaryPolynomial := mapRingHom (mapRingHom (evalRingHom a))
  have h0 : (evalRingHom a).comp C = RingHom.id ℚ := RingHom.ext_rat _ _
  have hσ : ∀ g : BinaryPolynomial, σ (polynomialRingsDef_384 g) = g := by
    intro g
    rw [polynomialRingsDef_384, RingHom.coe_mk]
    simp [Polynomial.map_map, mapRingHom_comp, h0]
  have h_step_hyp_59742 : σ (C (C X)) = C (C a) := by simp [σ]
  have h_step_hyp_43952 : σ (C (C w)) = C (C (w.eval a)) := by simp [σ]
  have e := congrArg σ hsum
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_sub, hσ, hσ, hσ, h_step_hyp_59742, h_step_hyp_43952] at e
  have coeff_ne_zero_of_val_lem : w.eval a ≠ 0 := witt_subspace_prop_of_mvpoly_poly_lem_138
  refine ⟨C (C (w.eval a)⁻¹) * σ p, C (C (w.eval a)⁻¹) * σ q, C (C (w.eval a)⁻¹) * σ r, ?_⟩
  rw [artin_galois_eq_lem_2598, deriv_coeff_eq_zero_lem_8, sub_zero, derivative_sub, derivative_C, sub_zero]
  calc _ = C (C (w.eval a)⁻¹) * (σ p * mvpoly_poly_tot_deg_le_lem f + (σ q * derivative f + σ r * (f - C (C a)))) := by
          ring
    _ = 1 := by rw [← e, ← map_mul, ← map_mul, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, map_one, map_one]

end Arithmetic2.Deduction.RationalValues
