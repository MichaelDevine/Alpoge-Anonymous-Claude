import Proofs.SchemesCurves.ParshinSchemeExistsPred4

noncomputable section

namespace Arithmetic2.Parshin.ConvexMeasureNs34

open SmoothCurve AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace SchemesCurvesAdjoinNs

section Adjoin
variable {k : Type} [Field k] (A : k[X])

abbrev submoduleDef_162 : k[X][X] := Polynomial.X ^ 2 - C A

lemma nat_deg_eq_lem_118 : (submoduleDef_162 A).Monic := monic_X_pow_sub_C A (by norm_num)

lemma nat_deg_exists_lem_12 : (submoduleDef_162 A).natDegree = 2 := natDegree_X_pow_sub_C

lemma schemes_curves_eq_lem_554 (z : AdjoinRoot (submoduleDef_162 A)) :
    ∃ P Q : k[X], z = AdjoinRoot.of _ P + AdjoinRoot.of _ Q * AdjoinRoot.root _ := by
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective z
  have hd : (h %ₘ submoduleDef_162 A).degree ≤ 1 := by
    have := degree_modByMonic_lt h (nat_deg_eq_lem_118 A)
    rw [degree_eq_natDegree (nat_deg_eq_lem_118 A).ne_zero, nat_deg_exists_lem_12] at this
    exact Order.le_of_lt_succ this
  refine ⟨(h %ₘ submoduleDef_162 A).coeff 0, (h %ₘ submoduleDef_162 A).coeff 1, ?_⟩
  have e1 : AdjoinRoot.mk (submoduleDef_162 A) h = AdjoinRoot.mk (submoduleDef_162 A) (h %ₘ submoduleDef_162 A) := by
    conv_lhs => rw [← modByMonic_add_div h (submoduleDef_162 A)]
    simp [AdjoinRoot.mk_self]
  rw [e1]
  conv_lhs => rw [eq_X_add_C_of_degree_le_one hd]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  ring

lemma schemes_curves_eq_zero_lem_2 {P Q : k[X]}
    (h : AdjoinRoot.of (submoduleDef_162 A) P + AdjoinRoot.of _ Q * AdjoinRoot.root _ = 0) : P = 0 ∧ Q = 0 := by
  have e : AdjoinRoot.mk (submoduleDef_162 A) (C P + C Q * Polynomial.X) = 0 := by
    simpa only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h
  rw [AdjoinRoot.mk_eq_zero] at e
  have h0 : C P + C Q * Polynomial.X = 0 := by
    refine eq_zero_of_dvd_of_degree_lt e ?_
    rw [degree_eq_natDegree (nat_deg_eq_lem_118 A).ne_zero, nat_deg_exists_lem_12]
    rw [add_comm]; exact degree_linear_lt
  constructor
  · simpa using congrArg (coeff · 0) h0
  · simpa using congrArg (coeff · 1) h0

lemma schemes_curves_eq_lem_1406 : AdjoinRoot.root (submoduleDef_162 A) ^ 2 = AdjoinRoot.of _ A := by
  have := AdjoinRoot.mk_self (f := submoduleDef_162 A)
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
  exact this

lemma schemes_curves_eq_lem_3274 (hA : A ≠ 0) (h2 : (2 : k) ≠ 0) : IsReduced (AdjoinRoot (submoduleDef_162 A)) := by
  rw [isReduced_iff_pow_one_lt 2 (by norm_num)]
  intro z hz
  obtain ⟨P, Q, rfl⟩ := schemes_curves_eq_lem_554 A z
  have e : (AdjoinRoot.of (submoduleDef_162 A) P + AdjoinRoot.of _ Q * AdjoinRoot.root _) ^ 2 =
      AdjoinRoot.of (submoduleDef_162 A) (P ^ 2 + Q ^ 2 * A) +
        AdjoinRoot.of _ (2 * P * Q) * AdjoinRoot.root _ := by
    have := schemes_curves_eq_lem_1406 A
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination (AdjoinRoot.of (submoduleDef_162 A) Q) ^ 2 * this
  rw [e] at hz
  obtain ⟨h1, h2'⟩ := schemes_curves_eq_zero_lem_2 A hz
  have h_le_hyp_2840 : (2 : k[X]) ≠ 0 := by
    intro h; apply h2; simpa using congrArg (coeff · 0) h
  have hPQ : P = 0 ∨ Q = 0 := by
    rcases mul_eq_zero.mp h2' with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h h_le_hyp_2840
      · exact Or.inl h
    · exact Or.inr h
  rcases hPQ with rfl | rfl
  · have : Q ^ 2 * A = 0 := by simpa using h1
    rcases mul_eq_zero.mp this with h | h
    · simp [pow_eq_zero_iff two_ne_zero |>.mp h]
    · exact absurd h hA
  · have : P ^ 2 = 0 := by simpa using h1
    simp [pow_eq_zero_iff two_ne_zero |>.mp this]

end Adjoin

end SchemesCurvesAdjoinNs

namespace SchemesCurvesAdjoinNs

section Basic
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}

lemma schemes_curves_mem_lem_42 (p : O[X]) : aeval x (p.map O.subtype) = aeval x p :=
  aeval_map_algebraMap F x p

lemma schemes_curves_eq_zero_lem_12 (p : O[X]) : aeval x p ∈ F⟮x⟯ := by
  rw [← schemes_curves_mem_lem_42]
  exact algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)

lemma schemes_curves_eq_zero_lem_68 (hx : Transcendental F x) {p : O[X]} (h : aeval x p = 0) : p = 0 := by
  have h0 : p.map O.subtype = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    exact hx ⟨_, coeff_ne_zero_of_val_lem, by rw [schemes_curves_mem_lem_42]; exact h⟩
  exact Polynomial.map_injective _ Subtype.val_injective (by simpa using h0)

lemma matrix_linear_eq_of_mvpoly_poly_lem_8 (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) {p q : O[X]}
    (h : aeval x p + aeval x q * y = 0) : p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq
    have hq' : aeval x q ≠ 0 := fun h0 => hq (schemes_curves_eq_zero_lem_68 hx h0)
    apply hy
    have : y = -(aeval x p) / aeval x q := by
      field_simp
      linear_combination h
    rw [this]
    exact div_mem (neg_mem (schemes_curves_eq_zero_lem_12 p)) (schemes_curves_eq_zero_lem_12 q)
  subst hq
  simp only [map_zero, zero_mul, add_zero] at h
  exact ⟨schemes_curves_eq_zero_lem_68 hx h, rfl⟩

end Basic

end SchemesCurvesAdjoinNs

namespace SchemesCurvesAdjoinNs

section ComplexAnalyticNs64
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}

def schemesCurvesDef_798 (hrep : ∀ z : K, z ∈ convex_measure_eq_lem_122 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y) :
    convex_measure_eq_lem_122 O x := ⟨x, (hrep x).2 ⟨Polynomial.X, 0, by simp⟩⟩

def schemesCurvesDef_10 (hrep : ∀ z : K, z ∈ convex_measure_eq_lem_122 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y) :
    convex_measure_eq_lem_122 O x := ⟨y, (hrep y).2 ⟨0, 1, by simp⟩⟩

variable (hrep : ∀ z : K, z ∈ convex_measure_eq_lem_122 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)

lemma mvpoly_poly_exists_lem_72 (p : O[X]) : ((aeval (schemesCurvesDef_798 hrep) p : convex_measure_eq_lem_122 O x) : K) = aeval x p :=
  aeval_subalgebra_coe p _ _

lemma rep (b : convex_measure_eq_lem_122 O x) :
    ∃ p q : O[X], b = aeval (schemesCurvesDef_798 hrep) p + aeval (schemesCurvesDef_798 hrep) q * schemesCurvesDef_10 hrep := by
  obtain ⟨p, q, h⟩ := (hrep b).1 b.2
  exact ⟨p, q, Subtype.ext (by simp [mvpoly_poly_exists_lem_72, h, schemesCurvesDef_10])⟩

lemma schemes_curves_eq_zero_lem_74 (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) {p q : O[X]}
    (h : aeval (schemesCurvesDef_798 hrep) p + aeval (schemesCurvesDef_798 hrep) q * schemesCurvesDef_10 hrep = 0) : p = 0 ∧ q = 0 := by
  refine matrix_linear_eq_of_mvpoly_poly_lem_8 hx hy ?_
  have := congrArg Subtype.val h
  simpa [mvpoly_poly_exists_lem_72, schemesCurvesDef_10] using this

lemma schemes_curves_eq_lem_2782 {a : O[X]} (h : y ^ 2 = aeval x (a.map O.subtype)) : schemesCurvesDef_10 hrep ^ 2 = aeval (schemesCurvesDef_798 hrep) a := by
  apply Subtype.ext
  simp [mvpoly_poly_exists_lem_72, schemesCurvesDef_10, h, schemes_curves_mem_lem_42]

def val : Fin 2 → convex_measure_eq_lem_122 O x := ![schemesCurvesDef_10 hrep, schemesCurvesDef_798 hrep]

def rel (a : O[X]) : MvPolynomial (Fin 2) O := MvPolynomial.X 0 ^ 2 - aeval (MvPolynomial.X 1) a

lemma mvpoly_poly_eq_lem_2140 (p : O[X]) :
    MvPolynomial.aeval (val hrep) (aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) O) p) =
      aeval (schemesCurvesDef_798 hrep) p := by
  rw [← Polynomial.aeval_algHom_apply]; simp [val]

lemma surj_eq_lem : Function.Surjective (MvPolynomial.aeval (R := O) (val hrep)) := by
  intro b
  obtain ⟨p, q, rfl⟩ := rep hrep b
  refine ⟨aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0, ?_⟩
  simp only [map_add, map_mul, mvpoly_poly_eq_lem_2140]
  simp [val]

lemma reduce (a : O[X]) (f : MvPolynomial (Fin 2) O) : ∃ p q : O[X],
    f - (aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0) ∈
      Ideal.span {rel a} := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨p, q, h⟩ := hf
    obtain ⟨p', q', h'⟩ := hg
    refine ⟨p + p', q + q', ?_⟩
    convert add_mem h h' using 1
    simp only [map_add]; ring
  | mul_X f n hf =>
    obtain ⟨p, q, h⟩ := hf
    fin_cases n
    · refine ⟨q * a, p, ?_⟩
      have hr : rel a ∈ Ideal.span {rel a} := Ideal.subset_span rfl
      convert add_mem (Ideal.mul_mem_right (MvPolynomial.X 0) _ h)
        (Ideal.mul_mem_left _ (aeval (MvPolynomial.X 1) q) hr) using 1
      simp only [rel, map_mul]; simp; ring
    · refine ⟨p * Polynomial.X, q * Polynomial.X, ?_⟩
      convert Ideal.mul_mem_right (MvPolynomial.X 1) _ h using 1
      simp only [map_mul]; simp; ring

end ComplexAnalyticNs64

end SchemesCurvesAdjoinNs

namespace SchemesCurvesAdjoinNs

section CoreArithmeticNs1386
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ convex_measure_eq_lem_122 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)

lemma mvpoly_poly_le_lem (hx : Transcendental F x) (hy : y ∉ F⟮x⟯)
    (h2 : y ^ 2 = aeval x (a.map O.subtype)) :
    RingHom.ker (MvPolynomial.aeval (R := O) (val hrep)) = Ideal.span {rel a} := by
  have hrel : MvPolynomial.aeval (val hrep) (rel a) = 0 := by
    simp only [rel, map_sub, map_pow, mvpoly_poly_eq_lem_2140]
    simp [val, schemes_curves_eq_lem_2782 hrep h2]
  apply le_antisymm
  · intro f hf
    obtain ⟨p, q, h⟩ := reduce a f
    have hk : Ideal.span {rel a} ≤ RingHom.ker (MvPolynomial.aeval (R := O) (val hrep)) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hrel
    have h0 := hk h
    rw [RingHom.mem_ker] at hf h0
    rw [map_sub, hf, zero_sub, neg_eq_zero] at h0
    simp only [map_add, map_mul, mvpoly_poly_eq_lem_2140] at h0
    obtain ⟨rfl, rfl⟩ := schemes_curves_eq_zero_lem_74 hrep hx hy (by simpa [val] using h0)
    simpa using h
  · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hrel

def val_exists_of_deriv_coeff_lem (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype)) :
    Algebra.Presentation O (convex_measure_eq_lem_122 O x) (Fin 2) (Fin 1) where
  toGenerators := Algebra.Generators.ofSurjective (val hrep) (surj_eq_lem hrep)
  relation := fun _ => rel a
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val, Set.range_const]
    exact (mvpoly_poly_le_lem hrep hx hy h2).symm

lemma matrix_linear_eq_lem_128 (p : MvPolynomial (Fin 2) O) :
    Arithmetic2.SmoothCurve.jacobianWith (fun _ : Fin 1 => rel a) p =
      -(MvPolynomial.pderiv 0 p * aeval (MvPolynomial.X 1) (derivative a)) -
        MvPolynomial.pderiv 1 p * (2 * MvPolynomial.X 0) := by
  unfold Arithmetic2.SmoothCurve.jacobianWith
  rw [Matrix.det_fin_two]
  simp [rel, Derivation.map_aeval, MvPolynomial.pderiv_X]

end CoreArithmeticNs1386

end SchemesCurvesAdjoinNs

namespace SchemesCurvesAdjoinNs

section PolynomialRingsNs448
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ convex_measure_eq_lem_122 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable {δ : Derivation O (convex_measure_eq_lem_122 O x) (convex_measure_eq_lem_122 O x)}
variable (hδ : ∀ p, δ (MvPolynomial.aeval (val hrep) p) =
  MvPolynomial.aeval (val hrep) (Arithmetic2.SmoothCurve.jacobianWith (fun _ : Fin 1 => rel a) p))
include hδ

lemma deriv_eq_lem_398 : δ (schemesCurvesDef_10 hrep) = -aeval (schemesCurvesDef_798 hrep) (derivative a) := by
  have := hδ (MvPolynomial.X 0)
  rw [matrix_linear_eq_lem_128, map_sub, map_neg, map_mul, mvpoly_poly_eq_lem_2140] at this
  simpa [val, MvPolynomial.pderiv_X] using this

lemma schemes_curves_eq_lem_1624 : δ (schemesCurvesDef_798 hrep) = -(2 * schemesCurvesDef_10 hrep) := by
  have := hδ (MvPolynomial.X 1)
  rw [matrix_linear_eq_lem_128] at this
  simpa [val, mvpoly_poly_eq_lem_2140, MvPolynomial.pderiv_X] using this

lemma ideal_deriv_mem_lem_4 (b : convex_measure_eq_lem_122 O x) : δ b ∈ Ideal.span {schemesCurvesDef_10 hrep, aeval (schemesCurvesDef_798 hrep) (derivative a)} := by
  obtain ⟨q, rfl⟩ := surj_eq_lem hrep b
  rw [hδ, matrix_linear_eq_lem_128, Ideal.mem_span_pair]
  refine ⟨-(2 * MvPolynomial.aeval (val hrep) (MvPolynomial.pderiv 1 q)),
    -MvPolynomial.aeval (val hrep) (MvPolynomial.pderiv 0 q), ?_⟩
  simp only [map_sub, map_neg, map_mul, mvpoly_poly_eq_lem_2140, map_ofNat]
  simp only [val, Matrix.cons_val_zero, MvPolynomial.aeval_X]
  ring

lemma witt_subspace_le_lem_2 (h2 : IsUnit (2 : O)) :
    Ideal.span (Set.range δ) = Ideal.span {schemesCurvesDef_10 hrep, aeval (schemesCurvesDef_798 hrep) (derivative a)} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    exact ideal_deriv_mem_lem_4 hrep hδ b
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    obtain ⟨u, hu⟩ := h2
    constructor
    · have e : schemesCurvesDef_10 hrep = -(algebraMap O (convex_measure_eq_lem_122 O x) (u⁻¹ : Oˣ)) * δ (schemesCurvesDef_798 hrep) := by
        rw [schemes_curves_eq_lem_1624 hrep hδ]
        have : algebraMap O (convex_measure_eq_lem_122 O x) (u⁻¹ : Oˣ) * 2 = 1 := by
          rw [← map_ofNat (algebraMap O (convex_measure_eq_lem_122 O x)) 2, ← map_mul, ← hu, Units.inv_mul,
            map_one]
        linear_combination (-(schemesCurvesDef_10 hrep)) * this
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
    · have e : aeval (schemesCurvesDef_798 hrep) (derivative a) = -δ (schemesCurvesDef_10 hrep) := by rw [deriv_eq_lem_398 hrep hδ, neg_neg]
      rw [e]
      exact neg_mem (Ideal.subset_span ⟨_, rfl⟩)

end PolynomialRingsNs448

end SchemesCurvesAdjoinNs

namespace SchemesCurvesAdjoinNs

section ArtinGaloisNs2148
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
variable (hrep : ∀ z : K, z ∈ convex_measure_eq_lem_122 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
include hrep

lemma fin : Module.Finite (Algebra.adjoin O {x}) (integralClosure (Algebra.adjoin O {x}) K) := by
  let polynomial_rings_eq_lem_1622 : integralClosure (Algebra.adjoin O {x}) K := ⟨y, (schemesCurvesDef_10 hrep).2⟩
  classical
  refine ⟨⟨{1, polynomial_rings_eq_lem_1622}, ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro z
  obtain ⟨p, q, hz⟩ := (hrep z).1 z.2
  rw [Finset.coe_insert, Finset.coe_singleton, Submodule.mem_span_pair]
  refine ⟨⟨aeval x p, aeval_mem_adjoin_singleton O x⟩,
    ⟨aeval x q, aeval_mem_adjoin_singleton O x⟩, ?_⟩
  apply Subtype.ext
  simp [Algebra.smul_def, hz, polynomial_rings_eq_lem_1622]

lemma mvpoly_poly_exists_lem_126 (hd : adjoin F {x, y} = ⊤) : IsFractionRing (convex_measure_eq_lem_122 O x) K := by
  have key : ∀ z : K, z ∈ Subfield.closure (convex_measure_eq_lem_122 O x : Set K) := by
    have hF : ∀ f : F, algebraMap F K f ∈ Subfield.closure (convex_measure_eq_lem_122 O x : Set K) := by
      intro f
      rcases O.mem_or_inv_mem f with h | h
      · apply Subfield.subset_closure
        exact (convex_measure_eq_lem_122 O x).algebraMap_mem (⟨f, h⟩ : O)
      · have : algebraMap F K f = (algebraMap F K f⁻¹)⁻¹ := by simp
        rw [this]
        apply inv_mem
        apply Subfield.subset_closure
        exact (convex_measure_eq_lem_122 O x).algebraMap_mem (⟨f⁻¹, h⟩ : O)
    let S := (Subfield.closure (convex_measure_eq_lem_122 O x : Set K)).toIntermediateField hF
    have hle : adjoin F {x, y} ≤ S := by
      rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Subfield.subset_closure (schemesCurvesDef_798 hrep).2, Subfield.subset_closure (schemesCurvesDef_10 hrep).2⟩
    intro z
    have : z ∈ S := hle (hd ▸ IntermediateField.mem_top)
    exact this
  apply IsFractionRing.of_field
  intro z
  obtain ⟨b, hb, c, hc, e⟩ := Subfield.mem_closure_iff.1 (key z)
  have hB : ∀ w ∈ Subring.closure (convex_measure_eq_lem_122 O x : Set K), w ∈ convex_measure_eq_lem_122 O x := by
    intro w hw
    exact (Subring.closure_le (t := (convex_measure_eq_lem_122 O x).toSubring)).2 (fun _ h => h) hw
  exact ⟨⟨b, hB b hb⟩, ⟨c, hB c hc⟩, e.symm⟩

end ArtinGaloisNs2148

end SchemesCurvesAdjoinNs

namespace SchemesCurvesAdjoinNs

section Lift
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ convex_measure_eq_lem_122 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

def mvpolyPolyDef_818 {T : Type} [CommRing T] [Algebra O T] (φ : MvPolynomial (Fin 2) O →ₐ[O] T)
    (hφ : φ (rel a) = 0) : convex_measure_eq_lem_122 O x →ₐ[O] T :=
  (Ideal.Quotient.liftₐ (RingHom.ker (MvPolynomial.aeval (R := O) (val hrep))) φ (by
    intro q hq
    rw [mvpoly_poly_le_lem hrep hx hy h2] at hq
    have : Ideal.span {rel a} ≤ RingHom.ker φ := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hφ
    exact this hq)).comp (Ideal.quotientKerAlgEquivOfSurjective (surj_eq_lem hrep)).symm.toAlgHom

lemma mvpoly_poly_eq_lem_388 {T : Type} [CommRing T] [Algebra O T] (φ : MvPolynomial (Fin 2) O →ₐ[O] T)
    (hφ : φ (rel a) = 0) (q : MvPolynomial (Fin 2) O) :
    mvpolyPolyDef_818 hrep hx hy h2 φ hφ (MvPolynomial.aeval (val hrep) q) = φ q := by
  have e : MvPolynomial.aeval (val hrep) q =
      Ideal.quotientKerAlgEquivOfSurjective (surj_eq_lem hrep) (Ideal.Quotient.mk _ q) := rfl
  simp only [mvpolyPolyDef_818, AlgHom.comp_apply, e]
  erw [AlgEquiv.symm_apply_apply]
  rfl

omit hx hy h2 in
lemma schemes_curves_eq_lem_2504 {T : Type} [CommRing T] [Algebra O T] (f g : convex_measure_eq_lem_122 O x →ₐ[O] T)
    (h0 : f (schemesCurvesDef_10 hrep) = g (schemesCurvesDef_10 hrep)) (h1 : f (schemesCurvesDef_798 hrep) = g (schemesCurvesDef_798 hrep)) : f = g := by
  have e : f.comp (MvPolynomial.aeval (val hrep)) = g.comp (MvPolynomial.aeval (val hrep)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [val, h0, h1]
  ext b
  obtain ⟨q, rfl⟩ := surj_eq_lem hrep b
  exact AlgHom.congr_fun e q

omit hx hy h2 in
lemma mvpoly_poly_eq_lem_1400 : schemesCurvesDef_10 hrep = MvPolynomial.aeval (R := O) (val hrep) (MvPolynomial.X 0) := by simp [val]

omit hx hy h2 in
lemma mvpoly_poly_iff_lem_32 : schemesCurvesDef_798 hrep = MvPolynomial.aeval (R := O) (val hrep) (MvPolynomial.X 1) := by simp [val]

end Lift

end SchemesCurvesAdjoinNs

namespace SchemesCurvesAdjoinNs

section Final
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ convex_measure_eq_lem_122 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

include hx hy h2 in
lemma deriv_eq_lem_12 (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, derivative a})) :
    Algebra.FormallyUnramified O
      (convex_measure_eq_lem_122 O x ⧸ Ideal.span {schemesCurvesDef_10 hrep, aeval (schemesCurvesDef_798 hrep) (derivative a)}) := by
  set J := Ideal.span {schemesCurvesDef_10 hrep, aeval (schemesCurvesDef_798 hrep) (derivative a)} with matrix_eq_zero_lem_168
  let φ : O[X] →ₐ[O] convex_measure_eq_lem_122 O x ⧸ J := (Ideal.Quotient.mkₐ O J).comp (aeval (schemesCurvesDef_798 hrep))
  have h_step_hyp_6362 : schemesCurvesDef_10 hrep ∈ J := Ideal.subset_span (by simp)
  have h_le_hyp_3272 : aeval (schemesCurvesDef_798 hrep) (derivative a) ∈ J := Ideal.subset_span (by simp)
  have hs : Function.Surjective φ := by
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, q, rfl⟩ := rep hrep b
    refine ⟨p, ?_⟩
    have hy0 : Ideal.Quotient.mk J (schemesCurvesDef_10 hrep) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h_step_hyp_6362
    simp [φ, hy0]
  have hk : RingHom.ker φ = Ideal.span {a, derivative a} := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have hm : aeval (schemesCurvesDef_798 hrep) p ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 hp
      obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hm
      obtain ⟨c1, c2, rfl⟩ := rep hrep c
      obtain ⟨d1, d2, rfl⟩ := rep hrep d
      have hsq := schemes_curves_eq_lem_2782 hrep h2
      obtain ⟨h0, -⟩ := schemes_curves_eq_zero_lem_74 hrep hx hy (p := p - c2 * a - d1 * derivative a)
        (q := -(c1 + d2 * derivative a)) (by
          simp only [map_sub, map_mul, map_add, map_neg]
          linear_combination (-1 : convex_measure_eq_lem_122 O x) * hcd + aeval (schemesCurvesDef_798 hrep) c2 * hsq)
      rw [Ideal.mem_span_pair]
      exact ⟨c2, d1, by linear_combination -h0⟩
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      constructor
      · show φ a = 0
        simp only [φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        rw [← schemes_curves_eq_lem_2782 hrep h2]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_of_mem J h_step_hyp_6362 2 (by norm_num))
      · show φ (derivative a) = 0
        simp only [φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        exact Ideal.Quotient.eq_zero_iff_mem.2 h_le_hyp_3272
  exact Algebra.FormallyUnramified.of_equiv
    ((Ideal.quotientEquivAlgOfEq O hk.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hs))

variable {δ : Derivation O (convex_measure_eq_lem_122 O x) (convex_measure_eq_lem_122 O x)}
variable (hδ : ∀ p, δ (MvPolynomial.aeval (val hrep) p) =
  MvPolynomial.aeval (val hrep) (Arithmetic2.SmoothCurve.jacobianWith (fun _ : Fin 1 => rel a) p))

include hδ in
lemma schemes_curves_eq_zero_lem_170 (h2u : IsUnit (2 : O)) {k : Type} [Field k] [Algebra O k] (p : convex_measure_eq_lem_122 O x →ₐ[O] k)
    (hp : ∀ b, p (δ b) = 0) : p (schemesCurvesDef_10 hrep) = 0 := by
  have := hp (schemesCurvesDef_798 hrep)
  rw [schemes_curves_eq_lem_1624 hrep hδ, map_neg, map_mul, map_ofNat, neg_eq_zero] at this
  have h_le_hyp_2840 : (2 : k) ≠ 0 := by
    have := h2u.map (algebraMap O k)
    rw [map_ofNat] at this
    exact this.ne_zero
  exact (mul_eq_zero.1 this).resolve_left h_le_hyp_2840

include hx hy h2 hδ in
lemma points_2 (h2u : IsUnit (2 : O)) (k : Type) [Field k] [Algebra O k] :
    Nonempty ({p : convex_measure_eq_lem_122 O x →ₐ[O] k // ∀ b, p (δ b) = 0} ≃
      {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0}) := by
  have hc : ∀ c : {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0},
      (MvPolynomial.aeval ![0, c.1] : MvPolynomial (Fin 2) O →ₐ[O] k) (rel a) = 0 := by
    intro c
    rw [rel, map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp [c.2.1]
  have hcx : ∀ c, mvpolyPolyDef_818 hrep hx hy h2 _ (hc c) (schemesCurvesDef_798 hrep) = c.1 := by
    intro c; rw [mvpoly_poly_iff_lem_32 hrep, mvpoly_poly_eq_lem_388]; simp
  have h_mem_hyp_4048 : ∀ c, mvpolyPolyDef_818 hrep hx hy h2 _ (hc c) (schemesCurvesDef_10 hrep) = 0 := by
    intro c; rw [mvpoly_poly_eq_lem_1400 hrep, mvpoly_poly_eq_lem_388]; simp
  refine ⟨{
    toFun := fun p => ⟨p.1 (schemesCurvesDef_798 hrep), ?_, ?_⟩
    invFun := fun c => ⟨mvpolyPolyDef_818 hrep hx hy h2 _ (hc c), ?_⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · rw [Polynomial.aeval_algHom_apply, ← schemes_curves_eq_lem_2782 hrep h2, map_pow, schemes_curves_eq_zero_lem_170 hrep hδ h2u p.1 p.2,
      zero_pow two_ne_zero]
  · rw [Polynomial.aeval_algHom_apply]
    have := p.2 (schemesCurvesDef_10 hrep)
    rwa [deriv_eq_lem_398 hrep hδ, map_neg, neg_eq_zero] at this
  · have hle : Ideal.span {schemesCurvesDef_10 hrep, aeval (schemesCurvesDef_798 hrep) (derivative a)} ≤
        RingHom.ker (mvpolyPolyDef_818 hrep hx hy h2 _ (hc c)) := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨h_mem_hyp_4048 c, ?_⟩
      show _ = _
      rw [← Polynomial.aeval_algHom_apply, hcx c]
      exact c.2.2
    exact fun b => hle (ideal_deriv_mem_lem_4 hrep hδ b)
  · intro p
    apply Subtype.ext
    apply schemes_curves_eq_lem_2504 hrep
    · rw [h_mem_hyp_4048, schemes_curves_eq_zero_lem_170 hrep hδ h2u p.1 p.2]
    · rw [hcx]
  · intro c
    apply Subtype.ext
    exact hcx c

end Final

end SchemesCurvesAdjoinNs

namespace SchemesCurvesAdjoinNs

section Red
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ convex_measure_eq_lem_122 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

include hrep hx hy h2 in
lemma zmodZmodDef (h2u : IsUnit (2 : O)) (hn : ∃ n, IsUnit (a.coeff n)) (k : Type) [Field k]
    [Algebra O k] :
    _root_.IsReduced (k ⊗[O] convex_measure_eq_lem_122 O x) := by
  set A : k[X] := a.map (algebraMap O k) with h_step_hyp_60346
  have hA : A ≠ 0 := by
    obtain ⟨n, hn⟩ := hn
    intro h
    have := congrArg (coeff · n) h
    simp only [h_step_hyp_60346, coeff_map, coeff_zero] at this
    exact (hn.map (algebraMap O k)).ne_zero this
  have h_le_hyp_2840 : (2 : k) ≠ 0 := by
    have := h2u.map (algebraMap O k)
    rw [map_ofNat] at this
    exact this.ne_zero
  have := schemes_curves_eq_lem_3274 A hA h_le_hyp_2840
  have h_step_hyp_31534 : ∀ {T : Type} [CommRing T] [Algebra O T] [Algebra k T] [IsScalarTower O k T] (t : T),
      aeval t A = aeval t a := fun t => aeval_map_algebraMap k t a
  have h_le_hyp_12114 : aeval (AdjoinRoot.of (submoduleDef_162 A) Polynomial.X) a = AdjoinRoot.of (submoduleDef_162 A) A := by
    rw [← AdjoinRoot.algebraMap_eq, Polynomial.aeval_algebraMap_apply, ← h_step_hyp_31534,
      aeval_X_left_apply]
  have hψ : (MvPolynomial.aeval ![AdjoinRoot.root (submoduleDef_162 A), AdjoinRoot.of (submoduleDef_162 A) Polynomial.X] :
      MvPolynomial (Fin 2) O →ₐ[O] AdjoinRoot (submoduleDef_162 A)) (rel a) = 0 := by
    rw [rel, map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp [h_le_hyp_12114, schemes_curves_eq_lem_1406]
  let h_eq_hyp_6642 := mvpolyPolyDef_818 hrep hx hy h2 _ hψ
  let Ψ : k ⊗[O] convex_measure_eq_lem_122 O x →ₐ[k] AdjoinRoot (submoduleDef_162 A) :=
    Algebra.TensorProduct.lift (Algebra.ofId k _) h_eq_hyp_6642 (fun _ _ => Commute.all _ _)
  have h_le_hyp_12496 : (submoduleDef_162 A).eval₂
      (aeval ((1 : k) ⊗ₜ[O] schemesCurvesDef_798 hrep) : k[X] →ₐ[k] k ⊗[O] convex_measure_eq_lem_122 O x)
      ((1 : k) ⊗ₜ[O] schemesCurvesDef_10 hrep) = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    simp only [AlgHom.coe_toRingHom]
    rw [h_step_hyp_31534,
      show ((1 : k) ⊗ₜ[O] schemesCurvesDef_798 hrep) = Algebra.TensorProduct.includeRight (schemesCurvesDef_798 hrep) from rfl,
      Polynomial.aeval_algHom_apply, ← schemes_curves_eq_lem_2782 hrep h2, map_pow]
    rfl
  let h_step_hyp_19362 : AdjoinRoot (submoduleDef_162 A) →ₐ[k] k ⊗[O] convex_measure_eq_lem_122 O x :=
    AdjoinRoot.liftAlgHom (submoduleDef_162 A) (aeval ((1 : k) ⊗ₜ[O] schemesCurvesDef_798 hrep)) ((1 : k) ⊗ₜ[O] schemesCurvesDef_10 hrep)
      h_le_hyp_12496
  have e : h_step_hyp_19362.comp Ψ = AlgHom.id k _ := by
    apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    apply schemes_curves_eq_lem_2504 hrep
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
      rw [show Ψ ((1 : k) ⊗ₜ[O] schemesCurvesDef_10 hrep) = h_eq_hyp_6642 (schemesCurvesDef_10 hrep) by simp [Ψ]]
      rw [show h_eq_hyp_6642 (schemesCurvesDef_10 hrep) = AdjoinRoot.root (submoduleDef_162 A) by
        simp only [h_eq_hyp_6642]; rw [mvpoly_poly_eq_lem_1400 hrep, mvpoly_poly_eq_lem_388]; simp]
      simp [h_step_hyp_19362]
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
      rw [show Ψ ((1 : k) ⊗ₜ[O] schemesCurvesDef_798 hrep) = h_eq_hyp_6642 (schemesCurvesDef_798 hrep) by simp [Ψ]]
      rw [show h_eq_hyp_6642 (schemesCurvesDef_798 hrep) = AdjoinRoot.of (submoduleDef_162 A) Polynomial.X by
        simp only [h_eq_hyp_6642]; rw [mvpoly_poly_iff_lem_32 hrep, mvpoly_poly_eq_lem_388]; simp]
      simp [h_step_hyp_19362]
  refine isReduced_of_injective Ψ (fun s t h => ?_)
  have := congrArg h_step_hyp_19362 h
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, e] at this

end Red

end SchemesCurvesAdjoinNs

theorem SchemesCurvesAdjoinNs : IsSchemesCurvesEqPred330 := by
  intro matrix_eq_zero_lem_168 h_le_hyp_866 F K _ _ _ O _ x y a h2u hd hsq hn hU
  have hrep := fun z => h_le_hyp_866 F K O x y a h2u hd hsq z
  obtain ⟨hx, hadj, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := matrix_eq_zero_lem_168 O (convex_measure_eq_lem_122 O x) 1 (SchemesCurvesAdjoinNs.val_exists_of_deriv_coeff_lem hrep hx hy hy2)
  have prop_fld_1140 : ∀ p, δ (MvPolynomial.aeval (SchemesCurvesAdjoinNs.val hrep) p) =
      MvPolynomial.aeval (SchemesCurvesAdjoinNs.val hrep)
        (Arithmetic2.SmoothCurve.jacobianWith (fun _ : Fin 1 => SchemesCurvesAdjoinNs.rel a) p) := hδ
  refine ⟨SchemesCurvesAdjoinNs.fin hrep, SchemesCurvesAdjoinNs.mvpoly_poly_exists_lem_126 hrep hadj,
    fun k _ _ => SchemesCurvesAdjoinNs.zmodZmodDef hrep hx hy hy2 h2u hn k, δ, ?_, ⟨1, _, hδ⟩, ?_,
    fun k _ _ => SchemesCurvesAdjoinNs.points_2 hrep hx hy hy2 prop_fld_1140 h2u k⟩
  · intro h
    obtain ⟨u, hu⟩ := h2u
    have h0 : (2 : convex_measure_eq_lem_122 O x) * SchemesCurvesAdjoinNs.schemesCurvesDef_10 hrep = 0 := by
      have := SchemesCurvesAdjoinNs.schemes_curves_eq_lem_1624 hrep prop_fld_1140
      rw [h, Derivation.zero_apply] at this
      simpa using this.symm
    have hinv : algebraMap O (convex_measure_eq_lem_122 O x) (u⁻¹ : Oˣ) * 2 = 1 := by
      rw [← map_ofNat (algebraMap O (convex_measure_eq_lem_122 O x)) 2, ← map_mul, ← hu, Units.inv_mul, map_one]
    have hz : SchemesCurvesAdjoinNs.schemesCurvesDef_10 hrep = 0 := by
      calc SchemesCurvesAdjoinNs.schemesCurvesDef_10 hrep
          = (algebraMap O (convex_measure_eq_lem_122 O x) (u⁻¹ : Oˣ) * 2) * SchemesCurvesAdjoinNs.schemesCurvesDef_10 hrep := by
            rw [hinv, one_mul]
        _ = algebraMap O (convex_measure_eq_lem_122 O x) (u⁻¹ : Oˣ) * (2 * SchemesCurvesAdjoinNs.schemesCurvesDef_10 hrep) := by ring
        _ = 0 := by rw [h0, mul_zero]
    apply hy
    have : y = 0 := congrArg Subtype.val hz
    rw [this]
    exact zero_mem _
  · unfold Arithmetic2.SmoothCurve.IsNodal
    rw [SchemesCurvesAdjoinNs.witt_subspace_le_lem_2 hrep prop_fld_1140 h2u]
    exact SchemesCurvesAdjoinNs.deriv_eq_lem_12 hrep hx hy hy2 hU

end Arithmetic2.Parshin.ConvexMeasureNs34
