import Proofs.Scheme.SchemeIntermediateFieldDerivation6

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs112

open AuxNs2369 AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace AuxNs3402

section Adjoin
variable {k : Type} [Field k] (A : k[X])

abbrev aux_sym_5088 : k[X][X] := Polynomial.X ^ 2 - C A

lemma poly_lem_101 : (aux_sym_5088 A).Monic := monic_X_pow_sub_C A (by norm_num)

lemma poly_eq_lem_43 : (aux_sym_5088 A).natDegree = 2 := natDegree_X_pow_sub_C

lemma poly_eq_lem_32 (z : AdjoinRoot (aux_sym_5088 A)) :
    ∃ P Q : k[X], z = AdjoinRoot.of _ P + AdjoinRoot.of _ Q * AdjoinRoot.root _ := by
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective z
  have hd : (h %ₘ aux_sym_5088 A).degree ≤ 1 := by
    have := degree_modByMonic_lt h (poly_lem_101 A)
    rw [degree_eq_natDegree (poly_lem_101 A).ne_zero, poly_eq_lem_43] at this
    exact Order.le_of_lt_succ this
  refine ⟨(h %ₘ aux_sym_5088 A).coeff 0, (h %ₘ aux_sym_5088 A).coeff 1, ?_⟩
  have e1 : AdjoinRoot.mk (aux_sym_5088 A) h = AdjoinRoot.mk (aux_sym_5088 A) (h %ₘ aux_sym_5088 A) := by
    conv_lhs => rw [← modByMonic_add_div h (aux_sym_5088 A)]
    simp [AdjoinRoot.mk_self]
  rw [e1]
  conv_lhs => rw [eq_X_add_C_of_degree_le_one hd]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  ring

lemma eq_zero_of_poly_lem_3 {P Q : k[X]}
    (h : AdjoinRoot.of (aux_sym_5088 A) P + AdjoinRoot.of _ Q * AdjoinRoot.root _ = 0) : P = 0 ∧ Q = 0 := by
  have e : AdjoinRoot.mk (aux_sym_5088 A) (C P + C Q * Polynomial.X) = 0 := by
    simpa only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h
  rw [AdjoinRoot.mk_eq_zero] at e
  have h0 : C P + C Q * Polynomial.X = 0 := by
    refine eq_zero_of_dvd_of_degree_lt e ?_
    rw [degree_eq_natDegree (poly_lem_101 A).ne_zero, poly_eq_lem_43]
    rw [add_comm]; exact degree_linear_lt
  constructor
  · simpa using congrArg (coeff · 0) h0
  · simpa using congrArg (coeff · 1) h0

lemma aux_eq_lem_5675 : AdjoinRoot.root (aux_sym_5088 A) ^ 2 = AdjoinRoot.of _ A := by
  have := AdjoinRoot.mk_self (f := aux_sym_5088 A)
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
  exact this

lemma aux_lem_26862 (hA : A ≠ 0) (h2 : (2 : k) ≠ 0) : IsReduced (AdjoinRoot (aux_sym_5088 A)) := by
  rw [isReduced_iff_pow_one_lt 2 (by norm_num)]
  intro z hz
  obtain ⟨P, Q, rfl⟩ := poly_eq_lem_32 A z
  have e : (AdjoinRoot.of (aux_sym_5088 A) P + AdjoinRoot.of _ Q * AdjoinRoot.root _) ^ 2 =
      AdjoinRoot.of (aux_sym_5088 A) (P ^ 2 + Q ^ 2 * A) +
        AdjoinRoot.of _ (2 * P * Q) * AdjoinRoot.root _ := by
    have := aux_eq_lem_5675 A
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination (AdjoinRoot.of (aux_sym_5088 A) Q) ^ 2 * this
  rw [e] at hz
  obtain ⟨h1, h2'⟩ := eq_zero_of_poly_lem_3 A hz
  have h_step_10441 : (2 : k[X]) ≠ 0 := by
    intro h; apply h2; simpa using congrArg (coeff · 0) h
  have hPQ : P = 0 ∨ Q = 0 := by
    rcases mul_eq_zero.mp h2' with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h h_step_10441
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

end AuxNs3402

namespace AuxNs3402

section Basic
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}

lemma aeval_eq_of_poly_lem_3 (p : O[X]) : aeval x (p.map O.subtype) = aeval x p :=
  aeval_map_algebraMap F x p

lemma aeval_mem_of_poly_lem_2 (p : O[X]) : aeval x p ∈ F⟮x⟯ := by
  rw [← aeval_eq_of_poly_lem_3]
  exact algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)

lemma of_poly_aeval_lem_11 (hx : Transcendental F x) {p : O[X]} (h : aeval x p = 0) : p = 0 := by
  have h0 : p.map O.subtype = 0 := by
    by_contra aux_sym_8036
    exact hx ⟨_, aux_sym_8036, by rw [aeval_eq_of_poly_lem_3]; exact h⟩
  exact Polynomial.map_injective _ Subtype.val_injective (by simpa using h0)

lemma aux_lem_361 (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) {p q : O[X]}
    (h : aeval x p + aeval x q * y = 0) : p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq
    have hq' : aeval x q ≠ 0 := fun h0 => hq (of_poly_aeval_lem_11 hx h0)
    apply hy
    have : y = -(aeval x p) / aeval x q := by
      field_simp
      linear_combination h
    rw [this]
    exact div_mem (neg_mem (aeval_mem_of_poly_lem_2 p)) (aeval_mem_of_poly_lem_2 q)
  subst hq
  simp only [map_zero, zero_mul, add_zero] at h
  exact ⟨of_poly_aeval_lem_11 hx h, rfl⟩

end Basic

end AuxNs3402

namespace AuxNs3402

section AuxStruct121
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}

def auxDef_12943 (hrep : ∀ z : K, z ∈ aux_sym_354 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y) :
    aux_sym_354 O x := ⟨x, (hrep x).2 ⟨Polynomial.X, 0, by simp⟩⟩

def polyAevalDef (hrep : ∀ z : K, z ∈ aux_sym_354 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y) :
    aux_sym_354 O x := ⟨y, (hrep y).2 ⟨0, 1, by simp⟩⟩

variable (hrep : ∀ z : K, z ∈ aux_sym_354 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)

lemma aeval_eq_lem_38 (p : O[X]) : ((aeval (auxDef_12943 hrep) p : aux_sym_354 O x) : K) = aeval x p :=
  aeval_subalgebra_coe p _ _

lemma rep (b : aux_sym_354 O x) :
    ∃ p q : O[X], b = aeval (auxDef_12943 hrep) p + aeval (auxDef_12943 hrep) q * polyAevalDef hrep := by
  obtain ⟨p, q, h⟩ := (hrep b).1 b.2
  exact ⟨p, q, Subtype.ext (by simp [aeval_eq_lem_38, h, polyAevalDef])⟩

lemma eq_zero_of_poly_aeval_lem_3 (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) {p q : O[X]}
    (h : aeval (auxDef_12943 hrep) p + aeval (auxDef_12943 hrep) q * polyAevalDef hrep = 0) : p = 0 ∧ q = 0 := by
  refine aux_lem_361 hx hy ?_
  have := congrArg Subtype.val h
  simpa [aeval_eq_lem_38, polyAevalDef] using this

lemma aeval_eq_of_poly_lem_43 {a : O[X]} (h : y ^ 2 = aeval x (a.map O.subtype)) : polyAevalDef hrep ^ 2 = aeval (auxDef_12943 hrep) a := by
  apply Subtype.ext
  simp [aeval_eq_lem_38, polyAevalDef, h, aeval_eq_of_poly_lem_3]

def val : Fin 2 → aux_sym_354 O x := ![polyAevalDef hrep, auxDef_12943 hrep]

def rel (a : O[X]) : MvPolynomial (Fin 2) O := MvPolynomial.X 0 ^ 2 - aeval (MvPolynomial.X 1) a

lemma mvpoly_aeval_of_poly_lem_5 (p : O[X]) :
    MvPolynomial.aeval (val hrep) (aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) O) p) =
      aeval (auxDef_12943 hrep) p := by
  rw [← Polynomial.aeval_algHom_apply]; simp [val]

lemma aux_lem_245 : Function.Surjective (MvPolynomial.aeval (R := O) (val hrep)) := by
  intro b
  obtain ⟨p, q, rfl⟩ := rep hrep b
  refine ⟨aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0, ?_⟩
  simp only [map_add, map_mul, mvpoly_aeval_of_poly_lem_5]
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

end AuxStruct121

end AuxNs3402

namespace AuxNs3402

section AuxNs2430
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ aux_sym_354 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)

lemma aux_lem_578 (hx : Transcendental F x) (hy : y ∉ F⟮x⟯)
    (h2 : y ^ 2 = aeval x (a.map O.subtype)) :
    RingHom.ker (MvPolynomial.aeval (R := O) (val hrep)) = Ideal.span {rel a} := by
  have hrel : MvPolynomial.aeval (val hrep) (rel a) = 0 := by
    simp only [rel, map_sub, map_pow, mvpoly_aeval_of_poly_lem_5]
    simp [val, aeval_eq_of_poly_lem_43 hrep h2]
  apply le_antisymm
  · intro f hf
    obtain ⟨p, q, h⟩ := reduce a f
    have hk : Ideal.span {rel a} ≤ RingHom.ker (MvPolynomial.aeval (R := O) (val hrep)) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hrel
    have h0 := hk h
    rw [RingHom.mem_ker] at hf h0
    rw [map_sub, hf, zero_sub, neg_eq_zero] at h0
    simp only [map_add, map_mul, mvpoly_aeval_of_poly_lem_5] at h0
    obtain ⟨rfl, rfl⟩ := eq_zero_of_poly_aeval_lem_3 hrep hx hy (by simpa [val] using h0)
    simpa using h
  · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hrel

def aux_sym_1070 (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype)) :
    Algebra.Presentation O (aux_sym_354 O x) (Fin 2) (Fin 1) where
  toGenerators := Algebra.Generators.ofSurjective (val hrep) (aux_lem_245 hrep)
  relation := fun _ => rel a
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val, Set.range_const]
    exact (aux_lem_578 hrep hx hy h2).symm

lemma aux_sym_211 (p : MvPolynomial (Fin 2) O) :
    aux_sym_5167.AuxNs2369.jacobianWith_2 (fun _ : Fin 1 => rel a) p =
      -(MvPolynomial.pderiv 0 p * aeval (MvPolynomial.X 1) (derivative a)) -
        MvPolynomial.pderiv 1 p * (2 * MvPolynomial.X 0) := by
  unfold aux_sym_5167.AuxNs2369.jacobianWith_2
  rw [Matrix.det_fin_two]
  simp [rel, Derivation.map_aeval, MvPolynomial.pderiv_X]

end AuxNs2430

end AuxNs3402

namespace AuxNs3402

section aux_sym_1806
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ aux_sym_354 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable {δ : Derivation O (aux_sym_354 O x) (aux_sym_354 O x)}
variable (hδ : ∀ p, δ (MvPolynomial.aeval (val hrep) p) =
  MvPolynomial.aeval (val hrep) (aux_sym_5167.AuxNs2369.jacobianWith_2 (fun _ : Fin 1 => rel a) p))
include hδ

lemma aeval_eq_lem_71 : δ (polyAevalDef hrep) = -aeval (auxDef_12943 hrep) (derivative a) := by
  have := hδ (MvPolynomial.X 0)
  rw [aux_sym_211, map_sub, map_neg, map_mul, mvpoly_aeval_of_poly_lem_5] at this
  simpa [val, MvPolynomial.pderiv_X] using this

lemma aux_sym_4523 : δ (auxDef_12943 hrep) = -(2 * polyAevalDef hrep) := by
  have := hδ (MvPolynomial.X 1)
  rw [aux_sym_211] at this
  simpa [val, mvpoly_aeval_of_poly_lem_5, MvPolynomial.pderiv_X] using this

lemma ideal_aeval_mem_lem_5 (b : aux_sym_354 O x) : δ b ∈ Ideal.span {polyAevalDef hrep, aeval (auxDef_12943 hrep) (derivative a)} := by
  obtain ⟨q, rfl⟩ := aux_lem_245 hrep b
  rw [hδ, aux_sym_211, Ideal.mem_span_pair]
  refine ⟨-(2 * MvPolynomial.aeval (val hrep) (MvPolynomial.pderiv 1 q)),
    -MvPolynomial.aeval (val hrep) (MvPolynomial.pderiv 0 q), ?_⟩
  simp only [map_sub, map_neg, map_mul, mvpoly_aeval_of_poly_lem_5, map_ofNat]
  simp only [val, Matrix.cons_val_zero, MvPolynomial.aeval_X]
  ring

lemma aux_lem_456 (h2 : IsUnit (2 : O)) :
    Ideal.span (Set.range δ) = Ideal.span {polyAevalDef hrep, aeval (auxDef_12943 hrep) (derivative a)} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    exact ideal_aeval_mem_lem_5 hrep hδ b
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    obtain ⟨u, hu⟩ := h2
    constructor
    · have e : polyAevalDef hrep = -(algebraMap O (aux_sym_354 O x) (u⁻¹ : Oˣ)) * δ (auxDef_12943 hrep) := by
        rw [aux_sym_4523 hrep hδ]
        have : algebraMap O (aux_sym_354 O x) (u⁻¹ : Oˣ) * 2 = 1 := by
          rw [← map_ofNat (algebraMap O (aux_sym_354 O x)) 2, ← map_mul, ← hu, Units.inv_mul,
            map_one]
        linear_combination (-(polyAevalDef hrep)) * this
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
    · have e : aeval (auxDef_12943 hrep) (derivative a) = -δ (polyAevalDef hrep) := by rw [aeval_eq_lem_71 hrep hδ, neg_neg]
      rw [e]
      exact neg_mem (Ideal.subset_span ⟨_, rfl⟩)

end aux_sym_1806

end AuxNs3402

namespace AuxNs3402

section AuxNs4657
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
variable (hrep : ∀ z : K, z ∈ aux_sym_354 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
include hrep

lemma fin : Module.Finite (Algebra.adjoin O {x}) (integralClosure (Algebra.adjoin O {x}) K) := by
  let aux_sym_2681 : integralClosure (Algebra.adjoin O {x}) K := ⟨y, (polyAevalDef hrep).2⟩
  classical
  refine ⟨⟨{1, aux_sym_2681}, ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro z
  obtain ⟨p, q, hz⟩ := (hrep z).1 z.2
  rw [Finset.coe_insert, Finset.coe_singleton, Submodule.mem_span_pair]
  refine ⟨⟨aeval x p, aeval_mem_adjoin_singleton O x⟩,
    ⟨aeval x q, aeval_mem_adjoin_singleton O x⟩, ?_⟩
  apply Subtype.ext
  simp [Algebra.smul_def, hz, aux_sym_2681]

lemma aux_sym_4111 (hd : adjoin F {x, y} = ⊤) : IsFractionRing (aux_sym_354 O x) K := by
  have key : ∀ z : K, z ∈ Subfield.closure (aux_sym_354 O x : Set K) := by
    have hF : ∀ f : F, algebraMap F K f ∈ Subfield.closure (aux_sym_354 O x : Set K) := by
      intro f
      rcases O.mem_or_inv_mem f with h | h
      · apply Subfield.subset_closure
        exact (aux_sym_354 O x).algebraMap_mem (⟨f, h⟩ : O)
      · have : algebraMap F K f = (algebraMap F K f⁻¹)⁻¹ := by simp
        rw [this]
        apply inv_mem
        apply Subfield.subset_closure
        exact (aux_sym_354 O x).algebraMap_mem (⟨f⁻¹, h⟩ : O)
    let S := (Subfield.closure (aux_sym_354 O x : Set K)).toIntermediateField hF
    have hle : adjoin F {x, y} ≤ S := by
      rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Subfield.subset_closure (auxDef_12943 hrep).2, Subfield.subset_closure (polyAevalDef hrep).2⟩
    intro z
    have : z ∈ S := hle (hd ▸ IntermediateField.mem_top)
    exact this
  apply IsFractionRing.of_field
  intro z
  obtain ⟨b, hb, c, hc, e⟩ := Subfield.mem_closure_iff.1 (key z)
  have hB : ∀ w ∈ Subring.closure (aux_sym_354 O x : Set K), w ∈ aux_sym_354 O x := by
    intro w hw
    exact (Subring.closure_le (t := (aux_sym_354 O x).toSubring)).2 (fun _ h => h) hw
  exact ⟨⟨b, hB b hb⟩, ⟨c, hB c hc⟩, e.symm⟩

end AuxNs4657

end AuxNs3402

namespace AuxNs3402

section Lift
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ aux_sym_354 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

def aux_decl_750 {T : Type} [CommRing T] [Algebra O T] (φ : MvPolynomial (Fin 2) O →ₐ[O] T)
    (hφ : φ (rel a) = 0) : aux_sym_354 O x →ₐ[O] T :=
  (Ideal.Quotient.liftₐ (RingHom.ker (MvPolynomial.aeval (R := O) (val hrep))) φ (by
    intro q hq
    rw [aux_lem_578 hrep hx hy h2] at hq
    have : Ideal.span {rel a} ≤ RingHom.ker φ := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hφ
    exact this hq)).comp (Ideal.quotientKerAlgEquivOfSurjective (aux_lem_245 hrep)).symm.toAlgHom

lemma aux_sym_1829 {T : Type} [CommRing T] [Algebra O T] (φ : MvPolynomial (Fin 2) O →ₐ[O] T)
    (hφ : φ (rel a) = 0) (q : MvPolynomial (Fin 2) O) :
    aux_decl_750 hrep hx hy h2 φ hφ (MvPolynomial.aeval (val hrep) q) = φ q := by
  have e : MvPolynomial.aeval (val hrep) q =
      Ideal.quotientKerAlgEquivOfSurjective (aux_lem_245 hrep) (Ideal.Quotient.mk _ q) := rfl
  simp only [aux_decl_750, AlgHom.comp_apply, e]
  erw [AlgEquiv.symm_apply_apply]
  rfl

omit hx hy h2 in
lemma eq_of_alg_hom_lem_184 {T : Type} [CommRing T] [Algebra O T] (f g : aux_sym_354 O x →ₐ[O] T)
    (h0 : f (polyAevalDef hrep) = g (polyAevalDef hrep)) (h1 : f (auxDef_12943 hrep) = g (auxDef_12943 hrep)) : f = g := by
  have e : f.comp (MvPolynomial.aeval (val hrep)) = g.comp (MvPolynomial.aeval (val hrep)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [val, h0, h1]
  ext b
  obtain ⟨q, rfl⟩ := aux_lem_245 hrep b
  exact AlgHom.congr_fun e q

omit hx hy h2 in
lemma aux_sym_5897 : polyAevalDef hrep = MvPolynomial.aeval (R := O) (val hrep) (MvPolynomial.X 0) := by simp [val]

omit hx hy h2 in
lemma aux_sym_2583 : auxDef_12943 hrep = MvPolynomial.aeval (R := O) (val hrep) (MvPolynomial.X 1) := by simp [val]

end Lift

end AuxNs3402

namespace AuxNs3402

section Final
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ aux_sym_354 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

include hx hy h2 in
lemma aux_decl_270 (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, derivative a})) :
    Algebra.FormallyUnramified O
      (aux_sym_354 O x ⧸ Ideal.span {polyAevalDef hrep, aeval (auxDef_12943 hrep) (derivative a)}) := by
  set J := Ideal.span {polyAevalDef hrep, aeval (auxDef_12943 hrep) (derivative a)} with aux_sym_5952
  let φ : O[X] →ₐ[O] aux_sym_354 O x ⧸ J := (Ideal.Quotient.mkₐ O J).comp (aeval (auxDef_12943 hrep))
  have h_step_5562 : polyAevalDef hrep ∈ J := Ideal.subset_span (by simp)
  have h_step_11957 : aeval (auxDef_12943 hrep) (derivative a) ∈ J := Ideal.subset_span (by simp)
  have hs : Function.Surjective φ := by
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, q, rfl⟩ := rep hrep b
    refine ⟨p, ?_⟩
    have hy0 : Ideal.Quotient.mk J (polyAevalDef hrep) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h_step_5562
    simp [φ, hy0]
  have hk : RingHom.ker φ = Ideal.span {a, derivative a} := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have hm : aeval (auxDef_12943 hrep) p ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 hp
      obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hm
      obtain ⟨c1, c2, rfl⟩ := rep hrep c
      obtain ⟨d1, d2, rfl⟩ := rep hrep d
      have hsq := aeval_eq_of_poly_lem_43 hrep h2
      obtain ⟨h0, -⟩ := eq_zero_of_poly_aeval_lem_3 hrep hx hy (p := p - c2 * a - d1 * derivative a)
        (q := -(c1 + d2 * derivative a)) (by
          simp only [map_sub, map_mul, map_add, map_neg]
          linear_combination (-1 : aux_sym_354 O x) * hcd + aeval (auxDef_12943 hrep) c2 * hsq)
      rw [Ideal.mem_span_pair]
      exact ⟨c2, d1, by linear_combination -h0⟩
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      constructor
      · show φ a = 0
        simp only [φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        rw [← aeval_eq_of_poly_lem_43 hrep h2]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_of_mem J h_step_5562 2 (by norm_num))
      · show φ (derivative a) = 0
        simp only [φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        exact Ideal.Quotient.eq_zero_iff_mem.2 h_step_11957
  exact Algebra.FormallyUnramified.of_equiv
    ((Ideal.quotientEquivAlgOfEq O hk.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hs))

variable {δ : Derivation O (aux_sym_354 O x) (aux_sym_354 O x)}
variable (hδ : ∀ p, δ (MvPolynomial.aeval (val hrep) p) =
  MvPolynomial.aeval (val hrep) (aux_sym_5167.AuxNs2369.jacobianWith_2 (fun _ : Fin 1 => rel a) p))

include hδ in
lemma eq_zero_of_alg_hom_lem_46 (h2u : IsUnit (2 : O)) {k : Type} [Field k] [Algebra O k] (p : aux_sym_354 O x →ₐ[O] k)
    (hp : ∀ b, p (δ b) = 0) : p (polyAevalDef hrep) = 0 := by
  have := hp (auxDef_12943 hrep)
  rw [aux_sym_4523 hrep hδ, map_neg, map_mul, map_ofNat, neg_eq_zero] at this
  have h_step_10441 : (2 : k) ≠ 0 := by
    have := h2u.map (algebraMap O k)
    rw [map_ofNat] at this
    exact this.ne_zero
  exact (mul_eq_zero.1 this).resolve_left h_step_10441

include hx hy h2 hδ in
lemma aux_decl_252 (h2u : IsUnit (2 : O)) (k : Type) [Field k] [Algebra O k] :
    Nonempty ({p : aux_sym_354 O x →ₐ[O] k // ∀ b, p (δ b) = 0} ≃
      {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0}) := by
  have hc : ∀ c : {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0},
      (MvPolynomial.aeval ![0, c.1] : MvPolynomial (Fin 2) O →ₐ[O] k) (rel a) = 0 := by
    intro c
    rw [rel, map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp [c.2.1]
  have hcx : ∀ c, aux_decl_750 hrep hx hy h2 _ (hc c) (auxDef_12943 hrep) = c.1 := by
    intro c; rw [aux_sym_2583 hrep, aux_sym_1829]; simp
  have h_step_52055 : ∀ c, aux_decl_750 hrep hx hy h2 _ (hc c) (polyAevalDef hrep) = 0 := by
    intro c; rw [aux_sym_5897 hrep, aux_sym_1829]; simp
  refine ⟨{
    toFun := fun p => ⟨p.1 (auxDef_12943 hrep), ?_, ?_⟩
    invFun := fun c => ⟨aux_decl_750 hrep hx hy h2 _ (hc c), ?_⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · rw [Polynomial.aeval_algHom_apply, ← aeval_eq_of_poly_lem_43 hrep h2, map_pow, eq_zero_of_alg_hom_lem_46 hrep hδ h2u p.1 p.2,
      zero_pow two_ne_zero]
  · rw [Polynomial.aeval_algHom_apply]
    have := p.2 (polyAevalDef hrep)
    rwa [aeval_eq_lem_71 hrep hδ, map_neg, neg_eq_zero] at this
  · have hle : Ideal.span {polyAevalDef hrep, aeval (auxDef_12943 hrep) (derivative a)} ≤
        RingHom.ker (aux_decl_750 hrep hx hy h2 _ (hc c)) := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨h_step_52055 c, ?_⟩
      show _ = _
      rw [← Polynomial.aeval_algHom_apply, hcx c]
      exact c.2.2
    exact fun b => hle (ideal_aeval_mem_lem_5 hrep hδ b)
  · intro p
    apply Subtype.ext
    apply eq_of_alg_hom_lem_184 hrep
    · rw [h_step_52055, eq_zero_of_alg_hom_lem_46 hrep hδ h2u p.1 p.2]
    · rw [hcx]
  · intro c
    apply Subtype.ext
    exact hcx c

end Final

end AuxNs3402

namespace AuxNs3402

section Red
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ aux_sym_354 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

include hrep hx hy h2 in
lemma aux_sym_27 (h2u : IsUnit (2 : O)) (hn : ∃ n, IsUnit (a.coeff n)) (k : Type) [Field k]
    [Algebra O k] :
    _root_.IsReduced (k ⊗[O] aux_sym_354 O x) := by
  set A : k[X] := a.map (algebraMap O k) with h_step_53407
  have hA : A ≠ 0 := by
    obtain ⟨n, hn⟩ := hn
    intro h
    have := congrArg (coeff · n) h
    simp only [h_step_53407, coeff_map, coeff_zero] at this
    exact (hn.map (algebraMap O k)).ne_zero this
  have h_step_10441 : (2 : k) ≠ 0 := by
    have := h2u.map (algebraMap O k)
    rw [map_ofNat] at this
    exact this.ne_zero
  have := aux_lem_26862 A hA h_step_10441
  have h_step_27813 : ∀ {T : Type} [CommRing T] [Algebra O T] [Algebra k T] [IsScalarTower O k T] (t : T),
      aeval t A = aeval t a := fun t => aeval_map_algebraMap k t a
  have h_step_43564 : aeval (AdjoinRoot.of (aux_sym_5088 A) Polynomial.X) a = AdjoinRoot.of (aux_sym_5088 A) A := by
    rw [← AdjoinRoot.algebraMap_eq, Polynomial.aeval_algebraMap_apply, ← h_step_27813,
      aeval_X_left_apply]
  have hψ : (MvPolynomial.aeval ![AdjoinRoot.root (aux_sym_5088 A), AdjoinRoot.of (aux_sym_5088 A) Polynomial.X] :
      MvPolynomial (Fin 2) O →ₐ[O] AdjoinRoot (aux_sym_5088 A)) (rel a) = 0 := by
    rw [rel, map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp [h_step_43564, aux_eq_lem_5675]
  let h_step_38160 := aux_decl_750 hrep hx hy h2 _ hψ
  let Ψ : k ⊗[O] aux_sym_354 O x →ₐ[k] AdjoinRoot (aux_sym_5088 A) :=
    Algebra.TensorProduct.lift (Algebra.ofId k _) h_step_38160 (fun _ _ => Commute.all _ _)
  have h_step_44832 : (aux_sym_5088 A).eval₂
      (aeval ((1 : k) ⊗ₜ[O] auxDef_12943 hrep) : k[X] →ₐ[k] k ⊗[O] aux_sym_354 O x)
      ((1 : k) ⊗ₜ[O] polyAevalDef hrep) = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    simp only [AlgHom.coe_toRingHom]
    rw [h_step_27813,
      show ((1 : k) ⊗ₜ[O] auxDef_12943 hrep) = Algebra.TensorProduct.includeRight (auxDef_12943 hrep) from rfl,
      Polynomial.aeval_algHom_apply, ← aeval_eq_of_poly_lem_43 hrep h2, map_pow]
    rfl
  let h_step_17131 : AdjoinRoot (aux_sym_5088 A) →ₐ[k] k ⊗[O] aux_sym_354 O x :=
    AdjoinRoot.liftAlgHom (aux_sym_5088 A) (aeval ((1 : k) ⊗ₜ[O] auxDef_12943 hrep)) ((1 : k) ⊗ₜ[O] polyAevalDef hrep)
      h_step_44832
  have e : h_step_17131.comp Ψ = AlgHom.id k _ := by
    apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    apply eq_of_alg_hom_lem_184 hrep
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
      rw [show Ψ ((1 : k) ⊗ₜ[O] polyAevalDef hrep) = h_step_38160 (polyAevalDef hrep) by simp [Ψ]]
      rw [show h_step_38160 (polyAevalDef hrep) = AdjoinRoot.root (aux_sym_5088 A) by
        simp only [h_step_38160]; rw [aux_sym_5897 hrep, aux_sym_1829]; simp]
      simp [h_step_17131]
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
      rw [show Ψ ((1 : k) ⊗ₜ[O] auxDef_12943 hrep) = h_step_38160 (auxDef_12943 hrep) by simp [Ψ]]
      rw [show h_step_38160 (auxDef_12943 hrep) = AdjoinRoot.of (aux_sym_5088 A) Polynomial.X by
        simp only [h_step_38160]; rw [aux_sym_2583 hrep, aux_sym_1829]; simp]
      simp [h_step_17131]
  refine isReduced_of_injective Ψ (fun s t h => ?_)
  have := congrArg h_step_17131 h
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, e] at this

end Red

end AuxNs3402

theorem AuxNs3402 : auxDef_11441 := by
  intro aux_sym_5952 h_step_3064 F K _ _ _ O _ x y a h2u hd hsq hn hU
  have hrep := fun z => h_step_3064 F K O x y a h2u hd hsq z
  obtain ⟨hx, hadj, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := aux_sym_5952 O (aux_sym_354 O x) 1 (AuxNs3402.aux_sym_1070 hrep hx hy hy2)
  have aux_sym_5513 : ∀ p, δ (MvPolynomial.aeval (AuxNs3402.val hrep) p) =
      MvPolynomial.aeval (AuxNs3402.val hrep)
        (aux_sym_5167.AuxNs2369.jacobianWith_2 (fun _ : Fin 1 => AuxNs3402.rel a) p) := hδ
  refine ⟨AuxNs3402.fin hrep, AuxNs3402.aux_sym_4111 hrep hadj,
    fun k _ _ => AuxNs3402.aux_sym_27 hrep hx hy hy2 h2u hn k, δ, ?_, ⟨1, _, hδ⟩, ?_,
    fun k _ _ => AuxNs3402.aux_decl_252 hrep hx hy hy2 aux_sym_5513 h2u k⟩
  · intro h
    obtain ⟨u, hu⟩ := h2u
    have h0 : (2 : aux_sym_354 O x) * AuxNs3402.polyAevalDef hrep = 0 := by
      have := AuxNs3402.aux_sym_4523 hrep aux_sym_5513
      rw [h, Derivation.zero_apply] at this
      simpa using this.symm
    have hinv : algebraMap O (aux_sym_354 O x) (u⁻¹ : Oˣ) * 2 = 1 := by
      rw [← map_ofNat (algebraMap O (aux_sym_354 O x)) 2, ← map_mul, ← hu, Units.inv_mul, map_one]
    have hz : AuxNs3402.polyAevalDef hrep = 0 := by
      calc AuxNs3402.polyAevalDef hrep
          = (algebraMap O (aux_sym_354 O x) (u⁻¹ : Oˣ) * 2) * AuxNs3402.polyAevalDef hrep := by
            rw [hinv, one_mul]
        _ = algebraMap O (aux_sym_354 O x) (u⁻¹ : Oˣ) * (2 * AuxNs3402.polyAevalDef hrep) := by ring
        _ = 0 := by rw [h0, mul_zero]
    apply hy
    have : y = 0 := congrArg Subtype.val hz
    rw [this]
    exact zero_mem _
  · unfold aux_sym_5167.AuxNs2369.auxDef_4549
    rw [AuxNs3402.aux_lem_456 hrep aux_sym_5513 h2u]
    exact AuxNs3402.aux_decl_270 hrep hx hy hy2 hU

end aux_sym_5167.AuxNs6225.AuxNs112
