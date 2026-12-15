module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258
public import Proofs.MatrixLinear.CurvesHomogeneousMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace ArtinGaloisNs2878
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

section MatrixLinearNs1410
variable {L F : Type} [Field L] [Field F] (z : CoreArithmeticNs62 L F)

lemma artin_galois_mem_lem_1028 {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

lemma artin_galois_eq_lem_8820 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [artin_galois_mem_lem_1028 z (mul_mem ha hb), artin_galois_mem_lem_1028 z ha, artin_galois_mem_lem_1028 z hb, ← map_mul]
  rfl

lemma artin_galois_eq_lem_2116 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [artin_galois_mem_lem_1028 z (add_mem ha hb), artin_galois_mem_lem_1028 z ha, artin_galois_mem_lem_1028 z hb, ← map_add]
  rfl

lemma artin_galois_eq_lem_5870 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  rw [artin_galois_mem_lem_1028 z (sub_mem ha hb), artin_galois_mem_lem_1028 z ha, artin_galois_mem_lem_1028 z hb, ← map_sub]
  rfl

lemma artin_galois_eq_zero_lem_496 : z.val 0 = 0 := by
  rw [artin_galois_mem_lem_1028 z (zero_mem z.A)]
  exact map_zero z.φ

lemma sum_mem_lem_162 : z.val 1 = 1 := by
  rw [artin_galois_mem_lem_1028 z (one_mem z.A)]
  exact map_one z.φ

lemma sum_mem_lem_1662 {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [artin_galois_eq_zero_lem_496, (zero_mem z.A)]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, artin_galois_eq_lem_2116 z h1 h2, h3]
    exact ⟨add_mem h1 h2, rfl⟩

lemma artin_galois_ne_zero_lem_264 {a : L} (h : z.val a ≠ 0) : a ≠ 0 :=
  fun h0 => h (by rw [h0, artin_galois_eq_zero_lem_496])

lemma artin_galois_eq_lem_4040 {a : L} (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A) (h0 : z.val a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have h1 : z.val a * z.val a⁻¹ = 1 := by
    rw [← artin_galois_eq_lem_8820 z ha hi, mul_inv_cancel₀ (artin_galois_ne_zero_lem_264 z h0), sum_mem_lem_162]
  exact eq_inv_of_mul_eq_one_right h1
lemma abs_mem_lem_290 {a : L} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => simp [sum_mem_lem_162]
  | succ n ih => rw [pow_succ, artin_galois_eq_lem_8820 z (pow_mem ha n) ha, ih, pow_succ]
end MatrixLinearNs1410

section IsPolyCardAbsExistsPred
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : points_2 F K}
  {φ : O.1 →+* F} (hφ : ∀ f : O.1, φ f = value_2 O f)
include hφ

lemma witt_subspace_eq_lem_1742 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    value_2 O (a * b) = value_2 O a * value_2 O b := by
  rw [← hφ ⟨a * b, mul_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_mul]
  rfl

lemma artin_galois_eq_lem_8598 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    value_2 O (a + b) = value_2 O a + value_2 O b := by
  rw [← hφ ⟨a + b, add_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_add]
  rfl

lemma artin_galois_eq_lem_10058 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    value_2 O (a - b) = value_2 O a - value_2 O b := by
  rw [← hφ ⟨a - b, sub_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_sub]
  rfl

lemma artin_galois_eq_zero_lem_296 : value_2 O 0 = 0 := by
  rw [← hφ ⟨0, (zero_mem O.1)⟩]
  exact map_zero φ

lemma sum_mem_lem_1170 : value_2 O 1 = 1 := by
  rw [← hφ ⟨1, (one_mem O.1)⟩]
  exact map_one φ

lemma sum_mem_lem_798 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ value_2 O (∑ i ∈ s, f i) = ∑ i ∈ s, value_2 O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [artin_galois_eq_zero_lem_296 hφ, (zero_mem O.1)]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, artin_galois_eq_lem_8598 hφ h1 h2, h3]
    exact ⟨add_mem h1 h2, rfl⟩

lemma artin_galois_ne_zero_lem_550 {a : K} (h : value_2 O a ≠ 0) : a ≠ 0 :=
  fun h0 => h (by rw [h0, artin_galois_eq_zero_lem_296 hφ])

lemma witt_subspace_eq_lem_964 {a : K} (ha : a ∈ O.1) (hi : a⁻¹ ∈ O.1) (h0 : value_2 O a ≠ 0) :
    value_2 O a⁻¹ = (value_2 O a)⁻¹ := by
  have h1 : value_2 O a * value_2 O a⁻¹ = 1 := by
    rw [← witt_subspace_eq_lem_1742 hφ ha hi, mul_inv_cancel₀ (artin_galois_ne_zero_lem_550 hφ h0), sum_mem_lem_1170 hφ]
  exact eq_inv_of_mul_eq_one_right h1

lemma artin_galois_eq_zero_lem_520 (hc : ∀ c : F, value_2 O (algebraMap F K c) = c) (G : F[X][X]) {a b : K}
    (ha : a ∈ O.1) (hb : b ∈ O.1) (h : G.eval₂ (aeval a : F[X] →ₐ[F] K).toRingHom b = 0) :
    G.evalEval (value_2 O a) (value_2 O b) = 0 := by
  let ι : F →+* O.1 :=
    { toFun := fun c => ⟨algebraMap F K c, O.2.1 c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun c d => Subtype.ext (map_mul _ c d)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun c d => Subtype.ext (map_add _ c d) }
  let h₁ : F[X] →+* O.1 := eval₂RingHom ι ⟨a, ha⟩
  have hK : O.1.subtype.comp h₁ = (aeval a : F[X] →ₐ[F] K).toRingHom := by
    refine ringHom_ext (fun c => ?_) ?_
    · simp [h₁, ι]
    · simp [h₁]
  have hF : φ.comp h₁ = (aeval (value_2 O a) : F[X] →ₐ[F] F).toRingHom := by
    refine ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, h₁, coe_eval₂RingHom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      rw [hφ]
      exact hc c
    · simp only [RingHom.comp_apply, h₁, coe_eval₂RingHom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X]
      exact hφ _
  have h0 : G.eval₂ h₁ ⟨b, hb⟩ = 0 := by
    apply Subtype.ext
    have := hom_eval₂ G h₁ O.1.subtype ⟨b, hb⟩
    rw [hK] at this
    simpa using this.trans h
  have := hom_eval₂ G h₁ φ ⟨b, hb⟩
  rw [h0, map_zero, hF, hφ] at this
  rw [MatrixLinearHomogeneousNs.matrix_linear_eq_lem_6330]
  exact this.symm
lemma abs_eq_lem_1436 {a : K} (ha : a ∈ O.1) (n : ℕ) : value_2 O (a ^ n) = value_2 O a ^ n := by
  induction n with
  | zero => simp [sum_mem_lem_1170 hφ]
  | succ n ih => rw [pow_succ, witt_subspace_eq_lem_1742 hφ (pow_mem ha n) ha, ih, pow_succ]
end IsPolyCardAbsExistsPred

end ArtinGaloisNs2878
end Corollaries.Curves
