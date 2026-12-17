module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehler22

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
namespace IntermediateFieldNumberFieldNs47
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

section AuxNs3499
variable {L F : Type} [Field L] [Field F] (z : AuxStruct13 L F)

lemma aux_eq_lem_12348 {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [AuxStruct13.val, h]

lemma aux_eq_lem_13879 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [aux_eq_lem_12348 z (mul_mem ha hb), aux_eq_lem_12348 z ha, aux_eq_lem_12348 z hb, ← map_mul]
  rfl

lemma aux_eq_lem_3480 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [aux_eq_lem_12348 z (add_mem ha hb), aux_eq_lem_12348 z ha, aux_eq_lem_12348 z hb, ← map_add]
  rfl

lemma aux_eq_lem_9366 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  rw [aux_eq_lem_12348 z (sub_mem ha hb), aux_eq_lem_12348 z ha, aux_eq_lem_12348 z hb, ← map_sub]
  rfl

lemma aux_eq_zero_lem_1156 : z.val 0 = 0 := by
  rw [aux_eq_lem_12348 z (zero_mem z.A)]
  exact map_zero z.φ

lemma aux_eq_lem_1197 : z.val 1 = 1 := by
  rw [aux_eq_lem_12348 z (one_mem z.A)]
  exact map_one z.φ

lemma sum_eq_of_finset_lem_134 {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_1156, (zero_mem z.A)]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, aux_eq_lem_3480 z h1 h2, h3]
    exact ⟨add_mem h1 h2, rfl⟩

lemma aux_ne_zero_lem_368 {a : L} (h : z.val a ≠ 0) : a ≠ 0 :=
  fun h0 => h (by rw [h0, aux_eq_zero_lem_1156])

lemma aux_eq_lem_6476 {a : L} (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A) (h0 : z.val a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have h1 : z.val a * z.val a⁻¹ = 1 := by
    rw [← aux_eq_lem_13879 z ha hi, mul_inv_cancel₀ (aux_ne_zero_lem_368 z h0), aux_eq_lem_1197]
  exact eq_inv_of_mul_eq_one_right h1
lemma aux_eq_lem_11226 {a : L} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => simp [aux_eq_lem_1197]
  | succ n ih => rw [pow_succ, aux_eq_lem_13879 z (pow_mem ha n) ha, ih, pow_succ]
end AuxNs3499

section polyFinsetCardDef_2
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : aux_decl_252 F K}
  {φ : O.1 →+* F} (hφ : ∀ f : O.1, φ f = aux_sym_42 O f)
include hφ

lemma aux_eq_lem_8021 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    aux_sym_42 O (a * b) = aux_sym_42 O a * aux_sym_42 O b := by
  rw [← hφ ⟨a * b, mul_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_mul]
  rfl

lemma aux_eq_lem_13496 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    aux_sym_42 O (a + b) = aux_sym_42 O a + aux_sym_42 O b := by
  rw [← hφ ⟨a + b, add_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_add]
  rfl

lemma aux_eq_lem_15859 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    aux_sym_42 O (a - b) = aux_sym_42 O a - aux_sym_42 O b := by
  rw [← hφ ⟨a - b, sub_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_sub]
  rfl

lemma aux_eq_zero_lem_731 : aux_sym_42 O 0 = 0 := by
  rw [← hφ ⟨0, (zero_mem O.1)⟩]
  exact map_zero φ

lemma aux_eq_lem_9391 : aux_sym_42 O 1 = 1 := by
  rw [← hφ ⟨1, (one_mem O.1)⟩]
  exact map_one φ

lemma sum_eq_of_finset_lem_62 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ aux_sym_42 O (∑ i ∈ s, f i) = ∑ i ∈ s, aux_sym_42 O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_731 hφ, (zero_mem O.1)]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, aux_eq_lem_13496 hφ h1 h2, h3]
    exact ⟨add_mem h1 h2, rfl⟩

lemma aux_ne_zero_lem_751 {a : K} (h : aux_sym_42 O a ≠ 0) : a ≠ 0 :=
  fun h0 => h (by rw [h0, aux_eq_zero_lem_731 hφ])

lemma aux_eq_lem_4629 {a : K} (ha : a ∈ O.1) (hi : a⁻¹ ∈ O.1) (h0 : aux_sym_42 O a ≠ 0) :
    aux_sym_42 O a⁻¹ = (aux_sym_42 O a)⁻¹ := by
  have h1 : aux_sym_42 O a * aux_sym_42 O a⁻¹ = 1 := by
    rw [← aux_eq_lem_8021 hφ ha hi, mul_inv_cancel₀ (aux_ne_zero_lem_751 hφ h0), aux_eq_lem_9391 hφ]
  exact eq_inv_of_mul_eq_one_right h1

lemma eq_zero_of_poly_alg_hom_lem_2 (hc : ∀ c : F, aux_sym_42 O (algebraMap F K c) = c) (G : F[X][X]) {a b : K}
    (ha : a ∈ O.1) (hb : b ∈ O.1) (h : G.eval₂ (aeval a : F[X] →ₐ[F] K).toRingHom b = 0) :
    G.evalEval (aux_sym_42 O a) (aux_sym_42 O b) = 0 := by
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
  have hF : φ.comp h₁ = (aeval (aux_sym_42 O a) : F[X] →ₐ[F] F).toRingHom := by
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
  rw [IntermediateFieldDerivationNs48.eval_eq_lem_65]
  exact this.symm
lemma aux_eq_lem_15458 {a : K} (ha : a ∈ O.1) (n : ℕ) : aux_sym_42 O (a ^ n) = aux_sym_42 O a ^ n := by
  induction n with
  | zero => simp [aux_eq_lem_9391 hφ]
  | succ n ih => rw [pow_succ, aux_eq_lem_8021 hφ (pow_mem ha n) ha, ih, pow_succ]
end polyFinsetCardDef_2

end IntermediateFieldNumberFieldNs47
end AuxNs3019.AuxNs6255
