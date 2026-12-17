import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val

open Module AuxNs6291 IntermediateField Polynomial
open scoped Classical

namespace IntermediateFieldDerivationNs26

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem alg_hom_eq_lem_109 [IsAlgClosed k] {y : K} (h : IsAlgebraic k y) :
    ∃ c : k, algebraMap k K c = y := by
  have hi : IsIntegral k y := h.isIntegral
  have h1 : (minpoly k y).natDegree = 1 := by
    have := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
    rw [degree_eq_natDegree (minpoly.ne_zero hi)] at this
    exact_mod_cast this
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h1
  exact ⟨c, hc⟩

theorem alg_hom_ne_lem_11 (X : Frame k K) (c : k) : X.x ≠ algebraMap k K c := by
  intro h
  have h1 := X.hD
  rw [h, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem of_alg_hom_lem_166 [AuxNs699 k K] {y : K} (h : ∀ c : k, y ≠ algebraMap k K c) :
    Transcendental k y := by
  have := AuxNs699.fld_78 (k := k) (F := K)
  intro ha
  obtain ⟨c, hc⟩ := alg_hom_eq_lem_109 ha
  exact h c hc.symm

theorem aeval_eq_of_poly_lem_58 (y : K) (p : k[X]) : ((aeval (AdjoinSimple.gen k y) p : k⟮y⟯) : K) = aeval y p :=
  (aeval_algHom_apply k⟮y⟯.val (AdjoinSimple.gen k y) p).symm

theorem poly_trace_eq_lem_4 {y : K} (hy : Transcendental k y) [FiniteDimensional k⟮y⟯ K] {ψ : K}
    (hψ : ψ ∈ integralClosure (Algebra.adjoin k {y}) K) :
    ∃ p : k[X], aeval (AdjoinSimple.gen k y) p = Algebra.trace k⟮y⟯ K ψ := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have : IsIntegrallyClosed (Algebra.adjoin k {y}) :=
    IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental k y hy).toRingEquiv
  have hi : IsIntegral (Algebra.adjoin k {y}) (Algebra.trace k⟮y⟯ K ψ) :=
    Algebra.isIntegral_trace hψ
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hmem : (a : K) ∈ (aeval y : k[X] →ₐ[k] K).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact a.2
  obtain ⟨p, hp⟩ := hmem
  refine ⟨p, Subtype.ext ?_⟩
  rw [aeval_eq_of_poly_lem_58, ← ha]
  exact hp

theorem trace_eq_of_intermediate_field_lem_3 {L L' : IntermediateField k K} (h : L = L') (a : K) :
    ((Algebra.trace L K a : L) : K) = ((Algebra.trace L' K a : L') : K) := by
  subst h
  rfl

theorem poly_le_of_aeval_lem_3 {y : K} (hy : Transcendental k y) {p q : k[X]} {m : ℕ}
    (h : aeval y p * y⁻¹ ^ m = aeval y⁻¹ q) : p.natDegree ≤ m := by
  have hy0 : y ≠ 0 := fun h0 => hy (by rw [h0]; exact isAlgebraic_zero)
  let _ : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero hy0)
  have hr := eval₂_reflect_mul_pow (algebraMap k K) y⁻¹ q.natDegree q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have aux_sym_8159 : p * X ^ q.natDegree = reflect q.natDegree q * X ^ m := by
    apply transcendental_iff_injective.mp hy
    simp only [map_mul, map_pow, aeval_X] at h ⊢
    simp only [aeval_def] at h hr ⊢
    rw [← hr, inv_pow, inv_pow] at h
    field_simp at h
    linear_combination h
  by_cases hp0 : p = 0
  · simp [hp0]
  have h1 := congrArg natDegree aux_sym_8159
  rw [natDegree_mul_X_pow _ hp0] at h1
  have h2 : (reflect q.natDegree q * X ^ m).natDegree ≤ q.natDegree + m :=
    (natDegree_mul_le).trans (add_le_add (natDegree_reflect_le.trans (by simp)) (natDegree_X_pow_le m))
  omega

theorem aux_lem_17145 [AuxNs699 k K] (hC : AuxNs2638) (X : Frame k K) {φ : K}
    (hφ : ∀ y : aux_sym_9762 k K, y.aux_decl_218 0 X.x → y.aux_decl_218 0 φ) {m : ℕ}
    (hm : ∀ y : aux_sym_9762 k K, ¬y.aux_decl_218 0 X.x → y.aux_decl_218 (m * y.aux_sym_61 X.x) φ) (y : aux_sym_9762 k K)
    (hy : y.aux_decl_218 0 X.x⁻¹) : y.aux_decl_218 0 (φ * X.x⁻¹ ^ m) := by
  by_cases h0 : y.aux_decl_218 0 X.x
  · simpa using y.aux_sym_1014 hC.aux_sym_7194 (hφ y h0) (y.aux_lem_14900 hC hy m)
  have hx0 : X.x ≠ 0 := fun h => h0 (Or.inl h)
  have ht : y.aux_decl_218 (-(m * y.aux_sym_61 X.x)) (X.x⁻¹ ^ m) := by
    rw [y.aux_iff_lem_967 (pow_ne_zero _ (inv_ne_zero hx0)), y.aux_lem_108 hC.aux_sym_7194 (inv_ne_zero hx0),
      y.aux_eq_lem_15486 hC.aux_sym_7194 hx0]
    simp
  simpa using y.aux_sym_1014 hC.aux_sym_7194 (hm y h0) ht

end IntermediateFieldDerivationNs26

open IntermediateFieldDerivationNs26 in
theorem aux_lem_5358 : auxDef_7567 := by
  intro hC k K _ _ _ _ X φ hφ
  have hx := alg_hom_ne_lem_11 X
  have : FiniteDimensional k⟮X.x⟯ K := (hC.aux_sym_5160 k K X.x hx).1
  have hex := poly_trace_eq_lem_4 (of_alg_hom_lem_166 hx)
    ((hC.fld_1290 k K X.x φ hx).mpr hφ)
  have hIs : traceAevalDef X φ := Classical.epsilon_spec hex
  refine ⟨hIs, fun m hm => ?_⟩
  have hx0 : X.x ≠ 0 := fun h => hx 0 (by simp [h])
  have ht : ∀ c : k, X.x⁻¹ ≠ algebraMap k K c := by
    intro c h
    apply hx c⁻¹
    rw [map_inv₀, ← h, inv_inv]
  have : FiniteDimensional k⟮X.x⁻¹⟯ K := (hC.aux_sym_5160 k K X.x⁻¹ ht).1
  obtain ⟨q, hq⟩ := poly_trace_eq_lem_4 (of_alg_hom_lem_166 ht)
    ((hC.fld_1290 k K X.x⁻¹ _ ht).mpr (aux_lem_17145 hC X hφ hm))
  have hF : k⟮X.x⁻¹⟯ = k⟮X.x⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact inv_mem (mem_adjoin_simple_self k X.x)
    · rw [adjoin_simple_le_iff]
      simpa using inv_mem (mem_adjoin_simple_self k X.x⁻¹)
  have aux_sym_4595 : φ * X.x⁻¹ ^ m = ((AdjoinSimple.gen k X.x)⁻¹ ^ m : k⟮X.x⟯) • φ := by
    rw [Algebra.smul_def, mul_comm]
    simp
  have key : aeval X.x (aux_sym_79 X φ) * X.x⁻¹ ^ m = aeval X.x⁻¹ q := by
    rw [← aeval_eq_of_poly_lem_58 X.x⁻¹ q, hq, trace_eq_of_intermediate_field_lem_3 hF, aux_sym_4595, LinearMap.map_smul, smul_eq_mul,
      IntermediateField.coe_mul, ← hIs, aeval_eq_of_poly_lem_58]
    simp [mul_comm]
  exact poly_le_of_aeval_lem_3 (of_alg_hom_lem_166 hx) key

end aux_sym_5167.AuxNs6225.Val
