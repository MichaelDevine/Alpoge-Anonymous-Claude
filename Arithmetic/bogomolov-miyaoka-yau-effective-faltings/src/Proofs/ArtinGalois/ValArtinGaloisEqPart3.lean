import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val

open Module CoreArithmeticNs3662 IntermediateField Polynomial
open scoped Classical

namespace ArtinGaloisNs1424

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_eq_lem_2720 [IsAlgClosed k] {y : K} (h : IsAlgebraic k y) :
    ∃ c : k, algebraMap k K c = y := by
  have hi : IsIntegral k y := h.isIntegral
  have h1 : (minpoly k y).natDegree = 1 := by
    have := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
    rw [degree_eq_natDegree (minpoly.ne_zero hi)] at this
    exact_mod_cast this
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h1
  exact ⟨c, hc⟩

theorem artin_galois_ne_lem_124 (X : Frame k K) (c : k) : X.x ≠ algebraMap k K c := by
  intro h
  have h1 := X.hD
  rw [h, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem polynomial_rings_prop_lem_1528 [MatrixLinearNs232 k K] {y : K} (h : ∀ c : k, y ≠ algebraMap k K c) :
    Transcendental k y := by
  have := MatrixLinearNs232.val_fld_182 (k := k) (F := K)
  intro ha
  obtain ⟨c, hc⟩ := artin_galois_eq_lem_2720 ha
  exact h c hc.symm

theorem artin_galois_exists_lem_862 (y : K) (p : k[X]) : ((aeval (AdjoinSimple.gen k y) p : k⟮y⟯) : K) = aeval y p :=
  (aeval_algHom_apply k⟮y⟯.val (AdjoinSimple.gen k y) p).symm

theorem artin_galois_eq_lem_8832 {y : K} (hy : Transcendental k y) [FiniteDimensional k⟮y⟯ K] {ψ : K}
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
  rw [artin_galois_exists_lem_862, ← ha]
  exact hp

theorem artin_galois_eq_lem_9776 {L L' : IntermediateField k K} (h : L = L') (a : K) :
    ((Algebra.trace L K a : L) : K) = ((Algebra.trace L' K a : L') : K) := by
  subst h
  rfl

theorem nat_deg_le_lem_134 {y : K} (hy : Transcendental k y) {p q : k[X]} {m : ℕ}
    (h : aeval y p * y⁻¹ ^ m = aeval y⁻¹ q) : p.natDegree ≤ m := by
  have hy0 : y ≠ 0 := fun h0 => hy (by rw [h0]; exact isAlgebraic_zero)
  let _ : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero hy0)
  have hr := eval₂_reflect_mul_pow (algebraMap k K) y⁻¹ q.natDegree q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : p * X ^ q.natDegree = reflect q.natDegree q * X ^ m := by
    apply transcendental_iff_injective.mp hy
    simp only [map_mul, map_pow, aeval_X] at h ⊢
    simp only [aeval_def] at h hr ⊢
    rw [← hr, inv_pow, inv_pow] at h
    field_simp at h
    linear_combination h
  by_cases hp0 : p = 0
  · simp [hp0]
  have h1 := congrArg natDegree matrix_linear_eq_of_mvpoly_poly_lem_444
  rw [natDegree_mul_X_pow _ hp0] at h1
  have h2 : (reflect q.natDegree q * X ^ m).natDegree ≤ q.natDegree + m :=
    (natDegree_mul_le).trans (add_le_add (natDegree_reflect_le.trans (by simp)) (natDegree_X_pow_le m))
  omega

theorem artin_galois_prop_lem_1678 [MatrixLinearNs232 k K] (hC : LinearRecurrenceNs64) (X : Frame k K) {φ : K}
    (hφ : ∀ y : Place k K, y.suppSumProdDef 0 X.x → y.suppSumProdDef 0 φ) {m : ℕ}
    (hm : ∀ y : Place k K, ¬y.suppSumProdDef 0 X.x → y.suppSumProdDef (m * y.nat_deg_exists_lem X.x) φ) (y : Place k K)
    (hy : y.suppSumProdDef 0 X.x⁻¹) : y.suppSumProdDef 0 (φ * X.x⁻¹ ^ m) := by
  by_cases h0 : y.suppSumProdDef 0 X.x
  · simpa using y.matrix_linear_le_lem_176 hC.val_eq_lem_308 (hφ y h0) (y.artin_galois_prop_lem_1450 hC hy m)
  have hx0 : X.x ≠ 0 := fun h => h0 (Or.inl h)
  have ht : y.suppSumProdDef (-(m * y.nat_deg_exists_lem X.x)) (X.x⁻¹ ^ m) := by
    rw [y.matrix_linear_iff_lem_570 (pow_ne_zero _ (inv_ne_zero hx0)), y.artin_galois_eq_lem_18 hC.val_eq_lem_308 (inv_ne_zero hx0),
      y.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hx0]
    simp
  simpa using y.matrix_linear_le_lem_176 hC.val_eq_lem_308 (hm y h0) ht

end ArtinGaloisNs1424

open ArtinGaloisNs1424 in
theorem artin_galois_eq_lem_1646 : IsArtinGaloisEqPred1150 := by
  intro hC k K _ _ _ _ X φ hφ
  have hx := artin_galois_ne_lem_124 X
  have : FiniteDimensional k⟮X.x⟯ K := (hC.artinGaloisDef_748 k K X.x hx).1
  have hex := artin_galois_eq_lem_8832 (polynomial_rings_prop_lem_1528 hx)
    ((hC.val_fld_2892 k K X.x φ hx).mpr hφ)
  have hIs : IsArtinGaloisEqPred242 X φ := Classical.epsilon_spec hex
  refine ⟨hIs, fun m hm => ?_⟩
  have hx0 : X.x ≠ 0 := fun h => hx 0 (by simp [h])
  have ht : ∀ c : k, X.x⁻¹ ≠ algebraMap k K c := by
    intro c h
    apply hx c⁻¹
    rw [map_inv₀, ← h, inv_inv]
  have : FiniteDimensional k⟮X.x⁻¹⟯ K := (hC.artinGaloisDef_748 k K X.x⁻¹ ht).1
  obtain ⟨q, hq⟩ := artin_galois_eq_lem_8832 (polynomial_rings_prop_lem_1528 ht)
    ((hC.val_fld_2892 k K X.x⁻¹ _ ht).mpr (artin_galois_prop_lem_1678 hC X hφ hm))
  have hF : k⟮X.x⁻¹⟯ = k⟮X.x⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact inv_mem (mem_adjoin_simple_self k X.x)
    · rw [adjoin_simple_le_iff]
      simpa using inv_mem (mem_adjoin_simple_self k X.x⁻¹)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : φ * X.x⁻¹ ^ m = ((AdjoinSimple.gen k X.x)⁻¹ ^ m : k⟮X.x⟯) • φ := by
    rw [Algebra.smul_def, mul_comm]
    simp
  have key : aeval X.x (mvpoly_poly_eq_lem_4 X φ) * X.x⁻¹ ^ m = aeval X.x⁻¹ q := by
    rw [← artin_galois_exists_lem_862 X.x⁻¹ q, hq, artin_galois_eq_lem_9776 hF, polynomial_rings_eq_of_mvpoly_poly_lem_560, LinearMap.map_smul, smul_eq_mul,
      IntermediateField.coe_mul, ← hIs, artin_galois_exists_lem_862]
    simp [mul_comm]
  exact nat_deg_le_lem_134 (polynomial_rings_prop_lem_1528 hx) key

end Arithmetic2.Parshin.Val
