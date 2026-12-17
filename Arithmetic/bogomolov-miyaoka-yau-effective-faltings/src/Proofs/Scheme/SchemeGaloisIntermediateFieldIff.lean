import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct


namespace aux_sym_7351

theorem aux_iff_lem_595 {E : Type*} [Field E] (O : ValuationSubring E) (x : E) :
    x ∈ O.nonunits ↔ x = 0 ∨ x⁻¹ ∉ O := by
  have := O.inv_mem_nonunits_iff (x := x⁻¹)
  rwa [inv_inv, inv_eq_zero] at this

theorem aux_lem_27300 {E : Type*} [Field E] (O : ValuationSubring E) {x : E}
    (hx : x ∉ O.nonunits) : x⁻¹ ∈ O := by
  rw [aux_iff_lem_595] at hx
  simp only [not_or, not_not] at hx
  exact hx.2

theorem aux_lem_19358 {A E : Type*} [CommRing A] [Field E] [Algebra A E] (O : ValuationSubring E)
    (hA : ∀ a : A, algebraMap A E a ∈ O) {z : E} (hz : IsIntegral A z) : z ∈ O := by
  let f : A →+* O := (algebraMap A E).codRestrict O.toSubring hA
  have hf : (algebraMap O E).comp f = algebraMap A E := by ext; rfl
  obtain ⟨p, hp, hpz⟩ := hz
  have : IsIntegral O z := ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map, hf]; exact hpz⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  exact y.2

theorem of_submodule_finset_lem_4 {R S : Type*} [CommRing R] [Field S] [Algebra R S] {x y : S}
    (hx : x ≠ 0) (M M' : ℕ) (hM' : 0 < M')
    (hp : y ∈ Submodule.span R ((x ^ ·) '' (Finset.range M : Set ℕ)))
    (hq : y ∈ Submodule.span R ((x⁻¹ ^ ·) '' (Finset.range M' : Set ℕ))) : IsIntegral R y := by
  set N : Submodule R S := Submodule.span R ((x ^ ·) '' (Finset.range (M + M') : Set ℕ))
  have key : ∀ j < M + M', y * x ^ j ∈ N := by
    intro j hj
    by_cases h_step_27819 : j < M'
    · refine Submodule.span_induction (p := fun z _ => z * x ^ j ∈ N) ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨i, hi, rfl⟩
        simp only [Finset.coe_range, Set.mem_Iio] at hi
        rw [← pow_add]
        exact Submodule.subset_span ⟨i + j, by simp; omega, rfl⟩
      · simp
      · intro a b _ _ ha hb; rw [add_mul]; exact N.add_mem ha hb
      · intro r a _ ha; rw [smul_mul_assoc]; exact N.smul_mem r ha
    · refine Submodule.span_induction (p := fun z _ => z * x ^ j ∈ N) ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨i, hi, rfl⟩
        simp only [Finset.coe_range, Set.mem_Iio] at hi
        have : x⁻¹ ^ i * x ^ j = x ^ (j - i) := by
          rw [pow_sub₀ _ hx (by omega), inv_pow, mul_comm]
        rw [this]
        exact Submodule.subset_span ⟨j - i, by simp; omega, rfl⟩
      · simp
      · intro a b _ _ ha hb; rw [add_mul]; exact N.add_mem ha hb
      · intro r a _ ha; rw [smul_mul_assoc]; exact N.smul_mem r ha
  have hN : ∀ n ∈ N, y • n ∈ N := by
    intro n hn
    refine Submodule.span_induction (p := fun z _ => y • z ∈ N) ?_ ?_ ?_ ?_ hn
    · rintro _ ⟨j, hj, rfl⟩
      simp only [Finset.coe_range, Set.mem_Iio] at hj
      rw [smul_eq_mul]; exact key j hj
    · simp
    · intro a b _ _ ha hb; rw [smul_add]; exact N.add_mem ha hb
    · intro r a _ ha; rw [smul_comm]; exact N.smul_mem r ha
  refine isIntegral_of_smul_mem_submodule N ?_ ?_ y hN
  · intro h
    have h1 : (1 : S) ∈ N := Submodule.subset_span ⟨0, by simp; omega, by simp⟩
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · exact Submodule.fg_span ((Finset.range _).finite_toSet.image _)

theorem sum_mem_of_finset_lem_41 {F E : Type*} [Field F] [Field E] [Algebra F E] (A : ValuationSubring F)
    [Algebra A E] [IsScalarTower A F E] (s : Finset ℕ) (a : ℕ → F) (g : ℕ → E) (S : Set E)
    (ha : ∀ i ∈ s, a i ∈ A) (hg : ∀ i ∈ s, g i ∈ S) :
    ∑ i ∈ s, a i • g i ∈ Submodule.span A S := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have : a i • g i = (⟨a i, ha i hi⟩ : A) • g i := by
    rw [← algebraMap_smul F (⟨a i, ha i hi⟩ : A) (g i)]; rfl
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (hg i hi))

theorem aux_sym_9145 {F E : Type*} [Field F] [Field E] [Algebra F E] (A : ValuationSubring F)
    [Algebra A E] [IsScalarTower A F E] (O : ValuationSubring E)
    (hO : ∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) {x : E} (h_step_30374 : x ∈ O) (hx0 : x ≠ 0)
    (halg : IsAlgebraic F x) :
    ∃ s t : E, IsIntegral A s ∧ IsIntegral A t ∧ s ∉ O.nonunits ∧ t = s * x := by
  have hlt : ∀ c : F, A.valuation c < 1 → O.valuation (algebraMap F E c) < 1 := by
    intro c hc
    rw [← ValuationSubring.mem_nonunits_iff, aux_iff_lem_595]
    rw [← ValuationSubring.mem_nonunits_iff, aux_iff_lem_595] at hc
    rcases hc with rfl | hc
    · simp
    · right; rw [← map_inv₀, hO]; exact hc
  have aux_sym_3753 : ∀ c : F, A.valuation c = 1 → O.valuation (algebraMap F E c) = 1 := by
    intro c hc
    have h1 : c ∈ A := (A.valuation_le_one_iff c).mp hc.le
    have h2 : c ∉ A.nonunits := by
      rw [ValuationSubring.mem_nonunits_iff, hc]; exact lt_irrefl 1
    rw [aux_iff_lem_595] at h2
    simp only [not_or, not_not] at h2
    apply le_antisymm ((O.valuation_le_one_iff _).mpr ((hO c).mpr h1))
    have : algebraMap F E c ∉ O.nonunits := by
      rw [aux_iff_lem_595]; simp only [not_or, not_not]
      exact ⟨by simpa using h2.1, by rw [← map_inv₀, hO]; exact h2.2⟩
    rw [ValuationSubring.mem_nonunits_iff, not_lt] at this
    exact this
  obtain ⟨f, aux_sym_706, hfx⟩ := halg
  set n := f.natDegree
  have hsum : ∑ i ∈ Finset.range (n + 1), f.coeff i • x ^ i = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hfx; exact hfx
  obtain ⟨k, hk, h_step_20580⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun i => A.valuation (f.coeff i)) ⟨n, by simp⟩
  have h_step_54076 : f.coeff k ≠ 0 := by
    intro h
    have := h_step_20580 n (by simp)
    simp only [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact aux_sym_706 (Polynomial.leadingCoeff_eq_zero.mp this)
  set d : ℕ → F := fun i => f.coeff i / f.coeff k with hd
  have h_step_27260 : ∀ i ∈ Finset.range (n + 1), A.valuation (d i) ≤ 1 := by
    intro i hi
    simp only [hd, map_div₀]
    exact div_le_one_of_le₀ (h_step_20580 i hi) zero_le
  have hdk : d k = 1 := div_self h_step_54076
  have h_step_2851 : ∑ i ∈ Finset.range (n + 1), d i • x ^ i = 0 := by
    have : ∑ i ∈ Finset.range (n + 1), d i • x ^ i =
        (f.coeff k)⁻¹ • ∑ i ∈ Finset.range (n + 1), f.coeff i • x ^ i := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]; congr 1; simp only [hd]; ring
    rw [this, hsum, smul_zero]
  set T := (Finset.range (n + 1)).filter (fun i => A.valuation (d i) = 1)
  have h_step_33949 : k ∈ T := Finset.mem_filter.mpr ⟨hk, by rw [hdk, map_one]⟩
  set r := T.max' ⟨k, h_step_33949⟩
  have h_step_16153 : r ∈ T := T.max'_mem _
  have hrn : r ≤ n := by
    have := (Finset.mem_filter.mp h_step_16153).1; simp only [Finset.mem_range] at this; omega
  have hdr : A.valuation (d r) = 1 := (Finset.mem_filter.mp h_step_16153).2
  have hgt : ∀ i ∈ Finset.range (n + 1), r < i → A.valuation (d i) < 1 := by
    intro i hi hri
    refine lt_of_le_of_ne (h_step_27260 i hi) fun h => ?_
    have := T.le_max' i (Finset.mem_filter.mpr ⟨hi, h⟩)
    omega
  have h_step_8017 : ∀ i ∈ Finset.range (n + 1), d i ∈ A := fun i hi =>
    (A.valuation_le_one_iff _).mp (h_step_27260 i hi)
  set u := ∑ j ∈ Finset.range (n + 1 - r), d (r + j) • x ^ j with hu
  have hsplit : ∑ i ∈ Finset.range r, d i • x ^ i + x ^ r * u = 0 := by
    rw [← h_step_2851, ← Finset.sum_range_add_sum_Ico _ (by omega : r ≤ n + 1),
      Finset.sum_Ico_eq_sum_range, hu, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, pow_add]
  have hxr : x ^ r ≠ 0 := pow_ne_zero _ hx0
  have aux_sym_5406 : ∀ i ≤ r, x ^ r * x⁻¹ ^ (r - i) = x ^ i := by
    intro i hi
    have : x ^ r = x ^ i * x ^ (r - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
    rw [this, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, mul_one]
  have hu' : u = ∑ i ∈ Finset.range r, (-d i) • x⁻¹ ^ (r - i) := by
    apply mul_left_cancel₀ hxr
    have : x ^ r * u = -∑ i ∈ Finset.range r, d i • x ^ i := by linear_combination hsplit
    rw [this, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_smul_comm, aux_sym_5406 i (by simp only [Finset.mem_range] at hi; omega), neg_smul]
  have hw1 : x * u = ∑ j ∈ Finset.range (n + 1 - r), d (r + j) • x ^ (j + 1) := by
    rw [hu, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, pow_succ']
  have aux_sym_5848 : x * u = ∑ i ∈ Finset.range r, (-d i) • x⁻¹ ^ (r - 1 - i) := by
    rw [hu', Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have : r - i = (r - 1 - i) + 1 := by omega
    rw [mul_smul_comm, this, pow_succ, mul_comm x, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
  have h_step_11925 : ∀ i ∈ Finset.range r, -d i ∈ A := fun i hi =>
    A.neg_mem _ (h_step_8017 i (by simp only [Finset.mem_range] at hi ⊢; omega))
  refine ⟨u, x * u, ?_, ?_, ?_, mul_comm _ _⟩
  · refine of_submodule_finset_lem_4 hx0 (n + 1 - r) (r + 1) (by omega) ?_ ?_
    · exact sum_mem_of_finset_lem_41 A _ _ _ _ (fun j hj => h_step_8017 _ (by
        simp only [Finset.mem_range] at hj ⊢; omega)) (fun j hj => ⟨j, hj, rfl⟩)
    · rw [hu']
      exact sum_mem_of_finset_lem_41 A _ _ _ _ h_step_11925 (fun i hi => ⟨r - i, by
        simp only [Finset.coe_range, Set.mem_Iio]; omega, rfl⟩)
  · refine of_submodule_finset_lem_4 hx0 (n + 2 - r) (r + 1) (by omega) ?_ ?_
    · rw [hw1]
      exact sum_mem_of_finset_lem_41 A _ _ _ _ (fun j hj => h_step_8017 _ (by
        simp only [Finset.mem_range] at hj ⊢; omega)) (fun j hj => ⟨j + 1, by
        simp only [Finset.coe_range, Set.mem_Iio]; simp only [Finset.mem_range] at hj; omega,
        rfl⟩)
    · rw [aux_sym_5848]
      exact sum_mem_of_finset_lem_41 A _ _ _ _ h_step_11925 (fun i hi => ⟨r - 1 - i, by
        simp only [Finset.coe_range, Set.mem_Iio]; omega, rfl⟩)
  · rw [ValuationSubring.mem_nonunits_iff, not_lt]
    have hnr : n + 1 - r = (n - r) + 1 := by omega
    have h_step_12352 : O.valuation (∑ j ∈ Finset.range (n - r), d (r + (j + 1)) • x ^ (j + 1)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
      simp only [Finset.mem_range] at hj
      rw [Algebra.smul_def, map_mul]
      calc O.valuation (algebraMap F E (d (r + (j + 1)))) * O.valuation (x ^ (j + 1))
          ≤ O.valuation (algebraMap F E (d (r + (j + 1)))) :=
            mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (O.pow_mem h_step_30374 _))
        _ < 1 := hlt _ (hgt _ (by simp only [Finset.mem_range]; omega) (by omega))
    have h_step_35130 : O.valuation (d (r + 0) • x ^ 0) = 1 := by
      rw [pow_zero, Algebra.smul_def, mul_one, add_zero]; exact aux_sym_3753 _ hdr
    rw [hu, hnr, Finset.sum_range_succ',
      Valuation.map_add_eq_of_lt_right _ (h_step_12352.trans_eq h_step_35130.symm), h_step_35130]

theorem transfer {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    (A : ValuationSubring F) [Algebra A E] [IsScalarTower A F E] (O O' : ValuationSubring E)
    (hO : ∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) (h_step_27837 : ∀ c : F, algebraMap F E c ∈ O' ↔ c ∈ A)
    (σ : E ≃ₐ[F] E) (hσ : ∀ b : E, IsIntegral A b → (b ∈ O'.nonunits ↔ σ b ∈ O.nonunits)) :
    ∀ y ∈ O', σ y ∈ O := by
  have h_step_16159 : ∀ a : A, algebraMap A E a ∈ O := fun a => by
    rw [IsScalarTower.algebraMap_apply A F E, hO]; exact a.2
  intro y hy
  by_cases hy0 : y = 0
  · simp [hy0]
  obtain ⟨s, t, hs, ht, aux_sym_10045, rfl⟩ := aux_sym_9145 A O' h_step_27837 hy hy0 (Algebra.IsAlgebraic.isAlgebraic y)
  have hs' : IsIntegral A (σ s) := hs.map (σ.toAlgHom.restrictScalars A)
  have ht' : IsIntegral A (σ (s * y)) := ht.map (σ.toAlgHom.restrictScalars A)
  have h_step_16278 : σ s ∉ O.nonunits := (hσ s hs).not.mp aux_sym_10045
  have hs0 : σ s ≠ 0 := fun h => h_step_16278 (by rw [h, aux_iff_lem_595]; exact Or.inl rfl)
  have : σ y = σ (s * y) * (σ s)⁻¹ := by rw [map_mul]; field_simp
  rw [this]
  exact O.mul_mem _ _ (aux_lem_19358 O h_step_16159 ht') (aux_lem_27300 O h_step_16278)

theorem conj {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [IsGalois F E] (aux_sym_3143 aux_sym_1772 : ValuationSubring E)
    (h : ∀ c : F, algebraMap F E c ∈ aux_sym_3143 ↔ algebraMap F E c ∈ aux_sym_1772) :
    ∃ σ : E ≃ₐ[F] E, ∀ y, y ∈ aux_sym_1772 ↔ σ y ∈ aux_sym_3143 := by
  let A : ValuationSubring F := aux_sym_3143.comap (algebraMap F E)
  let _ : Algebra A E := ((algebraMap F E).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : ∀ c : F, algebraMap F E c ∈ aux_sym_3143 ↔ c ∈ A := fun c => Iff.rfl
  have h2 : ∀ c : F, algebraMap F E c ∈ aux_sym_1772 ↔ c ∈ A := fun c => (h c).symm.trans (h1 c)
  let B := integralClosure A E
  have : IsFractionRing B E := IsIntegralClosure.isFractionRing_of_finite_extension A F E B
  let G := B ≃ₐ[A] B
  have : Algebra.IsInvariant A B G := Algebra.isInvariant_of_isGalois' A F E B
  have : Finite G := Finite.of_equiv _ (galRestrict A F E B).toEquiv
  have hmem : ∀ (O : ValuationSubring E), (∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) →
      ∀ b : B, algebraMap B E b ∈ O := fun O hO b =>
    aux_lem_19358 O (fun a => by rw [IsScalarTower.algebraMap_apply A F E, hO]; exact a.2) b.2
  let P : ∀ (O : ValuationSubring E), (∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) → Ideal B :=
    fun O hO => Ideal.comap ((algebraMap B E).codRestrict O.toSubring (hmem O hO))
      (IsLocalRing.maximalIdeal O)
  have hP : ∀ (O : ValuationSubring E) (hO : ∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) (b : B),
      b ∈ P O hO ↔ (b : E) ∈ O.nonunits := by
    intro O hO b
    simp only [P, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff,
      ValuationSubring.mem_nonunits_iff]
    rfl
  have h_step_13830 : ∀ O : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) →
      ∀ c : F, (algebraMap F E c ∈ O.nonunits ↔ c = 0 ∨ c⁻¹ ∉ A) := by
    intro O hO c
    rw [aux_iff_lem_595, ← map_inv₀, hO, map_eq_zero]
  have h_step_31812 : (P aux_sym_3143 h1).under A = (P aux_sym_1772 h2).under A := by
    ext a
    simp only [Ideal.under, Ideal.mem_comap, hP]
    exact (h_step_13830 aux_sym_3143 h1 a).trans (h_step_13830 aux_sym_1772 h2 a).symm
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G (P aux_sym_3143 h1) (P aux_sym_1772 h2) h_step_31812
  let σ : E ≃ₐ[F] E := (galRestrict A F E B).symm g⁻¹
  have h_step_27942 : galRestrict A F E B σ = g⁻¹ := (galRestrict A F E B).apply_symm_apply _
  have hσ : ∀ b : E, IsIntegral A b → (b ∈ aux_sym_1772.nonunits ↔ σ b ∈ aux_sym_3143.nonunits) := by
    intro b hb
    let b' : B := ⟨b, hb⟩
    have aux_sym_7858 : ((g⁻¹ • b' : B) : E) = σ b := by
      have := algebraMap_galRestrict_apply A σ b'
      rw [h_step_27942] at this
      exact this
    rw [← aux_sym_7858, ← hP aux_sym_3143 h1, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hg]
    exact (hP aux_sym_1772 h2 b').symm
  refine ⟨σ, fun y => ⟨transfer A aux_sym_3143 aux_sym_1772 h1 h2 σ hσ y, fun hy => ?_⟩⟩
  have hσ' : ∀ b : E, IsIntegral A b → (b ∈ aux_sym_3143.nonunits ↔ σ.symm b ∈ aux_sym_1772.nonunits) := by
    intro b hb
    have := hσ (σ.symm b) (hb.map (σ.symm.toAlgHom.restrictScalars A))
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have := transfer A aux_sym_1772 aux_sym_3143 h2 h1 σ.symm hσ' (σ y) hy
  rwa [AlgEquiv.symm_apply_apply] at this

theorem mem_of_alg_hom_subfield_lem {K : Type} [Field K] [Algebra aux_sym_7787 K] (K' : Subfield K)
    (hadj : adjoin aux_sym_7787 (K' : Set K) = ⊤) (S : Subfield K) (h1 : K' ≤ S)
    (h2 : ∀ a : aux_sym_7787, algebraMap aux_sym_7787 K a ∈ S) (x : K) : x ∈ S := by
  have : adjoin aux_sym_7787 (K' : Set K) ≤ S.toIntermediateField h2 :=
    IntermediateField.adjoin_le_iff.mpr h1
  rw [hadj] at this
  exact this IntermediateField.mem_top

theorem alg_hom_lem_54 {K : Type} [Field K] [CharZero K] [Algebra aux_sym_7787 K] (a : aux_sym_7787) :
    ((minpoly ℚ a).map (algebraMap ℚ K)).Splits := by
  have h : ((minpoly ℚ a).map (algebraMap ℚ aux_sym_7787)).Splits := IsAlgClosed.splits _
  have := h.map (algebraMap aux_sym_7787 K)
  rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this

theorem alg_hom_mem_of_subfield_lem {K : Type} [Field K] [CharZero K] [Algebra aux_sym_7787 K] (K' : Subfield K)
    (a : aux_sym_7787) :
    algebraMap aux_sym_7787 K a ∈ ((minpoly ℚ a).map (algebraMap ℚ K')).rootSet K := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  rw [Polynomial.mem_rootSet]
  refine ⟨Polynomial.map_ne_zero (minpoly.ne_zero hint), ?_⟩
  rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]

theorem galois_lem (K : Type) [Field K] [CharZero K] [Algebra aux_sym_7787 K] (K' : Subfield K)
    (hadj : adjoin aux_sym_7787 (K' : Set K) = ⊤) : IsGalois K' K := by
  let t : aux_sym_7787 → IntermediateField K' K := fun a =>
    IntermediateField.adjoin K' (((minpoly ℚ a).map (algebraMap ℚ K')).rootSet K)
  have h_step_42239 : ∀ a : aux_sym_7787, (((minpoly ℚ a).map (algebraMap ℚ K')).map (algebraMap K' K)).Splits := by
    intro a
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact alg_hom_lem_54 a
  have hn : ∀ a, Normal K' (t a) := fun a => by
    have := IntermediateField.adjoin_rootSet_isSplittingField (h_step_42239 a)
    exact Normal.of_isSplittingField ((minpoly ℚ a).map (algebraMap ℚ K'))
  have hN : Normal K' (⨆ a, t a : IntermediateField K' K) := IntermediateField.normal_iSup K' K t
  have htop : (⨆ a, t a : IntermediateField K' K) = ⊤ := by
    rw [eq_top_iff]; intro x _
    refine mem_of_alg_hom_subfield_lem K' hadj (⨆ a, t a).toSubfield ?_ ?_ x
    · intro y hy
      exact (⨆ a, t a).algebraMap_mem ⟨y, hy⟩
    · intro a
      exact le_iSup t a (IntermediateField.subset_adjoin _ _ (alg_hom_mem_of_subfield_lem K' a))
  rw [htop] at hN
  have : Normal K' K := Normal.of_algEquiv IntermediateField.topEquiv
  have : Algebra.IsSeparable K' K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact IsGalois.mk

def intermediateFieldDef_54 (Q : IntermediateField ℚ aux_sym_7787) : Prop := FiniteDimensional ℚ Q ∧ Normal ℚ Q

theorem AuxNs334 (a : aux_sym_7787) : ∃ Q, intermediateFieldDef_54 Q ∧ a ∈ Q := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hs : ((minpoly ℚ a).map (algebraMap ℚ aux_sym_7787)).Splits := IsAlgClosed.splits _
  have := IntermediateField.adjoin_rootSet_isSplittingField hs
  refine ⟨IntermediateField.adjoin ℚ ((minpoly ℚ a).rootSet aux_sym_7787),
    ⟨Polynomial.IsSplittingField.finiteDimensional _ (minpoly ℚ a),
    Normal.of_isSplittingField (minpoly ℚ a)⟩, IntermediateField.subset_adjoin _ _ ?_⟩
  rw [Polynomial.mem_rootSet]
  exact ⟨minpoly.ne_zero hint, minpoly.aeval ℚ a⟩

theorem aux_lem_12969 {aux_sym_4884 aux_sym_6486 : IntermediateField ℚ aux_sym_7787} (h1 : intermediateFieldDef_54 aux_sym_4884) (h2 : intermediateFieldDef_54 aux_sym_6486) :
    intermediateFieldDef_54 (aux_sym_4884 ⊔ aux_sym_6486) := by
  obtain ⟨_, _⟩ := h1
  obtain ⟨_, _⟩ := h2
  exact ⟨inferInstance, inferInstance⟩

def aux_decl_65 (v : AbsoluteValue aux_sym_7787 ℝ) (aux_sym_6589 : IsNonarchimedean v) : ValuationSubring aux_sym_7787 where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    show v (a * b) ≤ 1
    rw [map_mul]
    calc v a * v b ≤ 1 * 1 := mul_le_mul ha hb (v.nonneg b) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' {a b} ha hb := (aux_sym_6589 a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' a := by
    by_cases h : v a ≤ 1
    · exact Or.inl h
    · right
      show v a⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

theorem aux_lem_556 (v : AbsoluteValue aux_sym_7787 ℝ) (aux_sym_6589 : IsNonarchimedean v) (a : aux_sym_7787) :
    a ∈ aux_decl_65 v aux_sym_6589 ↔ v a ≤ 1 := Iff.rfl

theorem aux_decl_173 (K : Type) [Field K] [CharZero K] [Algebra aux_sym_7787 K] (K' : Subfield K)
    [IsGalois K' K] (v : AbsoluteValue aux_sym_7787 ℝ) (aux_sym_6589 : IsNonarchimedean v) (aux_sym_1489 : ValuationSubring K)
    (hV0 : ∀ a : aux_sym_7787, algebraMap aux_sym_7787 K a ∈ K' → (algebraMap aux_sym_7787 K a ∈ aux_sym_1489 ↔ v a ≤ 1))
    (Q : IntermediateField ℚ aux_sym_7787) (hQ : intermediateFieldDef_54 Q) :
    ∃ ρ : K ≃ₐ[K'] K, ∀ a ∈ Q, (v a ≤ 1 ↔ ρ (algebraMap aux_sym_7787 K a) ∈ aux_sym_1489) := by
  obtain ⟨_, _⟩ := hQ
  let h_step_55657 : aux_sym_7787 →ₐ[ℚ] K := IsScalarTower.toAlgHom ℚ aux_sym_7787 K
  let E : IntermediateField ℚ K := Q.map h_step_55657
  let eqv : Q ≃ₐ[ℚ] E := Q.equivMap h_step_55657
  have : FiniteDimensional ℚ E := LinearEquiv.finiteDimensional eqv.toLinearEquiv
  have : Normal ℚ E := Normal.of_algEquiv eqv
  let res : (K ≃ₐ[K'] K) →* (E ≃ₐ[ℚ] E) :=
    (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom ℚ)
  have hres : ∀ ρ (y : E), ((res ρ y : E) : K) = ρ y := fun ρ y =>
    AlgEquiv.restrictNormal_commutes (ρ.restrictScalars ℚ) E y
  let H := res.range
  let aux_sym_5369 : IntermediateField ℚ E := IntermediateField.fixedField H
  have aux_sym_2568 : ∀ x : aux_sym_5369, ((x : E) : K) ∈ K' := by
    intro x
    have hfix : ∀ ρ : K ≃ₐ[K'] K, ρ ((x : E) : K) = ((x : E) : K) := by
      intro ρ
      rw [← hres]
      congr 1
      exact (IntermediateField.mem_fixedField_iff H _).mp x.2 (res ρ) ⟨ρ, rfl⟩
    have := (InfiniteGalois.mem_bot_iff_fixed ((x : E) : K)).mpr hfix
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp this
    rw [← hy]; exact y.2
  have : Algebra.IsSeparable ℚ E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois ℚ E := IsGalois.mk
  have : IsGalois aux_sym_5369 E := IsGalois.tower_top_of_isGalois ℚ aux_sym_5369 E
  have : FiniteDimensional aux_sym_5369 E := Module.Finite.right ℚ aux_sym_5369 E
  let aux_sym_1855 : E →+* aux_sym_7787 := Q.val.toRingHom.comp eqv.symm.toRingEquiv.toRingHom
  have h_step_284 : ∀ y : E, algebraMap aux_sym_7787 K (aux_sym_1855 y) = y := by
    intro y
    obtain ⟨z, rfl⟩ := eqv.surjective y
    have h1 : aux_sym_1855 (eqv z) = (z : aux_sym_7787) := by
      show ((eqv.symm (eqv z) : Q) : aux_sym_7787) = z
      rw [AlgEquiv.symm_apply_apply]
    rw [h1]; rfl
  let aux_sym_3143 : ValuationSubring E := aux_sym_1489.comap (algebraMap E K)
  let aux_sym_1772 : ValuationSubring E := (aux_decl_65 v aux_sym_6589).comap aux_sym_1855
  have hconj : ∀ c : aux_sym_5369, algebraMap aux_sym_5369 E c ∈ aux_sym_3143 ↔ algebraMap aux_sym_5369 E c ∈ aux_sym_1772 := by
    intro c
    show ((c : E) : K) ∈ aux_sym_1489 ↔ aux_sym_1855 c ∈ aux_decl_65 v aux_sym_6589
    rw [aux_lem_556, ← hV0 _ (by rw [h_step_284]; exact aux_sym_2568 c), h_step_284]
  obtain ⟨τ, hτ⟩ := conj aux_sym_3143 aux_sym_1772 hconj
  let τ' := (IntermediateField.fixingSubgroupEquiv aux_sym_5369).symm τ
  have hτ' : ∀ y, (τ'.1 y) = τ y := fun y => by
    have : IntermediateField.fixingSubgroupEquiv aux_sym_5369 τ' = τ := MulEquiv.apply_symm_apply _ _
    rw [← this]; rfl
  have hH : τ'.1 ∈ H := (IntermediateField.fixingSubgroup_fixedField H).le τ'.2
  obtain ⟨ρ, hρ⟩ := hH
  refine ⟨ρ, fun a ha => ?_⟩
  let y : E := ⟨algebraMap aux_sym_7787 K a, ⟨a, ha, rfl⟩⟩
  have hy : aux_sym_1855 y = a := (algebraMap aux_sym_7787 K).injective (by rw [h_step_284])
  have h2 : y ∈ aux_sym_1772 ↔ v a ≤ 1 := by
    show aux_sym_1855 y ∈ aux_decl_65 v aux_sym_6589 ↔ _
    rw [hy, aux_lem_556]
  have h3 : ρ (algebraMap aux_sym_7787 K a) = ((τ y : E) : K) := by
    rw [← hτ', ← hρ, hres]
  rw [← h2, hτ y, h3]
  rfl

theorem aux_sym_10875 {E : Type*} [Field E] (O : ValuationSubring E) {x : E}
    (h : x ∈ O.nonunits) : x ∈ O :=
  (O.valuation_le_one_iff x).mp ((O.mem_nonunits_iff.mp h).le)

theorem aux_mem_lem_2 {E : Type*} [Field E] (O : ValuationSubring E) {x y : E}
    (hx : x ∈ O.nonunits) (hy : y ∈ O.nonunits) : x + y ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at *
  exact O.valuation.map_add_lt hx hy

theorem aux_mem_lem_458 {E : Type*} [Field E] (O : ValuationSubring E) {u x : E}
    (hu : u ∈ O) (hx : x ∈ O.nonunits) : u * x ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at *
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff u).mpr hu)) hx

theorem aux_mem_lem_1300 {E : Type*} [Field E] (O : ValuationSubring E) : (0 : E) ∈ O.nonunits := by
  rw [aux_iff_lem_595]; exact Or.inl rfl

theorem aux_lem_27467 {E : Type*} [Field E] (O : ValuationSubring E) : (1 : E) ∉ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, map_one]; exact lt_irrefl 1

theorem aux_lem_24890 {K : Type*} [Field K] (U : Subring K) (N : Set K) (h_step_38269 : ∀ x ∈ N, x ∈ U)
    (h0 : (0 : K) ∈ N) (aux_sym_1264 : ∀ x ∈ N, ∀ y ∈ N, x + y ∈ N)
    (hmul : ∀ u ∈ U, ∀ x ∈ N, u * x ∈ N) (h1 : (1 : K) ∉ N) :
    ∃ V : ValuationSubring K, U ≤ V.toSubring ∧ ∀ x ∈ N, x ∈ V.nonunits := by
  let J : Ideal U :=
    { carrier := {x | (x : K) ∈ N}
      add_mem' := fun {a b} ha hb => aux_sym_1264 _ ha _ hb
      zero_mem' := h0
      smul_mem' := fun c x hx => hmul _ c.2 _ hx }
  have aux_sym_5952 : J ≠ ⊤ := fun h => h1 (by
    have : (1 : U) ∈ J := h ▸ Submodule.mem_top
    exact this)
  obtain ⟨V, hUV, hV⟩ := Ideal.image_subset_nonunits_valuationSubring J aux_sym_5952
  exact ⟨V, hUV, fun x hx => hV ⟨⟨x, h_step_38269 x hx⟩, hx, rfl⟩⟩

theorem aux_lem_2630 {F K : Type*} [Field F] [Field K] (φ : F →+* K) (W : ValuationSubring F)
    (V : ValuationSubring K) (h1 : ∀ w ∈ W, φ w ∈ V) (h2 : ∀ w ∈ W.nonunits, φ w ∈ V.nonunits)
    (f : F) : φ f ∈ V ↔ f ∈ W := by
  refine ⟨fun hf => ?_, h1 f⟩
  by_contra h_step_44254
  have aux_sym_706 : f ≠ 0 := fun h => h_step_44254 (h ▸ W.zero_mem)
  have : f⁻¹ ∈ W.nonunits := W.inv_mem_nonunits_iff.mpr (Or.inr h_step_44254)
  have h3 := h2 _ this
  rw [map_inv₀, V.inv_mem_nonunits_iff] at h3
  rcases h3 with h3 | h3
  · exact aux_sym_706 ((map_eq_zero φ).mp h3)
  · exact h3 hf

theorem aux_lt_lem_913 (v : AbsoluteValue aux_sym_7787 ℝ) (aux_sym_6589 : IsNonarchimedean v) {a : aux_sym_7787}
    (h : a ∈ (aux_decl_65 v aux_sym_6589).nonunits) : v a < 1 := by
  rw [aux_iff_lem_595, aux_lem_556] at h
  rcases h with rfl | h
  · simp
  · have ha : a ≠ 0 := fun h0 => h (by simp [h0])
    rw [map_inv₀, not_le] at h
    exact (one_lt_inv₀ (v.pos ha)).mp h

end aux_sym_7351

theorem aux_sym_7351 : auxDef_934 := by
  intro K _ _ K' W v hadj aux_sym_6589 hW
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 K).injective
  have : IsGalois K' K := aux_sym_7351.galois_lem K K' hadj
  obtain ⟨aux_sym_1489, h_step_36149, h_step_649⟩ := aux_sym_7351.aux_lem_24890 (W.toSubring.map K'.subtype)
    (K'.subtype '' W.nonunits)
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w, aux_sym_7351.aux_sym_10875 W hw, rfl⟩)
    ⟨0, aux_sym_7351.aux_mem_lem_1300 W, map_zero _⟩
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨a + b, aux_sym_7351.aux_mem_lem_2 W ha hb, map_add _ _ _⟩)
    (by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨u * b, aux_sym_7351.aux_mem_lem_458 W hu hb, map_mul _ _ _⟩)
    (by
      rintro ⟨w, hw, hw1⟩
      have : w = 1 := K'.subtype_injective (by rw [hw1, map_one])
      exact aux_sym_7351.aux_lem_27467 W (this ▸ hw))
  have h_step_12689 : ∀ f : K', (f : K) ∈ aux_sym_1489 ↔ f ∈ W :=
    aux_sym_7351.aux_lem_2630 K'.subtype W aux_sym_1489 (fun w hw => h_step_36149 ⟨w, hw, rfl⟩)
      (fun w hw => h_step_649 _ ⟨w, hw, rfl⟩)
  have hV0 : ∀ a : aux_sym_7787, algebraMap aux_sym_7787 K a ∈ K' → (algebraMap aux_sym_7787 K a ∈ aux_sym_1489 ↔ v a ≤ 1) :=
    fun a h => (h_step_12689 ⟨_, h⟩).trans (hW a h)
  let aux_sym_8606 : IntermediateField ℚ aux_sym_7787 → (K ≃ₐ[K'] K) → Prop := fun Q ρ =>
    ∀ a ∈ Q, (v a ≤ 1 ↔ ρ (algebraMap aux_sym_7787 K a) ∈ aux_sym_1489)
  let aux_sym_5257 : (K → Prop) → K → Prop := fun P x =>
    ∃ Q, aux_sym_7351.intermediateFieldDef_54 Q ∧ ∀ ρ, aux_sym_8606 Q ρ → P (ρ x)
  have two : ∀ (aux_sym_918 aux_sym_3199 aux_sym_7320 : K → Prop) (x y z : K), aux_sym_5257 aux_sym_918 x → aux_sym_5257 aux_sym_3199 y →
      (∀ ρ : K ≃ₐ[K'] K, aux_sym_918 (ρ x) → aux_sym_3199 (ρ y) → aux_sym_7320 (ρ z)) → aux_sym_5257 aux_sym_7320 z := by
    rintro aux_sym_918 aux_sym_3199 aux_sym_7320 x y z ⟨aux_sym_4884, h_step_8187, h1⟩ ⟨aux_sym_6486, h_step_21208, h2⟩ h
    exact ⟨aux_sym_4884 ⊔ aux_sym_6486, aux_sym_7351.aux_lem_12969 h_step_8187 h_step_21208, fun ρ hρ =>
      h ρ (h1 ρ fun a ha => hρ a (le_sup_left (a := aux_sym_4884) ha))
        (h2 ρ fun a ha => hρ a (le_sup_right (a := aux_sym_4884) ha))⟩
  have one : ∀ (P : K → Prop) (z : K), (∀ ρ : K ≃ₐ[K'] K, P (ρ z)) → aux_sym_5257 P z := by
    intro P z h
    obtain ⟨Q, hQ, -⟩ := aux_sym_7351.AuxNs334 0
    exact ⟨Q, hQ, fun ρ _ => h ρ⟩
  let U : Subring K :=
    { carrier := {x | aux_sym_5257 (· ∈ aux_sym_1489) x}
      mul_mem' := fun {x y} hx hy => two _ _ _ x y (x * y) hx hy fun ρ h1 h2 => by
        rw [map_mul]; exact aux_sym_1489.mul_mem _ _ h1 h2
      one_mem' := one _ _ fun ρ => by rw [map_one]; exact aux_sym_1489.one_mem
      add_mem' := fun {x y} hx hy => two _ _ _ x y (x + y) hx hy fun ρ h1 h2 => by
        rw [map_add]; exact aux_sym_1489.add_mem _ _ h1 h2
      zero_mem' := one _ _ fun ρ => by rw [map_zero]; exact aux_sym_1489.zero_mem
      neg_mem' := fun {x} hx => two _ _ _ x x (-x) hx hx fun ρ h1 _ => by
        rw [map_neg]; exact aux_sym_1489.neg_mem _ h1 }
  let N : Set K := {x | aux_sym_5257 (· ∈ aux_sym_1489.nonunits) x}
  obtain ⟨V, hUV, h_step_44478⟩ := aux_sym_7351.aux_lem_24890 U N
    (fun x ⟨Q, hQ, h⟩ => ⟨Q, hQ, fun ρ hρ => aux_sym_7351.aux_sym_10875 aux_sym_1489 (h ρ hρ)⟩)
    (one _ _ fun ρ => by rw [map_zero]; exact aux_sym_7351.aux_mem_lem_1300 aux_sym_1489)
    (fun x hx y hy => two _ _ _ x y (x + y) hx hy fun ρ h1 h2 => by
      rw [map_add]; exact aux_sym_7351.aux_mem_lem_2 aux_sym_1489 h1 h2)
    (fun u hu x hx => two _ _ _ u x (u * x) hu hx fun ρ h1 h2 => by
      rw [map_mul]; exact aux_sym_7351.aux_mem_lem_458 aux_sym_1489 h1 h2)
    (by
      rintro ⟨Q, hQ, h⟩
      obtain ⟨ρ, hρ⟩ := aux_sym_7351.aux_decl_173 K K' v aux_sym_6589 aux_sym_1489 hV0 Q hQ
      have := h ρ hρ
      rw [map_one] at this
      exact aux_sym_7351.aux_lem_27467 aux_sym_1489 this)
  have hWU : ∀ w ∈ W, ((w : K') : K) ∈ U := fun w hw => one _ _ fun ρ => by
    have : ρ (w : K) = w := ρ.commutes w
    rw [this]; exact h_step_36149 ⟨w, hw, rfl⟩
  have h_step_31419 : ∀ w ∈ W.nonunits, ((w : K') : K) ∈ N := fun w hw => one _ _ fun ρ => by
    have : ρ (w : K) = w := ρ.commutes w
    rw [this]; exact h_step_649 _ ⟨w, hw, rfl⟩
  have h_step_28998 : ∀ a : aux_sym_7787, v a ≤ 1 → algebraMap aux_sym_7787 K a ∈ U := fun a ha => by
    obtain ⟨Q, hQ, h_step_26397⟩ := aux_sym_7351.AuxNs334 a
    exact ⟨Q, hQ, fun ρ hρ => (hρ a h_step_26397).mp ha⟩
  have h_step_55969 : ∀ a : aux_sym_7787, v a < 1 → algebraMap aux_sym_7787 K a ∈ N := fun a ha => by
    obtain ⟨Q, hQ, h_step_26397⟩ := aux_sym_7351.AuxNs334 a
    refine ⟨Q, hQ, fun ρ hρ => ?_⟩
    show ρ (algebraMap aux_sym_7787 K a) ∈ aux_sym_1489.nonunits
    by_cases ha0 : a = 0
    · rw [ha0, map_zero, map_zero]; exact aux_sym_7351.aux_mem_lem_1300 aux_sym_1489
    rw [aux_sym_7351.aux_iff_lem_595]
    right
    rw [← map_inv₀, ← map_inv₀]
    intro aux_sym_7472
    have h1 := (hρ a⁻¹ (Q.inv_mem h_step_26397)).mpr aux_sym_7472
    rw [map_inv₀] at h1
    have h2 : 1 < (v a)⁻¹ := (one_lt_inv₀ (v.pos ha0)).mpr ha
    linarith
  refine ⟨V, fun a => ?_, fun f => ?_⟩
  · exact (aux_sym_7351.aux_lem_2630 (algebraMap aux_sym_7787 K) (aux_sym_7351.aux_decl_65 v aux_sym_6589) V
      (fun w hw => hUV (h_step_28998 w hw))
      (fun w hw => h_step_44478 _ (h_step_55969 w (aux_sym_7351.aux_lt_lem_913 v aux_sym_6589 hw))) a).trans
      (aux_sym_7351.aux_lem_556 v aux_sym_6589 a)
  · exact aux_sym_7351.aux_lem_2630 K'.subtype W V (fun w hw => hUV (hWU w hw))
      (fun w hw => h_step_44478 _ (h_step_31419 w hw)) f

end aux_sym_5167.AuxNs6225.Scheme
