module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation40

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956.AuxNs4047

open aux_sym_5167.V.aux_sym_956 MvPolynomial NumberField Module aux_sym_5167.V.aux_sym_7037 aux_sym_4157

theorem aux_sym_6781 {K : Type} [Field K] [CharZero K] {n g : ℕ}
    {t : Fin n → K} {x : K} (ht : AlgebraicIndependent ℚ t) (hx : aux_sym_9536 g t x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range t)) x := by
  by_contra hnot
  obtain ⟨H, hH, -, aux_sym_1515⟩ := hx
  have hind : AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim x t :=
    AlgebraicIndependent.option_iff.2 ⟨ht, hnot⟩
  apply hH
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
  apply algebraicIndependent_iff_injective_aeval.1 hind
  rw [MvPolynomial.aeval_map_algebraMap, map_zero, map_zero, aux_sym_1515]

theorem of_number_field_lem_88 {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] {n g : ℕ} {ι : Type} (t : Fin n → K) (w : ι → K)
    (ht : AlgebraicIndependent ℚ t) (hw : ∀ o, aux_sym_9536 g t (w o)) (hgen : gen w = ⊤) :
    HasTrdeg2 k K n := by
  set L := IntermediateField.adjoin ℚ (Set.range t)
  have h_step_10583 : ∀ o, IsIntegral L (w o) := fun o =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (aux_sym_6781 ht (hw o))).isIntegral
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤
      (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L _)
  have halg : Algebra.IsAlgebraic L (IntermediateField.adjoin L (Set.range w)) :=
    IntermediateField.isAlgebraic_adjoin fun _ ⟨o, ho⟩ => ho ▸ h_step_10583 o
  have hL : Algebra.IsAlgebraic L K := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin L (Set.range w) := by
      have : z ∈ gen w := hgen ▸ IntermediateField.mem_top
      exact hle this
    exact (IntermediateField.isAlgebraic_iff
      (x := (⟨z, hz⟩ : IntermediateField.adjoin L (Set.range w)))).1 (halg.isAlgebraic _)
  have aux_sym_8683 : IsTranscendenceBasis ℚ t :=
    ht.isTranscendenceBasis_iff_isAlgebraic.2 (IntermediateField.isAlgebraic_adjoin_iff_top.1 hL)
  exact ⟨t, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).1 aux_sym_8683⟩

theorem alg_hom_mem_lem_69 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (O : ValuationSubring K) (hO : ∀ q : ℚ, (q : K) ∈ O) (a : k) :
    algebraMap k K a ∈ O := by
  set x := algebraMap k K a
  have hx : IsIntegral ℚ x := (Algebra.IsIntegral.isIntegral a).map (algebraMap k K).toRatAlgHom
  let φ : ℚ →+* O := (algebraMap ℚ K).codRestrict O fun q => by
    rw [eq_ratCast]
    exact hO q
  have hφ : (algebraMap O K).comp φ = algebraMap ℚ K := by
    ext q
    rfl
  have h_step_30374 : IsIntegral O x := by
    refine ⟨(minpoly ℚ x).map φ, (minpoly.monic hx).map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ, ← Polynomial.aeval_def, minpoly.aeval]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h_step_30374
  rw [← hy]
  exact y.2

theorem aux_eq_lem_5528 {K : Type} [Field K] (O : ValuationSubring K) {u : K}
    (hu : u ∈ O) : O.valuation u = 1 ∨ O.valuation (1 + u) = 1 := by
  rcases (O.valuation_le_one_iff u).mpr hu |>.lt_or_eq with h | h
  · right
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  · exact Or.inl h

theorem mem_of_number_field_alg_hom_lem {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hS : numberFieldKaehlerSumDef) (hR : subalgebraDef_18) (hF : kaehlerSubalgebraSumDef)
    {n m : ℕ} (hn : HasTrdeg2 k K n) (y : Fin 0 → K) (A : AuxNs4495 y n) (t : Fin n → K)
    (f : Fin (n + 1) → K) (hf : BigDivisorialInternal k m t f) (O : ValuationSubring K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (hA : ∀ i, A.x i ∈ O) (i : Fin (n + 1)) :
    ∃ h ∈ O, (f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_2 k n t : PluriFormInternal k K n m)) =
      h • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_2 k n fun l => A.x (.inl l)) := by
  set B : Subalgebra k K := Algebra.adjoin k (Set.range A.x) with hB
  obtain ⟨aux_sym_4595, hdiff⟩ := hS k K n y A hn
  have h_step_48952 : ∀ z ∈ B, z ∈ O := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hA j
    | algebraMap a => exact hk a
    | add a b _ _ ha hb => exact O.add_mem _ _ ha hb
    | mul a b _ _ ha hb => exact O.mul_mem _ _ ha hb
  let ι : B →+* O :=
    { toFun := fun z => ⟨z, h_step_48952 z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let q : PrimeSpectrum B := ⟨(IsLocalRing.maximalIdeal O).comap ι, inferInstance⟩
  have hloc : ∀ z ∈ subalgebraDef_22 B q, z ∈ O := by
    rintro z ⟨s, hs, aux_sym_2965⟩
    have hunit : IsUnit (ι s) := by
      by_contra h_step_13830
      exact hs ((IsLocalRing.mem_maximalIdeal _).2 h_step_13830)
    obtain ⟨v, aux_sym_6589⟩ := hunit.exists_left_inv
    have hv' : (v : K) * (s : K) = 1 := by
      have := congrArg (fun r : O => (r : K)) aux_sym_6589
      simpa [ι] using this
    have hz : z = (v : K) * ((s : K) * z) := by
      rw [← mul_assoc, hv', one_mul]
    rw [hz]
    exact O.mul_mem _ _ v.2 (h_step_48952 _ aux_sym_2965)
  have h_step_25738 : ∀ l, A.x (.inl l) ∈ subalgebraDef_22 B q := by
    intro l
    refine ⟨1, ?_, ?_⟩
    · exact q.2.ne_top' ∘ fun h => (Ideal.eq_top_iff_one _).2 h
    · rw [OneMemClass.coe_one, one_mul]
      exact Algebra.subset_adjoin (Set.mem_range_self _)
  have hreg := hR k K n m B aux_sym_4595 hn _ (hf.2 i) q
  obtain ⟨h, hh, he⟩ := hF k K n m B q (fun l => A.x (.inl l)) h_step_25738 (hdiff q) q le_rfl _ hreg
  exact ⟨h, hloc h hh, he⟩

def matrixDetDef_14 {K : Type} [Field K] [CharZero K] {n : ℕ} (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K))
    (z : Fin n → K) : K :=
  (Matrix.of fun i j => aux_sym_1508 j (z i)).det

theorem eq_of_number_field_derivation_lem_3 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : numberFieldDerivationMatrixDef_2) {n m : ℕ} (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K))
    {t u : Fin n → K} {a h : K}
    (he : (a • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_2 k n t : PluriFormInternal k K n m)) =
      h • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_2 k n u)) :
    a * matrixDetDef_14 aux_sym_1508 t ^ m = h * matrixDetDef_14 aux_sym_1508 u ^ m := by
  obtain ⟨ev, -, aux_sym_398⟩ := hE k K n m aux_sym_1508
  have ht := aux_sym_398 fun _ => t
  have hu := aux_sym_398 fun _ => u
  have h1 := congrArg ev he
  rw [map_smul, map_smul, ht, hu] at h1
  simpa [matrixDetDef_14, smul_eq_mul, Finset.prod_const] using h1

theorem ne_zero_of_number_field_derivation_lem {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : numberFieldDerivationMatrixDef_2) {n m : ℕ} (hm : 0 < m)
    (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) {u : Fin n → K} {h : K}
    (he : (h • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_2 k n u : PluriFormInternal k K n m)) ≠ 0) :
    matrixDetDef_14 aux_sym_1508 u ≠ 0 := by
  intro h0
  obtain ⟨ev, hinj, aux_sym_398⟩ := hE k K n m aux_sym_1508
  have hu := aux_sym_398 fun _ => u
  apply he
  apply hinj
  rw [map_zero, map_smul, hu]
  simp only [matrixDetDef_14] at h0
  simp [Finset.prod_const, h0, hm.ne']

theorem aux_lem_19218 (P : Pair) (z : Fin P.n → P.K) :
    P.aux_sym_10671 z = matrixDetDef_14 P.aux_sym_1508 z / ∏ i, z i := by
  have h := Matrix.det_mul_column (fun i => (z i)⁻¹) (Matrix.of fun i j => P.aux_sym_1508 j (z i))
  simp only [Matrix.of_apply] at h
  rw [Pair.aux_sym_10671, matrixDetDef_14, div_eq_inv_mul, ← Finset.prod_inv_distrib, ← h]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem eq_of_derivation_lem_343 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) (u : Fin n → K) (c : Fin n → Bool) :
    matrixDetDef_14 aux_sym_1508 (fun i => if c i then 1 + u i else u i) = matrixDetDef_14 aux_sym_1508 u := by
  unfold matrixDetDef_14
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  split_ifs <;> simp

def aux_sym_1599 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) :
    IntermediateField ℚ K where
  carrier := {z | D z = 0}
  mul_mem' {a b} (ha : D a = 0) (hb : D b = 0) := show D (a * b) = 0 by
    rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} (ha : D a = 0) (hb : D b = 0) := show D (a + b) = 0 by
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' q := D.map_algebraMap q
  inv_mem' a (ha : D a = 0) := show D a⁻¹ = 0 by rw [Derivation.leibniz_inv, ha, smul_zero]

def derivationDef_124 {K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (D : Derivation ℚ K K) (hD : ∀ a ∈ L, D a = 0) : Derivation L K K where
  toFun := D
  map_add' := D.map_add
  map_smul' a z := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    rw [Derivation.leibniz, show D (algebraMap L K a) = 0 from hD _ a.2, smul_zero, add_zero,
      smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem eq_zero_of_derivation_lem_77 {K : Type} [Field K] [CharZero K]
    {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) (D : Derivation ℚ K K)
    (hD : ∀ i, D (t i) = 0) : D = 0 := by
  set L := IntermediateField.adjoin ℚ (Set.range t)
  have hL : ∀ a ∈ L, D a = 0 := fun a ha =>
    (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hD i) : L ≤ aux_sym_1599 D) ha
  have : Algebra.IsAlgebraic L K := ht.isAlgebraic_field
  ext z
  have hsep : (minpoly L z).Separable := Algebra.IsSeparable.isSeparable L z
  have hz := (derivationDef_124 L D hL).map_aeval (minpoly L z) z
  rw [minpoly.aeval, map_zero] at hz
  have aux_sym_8036 := hsep.aeval_derivative_ne_zero (minpoly.aeval L z)
  have aux_sym_8200 : Polynomial.aeval z (Polynomial.derivative (minpoly L z)) * D z = 0 := by
    rw [hz]; rfl
  simpa [aux_sym_8036] using aux_sym_8200

theorem aux_lem_31877 {K : Type} [Field K] [CharZero K] {n g : ℕ}
    {ι : Type} (t : Fin n → K) (w : ι → K) (ht : AlgebraicIndependent ℚ t)
    (hw : ∀ o, aux_sym_9536 g t (w o)) (hgen : gen w = ⊤) : IsTranscendenceBasis ℚ t := by
  set L := IntermediateField.adjoin ℚ (Set.range t)
  have h_step_10583 : ∀ o, IsIntegral L (w o) := fun o =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (aux_sym_6781 ht (hw o))).isIntegral
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤
      (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L _)
  have halg : Algebra.IsAlgebraic L (IntermediateField.adjoin L (Set.range w)) :=
    IntermediateField.isAlgebraic_adjoin fun _ ⟨o, ho⟩ => ho ▸ h_step_10583 o
  have hL : Algebra.IsAlgebraic L K := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin L (Set.range w) := by
      have : z ∈ gen w := hgen ▸ IntermediateField.mem_top
      exact hle this
    exact (IntermediateField.isAlgebraic_iff
      (x := (⟨z, hz⟩ : IntermediateField.adjoin L (Set.range w)))).1 (halg.isAlgebraic _)
  exact ht.isTranscendenceBasis_iff_isAlgebraic.2 (IntermediateField.isAlgebraic_adjoin_iff_top.1 hL)

theorem ne_zero_of_derivation_lem_35 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K) (ht : IsTranscendenceBasis ℚ t) :
    matrixDetDef_14 aux_sym_1508 t ≠ 0 := by
  intro h
  obtain ⟨v, aux_sym_6589, h_step_54861⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  apply aux_sym_6589
  have hD : ∑ j, v j • aux_sym_1508 j = 0 := by
    apply eq_zero_of_derivation_lem_77 ht
    intro i
    have := congrFun h_step_54861 i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    have hsum : (∑ j, v j • aux_sym_1508 j : Derivation ℚ K K) (t i) = ∑ j, v j • aux_sym_1508 j (t i) := by
      rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
      simp
    rw [hsum, ← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact funext fun j => Fintype.linearIndependent_iff.1 aux_sym_1508.linearIndependent v hD j

def auxDef_12486 {K : Type} [Field K] (z : K) : Fin 3 → K := ![z, 1 + z, 1 + z⁻¹]

theorem eq_of_derivation_lem_700 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (z : K)
    (c : Fin 3) : D (auxDef_12486 z c) = ![1, 1, -(z⁻¹ ^ 2)] c * D z := by
  fin_cases c
  · simp [auxDef_12486]
  · simp [auxDef_12486]
  · simp [auxDef_12486, Derivation.leibniz_inv, smul_eq_mul]

theorem aux_eq_lem_11468 {K : Type} [Field K] (O : ValuationSubring K) (z : K) :
    ∃ c, O.valuation (auxDef_12486 z c) = 1 := by
  rcases lt_trichotomy (O.valuation z) 1 with h | h | h
  · refine ⟨1, ?_⟩
    change O.valuation (1 + z) = 1
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  · exact ⟨0, h⟩
  · refine ⟨2, ?_⟩
    change O.valuation (1 + z⁻¹) = 1
    have aux_sym_6589 : O.valuation z⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (zero_lt_one.trans h)).2 h
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]

theorem ne_zero_of_derivation_lem_13 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K) (ht : ∀ l, t l ≠ 0)
    (c : Fin n → Fin 3) (hj : matrixDetDef_14 aux_sym_1508 t ≠ 0) :
    matrixDetDef_14 aux_sym_1508 (fun l => auxDef_12486 (t l) (c l)) ≠ 0 := by
  have h : matrixDetDef_14 aux_sym_1508 (fun l => auxDef_12486 (t l) (c l)) =
      (∏ l, (![1, 1, -((t l)⁻¹ ^ 2)] : Fin 3 → K) (c l)) * matrixDetDef_14 aux_sym_1508 t := by
    unfold matrixDetDef_14
    rw [← Matrix.det_mul_column]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact eq_of_derivation_lem_700 (aux_sym_1508 j) (t i) (c i)
  rw [h]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => ?_) hj
  have hl := ht l
  generalize c l = d
  fin_cases d <;> simp [hl]

def aux_sym_288 {K : Type} [Field K] [CharZero K] {a n J : ℕ} {y : Fin a → K}
    (A : Fin J → AuxNs4495 y n) (t : Fin n → K) : (Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3) → K
  | .inl p => if p.2.2 then 1 + (A p.1).x (.inl p.2.1) else (A p.1).x (.inl p.2.1)
  | .inr p => auxDef_12486 (t p.1) p.2

theorem aux_lem_30523 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : numberFieldDerivationMatrixDef_2) (hS : numberFieldKaehlerSumDef) (hR : subalgebraDef_18)
    (hF : kaehlerSubalgebraSumDef) {n m J : ℕ} (hn : HasTrdeg2 k K n)
    (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K) (aux_sym_8993 : IsTranscendenceBasis ℚ t)
    (f : Fin (n + 1) → K) (hf : BigDivisorialInternal k m t f) (y : Fin 0 → K)
    (A : Fin J → AuxNs4495 y n) (hA : auxDef_10 A) (O : ValuationSubring K)
    (hO : ∀ q : ℚ, (q : K) ∈ O) :
    ∃ I : Fin n → (Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3), matrixDetDef_14 aux_sym_1508 (aux_sym_288 A t ∘ I) ≠ 0 ∧
      (∀ l, O.valuation (aux_sym_288 A t (I l)) = 1) ∧
      ∀ i, f i * matrixDetDef_14 aux_sym_1508 t ^ m / (matrixDetDef_14 aux_sym_1508 (aux_sym_288 A t ∘ I) / ∏ l, aux_sym_288 A t (I l)) ^ m ∈ O := by
  classical
  have hk := alg_hom_mem_lem_69 (k := k) O hO
  have hgy : ∀ c ∈ gen y, c ∈ O := by
    intro c hc
    have hy : gen y = ⊥ := by
      rw [gen, Set.range_eq_empty, IntermediateField.adjoin_empty]
    rw [hy, IntermediateField.mem_bot] at hc
    obtain ⟨q, rfl⟩ := hc
    simpa [eq_ratCast] using hO q
  obtain ⟨j, hj⟩ := hA O hgy
  have h_step_2164 := hf.1.1
  have h_step_15035 : matrixDetDef_14 aux_sym_1508 t ≠ 0 := ne_zero_of_derivation_lem_35 aux_sym_1508 t aux_sym_8993
  have aux_sym_8036 : ∀ z : K, O.valuation z = 1 → z ≠ 0 := fun z hz h => by
    rw [h, map_zero] at hz; exact zero_ne_one hz
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hc : ∀ l, ∃ c, O.valuation (auxDef_12486 (t l) c) = 1 := fun l =>
      aux_eq_lem_11468 O (t l)
    choose c hc using hc
    refine ⟨fun l => .inr (l, c l), ?_, fun l => hc l, fun i => ?_⟩
    · exact ne_zero_of_derivation_lem_13 aux_sym_1508 t (fun l => aux_sym_8993.1.ne_zero l) c h_step_15035
    · simp only [pow_zero, div_one, mul_one]
      obtain ⟨h, h_step_1428, he⟩ := mem_of_number_field_alg_hom_lem hS hR hF hn y (A j) t f hf O hk hj i
      have hW : (PiTensorProduct.tprod K fun _ : Fin 0 => wedgeD_2 k n t : PluriFormInternal k K n 0) =
          PiTensorProduct.tprod K fun _ : Fin 0 => wedgeD_2 k n fun l => (A j).x (.inl l) :=
        congrArg _ (Subsingleton.elim _ _)
      rw [← hW] at he
      have h_step_30850 : (PiTensorProduct.tprod K fun _ : Fin 0 => wedgeD_2 k n t : PluriFormInternal k K n 0) ≠ 0 :=
        fun h0 => h_step_2164 (by simp only [h0, smul_zero])
      have hfi : f i = h := by
        rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at he
        exact sub_eq_zero.1 (he.resolve_right h_step_30850)
      rw [hfi]; exact h_step_1428
  · set u : Fin n → K := fun l => (A j).x (.inl l) with hu
    set c : Fin n → Bool := fun l => decide (O.valuation (u l) ≠ 1) with hc
    have hcu : ∀ l, O.valuation (if c l then 1 + u l else u l) = 1 := by
      intro l
      by_cases h1 : O.valuation (u l) = 1
      · simp [hc, h1]
      · simpa [hc, h1] using (aux_eq_lem_5528 O (hj (.inl l))).resolve_left h1
    have hframe : aux_sym_288 A t ∘ (fun l => .inl (j, l, c l)) = fun l => if c l then 1 + u l else u l := by
      funext l; simp [aux_sym_288, hu]
    obtain ⟨h0, -, he0⟩ := mem_of_number_field_alg_hom_lem hS hR hF hn y (A j) t f hf O hk hj 0
    have h_step_47659 : matrixDetDef_14 aux_sym_1508 u ≠ 0 := ne_zero_of_number_field_derivation_lem hE hm aux_sym_1508 (by rw [← he0]; exact h_step_2164)
    refine ⟨fun l => .inl (j, l, c l), ?_, fun l => ?_, fun i => ?_⟩
    · rw [hframe, eq_of_derivation_lem_343]; exact h_step_47659
    · have := congrFun hframe l
      simp only [Function.comp_apply] at this
      rw [this]; exact hcu l
    · obtain ⟨h, h_step_1428, he⟩ := mem_of_number_field_alg_hom_lem hS hR hF hn y (A j) t f hf O hk hj i
      have key : f i * matrixDetDef_14 aux_sym_1508 t ^ m = h * matrixDetDef_14 aux_sym_1508 u ^ m := eq_of_number_field_derivation_lem_3 hE aux_sym_1508 he
      have hz : ∀ l, aux_sym_288 A t (.inl (j, l, c l)) = if c l then 1 + u l else u l := fun l =>
        congrFun hframe l
      have aux_sym_8200 : ∏ l, aux_sym_288 A t (.inl (j, l, c l)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun l _ => by rw [hz]; exact aux_sym_8036 _ (hcu l)
      have heq : f i * matrixDetDef_14 aux_sym_1508 t ^ m / (matrixDetDef_14 aux_sym_1508 (aux_sym_288 A t ∘ fun l => .inl (j, l, c l)) /
          ∏ l, aux_sym_288 A t (.inl (j, l, c l))) ^ m = h * (∏ l, aux_sym_288 A t (.inl (j, l, c l))) ^ m := by
        rw [hframe, eq_of_derivation_lem_343, key, div_pow, div_div_eq_mul_div, mul_right_comm,
          mul_div_cancel_right₀ _ (pow_ne_zero _ h_step_47659)]
      rw [heq]
      refine mul_mem h_step_1428 (pow_mem (prod_mem fun l _ => ?_) _)
      rw [hz]
      split_ifs
      · exact add_mem (one_mem _) (hj (.inl l))
      · exact hj (.inl l)

theorem of_number_field_lem_18 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] {n m : ℕ} {t : Fin n → K} {f : Fin (n + 1) → K} (hf : BigDivisorialInternal k m t f)
    {c : K} (hc : c ≠ 0) : AlgebraicIndependent ℚ fun i : Fin n => f i.succ * c / (f 0 * c) := by
  obtain ⟨⟨h_step_2164, gg, hgi, hgr⟩, -⟩ := hf
  have h_step_30850 : (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_2 k n t : PluriFormInternal k K n m) ≠ 0 :=
    fun h0 => h_step_2164 (by simp only [h0, smul_zero])
  have aux_sym_706 : f 0 ≠ 0 := fun h0 => h_step_2164 (by simp only [h0, zero_smul])
  have aux_sym_6822 : ∀ i, f i.succ = gg i * f 0 := by
    intro i
    have h := hgr i
    simp only [smul_smul] at h
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
    exact sub_eq_zero.1 (h.resolve_right h_step_30850)
  have h_step_55675 : (fun i : Fin n => f i.succ * c / (f 0 * c)) = gg := by
    funext i; rw [aux_sym_6822]; field_simp
  rw [h_step_55675]
  exact hgi.restrictScalars (algebraMap ℚ k).injective

theorem aux_lem_9384 {e : ℕ} {σ F : Type} [CommRing F] {t t' : σ → F}
    (h : ∀ l, t l = t' l) (hE : aux_sym_6190 e t) : aux_sym_6190 e t' := by
  obtain ⟨H, h0, hb, aux_sym_6589⟩ := hE
  exact ⟨H, h0, hb, funext h ▸ aux_sym_6589⟩

theorem aux_ne_zero_lem_408 {K : Type} [Field K] (O : ValuationSubring K) {z : K}
    (h : O.valuation z = 1) : z ≠ 0 := fun h0 => by
  rw [h0, map_zero] at h; exact zero_ne_one h

def cardDef_43 {K : Type} [Field K] [CharZero K] {a n J : ℕ} {y : Fin a → K}
    (A : Fin J → AuxNs4495 y n) (t : Fin n → K) :
    Fin (Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3))) → K :=
  fun j => aux_sym_288 A t ((Fintype.equivFin _).symm j)

theorem card_prod_ne_zero_of_number_field_lem {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : numberFieldDerivationMatrixDef_2) (hS : numberFieldKaehlerSumDef) (hR : subalgebraDef_18)
    (hF : kaehlerSubalgebraSumDef) {n m J : ℕ} (hn : HasTrdeg2 k K n)
    (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K) (aux_sym_8993 : IsTranscendenceBasis ℚ t)
    (f : Fin (n + 1) → K) (hf : BigDivisorialInternal k m t f) (y : Fin 0 → K)
    (A : Fin J → AuxNs4495 y n) (hA : auxDef_10 A) (O : ValuationSubring K)
    (hO : ∀ q : ℚ, (q : K) ∈ O) :
    ∃ I : Fin n → Fin (Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3))),
      matrixDetDef_14 aux_sym_1508 (fun l => cardDef_43 A t (I l)) / ∏ l, cardDef_43 A t (I l) ≠ 0 ∧
      (∀ l, O.valuation (cardDef_43 A t (I l)) = 1) ∧
      ∀ i, f i * matrixDetDef_14 aux_sym_1508 t ^ m /
        (matrixDetDef_14 aux_sym_1508 (fun l => cardDef_43 A t (I l)) / ∏ l, cardDef_43 A t (I l)) ^ m ∈ O := by
  obtain ⟨I, h_step_14577, h_step_39728, hIm⟩ := aux_lem_30523 hE hS hR hF hn aux_sym_1508 t aux_sym_8993 f hf y A hA O hO
  have hc : (fun l => cardDef_43 A t (Fintype.equivFin _ (I l))) = fun l => aux_sym_288 A t (I l) := by
    funext l; simp [cardDef_43]
  have aux_sym_8036 : ∀ l, aux_sym_288 A t (I l) ≠ 0 := fun l => aux_ne_zero_lem_408 O (h_step_39728 l)
  refine ⟨fun l => Fintype.equivFin _ (I l), ?_, fun l => ?_, fun i => ?_⟩
  · rw [hc]
    exact div_ne_zero h_step_14577 (Finset.prod_ne_zero_iff.2 fun l _ => aux_sym_8036 l)
  · have := congrFun hc l
    rw [this]; exact h_step_39728 l
  · rw [hc]; exact hIm i

theorem of_number_field_derivation_lem {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : numberFieldDerivationMatrixDef_2) (hS : numberFieldKaehlerSumDef) (hR : subalgebraDef_18)
    (hF : kaehlerSubalgebraSumDef) {ι : Type} [Fintype ι] (w : ι → K) (hw : gen w = ⊤) {n m J : ℕ}
    (hn : HasTrdeg2 k K n) (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K)
    (aux_sym_8993 : IsTranscendenceBasis ℚ t) (f : Fin (n + 1) → K) (hf : BigDivisorialInternal k m t f)
    (y : Fin 0 → K) (A : Fin J → AuxNs4495 y n) (hA : auxDef_10 A) :
    AuxNs890.auxDef_5547 (aux_decl_605 w hw aux_sym_1508) m 0 (cardDef_43 A t : _ → K)
      (fun i => f i * matrixDetDef_14 aux_sym_1508 t ^ m) := by
  intro O b' hO _
  obtain ⟨I, h1, h2, h3⟩ := card_prod_ne_zero_of_number_field_lem hE hS hR hF hn aux_sym_1508 t aux_sym_8993 f hf y A hA O hO
  refine ⟨I, ?_, fun i => ?_, fun _ l => h2 l⟩
  · rw [aux_lem_19218]; exact h1
  · rw [aux_lem_19218, pow_zero, one_mul]; exact h3 i

theorem aux_eq_lem_6782 {K : Type} [Field K] {m : ℕ} {a J p : K} (aux_sym_5952 : J ≠ 0) : a * J ^ m / (J / p) ^ m = a * p ^ m := by
  rw [div_pow, div_div_eq_mul_div, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ aux_sym_5952)]

theorem card_le_lem_6 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {J n c : ℕ} (aux_sym_5952 : J ≤ c)
    (hn : 2 * n + 3 ≤ c) :
    Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)) ≤ G (G c) := by
  have h1 := aux_le_lem_802 hG (a := J) (b := n * 2) (c := c) aux_sym_5952 (by omega)
  have h3 := aux_le_lem_802 hG (a := n) (b := 3) (c := c) (by omega) (by omega)
  have h4 := aux_le_lem_2290 hG (a := J * (n * 2)) (b := n * 3) (c := G c) h1 h3
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

theorem aux_le_lem_8671 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)


end aux_sym_5167.V.aux_sym_956.AuxNs4047
