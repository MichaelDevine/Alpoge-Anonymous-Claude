import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs3694

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def aux_sym_4258 (u : Kˣ) : LaurentPolynomial k →ₗ[k] K where
  toFun f := LaurentPolynomial.eval₂ (algebraMap k K) u f
  map_add' := map_add _
  map_smul' r f := by
    rw [LaurentPolynomial.smul_eq_C_mul, map_mul, LaurentPolynomial.eval₂_C, RingHom.id_apply,
      Algebra.smul_def]

lemma aux_injective_lem_350 (u : Kˣ) (ht : Transcendental k (u : K)) :
    Function.Injective (aux_sym_4258 (k := k) u) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, f', hf'⟩ := LaurentPolynomial.exists_T_pow f
  have h1 : aeval (u : K) f' = 0 := by
    have := congrArg (LaurentPolynomial.eval₂ (algebraMap k K) u) hf'
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul] at this
    rw [aeval_def, this]
    simp only [aux_sym_4258, LinearMap.coe_mk, AddHom.coe_mk] at hf
    rw [hf, zero_mul]
  have h2 : f' = 0 := (injective_iff_map_eq_zero _).1 (transcendental_iff_injective.1 ht) f' h1
  subst h2
  have h3 : f * LaurentPolynomial.T n = 0 := by rw [← hf']; simp
  exact (LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_eq_zero.1 h3

def linearMapCoeffDef : LaurentPolynomial k →ₗ[k] k where
  toFun f := f.coeff (-1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def aux_sym_81 (u : Kˣ) (ht : Transcendental k (u : K)) : K →ₗ[k] k :=
  Classical.choose (LinearMap.exists_extend (linearMapCoeffDef.comp
    (LinearEquiv.ofInjective (aux_sym_4258 u) (aux_injective_lem_350 u ht)).symm.toLinearMap))

lemma coeff_eq_lem_114 (u : Kˣ) (ht : Transcendental k (u : K)) (f : LaurentPolynomial k) :
    aux_sym_81 u ht (aux_sym_4258 u f) = f.coeff (-1) := by
  have h := Classical.choose_spec (LinearMap.exists_extend (linearMapCoeffDef.comp
    (LinearEquiv.ofInjective (aux_sym_4258 u) (aux_injective_lem_350 u ht)).symm.toLinearMap))
  have := LinearMap.congr_fun h ⟨aux_sym_4258 u f, f, rfl⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply] at this
  rw [aux_sym_81, this]
  have e : (LinearEquiv.ofInjective (aux_sym_4258 u) (aux_injective_lem_350 u ht)).symm ⟨aux_sym_4258 u f, f, rfl⟩ = f :=
    (LinearEquiv.ofInjective (aux_sym_4258 u) (aux_injective_lem_350 u ht)).symm_apply_apply f
  rw [LinearEquiv.coe_coe, e]
  rfl

lemma aux_eq_lem_3524 (u : Kˣ) (ht : Transcendental k (u : K)) (n : ℤ) :
    aux_sym_81 u ht ((u : K) ^ n) = if n = -1 then 1 else 0 := by
  have : ((u : K) ^ n) = aux_sym_4258 u (LaurentPolynomial.T n : LaurentPolynomial k) := by
    simp [aux_sym_4258, Units.val_zpow_eq_zpow_val]
  rw [this, coeff_eq_lem_114, LaurentPolynomial.T_apply]

lemma aux_ne_zero_lem_633 {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  rintro rfl
  exact ht isAlgebraic_zero

def linearMapDef_83 (t : K) (ht : Transcendental k t) : K →ₗ[k] k :=
  aux_sym_81 (Units.mk0 t (aux_ne_zero_lem_633 ht)) ht

lemma aux_eq_lem_10524 {t : K} (ht : Transcendental k t) (n : ℤ) :
    linearMapDef_83 t ht (t ^ n) = if n = -1 then 1 else 0 :=
  aux_eq_lem_3524 (Units.mk0 t (aux_ne_zero_lem_633 ht)) ht n

lemma coeff_aeval_le_of_poly_lem {t : K} (ht : Transcendental k t) (n : ℤ) (q : k[X]) :
    linearMapDef_83 t ht (t ^ n * aeval t q) = if n + 1 ≤ 0 then q.coeff (-1 - n).toNat else 0 := by
  have aux_sym_9449 := aux_ne_zero_lem_633 ht
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, map_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial i a =>
    rw [aeval_monomial, show t ^ n * (algebraMap k K a * t ^ i) = a • t ^ (n + i) by
      rw [zpow_add₀ aux_sym_9449, zpow_natCast, Algebra.smul_def]; ring, map_smul, aux_eq_lem_10524, coeff_monomial]
    by_cases h1 : n + i = -1
    · have h2 : n + 1 ≤ 0 := by omega
      have h3 : i = (-1 - n).toNat := by omega
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, smul_eq_mul, mul_one]
    · by_cases h2 : n + 1 ≤ 0
      · have h3 : i ≠ (-1 - n).toNat := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, smul_zero]
      · rw [ite_eq_right h1, ite_eq_right h2, smul_zero]

lemma coeff_aeval_eq_of_poly_lem_6 {t : K} (ht : Transcendental k t) (j : ℕ) (q : k[X]) :
    linearMapDef_83 t ht (t⁻¹ ^ (j + 1) * aeval t q) = q.coeff j := by
  have e : t⁻¹ ^ (j + 1) = t ^ (-((j + 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [e, coeff_aeval_le_of_poly_lem]
  simp

lemma aeval_eq_zero_of_poly_lem_4 {t : K} (ht : Transcendental k t) (q : k[X]) : linearMapDef_83 t ht (aeval t q) = 0 := by
  simpa using coeff_aeval_le_of_poly_lem ht 0 q

lemma aeval_eq_zero_of_poly_lem_2 {t : K} (ht : Transcendental k t) (q : k[X]) :
    linearMapDef_83 t ht (t⁻¹ ^ 2 * aeval t⁻¹ q) = 0 := by
  have aux_sym_9449 := aux_ne_zero_lem_633 ht
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, add_zero]
  | monomial i a =>
    rw [aeval_monomial,
      show t⁻¹ ^ 2 * (algebraMap k K a * t⁻¹ ^ i) = a • t ^ (-((i + 2 : ℕ) : ℤ)) by
      rw [zpow_neg, zpow_natCast, Algebra.smul_def, ← inv_pow, pow_add]; ring, map_smul, aux_eq_lem_10524]
    have : -((i + 2 : ℕ) : ℤ) ≠ -1 := by omega
    rw [ite_eq_right this, smul_zero]

def aux_sym_9603 (t : K) : K →ₗ[k] K :=
  ((k⟮t⟯ : IntermediateField k K).val.toLinearMap).comp ((Algebra.trace k⟮t⟯ K).restrictScalars k)

lemma trace_eq_lem_77 (t x : K) : aux_sym_9603 (k := k) t x = (Algebra.trace k⟮t⟯ K x : K) := rfl

lemma aux_eq_lem_7852 {t c : K} (hc : c ∈ k⟮t⟯) (x : K) :
    aux_sym_9603 (k := k) t (c * x) = c * aux_sym_9603 (k := k) t x := by
  rw [trace_eq_lem_77, trace_eq_lem_77]
  have := (Algebra.trace k⟮t⟯ K).map_smul ⟨c, hc⟩ x
  rw [Algebra.smul_def] at this
  change (Algebra.trace k⟮t⟯ K (c * x) : K) = _
  have e : (algebraMap k⟮t⟯ K ⟨c, hc⟩) = c := rfl
  rw [e] at this
  rw [this]
  rfl

lemma aux_eq_lem_1203 (t : K) : k⟮t⁻¹⟯ = k⟮t⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self k t)
  · rw [adjoin_simple_le_iff]
    have := inv_mem (mem_adjoin_simple_self k t⁻¹)
    rwa [inv_inv] at this

lemma trace_eq_of_intermediate_field_lem (E₁ E₂ : IntermediateField k K) (h : E₁ = E₂) (x : K) :
    (Algebra.trace E₁ K x : K) = Algebra.trace E₂ K x := by
  subst h; rfl

lemma trace_eq_lem_18 (t x : K) : (Algebra.trace k⟮t⁻¹⟯ K x : K) = aux_sym_9603 (k := k) t x :=
  trace_eq_of_intermediate_field_lem _ _ (aux_eq_lem_1203 t) x

lemma aeval_mem_of_poly_lem_5 (t : K) (q : k[X]) : aeval t q ∈ k⟮t⟯ := by
  rw [← AdjoinSimple.coe_aeval_gen_apply]; exact SetLike.coe_mem _

lemma aux_sym_315 {t f : K} : f ∈ aux_sym_354 k t ↔ IsIntegral (Algebra.adjoin k {t}) f := Iff.rfl

lemma aux_mem_lem_2578 {t f : K} (h : f ∈ Algebra.adjoin k {t}) : f ∈ aux_sym_354 k t :=
  aux_sym_315.2 (isIntegral_algebraMap (x := (⟨f, h⟩ : Algebra.adjoin k {t})))

lemma aux_mem_lem_952 (t : K) : t ∈ aux_sym_354 k t :=
  aux_mem_lem_2578 (Algebra.subset_adjoin rfl)

lemma aeval_mem_lem_25 (t : K) (q : k[X]) : aeval t q ∈ aux_sym_354 k t :=
  aux_mem_lem_2578 (aeval_mem_adjoin_singleton k t)

lemma aux_mem_lem_495 (t : K) (n : ℕ) : t⁻¹ ^ n ∈ k⟮t⟯ :=
  pow_mem (inv_mem (mem_adjoin_simple_self k t)) n

def aux_sym_352 (t : K) (ht : Transcendental k t) : K →ₗ[k] K →ₗ[k] k :=
  (LinearMap.mul k K).compr₂ ((linearMapDef_83 t ht).comp (aux_sym_9603 (k := k) t))

lemma aux_eq_lem_1670 (t : K) (ht : Transcendental k t) (s f : K) :
    aux_sym_352 t ht s f = linearMapDef_83 t ht (aux_sym_9603 (k := k) t (s * f)) := rfl

lemma aux_eq_zero_lem_1207 {t : K} (ht : Transcendental k t) {s : K} (h0 : AuxNs1177 k t s)
    (h1 : AuxNs1177 k t⁻¹ (t ^ 2 * s)) {f : K}
    (hf : f ∈ (aux_sym_354 k t).toSubmodule ⊔ (aux_sym_354 k t⁻¹).toSubmodule) : aux_sym_352 t ht s f = 0 := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
  have aux_sym_9449 := aux_ne_zero_lem_633 ht
  rw [map_add, aux_eq_lem_1670, aux_eq_lem_1670]
  have hy' := h0 y hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨q, hq⟩ := hy'
  change aeval t q = _ at hq
  have hz' := h1 z hz
  rw [Algebra.adjoin_singleton_eq_range_aeval, trace_eq_lem_18] at hz'
  obtain ⟨q', hq'⟩ := hz'
  change aeval t⁻¹ q' = _ at hq'
  have e : s * z = t⁻¹ ^ 2 * (t ^ 2 * s * z) := by field_simp
  rw [trace_eq_lem_77, ← hq, aeval_eq_zero_of_poly_lem_4, e, aux_eq_lem_7852 (aux_mem_lem_495 t 2), ← hq', aeval_eq_zero_of_poly_lem_2, add_zero]

def Φ (t : K) (ht : Transcendental k t) (N : Submodule k K)
    (hN : ∀ s ∈ N, AuxNs1177 k t s ∧ AuxNs1177 k t⁻¹ (t ^ 2 * s)) :
    N →ₗ[k] Module.Dual k (H (aux_sym_354 k t) (aux_sym_354 k t⁻¹)) where
  toFun s := Submodule.liftQ _ ((aux_sym_352 t ht s.1).comp (Submodule.subtype _)) (by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    exact aux_eq_zero_lem_1207 ht (hN s.1 s.2).1 (hN s.1 s.2).2 hx)
  map_add' s s' := by
    ext x
    simp
  map_smul' c s := by
    ext x
    simp

lemma submodule_eq_lem_8 (t : K) (ht : Transcendental k t) (N : Submodule k K)
    (hN : ∀ s ∈ N, AuxNs1177 k t s ∧ AuxNs1177 k t⁻¹ (t ^ 2 * s)) (s : N) (x : K)
    (hx : x ∈ aux_sym_354 k t ⊔ aux_sym_354 k t⁻¹) :
    Φ t ht N hN s (Submodule.Quotient.mk ⟨x, hx⟩) = aux_sym_352 t ht s.1 x := rfl

lemma injective_of_submodule_lem {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K]
    (hM : ∀ f, f ∈ aux_sym_354 k t ⊔ aux_sym_354 k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ aux_sym_354 k t)
    (h_step_45022 : ∀ f : K, ∃ c ∈ Algebra.adjoin k {t}, c ≠ 0 ∧
      IsIntegral (Algebra.adjoin k {t}) (c * f))
    (N : Submodule k K) (hN : ∀ s ∈ N, AuxNs1177 k t s ∧ AuxNs1177 k t⁻¹ (t ^ 2 * s)) :
    Function.Injective (Φ t ht N hN) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro s hs
  have h1 : ∀ x (hx : x ∈ aux_sym_354 k t ⊔ aux_sym_354 k t⁻¹), aux_sym_352 t ht s.1 x = 0 := by
    intro x hx
    rw [← submodule_eq_lem_8 t ht N hN s x hx, hs]
    rfl
  have h2 : ∀ b ∈ aux_sym_354 k t, aux_sym_9603 (k := k) t (s.1 * b) = 0 := by
    intro b hb
    have hd := (hN s.1 s.2).1 b hb
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hd
    obtain ⟨q, hq⟩ := hd
    change aeval t q = _ at hq
    rw [trace_eq_lem_77, ← hq]
    have aux_sym_2439 : q = 0 := by
      ext j
      rw [coeff_zero, ← coeff_aeval_eq_of_poly_lem_6 ht j q, hq, ← trace_eq_lem_77, ← aux_eq_lem_7852 (aux_mem_lem_495 t _),
        show t⁻¹ ^ (j + 1) * (s.1 * b) = s.1 * (t⁻¹ ^ (j + 1) * b) by ring]
      refine h1 _ ((hM _).2 ⟨j + 1, ?_⟩)
      rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (aux_ne_zero_lem_633 ht), one_pow, one_mul]
    rw [aux_sym_2439, map_zero]
  have h3 : ∀ z, aux_sym_9603 (k := k) t (s.1 * z) = 0 := by
    intro z
    obtain ⟨c, h_step_54585, hc0, hci⟩ := h_step_45022 z
    have hcF : c ∈ k⟮t⟯ := algebra_adjoin_le_adjoin k {t} h_step_54585
    have := h2 (c * z) hci
    rw [show s.1 * (c * z) = c * (s.1 * z) by ring, aux_eq_lem_7852 hcF] at this
    exact (mul_eq_zero.1 this).resolve_left hc0
  have h4 : s.1 = 0 := by
    apply (traceForm_nondegenerate k⟮t⟯ K).1 s.1
    intro z
    rw [Algebra.traceForm_apply]
    exact Subtype.ext (h3 z)
  exact Subtype.ext h4

open Classical in
def φ (t : K) (Λ : K →ₗ[k] k) (z : K) : k[X] :=
  if h : ∃ n : ℕ, ∀ j, n ≤ j → Λ (t⁻¹ ^ (j + 1) * z) = 0 then
    ∑ j ∈ Finset.range (Classical.choose h),
      Polynomial.C (Λ (t⁻¹ ^ (j + 1) * z)) * (Polynomial.X : k[X]) ^ j
  else 0

lemma coeff_eq_of_linear_map_lem {t : K} {Λ : K →ₗ[k] k} {z : K}
    (h : ∃ n : ℕ, ∀ j, n ≤ j → Λ (t⁻¹ ^ (j + 1) * z) = 0) (j : ℕ) :
    (φ t Λ z).coeff j = Λ (t⁻¹ ^ (j + 1) * z) := by
  rw [φ, dite_eq_left h, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · exact (Classical.choose_spec h j (by simpa using hj)).symm

def aux_sym_8606 (t : K) (Λ : K →ₗ[k] k) : Prop :=
  (∀ b ∈ aux_sym_354 k t, Λ b = 0) ∧ (∀ b ∈ aux_sym_354 k t⁻¹, Λ b = 0) ∧
    ∀ b ∈ aux_sym_354 k t, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → t⁻¹ ^ m * b ∈ aux_sym_354 k t⁻¹

lemma aux_sym_8606.coeff {t : K} {Λ : K →ₗ[k] k} (hG : aux_sym_8606 t Λ) {b : K} (hb : b ∈ aux_sym_354 k t)
    (j : ℕ) : (φ t Λ b).coeff j = Λ (t⁻¹ ^ (j + 1) * b) := by
  obtain ⟨m₀, hm⟩ := hG.2.2 b hb
  exact coeff_eq_of_linear_map_lem ⟨m₀, fun j hj => hG.2.1 _ (hm _ (by omega))⟩ j

lemma aux_sym_8606.add {t : K} {Λ : K →ₗ[k] k} (hG : aux_sym_8606 t Λ) {b b' : K} (hb : b ∈ aux_sym_354 k t)
    (hb' : b' ∈ aux_sym_354 k t) : φ t Λ (b + b') = φ t Λ b + φ t Λ b' := by
  ext j
  rw [coeff_add, hG.coeff (add_mem hb hb'), hG.coeff hb, hG.coeff hb', mul_add, map_add]

lemma aux_sym_8606.aux_decl_219 {t : K} {Λ : K →ₗ[k] k} (hG : aux_sym_8606 t Λ) {b : K} (hb : b ∈ aux_sym_354 k t)
    (a : k) : φ t Λ (algebraMap k K a * b) = Polynomial.C a * φ t Λ b := by
  ext j
  rw [coeff_C_mul, hG.coeff (mul_mem (Subalgebra.algebraMap_mem _ a) hb), hG.coeff hb,
    mul_left_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]

lemma aux_sym_8606.aux_sym_7516 {t : K} {Λ : K →ₗ[k] k} (hG : aux_sym_8606 t Λ) (aux_sym_9449 : t ≠ 0) {b : K}
    (hb : b ∈ aux_sym_354 k t) : φ t Λ (t * b) = Polynomial.X * φ t Λ b := by
  ext j
  rw [hG.coeff (mul_mem (aux_mem_lem_952 t) hb)]
  cases j with
  | zero =>
    rw [coeff_X_mul_zero, zero_add, pow_one, ← mul_assoc, inv_mul_cancel₀ aux_sym_9449, one_mul]
    exact hG.1 b hb
  | succ j =>
    rw [coeff_X_mul, hG.coeff hb, pow_succ, mul_assoc, ← mul_assoc t⁻¹, inv_mul_cancel₀ aux_sym_9449,
      one_mul]

lemma aux_sym_8606.aeval_eq_of_poly_linear_map_lem {t : K} {Λ : K →ₗ[k] k} (hG : aux_sym_8606 t Λ) (aux_sym_9449 : t ≠ 0) {b : K}
    (hb : b ∈ aux_sym_354 k t) (q : k[X]) : φ t Λ (aeval t q * b) = q * φ t Λ b := by
  refine Polynomial.induction_on q ?_ ?_ ?_
  · intro a
    rw [aeval_C, hG.aux_decl_219 hb]
  · intro p q hp hq
    rw [map_add, add_mul, hG.add (mul_mem (aeval_mem_lem_25 t p) hb)
      (mul_mem (aeval_mem_lem_25 t q) hb), hp, hq, add_mul]
  · intro n a ih
    rw [show Polynomial.aeval t (Polynomial.C a * Polynomial.X ^ (n + 1)) * b =
        t * (Polynomial.aeval t (Polynomial.C a * Polynomial.X ^ n) * b) by
          simp only [map_mul, aeval_C, aeval_X, map_pow]; ring,
      hG.aux_sym_7516 aux_sym_9449 (mul_mem (aeval_mem_lem_25 t _) hb), ih]
    ring

lemma aux_sym_8606.aux_sym_39 {t : K} {Λ : K →ₗ[k] k} (hG : aux_sym_8606 t Λ) {ι : Type} (S : Finset ι) (f : ι → K)
    (hf : ∀ i, f i ∈ aux_sym_354 k t) : φ t Λ (∑ i ∈ S, f i) = ∑ i ∈ S, φ t Λ (f i) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · ext j
    rw [Finset.sum_empty, Finset.sum_empty, hG.coeff (zero_mem _), mul_zero, map_zero, coeff_zero]
  · intro a S ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hG.add (hf a) (Subalgebra.sum_mem _ fun i _ => hf i), ih]

lemma poly_aeval_ne_zero_lem_22 {t : K} (y : k⟮t⟯) :
    ∃ d r : k[X], d ≠ 0 ∧ aeval t d * (y : K) = aeval t r := by
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff k (y : K)).1 y.2
  by_cases hs : aeval t s = 0
  · refine ⟨1, 0, one_ne_zero, ?_⟩
    rw [hrs, hs, div_zero, mul_zero, map_zero]
  · refine ⟨s, r, ?_, ?_⟩
    · rintro rfl
      exact hs (map_zero _)
    · rw [hrs]
      field_simp

lemma poly_aeval_ne_zero_of_finset_lem {t : K} {ι : Type} (S : Finset ι) (y : ι → k⟮t⟯) :
    ∃ d : k[X], d ≠ 0 ∧ ∀ i ∈ S, ∃ r : k[X], aeval t d * (y i : K) = aeval t r := by
  classical
  refine Finset.induction_on S ⟨1, one_ne_zero, by simp⟩ ?_
  intro a S ha ih
  obtain ⟨d, aux_sym_6653, hd⟩ := ih
  obtain ⟨d', r', h_step_25613, hd'⟩ := poly_aeval_ne_zero_lem_22 (y a)
  refine ⟨d * d', mul_ne_zero aux_sym_6653 h_step_25613, fun i hi => ?_⟩
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact ⟨d * r', by rw [map_mul, map_mul, mul_assoc, hd']⟩
  · obtain ⟨r, hr⟩ := hd i hi
    exact ⟨d' * r, by rw [map_mul, map_mul, mul_comm (aeval t d), mul_assoc, hr]⟩

lemma poly_aeval_eq_of_linear_map_lem {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K]
    (h_step_45022 : ∀ f : K, ∃ c ∈ Algebra.adjoin k {t}, c ≠ 0 ∧
      IsIntegral (Algebra.adjoin k {t}) (c * f))
    {Λ : K →ₗ[k] k} (hG : aux_sym_8606 t Λ) :
    ∃ s : K, ∀ b ∈ aux_sym_354 k t, aux_sym_9603 (k := k) t (s * b) = Polynomial.aeval t (φ t Λ b) := by
  have aux_sym_9449 := aux_ne_zero_lem_633 ht
  let v := Module.finBasis k⟮t⟯ K
  choose c h_step_54585 hc0 h_step_51065 using fun i => h_step_45022 (v i)
  have hcF : ∀ i, c i ∈ k⟮t⟯ := fun i => algebra_adjoin_le_adjoin k {t} (h_step_54585 i)
  let w : _ → k⟮t⟯ := fun i => ⟨c i, hcF i⟩
  have hw : ∀ i, IsUnit (w i) :=
    fun i => isUnit_iff_ne_zero.2 (fun h => hc0 i (congrArg Subtype.val h))
  let e := v.isUnitSMul hw
  have he : ∀ i, (e i : K) = c i * v i := fun i => by
    simp only [e, Module.Basis.isUnitSMul_apply, Algebra.smul_def]; rfl
  have heB : ∀ i, e i ∈ aux_sym_354 k t := fun i => by rw [he]; exact h_step_51065 i
  let g : k[X] →ₐ[k] k⟮t⟯ := Polynomial.aeval (AdjoinSimple.gen k t)
  have hg : ∀ q, ((g q : k⟮t⟯) : K) = Polynomial.aeval t q :=
    fun q => by simp [g]
  let ψ : Module.Dual k⟮t⟯ K := e.constr k⟮t⟯ (fun i => g (φ t Λ (e i)))
  let s := ((Algebra.traceForm k⟮t⟯ K).toDual (traceForm_nondegenerate k⟮t⟯ K)).symm ψ
  have hs : ∀ z, Algebra.trace k⟮t⟯ K (s * z) = ψ z := fun z => by
    rw [← Algebra.traceForm_apply]
    exact LinearMap.BilinForm.apply_toDual_symm_apply ..
  refine ⟨s, fun b hb => ?_⟩
  obtain ⟨d, aux_sym_6653, hd⟩ := poly_aeval_ne_zero_of_finset_lem Finset.univ (fun i => e.repr b i)
  choose r hr using fun i => hd i (Finset.mem_univ i)
  have hgd : Polynomial.aeval t d ≠ 0 := fun h =>
    aux_sym_6653 ((injective_iff_map_eq_zero _).1 (transcendental_iff_injective.1 ht) d h)
  have aux_sym_6793 : Polynomial.aeval t d * b = ∑ i, Polynomial.aeval t (r i) * e i := by
    conv_lhs => rw [← e.sum_repr b]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, ← mul_assoc, ← hr i]
    rfl
  have h1 : g d • b = ∑ i, g (r i) • e i := by
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, hg]
    exact aux_sym_6793
  have aux_sym_4295 : g d * ψ b = g (d * φ t Λ b) := by
    calc g d * ψ b = ψ (g d • b) := by rw [map_smul, smul_eq_mul]
    _ = ∑ i, g (r i) * g (φ t Λ (e i)) := by
        rw [h1, map_sum]
        simp only [map_smul, smul_eq_mul, ψ, Module.Basis.constr_basis]
    _ = g (∑ i, r i * φ t Λ (e i)) := by simp only [map_sum, map_mul]
    _ = g (φ t Λ (∑ i, Polynomial.aeval t (r i) * e i)) := by
        rw [hG.aux_sym_39 _ _ (fun i => mul_mem (aeval_mem_lem_25 t _) (heB i))]
        simp only [hG.aeval_eq_of_poly_linear_map_lem aux_sym_9449 (heB _)]
    _ = g (d * φ t Λ b) := by rw [← aux_sym_6793, hG.aeval_eq_of_poly_linear_map_lem aux_sym_9449 hb]
  have h_step_3251 : ψ b = g (φ t Λ b) := by
    rw [map_mul] at aux_sym_4295
    refine mul_left_cancel₀ (fun h => hgd ?_) aux_sym_4295
    rw [← hg d, h]
    rfl
  rw [trace_eq_lem_77, hs, h_step_3251, hg]

lemma aeval_mem_of_poly_lem_7 {t : K} (aux_sym_9449 : t ≠ 0) {n : ℕ} {q : k[X]}
    (hq : ∀ j, n + 1 ≤ j → q.coeff j = 0) :
    t⁻¹ ^ n * Polynomial.aeval t q ∈ Algebra.adjoin k {t⁻¹} := by
  have aux_sym_8921 : q.natDegree < n + 1 := by
    have : q.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.2 fun j hj => hq j hj
    omega
  rw [aeval_eq_sum_range' aux_sym_8921, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun i hi => ?_
  have hi' : i ≤ n := by
    have := Finset.mem_range.1 hi
    omega
  have e : t⁻¹ ^ n * (q.coeff i • t ^ i) = q.coeff i • t⁻¹ ^ (n - i) := by
    rw [mul_smul_comm]
    congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi'
    rw [Nat.add_sub_cancel_left, pow_add, mul_comm (t⁻¹ ^ i) (t⁻¹ ^ m), mul_assoc, ← mul_pow,
      inv_mul_cancel₀ aux_sym_9449, one_pow, mul_one]
  rw [e]
  exact Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _) _

lemma surjective_of_submodule_lem {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K]
    (hM : ∀ f, f ∈ aux_sym_354 k t ⊔ aux_sym_354 k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ aux_sym_354 k t)
    (h_step_45022 : ∀ f : K, ∃ c ∈ Algebra.adjoin k {t}, c ≠ 0 ∧
      IsIntegral (Algebra.adjoin k {t}) (c * f))
    (h_step_52772 : ∀ b ∈ aux_sym_354 k t, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → t⁻¹ ^ m * b ∈ aux_sym_354 k t⁻¹)
    (N : Submodule k K) (hN : ∀ s ∈ N, AuxNs1177 k t s ∧ AuxNs1177 k t⁻¹ (t ^ 2 * s))
    (hN' : ∀ s, AuxNs1177 k t s ∧ AuxNs1177 k t⁻¹ (t ^ 2 * s) → s ∈ N) :
    Function.Surjective (Φ t ht N hN) := by
  intro l
  have aux_sym_9449 := aux_ne_zero_lem_633 ht
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend (l.comp (Submodule.mkQ _) :
    (aux_sym_354 k t ⊔ aux_sym_354 k t⁻¹).toSubmodule →ₗ[k] k)
  have h_step_33016 : ∀ x (hx : x ∈ aux_sym_354 k t ⊔ aux_sym_354 k t⁻¹),
      Λ x = l (Submodule.Quotient.mk ⟨x, hx⟩) := fun x hx => LinearMap.congr_fun hΛ ⟨x, hx⟩
  have hB0 : aux_sym_354 k t ≤ aux_sym_354 k t ⊔ aux_sym_354 k t⁻¹ := le_sup_left
  have hB1 : aux_sym_354 k t⁻¹ ≤ aux_sym_354 k t ⊔ aux_sym_354 k t⁻¹ := le_sup_right
  have hG : aux_sym_8606 t Λ := by
    refine ⟨fun b hb => ?_, fun b hb => ?_, h_step_52772⟩
    · rw [h_step_33016 b (hB0 hb), (Submodule.Quotient.mk_eq_zero _).2, map_zero]
      exact Submodule.mem_sup_left hb
    · rw [h_step_33016 b (hB1 hb), (Submodule.Quotient.mk_eq_zero _).2, map_zero]
      exact Submodule.mem_sup_right hb
  obtain ⟨s, hs⟩ := poly_aeval_eq_of_linear_map_lem ht h_step_45022 hG
  have hsN : s ∈ N := by
    apply hN'
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · rw [← trace_eq_lem_77, hs f hf]
      exact aeval_mem_adjoin_singleton k t
    · rw [trace_eq_lem_18]
      obtain ⟨n, hn⟩ := (hM f).1 (hB1 hf)
      have hn2 : t ^ (n + 2) * f ∈ aux_sym_354 k t := by
        rw [pow_add, mul_comm (t ^ n), mul_assoc]
        exact mul_mem (pow_mem (aux_mem_lem_952 t) 2) hn
      have h0 : t⁻¹ ^ n * t ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ aux_sym_9449, one_pow]
      have e1 : t ^ 2 * s * f = t⁻¹ ^ n * (s * (t ^ (n + 2) * f)) := by
        linear_combination (-(t ^ 2 * s * f)) * h0
      rw [e1, aux_eq_lem_7852 (aux_mem_lem_495 t n), hs _ hn2]
      refine aeval_mem_of_poly_lem_7 aux_sym_9449 fun j hj => ?_
      rw [hG.coeff hn2]
      apply hG.2.1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
      have h2 : t⁻¹ ^ (n + 2) * t ^ (n + 2) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ aux_sym_9449, one_pow]
      have e2 : t⁻¹ ^ (n + 1 + m + 1) * (t ^ (n + 2) * f) = t⁻¹ ^ m * f := by
        linear_combination (t⁻¹ ^ m * f) * h2
      rw [e2]
      exact mul_mem (pow_mem (aux_mem_lem_952 t⁻¹) m) hf
  refine ⟨⟨s, hsN⟩, ?_⟩
  ext ⟨x, hx⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, submodule_eq_lem_8, ← h_step_33016 x hx,
    aux_eq_lem_1670]
  obtain ⟨n, hn⟩ := (hM x).1 hx
  have hn1 : t ^ (n + 1) * x ∈ aux_sym_354 k t := by
    rw [pow_succ, mul_comm (t ^ n), mul_assoc]
    exact mul_mem (aux_mem_lem_952 t) hn
  have h1 : t⁻¹ ^ (n + 1) * t ^ (n + 1) = 1 := by rw [← mul_pow, inv_mul_cancel₀ aux_sym_9449, one_pow]
  have e1 : s * x = t⁻¹ ^ (n + 1) * (s * (t ^ (n + 1) * x)) := by
    linear_combination (-(s * x)) * h1
  rw [e1, aux_eq_lem_7852 (aux_mem_lem_495 t _), hs _ hn1, coeff_aeval_eq_of_poly_lem_6, hG.coeff hn1, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ aux_sym_9449, one_pow, one_mul]

end AuxNs3694

theorem AuxNs3694 : auxDef_4096 := by
  intro hE hS hSt k K _ _ _ _ h_step_28077 t N ht hN
  have hfin := (hS k K h_step_28077).1 t ht.1
  have := ht.2
  have aux_sym_446 := hE.closure k K t ht.1 hfin
  have hM := (hSt k K h_step_28077 t ht.1).2.2.1
  have h_step_52772 : ∀ b ∈ aux_sym_354 k t, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → t⁻¹ ^ m * b ∈ aux_sym_354 k t⁻¹ := by
    intro b hb
    obtain ⟨m₀, hm⟩ := Filter.eventually_atTop.1 (aux_sym_446.2.2.2.2 b hb)
    refine ⟨m₀, fun m hm' => ?_⟩
    have := ((aux_sym_446.2.2.2.1 m b).1 (hm m hm')).2
    rw [div_eq_mul_inv, mul_comm, ← inv_pow] at this
    exact this
  have hN1 : ∀ s ∈ N, AuxNs1177 k t s ∧ AuxNs1177 k t⁻¹ (t ^ 2 * s) := fun s hs => (hN s).1 hs
  exact ⟨LinearEquiv.ofBijective (AuxNs3694.Φ t ht.1 N hN1)
    ⟨AuxNs3694.injective_of_submodule_lem ht.1 hM aux_sym_446.2.2.1 N hN1,
      AuxNs3694.surjective_of_submodule_lem ht.1 hM aux_sym_446.2.2.1 h_step_52772 N hN1 fun s hs => (hN s).2 hs⟩⟩

end aux_sym_5167.AuxNs2369
