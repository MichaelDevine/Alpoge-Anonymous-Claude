module

public import Proofs.NumberField.NumberFieldPlaceIdeal15
public import Proofs.NumberField.NumberFieldIdealPrime6
public import Proofs.NumberField.NumberFieldPlaceFinrank80

@[expose] public section

namespace aux_sym_10207.NumberFieldIdealNs3

open Ideal NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
noncomputable def aux_sym_5859 (F : Ideal (𝓞 K) →* ℂ) (p : ℕ) : ℂ :=
  if h : ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, aux_sym_9833.idealPrimeDef_6 K P.1 = p then
    F h.choose.1
  else 0

theorem eq_of_ideal_complex_lem_9 (F : Ideal (𝓞 K) →* ℂ)
    (P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}) :
    aux_sym_5859 K F (aux_sym_9833.idealPrimeDef_6 K P.1) = F P.1 := by
  have h : ∃ Q : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      aux_sym_9833.idealPrimeDef_6 K Q.1 = aux_sym_9833.idealPrimeDef_6 K P.1 := ⟨P, rfl⟩
  rw [aux_sym_5859, dite_eq_left_of_eq_true (eq_true h), aux_sym_9833.aux_injective_lem_131 K h.choose_spec]

theorem ideal_ne_of_complex_lem_5 (F : Ideal (𝓞 K) →* ℂ) {p : ℕ}
    (h : aux_sym_5859 K F p ≠ 0) :
    ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, aux_sym_9833.idealPrimeDef_6 K P.1 = p := by
  by_contra hn
  exact h (by rw [aux_sym_5859, dite_eq_right_of_eq_false (eq_false hn)])

noncomputable def aux_sym_6018 (F : Ideal (𝓞 K) →* ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦ aux_sym_5859 K F p ^ k
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [mul_eq_zero, hm, hn, or_self, ↓reduceIte, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

theorem eq_of_ideal_prime_lem_3 (F : Ideal (𝓞 K) →* ℂ) {p : ℕ} (hp : p.Prime) :
    aux_sym_6018 K F p = aux_sym_5859 K F p := by
  simp [aux_sym_6018, hp.ne_zero, hp.factorization]

theorem aux_sym_4999 (F : Ideal (𝓞 K) →* ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    aux_sym_6018 K F (aux_sym_9833.idealProdDef K I) = F I := by
  conv_rhs =>
    rw [← associated_iff_eq.mp (prod_normalizedFactors (aux_sym_9833.ne_zero_of_ideal_lem K hI))]
  rw [aux_sym_9833.idealProdDef, map_multiset_prod, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun P hP ↦ ?_
  have hp := prime_of_normalized_factor P hP
  have h0 : P ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact hp.ne_zero
  simp only [Function.comp_apply]
  rw [eq_of_ideal_prime_lem_3 K F (aux_sym_9833.prime_of_ideal_lem K P),
    eq_of_ideal_complex_lem_9 K F ⟨P, Ideal.isPrime_of_prime hp, h0⟩]

theorem ideal_ne_of_complex_lem_3 (F : Ideal (𝓞 K) →* ℂ) (n : ℕ) (hn : aux_sym_6018 K F n ≠ 0) :
    ∃ I : {I : Ideal (𝓞 K) // I ≠ ⊥}, aux_sym_9833.idealProdDef K I.1 = n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd (map_zero _) hn
  | one => exact ⟨⟨⊤, top_ne_bot⟩, aux_sym_9833.aux_eq_lem_15207 K⟩
  | prime p hp =>
    obtain ⟨P, hP⟩ := ideal_ne_of_complex_lem_5 K F (eq_of_ideal_prime_lem_3 K F hp ▸ hn)
    exact ⟨⟨P.1, P.2.2⟩, (aux_sym_9833.eq_of_ideal_lem_9 K P.2.1 P.2.2).trans hP⟩
  | mul a b ha hb =>
    rw [map_mul, mul_ne_zero_iff] at hn
    obtain ⟨I, hI⟩ := ha hn.1
    obtain ⟨J, aux_sym_5952⟩ := hb hn.2
    refine ⟨⟨I.1 * J.1, fun h ↦ ?_⟩, ?_⟩
    · rcases Ideal.mul_eq_bot.mp h with h | h
      exacts [I.2 h, J.2 h]
    · rw [aux_sym_9833.eq_of_ideal_lem_108 K I.2 J.2, hI, aux_sym_5952]

theorem eq_zero_of_ideal_complex_lem (F : Ideal (𝓞 K) →* ℂ) (n : ℕ)
    (hn : n ∉ Set.range fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ aux_sym_9833.idealProdDef K I.1) :
    aux_sym_6018 K F n = 0 := by
  by_contra h
  obtain ⟨I, hI⟩ := ideal_ne_of_complex_lem_3 K F n h
  exact hn ⟨I, hI⟩

theorem norm_of_ideal_complex_lem (F : Ideal (𝓞 K) →* ℂ)
    (hF : Summable fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ‖F I.1‖) :
    Summable fun n ↦ ‖aux_sym_6018 K F n‖ := by
  rw [← (aux_sym_9833.ideal_ne_lem_12 K).summable_iff fun n hn ↦ by
    rw [eq_zero_of_ideal_complex_lem K F n hn, norm_zero]]
  refine hF.congr fun I ↦ ?_
  simp only [Function.comp_apply, aux_sym_4999 K F I.2]

theorem ideal_sum_ne_of_complex_lem (F : Ideal (𝓞 K) →* ℂ) :
    ∑' n, aux_sym_6018 K F n = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, F I.1 := by
  rw [← (aux_sym_9833.ideal_ne_lem_12 K).tsum_eq (f := fun n ↦ aux_sym_6018 K F n) fun n hn ↦ by
    by_contra h
    exact hn (eq_zero_of_ideal_complex_lem K F n h)]
  exact tsum_congr fun I ↦ aux_sym_4999 K F I.2

theorem ideal_complex_ne_lem (F : Ideal (𝓞 K) →* ℂ) :
    ∑' p : Nat.Primes, -Complex.log (1 - aux_sym_6018 K F p) =
      ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, -Complex.log (1 - F P.1) := by
  have hg : Function.Injective fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨aux_sym_9833.idealPrimeDef_6 K P.1, aux_sym_9833.prime_of_ideal_lem K P.1⟩ : Nat.Primes) := fun P Q h ↦
    Subtype.ext (aux_sym_9833.aux_injective_lem_131 K (congrArg Subtype.val h))
  refine Eq.trans (hg.tsum_eq (f := fun p : Nat.Primes ↦ -Complex.log (1 - aux_sym_6018 K F p))
    fun p hp ↦ ?_).symm ?_
  rotate_left
  · refine tsum_congr fun P ↦ ?_
    simp only
    rw [eq_of_ideal_prime_lem_3 K F (aux_sym_9833.prime_of_ideal_lem K P.1), eq_of_ideal_complex_lem_9]
  · have h1 : aux_sym_5859 K F p ≠ 0 := by
      intro h
      apply hp
      simp only
      rw [eq_of_ideal_prime_lem_3 K F p.2, h, sub_zero, Complex.log_one, neg_zero]
    obtain ⟨P, hP⟩ := ideal_ne_of_complex_lem_5 K F h1
    exact ⟨P, Subtype.ext hP⟩

theorem ideal_complex_ne_of_norm_lem (F : Ideal (𝓞 K) →* ℂ)
    (hF : Summable fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ‖F I.1‖) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, -Complex.log (1 - F P.1)) =
      ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, F I.1 := by
  rw [← ideal_complex_ne_lem K F,
    EulerProduct.exp_tsum_primes_log_eq_tsum (norm_of_ideal_complex_lem K F hF), ideal_sum_ne_of_complex_lem K F]

variable {K}

noncomputable def idealComplexDef_8 (c : aux_sym_851 K) (s : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := c.toFun I * (absNorm I : ℂ) ^ (-s)
  map_one' := by
    change c.toFun 1 * ((absNorm (1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) = 1
    rw [map_one, Nat.cast_one, Complex.one_cpow, mul_one, Ideal.one_eq_top, c.map_top]
  map_mul' I J := by
    change c.toFun (I * J) * ((absNorm (I * J) : ℕ) : ℂ) ^ (-s) =
      c.toFun I * (absNorm I : ℂ) ^ (-s) * (c.toFun J * (absNorm J : ℂ) ^ (-s))
    rw [c.map_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring

theorem complex_eq_of_ideal_lem_2 (c : aux_sym_851 K) (s : ℂ) (I : Ideal (𝓞 K)) :
    idealComplexDef_8 c s I = c.toFun I * (absNorm I : ℂ) ^ (-s) := rfl

theorem aux_sym_3061 (c : aux_sym_851 K) (s : ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ‖idealComplexDef_8 c s I‖ ≤ (absNorm I : ℝ) ^ (-s.re) := by
  rw [complex_eq_of_ideal_lem_2, norm_mul,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero fun h ↦ hI (absNorm_eq_zero_iff.mp h)),
    Complex.neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (c.norm_le_one I)

theorem norm_lt_of_ideal_complex_lem (c : aux_sym_851 K) {s : ℂ} (hs : 1 < s.re) {P : Ideal (𝓞 K)}
    (hP : P.IsPrime) (h0 : P ≠ ⊥) : ‖idealComplexDef_8 c s P‖ < 1 := by
  refine (aux_sym_3061 c s h0).trans_lt ?_
  have h2 := aux_sym_9833.aux_sym_4864 K hP h0
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < absNorm P))
    (by linarith)

theorem ideal_norm_ne_of_complex_lem (c : aux_sym_851 K) {s : ℂ} (hs : 1 < s.re) :
    Summable fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ‖idealComplexDef_8 c s I.1‖ :=
  (aux_sym_9833.ideal_lem_12 K hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun I ↦ aux_sym_3061 c s I.2

theorem ideal_coeff_ne_lem (c : aux_sym_851 K) {n : ℕ} (hn : n ≠ 0) :
    c.coeff n =
      ∑' y : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n}, c.toFun y.1.1 := by
  let e : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n} ≃
      {I : Ideal (𝓞 K) // absNorm I = n} :=
    { toFun := fun I ↦ ⟨I.1.1, I.2⟩
      invFun := fun I ↦ ⟨⟨I.1, aux_sym_9833.aux_sym_5052 K I.2 hn⟩, I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Eq.trans ?_ (e.tsum_eq fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦ c.toFun I.1).symm
  rw [tsum_eq_finsum (Set.toFinite _), aux_sym_851.coeff]
  exact (finsum_subtype_eq_finsum_cond (f := c.toFun) fun I ↦ absNorm I = n).symm

theorem ideal_sum_of_complex_lem (c : aux_sym_851 K) {s : ℂ} (hs : 1 < s.re) :
    c.complexCoeffDef s = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, idealComplexDef_8 c s I.1 := by
  have hsum := (ideal_norm_ne_of_complex_lem c hs).of_norm
  have h1 := ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦
    absNorm I.1).hasSum_iff.mpr hsum.hasSum).sigma fun n ↦ (Summable.of_finite).hasSum
  rw [← h1.tsum_eq, aux_sym_851.complexCoeffDef, LSeries]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hc : ∀ y : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n},
      idealComplexDef_8 c s ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦
        absNorm I.1) ⟨n, y⟩).1 = c.toFun y.1.1 * (n : ℂ) ^ (-s) := fun y ↦ by
    simp [Equiv.sigmaFiberEquiv, complex_eq_of_ideal_lem_2, y.2]
  simp only [Function.comp_def]
  simp_rw [hc]
  rw [tsum_mul_right, LSeries.term_def, if_neg hn, ideal_coeff_ne_lem c hn, Complex.cpow_neg,
    div_eq_mul_inv]

theorem ideal_complex_ne_lem_2 (c : aux_sym_851 K) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      -Complex.log (1 - idealComplexDef_8 c s P.1)) = c.complexCoeffDef s := by
  rw [ideal_complex_ne_of_norm_lem K (idealComplexDef_8 c s) (ideal_norm_ne_of_complex_lem c hs), ideal_sum_of_complex_lem c hs]

theorem complex_log_of_norm_lem {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ ↦ z ^ (j + 1) / ((j : ℂ) + 1)) (-Complex.log (1 - z)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hz)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero,
    sub_zero] at h
  convert h using 2 with j
  push_cast
  rfl

end aux_sym_10207.NumberFieldIdealNs3
