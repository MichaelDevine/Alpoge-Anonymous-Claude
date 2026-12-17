module

public import Proofs.NumberField.NumberFieldIdealComplexEq
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

@[expose] public section

namespace aux_sym_9833

open Filter Ideal NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

theorem aux_lem_7844 : Countable (𝓞 K) :=
  (Module.Free.chooseBasis ℤ (𝓞 K)).equivFun.toEquiv.injective.countable

theorem ideal_lem_16 : Countable (Ideal (𝓞 K)) := by
  have := aux_lem_7844 K
  refine Function.Surjective.countable
    (f := fun s : Finset (𝓞 K) ↦ Ideal.span (s : Set (𝓞 K))) fun I ↦ ?_
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  exact ⟨s, hs⟩

noncomputable def idealDef_82 : Ideal (𝓞 K) → ℕ :=
  (@exists_injective_nat _ (ideal_lem_16 K)).choose

theorem aux_injective_lem_87 : Function.Injective (idealDef_82 K) :=
  (@exists_injective_nat _ (ideal_lem_16 K)).choose_spec

noncomputable def idealPrimeDef_6 (I : Ideal (𝓞 K)) : ℕ :=
  Nat.nth Nat.Prime (idealDef_82 K I)

theorem aux_injective_lem_131 : Function.Injective (idealPrimeDef_6 K) :=
  (Nat.nth_injective Nat.infinite_setOfPred_prime).comp (aux_injective_lem_87 K)

theorem prime_of_ideal_lem (I : Ideal (𝓞 K)) : (idealPrimeDef_6 K I).Prime :=
  Nat.prime_nth_prime _

noncomputable def idealProdDef (I : Ideal (𝓞 K)) : ℕ :=
  ((normalizedFactors I).map (idealPrimeDef_6 K)).prod

omit [NumberField K] in
theorem ne_zero_of_ideal_lem {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : I ≠ 0 := by
  rwa [Ideal.zero_eq_bot]

theorem eq_of_ideal_lem_108 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (aux_sym_5952 : J ≠ ⊥) :
    idealProdDef K (I * J) = idealProdDef K I * idealProdDef K J := by
  simp [idealProdDef, normalizedFactors_mul (ne_zero_of_ideal_lem K hI) (ne_zero_of_ideal_lem K aux_sym_5952)]

theorem eq_of_ideal_lem_9 {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    idealProdDef K P = idealPrimeDef_6 K P := by
  simp [idealProdDef, normalizedFactors_irreducible (Ideal.prime_of_isPrime h0 hP).irreducible]

theorem aux_eq_lem_15207 : idealProdDef K ⊤ = 1 := by
  simp [idealProdDef, ← Ideal.one_eq_top, normalizedFactors_one]

theorem eq_of_ideal_lem_10 (I : Ideal (𝓞 K)) :
    normalizedFactors (idealProdDef K I) = (normalizedFactors I).map (idealPrimeDef_6 K) :=
  normalizedFactors_prod_of_prime fun p hp ↦ by
    obtain ⟨P, -, rfl⟩ := Multiset.mem_map.1 hp
    exact (prime_of_ideal_lem K P).prime

theorem ideal_ne_lem_12 : Function.Injective
    (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ idealProdDef K I.1) := by
  intro I J h
  have h1 := congrArg normalizedFactors h
  simp only [eq_of_ideal_lem_10] at h1
  have h2 := Multiset.map_injective (aux_injective_lem_131 K) h1
  refine Subtype.ext ?_
  rw [← associated_iff_eq.mp (prod_normalizedFactors (ne_zero_of_ideal_lem K I.2)),
    ← associated_iff_eq.mp (prod_normalizedFactors (ne_zero_of_ideal_lem K J.2)), h2]

open scoped Classical in
noncomputable def aux_sym_9944 (w : ℂ) (p : ℕ) : ℂ :=
  if h : ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, idealPrimeDef_6 K P.1 = p then
    (absNorm h.choose.1 : ℂ) ^ (-w)
  else 0

theorem complex_eq_of_ideal_lem (w : ℂ) (P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}) :
    aux_sym_9944 K w (idealPrimeDef_6 K P.1) = (absNorm P.1 : ℂ) ^ (-w) := by
  have h : ∃ Q : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, idealPrimeDef_6 K Q.1 = idealPrimeDef_6 K P.1 :=
    ⟨P, rfl⟩
  rw [aux_sym_9944, dite_eq_left_of_eq_true (eq_true h), aux_injective_lem_131 K h.choose_spec]

theorem ideal_ne_of_complex_lem {w : ℂ} {p : ℕ} (h : aux_sym_9944 K w p ≠ 0) :
    ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, idealPrimeDef_6 K P.1 = p := by
  by_contra hn
  exact h (by rw [aux_sym_9944, dite_eq_right_of_eq_false (eq_false hn)])

noncomputable def aux_sym_6288 (w : ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦ aux_sym_9944 K w p ^ k
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [mul_eq_zero, hm, hn, or_self, ↓reduceIte, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

theorem eq_of_prime_complex_lem_5 (w : ℂ) {p : ℕ} (hp : p.Prime) :
    aux_sym_6288 K w p = aux_sym_9944 K w p := by
  simp [aux_sym_6288, hp.ne_zero, hp.factorization]

noncomputable def aux_decl_661 (w : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := (absNorm I : ℂ) ^ (-w)
  map_one' := by simp
  map_mul' I J := by simp [map_mul, Complex.natCast_mul_natCast_cpow]

theorem aux_sym_1178 (w : ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    aux_sym_6288 K w (idealProdDef K I) = (absNorm I : ℂ) ^ (-w) := by
  have h1 : (absNorm I : ℂ) ^ (-w) = aux_decl_661 K w I := rfl
  conv_rhs => rw [h1, ← associated_iff_eq.mp (prod_normalizedFactors (ne_zero_of_ideal_lem K hI))]
  rw [idealProdDef, map_multiset_prod, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun P hP ↦ ?_
  have hp := prime_of_normalized_factor P hP
  have h0 : P ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact hp.ne_zero
  simp only [Function.comp_apply]
  rw [eq_of_prime_complex_lem_5 K w (prime_of_ideal_lem K P),
    complex_eq_of_ideal_lem K w ⟨P, Ideal.isPrime_of_prime hp, h0⟩]
  rfl

theorem ideal_ne_of_complex_lem_3 (w : ℂ) (n : ℕ) (hn : aux_sym_6288 K w n ≠ 0) :
    ∃ I : {I : Ideal (𝓞 K) // I ≠ ⊥}, idealProdDef K I.1 = n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd (map_zero _) hn
  | one => exact ⟨⟨⊤, top_ne_bot⟩, aux_eq_lem_15207 K⟩
  | prime p hp =>
    obtain ⟨P, hP⟩ := ideal_ne_of_complex_lem K (eq_of_prime_complex_lem_5 K w hp ▸ hn)
    exact ⟨⟨P.1, P.2.2⟩, (eq_of_ideal_lem_9 K P.2.1 P.2.2).trans hP⟩
  | mul a b ha hb =>
    rw [map_mul, mul_ne_zero_iff] at hn
    obtain ⟨I, hI⟩ := ha hn.1
    obtain ⟨J, aux_sym_5952⟩ := hb hn.2
    refine ⟨⟨I.1 * J.1, fun h ↦ ?_⟩, ?_⟩
    · rcases Ideal.mul_eq_bot.mp h with h | h
      exacts [I.2 h, J.2 h]
    · rw [eq_of_ideal_lem_108 K I.2 J.2, hI, aux_sym_5952]

theorem eq_zero_of_ideal_complex_lem_2 (w : ℂ) (n : ℕ)
    (hn : n ∉ Set.range fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ idealProdDef K I.1) :
    aux_sym_6288 K w n = 0 := by
  by_contra h
  obtain ⟨I, hI⟩ := ideal_ne_of_complex_lem_3 K w n h
  exact hn ⟨I, hI⟩

theorem norm_of_complex_lem_2 {w : ℂ} (hw : 1 < w.re) :
    Summable fun n ↦ ‖aux_sym_6288 K w n‖ := by
  rw [← (ideal_ne_lem_12 K).summable_iff fun n hn ↦ by
    rw [eq_zero_of_ideal_complex_lem_2 K w n hn, norm_zero]]
  refine (ideal_lem_12 K hw).congr fun I ↦ ?_
  simp only [Function.comp_apply, aux_sym_1178 K w I.2]
  rw [Complex.norm_natCast_cpow_of_pos (aux_lt_lem_892 K I), Complex.neg_re]

theorem ideal_complex_ne_lem_4 (w : ℂ) :
    ∑' n, aux_sym_6288 K w n = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (absNorm I.1 : ℂ) ^ (-w) := by
  rw [← (ideal_ne_lem_12 K).tsum_eq (f := fun n ↦ aux_sym_6288 K w n) fun n hn ↦ by
    by_contra h
    exact hn (eq_zero_of_ideal_complex_lem_2 K w n h)]
  exact tsum_congr fun I ↦ aux_sym_1178 K w I.2

theorem ideal_complex_ne_lem_7 (w : ℂ) :
    ∑' p : Nat.Primes, -Complex.log (1 - aux_sym_6288 K w p) =
      ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
        -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w)) := by
  have hg : Function.Injective fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨idealPrimeDef_6 K P.1, prime_of_ideal_lem K P.1⟩ : Nat.Primes) := fun P Q h ↦
    Subtype.ext (aux_injective_lem_131 K (congrArg Subtype.val h))
  refine Eq.trans (hg.tsum_eq (f := fun p : Nat.Primes ↦ -Complex.log (1 - aux_sym_6288 K w p))
    fun p hp ↦ ?_).symm ?_
  rotate_left
  · refine tsum_congr fun P ↦ ?_
    simp only
    rw [eq_of_prime_complex_lem_5 K w (prime_of_ideal_lem K P.1), complex_eq_of_ideal_lem]
  · have h1 : aux_sym_9944 K w p ≠ 0 := by
      intro h
      apply hp
      simp only
      rw [eq_of_prime_complex_lem_5 K w p.2, h, sub_zero, Complex.log_one, neg_zero]
    obtain ⟨P, hP⟩ := ideal_ne_of_complex_lem K h1
    exact ⟨P, Subtype.ext hP⟩

theorem ideal_complex_ne_lem_5 {w : ℂ} (hw : 1 < w.re) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w))) = dedekindZeta K w := by
  rw [← ideal_complex_ne_lem_7 K w,
    EulerProduct.exp_tsum_primes_log_eq_tsum (norm_of_complex_lem_2 K hw), ideal_complex_ne_lem_4 K w,
    ideal_complex_ne_lem_3 K hw]

end aux_sym_9833
