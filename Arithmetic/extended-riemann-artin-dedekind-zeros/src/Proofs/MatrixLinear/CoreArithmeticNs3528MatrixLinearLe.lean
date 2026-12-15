module
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.MatrixLinear.MatrixLinearNs1962ArtinGaloisExists

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field.CoreArithmeticNs3528

namespace MatrixLinearNs200
variable {R : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]

theorem matrix_linear_le_of_ideal_prime_lem {I J : Ideal R} (hI : I ≠ ⊥)
    (h : ∀ 𝔯 : Ideal R, 𝔯.IsPrime → 𝔯 ≠ ⊥ → ∀ m : ℕ, I ≤ 𝔯 ^ m → J ≤ 𝔯 ^ m) : J ≤ I := by
  classical
  rcases eq_or_ne J ⊥ with rfl | matrix_eq_zero_lem_168
  · exact bot_le
  rw [← Ideal.dvd_iff_le, UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI matrix_eq_zero_lem_168,
    Multiset.le_iff_count]
  intro 𝔯
  by_cases h_mem_hyp_280 : 𝔯 ∈ UniqueFactorizationMonoid.normalizedFactors I
  · have hp : Prime 𝔯 := UniqueFactorizationMonoid.prime_of_normalized_factor 𝔯 h_mem_hyp_280
    have combinatoricsGraphDef_556 := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hp.irreducible hI
    have h_step_hyp_43616 := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hp.irreducible matrix_eq_zero_lem_168
    rw [normalize_eq] at combinatoricsGraphDef_556 h_step_hyp_43616
    have h1 : 𝔯 ^ (UniqueFactorizationMonoid.normalizedFactors I).count 𝔯 ∣ I :=
      pow_dvd_of_le_emultiplicity (by rw [combinatoricsGraphDef_556])
    have h2 := h 𝔯 (Ideal.isPrime_of_prime hp) hp.ne_zero _ (Ideal.le_of_dvd h1)
    have h3 := le_emultiplicity_of_pow_dvd (Ideal.dvd_iff_le.2 h2)
    rw [h_step_hyp_43616] at h3
    exact_mod_cast h3
  · rw [Multiset.count_eq_zero.2 h_mem_hyp_280]
    exact Nat.zero_le _

theorem poly_ideal_iff_lem {𝔯 : Ideal R} {x : R} {m : ℕ} :
    x ∈ 𝔯 ^ m ↔ (m : ℕ∞) ≤ emultiplicity 𝔯 (Ideal.span {x}) := by
  rw [← Ideal.dvd_span_singleton]
  exact ⟨le_emultiplicity_of_pow_dvd, pow_dvd_of_le_emultiplicity⟩

theorem matrix_linear_prop_of_ideal_prime_lem {𝔯 : Ideal R} (h_mem_hyp_280 : Prime 𝔯) {x y : R} {a b : ℕ}
    (hx : x ∉ 𝔯 ^ (a + 1)) (hy : y ∉ 𝔯 ^ (b + 1)) : x * y ∉ 𝔯 ^ (a + b + 1) := by
  rw [poly_ideal_iff_lem] at hx hy ⊢
  rw [← Ideal.span_singleton_mul_span_singleton, emultiplicity_mul h_mem_hyp_280]
  generalize emultiplicity 𝔯 (Ideal.span {x}) = u at hx ⊢
  generalize emultiplicity 𝔯 (Ideal.span {y}) = w at hy ⊢
  induction u using ENat.recTopCoe with
  | top => simp at hx
  | coe u =>
    induction w using ENat.recTopCoe with
    | top => simp at hy
    | coe w =>
      norm_cast at hx hy ⊢
      omega

theorem sum_prod_mem_of_ideal_prime_lem {ι : Type*} {𝔯 : Ideal R} (h_mem_hyp_280 : Prime 𝔯) (s : Finset ι) (f : ι → R) (o : ι → ℕ)
    (h : ∀ i ∈ s, f i ∉ 𝔯 ^ (o i + 1)) : ∏ i ∈ s, f i ∉ 𝔯 ^ (∑ i ∈ s, o i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, zero_add, pow_one]
    exact (Ideal.ne_top_iff_one 𝔯).1 (Ideal.isPrime_of_prime h_mem_hyp_280).ne_top
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact matrix_linear_prop_of_ideal_prime_lem h_mem_hyp_280 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem submodule_abs_prod_le_lem {ι : Type*} (𝔯 : Ideal R) (s : Finset ι) (f : ι → R) (o : ι → ℕ)
    (h : ∀ i ∈ s, f i ∈ 𝔯 ^ o i) : ∏ i ∈ s, f i ∈ 𝔯 ^ (∑ i ∈ s, o i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Ideal.mul_mem_mul (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod_le_lem_188 {ι : Type*} (𝔯 : Ideal R) (s : Finset ι) (Q : ι → Ideal R) (o : ι → ℕ)
    (h : ∀ i ∈ s, Q i ≤ 𝔯 ^ o i) : ∏ i ∈ s, Q i ≤ 𝔯 ^ (∑ i ∈ s, o i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Ideal.mul_mono (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end MatrixLinearNs200

open MatrixLinearNs200

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

theorem matrix_linear_prop_of_ideal_norm_ideal_lem_2 (q₀ : Nat.Primes) (e n : ℕ) (π : ℕ → 𝓞 L) (h_step_hyp_18608 h_ideal_hyp_114 : Ideal (𝓞 L))
    (h₀ : Ideal.absNorm h_step_hyp_18608 = q₀) (h₁ : Ideal.absNorm h_ideal_hyp_114 = q₀) (he : 1 ≤ e) (hn : 1 ≤ n)
    (hπ₀ : π 0 ∈ h_step_hyp_18608 ∧ π 0 ∉ h_step_hyp_18608 ^ 2) (hπ₁ : ∀ k, 1 ≤ k → k < n → π k ∈ h_ideal_hyp_114 ∧ π k ∉ h_ideal_hyp_114 ^ 2)
    (h_step_hyp_41716 : ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ h_step_hyp_18608 → π 0 ∉ 𝔯)
    (h_le_hyp_712 : ∀ k, 1 ≤ k → k < n → ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ h_ideal_hyp_114 →
      π k ∉ 𝔯) :
    Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range n,
        (((q₀ : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k n, π j,
      (((q₀ : ℕ) : 𝓞 L) ^ (2 * e)) ^ n}) ≤ (q₀ : ℕ) ^ n := by
  classical
  set s : 𝓞 L := ((q₀ : ℕ) : 𝓞 L) ^ (2 * e) with hs
  set f : ℕ → 𝓞 L := fun k => s ^ k * ∏ j ∈ Finset.Ico k n, π j with hf
  set Q : ℕ → Ideal (𝓞 L) := fun j => if j = 0 then h_step_hyp_18608 else h_ideal_hyp_114 with hQ
  have hmem : ∀ j < n, π j ∈ Q j ∧ π j ∉ Q j ^ 2 := by
    intro j hj
    by_cases h : j = 0
    · subst h; simpa [Q] using hπ₀
    · simpa [Q, h] using hπ₁ j (Nat.one_le_iff_ne_zero.2 h) hj
  have hout : ∀ j < n, ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ Q j → π j ∉ 𝔯 := by
    intro j hj 𝔯 h1 h2 h3
    by_cases h : j = 0
    · subst h; exact h_step_hyp_41716 𝔯 h1 h2 (by simpa [Q] using h3)
    · exact h_le_hyp_712 j (Nat.one_le_iff_ne_zero.2 h) hj 𝔯 h1 h2 (by simpa [Q, h] using h3)
  have matrix_eq_zero_lem_168 : Ideal.absNorm (∏ j ∈ Finset.range n, Q j) = (q₀ : ℕ) ^ n := by
    rw [map_prod, Finset.prod_congr rfl (g := fun _ => (q₀ : ℕ)) (fun j _ => by
      by_cases h : j = 0 <;> simp [Q, h, h₀, h₁])]
    simp
  have polynomial_rings_eq_lem_1442 : ((q₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 q₀.prop.ne_zero
  have h_mem_hyp_2668 : s ^ n ∈ Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} :=
    Ideal.subset_span (by simp)
  have h_exists_hyp_286 : ∑ k ∈ Finset.range n, f k ∈ Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} :=
    Ideal.subset_span (by simp)
  have hI : Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at h_mem_hyp_2668
    exact pow_ne_zero _ (pow_ne_zero _ polynomial_rings_eq_lem_1442) h_mem_hyp_2668
  have hle : ∏ j ∈ Finset.range n, Q j ≤ Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} := by
    refine matrix_linear_le_of_ideal_prime_lem hI fun 𝔯 h_mem_hyp_280 coeff_ne_zero_of_val_lem m hm => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    have hp : Prime 𝔯 := Ideal.prime_of_isPrime coeff_ne_zero_of_val_lem h_mem_hyp_280
    have h_step_hyp_39036 : s ^ n ∈ 𝔯 := Ideal.pow_le_self hm0.ne' (hm h_mem_hyp_2668)
    have hqr : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 := h_mem_hyp_280.mem_of_pow_mem _ (h_mem_hyp_280.mem_of_pow_mem _ h_step_hyp_39036)
    set o : ℕ → ℕ := fun j => if 𝔯 = Q j then 1 else 0 with ho
    have h_le_hyp_1830 : ∀ j, o j ≤ 1 := fun j => by by_cases h : 𝔯 = Q j <;> simp [o, h]
    have core_arithmetic_prop_lem_2620 : ∀ j < n, π j ∈ 𝔯 ^ o j := fun j hj => by
      by_cases h : 𝔯 = Q j
      · rw [show o j = 1 from if_pos h, pow_one, h]; exact (hmem j hj).1
      · rw [show o j = 0 from if_neg h, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    have hnot : ∀ j < n, π j ∉ 𝔯 ^ (o j + 1) := fun j hj => by
      by_cases h : 𝔯 = Q j
      · rw [show o j = 1 from if_pos h, h]; exact (hmem j hj).2
      · rw [show o j = 0 from if_neg h, zero_add, pow_one]; exact hout j hj 𝔯 h_mem_hyp_280 hqr h
    have h_mem_hyp_1032 : ∀ j, Q j ≤ 𝔯 ^ o j := fun j => by
      by_cases h : 𝔯 = Q j
      · rw [show o j = 1 from if_pos h, pow_one, h]
      · rw [show o j = 0 from if_neg h, pow_zero, Ideal.one_eq_top]; exact le_top
    set V := ∑ j ∈ Finset.range n, o j with hV
    have h_abs_hyp_36 : ∀ k ∈ (Finset.range n).erase 0, f k ∈ 𝔯 ^ (V + 1) := by
      intro k hk
      have schemes_curves_mem_lem_272 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Finset.ne_of_mem_erase hk)
      have matrix_linear_eq_lem_14132 : k < n := Finset.mem_range.1 (Finset.mem_of_mem_erase hk)
      have hsk : s ^ k ∈ 𝔯 ^ (2 * e * k) := by
        rw [hs, ← pow_mul]; exact Ideal.pow_mem_pow hqr _
      have hP : ∏ j ∈ Finset.Ico k n, π j ∈ 𝔯 ^ (∑ j ∈ Finset.Ico k n, o j) :=
        submodule_abs_prod_le_lem _ _ _ _ fun j hj => core_arithmetic_prop_lem_2620 j (Finset.mem_Ico.1 hj).2
      have hsum : ∑ j ∈ Finset.range k, o j + ∑ j ∈ Finset.Ico k n, o j = V :=
        Finset.sum_range_add_sum_Ico _ matrix_linear_eq_lem_14132.le
      have hk : ∑ j ∈ Finset.range k, o j ≤ k := by
        calc ∑ j ∈ Finset.range k, o j ≤ ∑ _j ∈ Finset.range k, 1 := Finset.sum_le_sum fun j _ => h_le_hyp_1830 j
          _ = k := by simp
      have h_le_hyp_12408 : k + 1 ≤ 2 * e * k := by
        have := Nat.mul_le_mul_right k he
        rw [one_mul] at this
        nlinarith
      refine Ideal.pow_le_pow_right (show V + 1 ≤ 2 * e * k + ∑ j ∈ Finset.Ico k n, o j by omega) ?_
      rw [pow_add]
      exact Ideal.mul_mem_mul hsk hP
    have h_supp_subset_hyp_12 : m ≤ V := by
      by_contra hlt
      push_neg at hlt
      have hbe : ∑ k ∈ Finset.range n, f k ∈ 𝔯 ^ (V + 1) := Ideal.pow_le_pow_right hlt (hm h_exists_hyp_286)
      have h_prod_mem_hyp_4 : ∑ k ∈ (Finset.range n).erase 0, f k ∈ 𝔯 ^ (V + 1) := Ideal.sum_mem _ h_abs_hyp_36
      have h0 : f 0 ∈ 𝔯 ^ (V + 1) := by
        have := Ideal.sub_mem _ hbe h_prod_mem_hyp_4
        rwa [← Finset.add_sum_erase _ f (Finset.mem_range.2 hn), add_sub_cancel_right] at this
      apply sum_prod_mem_of_ideal_prime_lem hp (Finset.range n) π o (fun j hj => hnot j (Finset.mem_range.1 hj))
      have core_arithmetic_eq_zero_lem_46 : f 0 = ∏ j ∈ Finset.range n, π j := by
        rw [hf]; simp only [pow_zero, one_mul]; rw [Finset.range_eq_Ico]
      rwa [core_arithmetic_eq_zero_lem_46] at h0
    calc ∏ j ∈ Finset.range n, Q j ≤ 𝔯 ^ V := prod_le_lem_188 _ _ _ _ fun j _ => h_mem_hyp_1032 j
      _ ≤ 𝔯 ^ m := Ideal.pow_le_pow_right h_supp_subset_hyp_12
  have hdvd : Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n}) ∣ (q₀ : ℕ) ^ n := by
    rw [← matrix_eq_zero_lem_168]; exact map_dvd _ (Ideal.dvd_iff_le.2 hle)
  exact Nat.le_of_dvd (pow_pos q₀.prop.pos _) hdvd

theorem witt_subspace_ne_zero_of_ideal_lem (b : Module.Basis D ℤ (𝓞 L)) (q₀ : Nat.Primes) (𝔮 : Ideal (𝓞 L)) (h_eq_hyp_8458 : 𝔮.IsPrime)
    (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      (∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯) ∧
      coreArithmeticDef_548 b π < (q₀ : ℕ) ^ 2 := by
  obtain ⟨π, h1, h2, h3⟩ := MatrixLinearNs1962.artin_galois_exists_lem_684 q₀ 𝔮 h_eq_hyp_8458 hq
  haveI : NeZero ((q₀ : ℕ) ^ 2) := ⟨pow_ne_zero _ q₀.prop.ne_zero⟩
  set π' := core_arithmetic_iff_lem_206 b (zmodDef_370 b ((q₀ : ℕ) ^ 2) π)
  have hd : π - π' ∈ Ideal.span {(((q₀ : ℕ) ^ 2 : ℕ) : 𝓞 L)} := by
    rw [← combinatorics_graph_eq_lem_5302 b, ← ideal_iff_lem_4 b, map_sub, ideal_iff_lem_4, ideal_iff_lem_4, zmod_eq_lem_198, sub_self]
  have h_det_mem_hyp : ∀ K : Ideal (𝓞 L), ((q₀ : ℕ) : 𝓞 L) ^ 2 ∈ K → π - π' ∈ K := fun K hK =>
    (Ideal.span_singleton_le_iff_mem K).2 (by rw [Nat.cast_pow]; exact hK) hd
  have norm_le_lem_540 : ((q₀ : ℕ) : 𝓞 L) ^ 2 ∈ 𝔮 ^ 2 := Ideal.pow_mem_pow hq 2
  have hπ' : π' = π - (π - π') := by ring
  refine ⟨π', ?_, ?_, ?_, core_arithmetic_lt_lem_790 b _⟩
  · rw [hπ']; exact 𝔮.sub_mem h1 (Ideal.pow_le_self two_ne_zero (h_det_mem_hyp _ norm_le_lem_540))
  · intro h; exact h2 (by rw [show π = π' + (π - π') by ring]; exact Ideal.add_mem _ h (h_det_mem_hyp _ norm_le_lem_540))
  · intro 𝔯 hr hqr coeff_ne_zero_of_val_lem h
    exact h3 𝔯 hr hqr coeff_ne_zero_of_val_lem (by
      rw [show π = π' + (π - π') by ring]
      exact Ideal.add_mem _ h (h_det_mem_hyp _ (Ideal.pow_le_self two_ne_zero (Ideal.pow_mem_pow hqr 2))))

theorem ideal_prime_ne_lem_12 {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : MatrixLinearBoxNs b c) (q₀ : Nat.Primes)
    (𝔮 : Ideal (𝓞 L)) (h_eq_hyp_8458 : 𝔮.IsPrime) (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      (∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯) ∧
      NumberField.house (π : L) ≤ c ^ 2 * ((q₀ : ℕ) : ℝ) ^ 2 := by
  obtain ⟨π, h1, h2, h3, h4⟩ := witt_subspace_ne_zero_of_ideal_lem b q₀ 𝔮 h_eq_hyp_8458 hq
  refine ⟨π, h1, h2, h3, (hb.core_arithmetic_le_lem_194 π).trans ?_⟩
  have : (coreArithmeticDef_548 b π : ℝ) ≤ ((q₀ : ℕ) : ℝ) ^ 2 := by exact_mod_cast h4.le
  exact mul_le_mul_of_nonneg_left this (sq_nonneg c)

end AnalyticZeroFree.Field.CoreArithmeticNs3528
