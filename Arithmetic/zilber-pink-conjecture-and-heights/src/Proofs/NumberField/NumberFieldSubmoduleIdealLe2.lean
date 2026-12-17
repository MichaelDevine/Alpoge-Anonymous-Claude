module
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.NumberField.NumberFieldSubmoduleIdealNe2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs6046

namespace NumberFieldSubmoduleNs
variable {R : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]

theorem le_of_ideal_lem_16 {I J : Ideal R} (hI : I ≠ ⊥)
    (h : ∀ 𝔯 : Ideal R, 𝔯.IsPrime → 𝔯 ≠ ⊥ → ∀ m : ℕ, I ≤ 𝔯 ^ m → J ≤ 𝔯 ^ m) : J ≤ I := by
  classical
  rcases eq_or_ne J ⊥ with rfl | aux_sym_5952
  · exact bot_le
  rw [← Ideal.dvd_iff_le, UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI aux_sym_5952,
    Multiset.le_iff_count]
  intro 𝔯
  by_cases h_step_2985 : 𝔯 ∈ UniqueFactorizationMonoid.normalizedFactors I
  · have hp : Prime 𝔯 := UniqueFactorizationMonoid.prime_of_normalized_factor 𝔯 h_step_2985
    have aux_sym_8859 := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hp.irreducible hI
    have h_step_38518 := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hp.irreducible aux_sym_5952
    rw [normalize_eq] at aux_sym_8859 h_step_38518
    have h1 : 𝔯 ^ (UniqueFactorizationMonoid.normalizedFactors I).count 𝔯 ∣ I :=
      pow_dvd_of_le_emultiplicity (by rw [aux_sym_8859])
    have h2 := h 𝔯 (Ideal.isPrime_of_prime hp) hp.ne_zero _ (Ideal.le_of_dvd h1)
    have h3 := le_emultiplicity_of_pow_dvd (Ideal.dvd_iff_le.2 h2)
    rw [h_step_38518] at h3
    exact_mod_cast h3
  · rw [Multiset.count_eq_zero.2 h_step_2985]
    exact Nat.zero_le _

theorem aux_iff_lem_122 {𝔯 : Ideal R} {x : R} {m : ℕ} :
    x ∈ 𝔯 ^ m ↔ (m : ℕ∞) ≤ emultiplicity 𝔯 (Ideal.span {x}) := by
  rw [← Ideal.dvd_span_singleton]
  exact ⟨le_emultiplicity_of_pow_dvd, pow_dvd_of_le_emultiplicity⟩

theorem of_ideal_prime_lem_3 {𝔯 : Ideal R} (h_step_2985 : Prime 𝔯) {x y : R} {a b : ℕ}
    (hx : x ∉ 𝔯 ^ (a + 1)) (hy : y ∉ 𝔯 ^ (b + 1)) : x * y ∉ 𝔯 ^ (a + b + 1) := by
  rw [aux_iff_lem_122] at hx hy ⊢
  rw [← Ideal.span_singleton_mul_span_singleton, emultiplicity_mul h_step_2985]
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

theorem sum_prod_mem_of_ideal_lem {ι : Type*} {𝔯 : Ideal R} (h_step_2985 : Prime 𝔯) (s : Finset ι) (f : ι → R) (o : ι → ℕ)
    (h : ∀ i ∈ s, f i ∉ 𝔯 ^ (o i + 1)) : ∏ i ∈ s, f i ∉ 𝔯 ^ (∑ i ∈ s, o i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, zero_add, pow_one]
    exact (Ideal.ne_top_iff_one 𝔯).1 (Ideal.isPrime_of_prime h_step_2985).ne_top
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact of_ideal_prime_lem_3 h_step_2985 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod_mem_lem_20 {ι : Type*} (𝔯 : Ideal R) (s : Finset ι) (f : ι → R) (o : ι → ℕ)
    (h : ∀ i ∈ s, f i ∈ 𝔯 ^ o i) : ∏ i ∈ s, f i ∈ 𝔯 ^ (∑ i ∈ s, o i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Ideal.mul_mem_mul (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod_le_lem_45 {ι : Type*} (𝔯 : Ideal R) (s : Finset ι) (Q : ι → Ideal R) (o : ι → ℕ)
    (h : ∀ i ∈ s, Q i ≤ 𝔯 ^ o i) : ∏ i ∈ s, Q i ≤ 𝔯 ^ (∑ i ∈ s, o i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Ideal.mul_mono (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end NumberFieldSubmoduleNs

open NumberFieldSubmoduleNs

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

theorem ideal_finset_le_lem_5 (q₀ : Nat.Primes) (e n : ℕ) (π : ℕ → 𝓞 L) (h_step_16439 h_step_41492 : Ideal (𝓞 L))
    (h₀ : Ideal.absNorm h_step_16439 = q₀) (h₁ : Ideal.absNorm h_step_41492 = q₀) (he : 1 ≤ e) (hn : 1 ≤ n)
    (hπ₀ : π 0 ∈ h_step_16439 ∧ π 0 ∉ h_step_16439 ^ 2) (hπ₁ : ∀ k, 1 ≤ k → k < n → π k ∈ h_step_41492 ∧ π k ∉ h_step_41492 ^ 2)
    (h_step_36802 : ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ h_step_16439 → π 0 ∉ 𝔯)
    (h_step_2649 : ∀ k, 1 ≤ k → k < n → ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ h_step_41492 →
      π k ∉ 𝔯) :
    Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range n,
        (((q₀ : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k n, π j,
      (((q₀ : ℕ) : 𝓞 L) ^ (2 * e)) ^ n}) ≤ (q₀ : ℕ) ^ n := by
  classical
  set s : 𝓞 L := ((q₀ : ℕ) : 𝓞 L) ^ (2 * e) with hs
  set f : ℕ → 𝓞 L := fun k => s ^ k * ∏ j ∈ Finset.Ico k n, π j with hf
  set Q : ℕ → Ideal (𝓞 L) := fun j => if j = 0 then h_step_16439 else h_step_41492 with hQ
  have hmem : ∀ j < n, π j ∈ Q j ∧ π j ∉ Q j ^ 2 := by
    intro j hj
    by_cases h : j = 0
    · subst h; simpa [Q] using hπ₀
    · simpa [Q, h] using hπ₁ j (Nat.one_le_iff_ne_zero.2 h) hj
  have hout : ∀ j < n, ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ Q j → π j ∉ 𝔯 := by
    intro j hj 𝔯 h1 h2 h3
    by_cases h : j = 0
    · subst h; exact h_step_36802 𝔯 h1 h2 (by simpa [Q] using h3)
    · exact h_step_2649 j (Nat.one_le_iff_ne_zero.2 h) hj 𝔯 h1 h2 (by simpa [Q, h] using h3)
  have aux_sym_5952 : Ideal.absNorm (∏ j ∈ Finset.range n, Q j) = (q₀ : ℕ) ^ n := by
    rw [map_prod, Finset.prod_congr rfl (g := fun _ => (q₀ : ℕ)) (fun j _ => by
      by_cases h : j = 0 <;> simp [Q, h, h₀, h₁])]
    simp
  have aux_sym_2439 : ((q₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 q₀.prop.ne_zero
  have h_step_34360 : s ^ n ∈ Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} :=
    Ideal.subset_span (by simp)
  have h_step_33701 : ∑ k ∈ Finset.range n, f k ∈ Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} :=
    Ideal.subset_span (by simp)
  have hI : Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at h_step_34360
    exact pow_ne_zero _ (pow_ne_zero _ aux_sym_2439) h_step_34360
  have hle : ∏ j ∈ Finset.range n, Q j ≤ Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} := by
    refine le_of_ideal_lem_16 hI fun 𝔯 h_step_2985 aux_sym_8036 m hm => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    have hp : Prime 𝔯 := Ideal.prime_of_isPrime aux_sym_8036 h_step_2985
    have h_step_34500 : s ^ n ∈ 𝔯 := Ideal.pow_le_self hm0.ne' (hm h_step_34360)
    have hqr : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 := h_step_2985.mem_of_pow_mem _ (h_step_2985.mem_of_pow_mem _ h_step_34500)
    set o : ℕ → ℕ := fun j => if 𝔯 = Q j then 1 else 0 with ho
    have h_step_6791 : ∀ j, o j ≤ 1 := fun j => by by_cases h : 𝔯 = Q j <;> simp [o, h]
    have aux_sym_7472 : ∀ j < n, π j ∈ 𝔯 ^ o j := fun j hj => by
      by_cases h : 𝔯 = Q j
      · rw [show o j = 1 from if_pos h, pow_one, h]; exact (hmem j hj).1
      · rw [show o j = 0 from if_neg h, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    have hnot : ∀ j < n, π j ∉ 𝔯 ^ (o j + 1) := fun j hj => by
      by_cases h : 𝔯 = Q j
      · rw [show o j = 1 from if_pos h, h]; exact (hmem j hj).2
      · rw [show o j = 0 from if_neg h, zero_add, pow_one]; exact hout j hj 𝔯 h_step_2985 hqr h
    have h_step_12739 : ∀ j, Q j ≤ 𝔯 ^ o j := fun j => by
      by_cases h : 𝔯 = Q j
      · rw [show o j = 1 from if_pos h, pow_one, h]
      · rw [show o j = 0 from if_neg h, pow_zero, Ideal.one_eq_top]; exact le_top
    set V := ∑ j ∈ Finset.range n, o j with hV
    have h_step_12338 : ∀ k ∈ (Finset.range n).erase 0, f k ∈ 𝔯 ^ (V + 1) := by
      intro k hk
      have aux_sym_6640 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Finset.ne_of_mem_erase hk)
      have aux_sym_11025 : k < n := Finset.mem_range.1 (Finset.mem_of_mem_erase hk)
      have hsk : s ^ k ∈ 𝔯 ^ (2 * e * k) := by
        rw [hs, ← pow_mul]; exact Ideal.pow_mem_pow hqr _
      have hP : ∏ j ∈ Finset.Ico k n, π j ∈ 𝔯 ^ (∑ j ∈ Finset.Ico k n, o j) :=
        prod_mem_lem_20 _ _ _ _ fun j hj => aux_sym_7472 j (Finset.mem_Ico.1 hj).2
      have hsum : ∑ j ∈ Finset.range k, o j + ∑ j ∈ Finset.Ico k n, o j = V :=
        Finset.sum_range_add_sum_Ico _ aux_sym_11025.le
      have hk : ∑ j ∈ Finset.range k, o j ≤ k := by
        calc ∑ j ∈ Finset.range k, o j ≤ ∑ _j ∈ Finset.range k, 1 := Finset.sum_le_sum fun j _ => h_step_6791 j
          _ = k := by simp
      have h_step_44514 : k + 1 ≤ 2 * e * k := by
        have := Nat.mul_le_mul_right k he
        rw [one_mul] at this
        nlinarith
      refine Ideal.pow_le_pow_right (show V + 1 ≤ 2 * e * k + ∑ j ∈ Finset.Ico k n, o j by omega) ?_
      rw [pow_add]
      exact Ideal.mul_mem_mul hsk hP
    have h_step_25696 : m ≤ V := by
      by_contra hlt
      push_neg at hlt
      have hbe : ∑ k ∈ Finset.range n, f k ∈ 𝔯 ^ (V + 1) := Ideal.pow_le_pow_right hlt (hm h_step_33701)
      have h_step_12352 : ∑ k ∈ (Finset.range n).erase 0, f k ∈ 𝔯 ^ (V + 1) := Ideal.sum_mem _ h_step_12338
      have h0 : f 0 ∈ 𝔯 ^ (V + 1) := by
        have := Ideal.sub_mem _ hbe h_step_12352
        rwa [← Finset.add_sum_erase _ f (Finset.mem_range.2 hn), add_sub_cancel_right] at this
      apply sum_prod_mem_of_ideal_lem hp (Finset.range n) π o (fun j hj => hnot j (Finset.mem_range.1 hj))
      have aux_sym_706 : f 0 = ∏ j ∈ Finset.range n, π j := by
        rw [hf]; simp only [pow_zero, one_mul]; rw [Finset.range_eq_Ico]
      rwa [aux_sym_706] at h0
    calc ∏ j ∈ Finset.range n, Q j ≤ 𝔯 ^ V := prod_le_lem_45 _ _ _ _ fun j _ => h_step_12739 j
      _ ≤ 𝔯 ^ m := Ideal.pow_le_pow_right h_step_25696
  have hdvd : Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n}) ∣ (q₀ : ℕ) ^ n := by
    rw [← aux_sym_5952]; exact map_dvd _ (Ideal.dvd_iff_le.2 hle)
  exact Nat.le_of_dvd (pow_pos q₀.prop.pos _) hdvd

theorem aux_lem_17985 (b : Module.Basis D ℤ (𝓞 L)) (q₀ : Nat.Primes) (𝔮 : Ideal (𝓞 L)) (h_step_48357 : 𝔮.IsPrime)
    (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      (∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯) ∧
      finsetDef_86 b π < (q₀ : ℕ) ^ 2 := by
  obtain ⟨π, h1, h2, h3⟩ := NumberFieldSubmoduleNs3.aux_lem_22089 q₀ 𝔮 h_step_48357 hq
  haveI : NeZero ((q₀ : ℕ) ^ 2) := ⟨pow_ne_zero _ q₀.prop.ne_zero⟩
  set π' := aux_sym_1850 b (zmodDef_268 b ((q₀ : ℕ) ^ 2) π)
  have hd : π - π' ∈ Ideal.span {(((q₀ : ℕ) ^ 2 : ℕ) : 𝓞 L)} := by
    rw [← aux_iff_lem_1756 b, ← aux_eq_lem_477 b, map_sub, aux_eq_lem_477, aux_eq_lem_477, aux_eq_lem_2846, sub_self]
  have h_step_2288 : ∀ K : Ideal (𝓞 L), ((q₀ : ℕ) : 𝓞 L) ^ 2 ∈ K → π - π' ∈ K := fun K hK =>
    (Ideal.span_singleton_le_iff_mem K).2 (by rw [Nat.cast_pow]; exact hK) hd
  have aux_sym_5010 : ((q₀ : ℕ) : 𝓞 L) ^ 2 ∈ 𝔮 ^ 2 := Ideal.pow_mem_pow hq 2
  have hπ' : π' = π - (π - π') := by ring
  refine ⟨π', ?_, ?_, ?_, aux_lt_lem_1163 b _⟩
  · rw [hπ']; exact 𝔮.sub_mem h1 (Ideal.pow_le_self two_ne_zero (h_step_2288 _ aux_sym_5010))
  · intro h; exact h2 (by rw [show π = π' + (π - π') by ring]; exact Ideal.add_mem _ h (h_step_2288 _ aux_sym_5010))
  · intro 𝔯 hr hqr aux_sym_8036 h
    exact h3 𝔯 hr hqr aux_sym_8036 (by
      rw [show π = π' + (π - π') by ring]
      exact Ideal.add_mem _ h (h_step_2288 _ (Ideal.pow_le_self two_ne_zero (Ideal.pow_mem_pow hqr 2))))

theorem number_field_ideal_le_lem {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : AuxNs2825 b c) (q₀ : Nat.Primes)
    (𝔮 : Ideal (𝓞 L)) (h_step_48357 : 𝔮.IsPrime) (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      (∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯) ∧
      NumberField.house (π : L) ≤ c ^ 2 * ((q₀ : ℕ) : ℝ) ^ 2 := by
  obtain ⟨π, h1, h2, h3, h4⟩ := aux_lem_17985 b q₀ 𝔮 h_step_48357 hq
  refine ⟨π, h1, h2, h3, (hb.number_field_le_lem π).trans ?_⟩
  have : (finsetDef_86 b π : ℝ) ≤ ((q₀ : ℕ) : ℝ) ^ 2 := by exact_mod_cast h4.le
  exact mul_le_mul_of_nonneg_left this (sq_nonneg c)

end aux_sym_9833.Field.AuxNs6046
