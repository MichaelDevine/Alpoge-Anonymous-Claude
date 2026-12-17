import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly141

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
noncomputable section

namespace aux_sym_6671.AuxNs64
open aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157

section h_step_43701
variable (V : ValuationSubring ℂ)

theorem complex_le_lem_23 (n : ℤ) : V.valuation (n : ℂ) ≤ 1 :=
  (V.valuation_le_one_iff _).2 (intCast_mem V n)

theorem complex_eq_of_prime_lem_2 {p : ℕ} (aux_sym_6589 : V.valuation (p : ℂ) < 1) (hp : p.Prime) (n : ℕ) (hn : ¬ p ∣ n) :
    V.valuation (n : ℂ) = 1 := by
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hn
  obtain ⟨x, y, hxy⟩ : IsCoprime (p : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.2 hc
  refine le_antisymm (by simpa using complex_le_lem_23 V n) ?_
  by_contra h
  push Not at h
  have h1 : ((x : ℂ) * (p : ℂ) + (y : ℂ) * (n : ℂ)) = 1 := by exact_mod_cast hxy
  have h2 : V.valuation ((x : ℂ) * (p : ℂ) + (y : ℂ) * (n : ℂ)) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      calc V.valuation (x : ℂ) * V.valuation (p : ℂ) ≤ 1 * V.valuation (p : ℂ) :=
            mul_le_mul_of_nonneg_right (complex_le_lem_23 V x) zero_le
        _ < 1 := by rw [one_mul]; exact aux_sym_6589
    · rw [map_mul]
      calc V.valuation (y : ℂ) * V.valuation (n : ℂ) ≤ 1 * V.valuation (n : ℂ) :=
            mul_le_mul_of_nonneg_right (complex_le_lem_23 V y) zero_le
        _ < 1 := by rw [one_mul]; exact h
  rw [h1, map_one] at h2
  exact lt_irrefl _ h2

theorem complex_eq_of_prime_lem_4 {p : ℕ} (aux_sym_6589 : V.valuation (p : ℂ) < 1) (hp : p.Prime) (n : ℕ) (hn : n ≠ 0) :
    ∃ e : ℕ, V.valuation (n : ℂ) = V.valuation (p : ℂ) ^ e := by
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  refine ⟨e, ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, complex_eq_of_prime_lem_2 V aux_sym_6589 hp n' hn', mul_one]

theorem complex_eq_of_prime_lem_16 {p : ℕ} (aux_sym_6589 : V.valuation (p : ℂ) < 1) (hp : p.Prime) (n : ℤ) (hn : n ≠ 0) :
    ∃ e : ℕ, V.valuation (n : ℂ) = V.valuation (p : ℂ) ^ e := by
  obtain ⟨e, he⟩ := complex_eq_of_prime_lem_4 V aux_sym_6589 hp n.natAbs (Int.natAbs_ne_zero.2 hn)
  refine ⟨e, ?_⟩
  rw [← he]
  rcases Int.natAbs_eq n with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

theorem complex_eq_of_prime_lem_14 {p : ℕ} (aux_sym_6589 : V.valuation (p : ℂ) < 1) (hp : p.Prime) (q : ℚ) (hq : q ≠ 0) :
    ∃ m : ℤ, V.valuation (q : ℂ) = V.valuation (p : ℂ) ^ m := by
  have h_step_40064 : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  obtain ⟨a, ha⟩ := complex_eq_of_prime_lem_16 V aux_sym_6589 hp q.num (Rat.num_ne_zero.2 hq)
  obtain ⟨b, hb⟩ := complex_eq_of_prime_lem_4 V aux_sym_6589 hp q.den q.den_nz
  refine ⟨(a : ℤ) - b, ?_⟩
  rw [Rat.cast_def, map_div₀, ha, hb, zpow_sub₀ h_step_40064, zpow_natCast, zpow_natCast]

theorem ne_zero_of_complex_finset_lem_2 {s : Finset ℕ} {f : ℕ → ℂ} (h0 : ∑ i ∈ s, f i = 0) (h1 : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ f i ≠ 0 ∧ V.valuation (f i) = V.valuation (f j) := by
  obtain ⟨k, hk, h_step_40333⟩ := h1
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => V.valuation (f i)) ⟨k, hk⟩
  have aux_sym_8036 : V.valuation (f i₀) ≠ 0 := by
    intro h
    have h' := hmax k hk
    rw [h] at h'
    exact h_step_40333 ((Valuation.zero_iff _).1 (le_antisymm h' zero_le))
  have h_step_12409 : f i₀ ≠ 0 := fun h => aux_sym_8036 (by rw [h, map_zero])
  have hex : ∃ j ∈ s.erase i₀, V.valuation (f j) = V.valuation (f i₀) := by
    by_contra hc
    push Not at hc
    have hlt : ∀ j ∈ s.erase i₀, V.valuation (f j) < V.valuation (f i₀) :=
      fun j hj => lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj)) (hc j hj)
    have hs := Valuation.map_sum_lt V.valuation aux_sym_8036 hlt
    rw [← Finset.add_sum_erase s f hi₀] at h0
    have he : ∑ j ∈ s.erase i₀, f j = - f i₀ := by linear_combination h0
    rw [he, Valuation.map_neg] at hs
    exact lt_irrefl _ hs
  obtain ⟨j, hj, h_step_9721⟩ := hex
  have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
  have hjs := Finset.mem_of_mem_erase hj
  rcases lt_or_gt_of_ne hji with h | h
  · exact ⟨j, hjs, i₀, hi₀, h, fun hz => aux_sym_8036 (by rw [← h_step_9721, hz, map_zero]), h_step_9721⟩
  · exact ⟨i₀, hi₀, j, hjs, h, h_step_12409, h_step_9721.symm⟩

theorem finrank_complex_eq_of_intermediate_field_lem {p : ℕ} (aux_sym_6589 : V.valuation (p : ℂ) < 1) (hp : p.Prime) (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] (a : ℂ) (ha : a ∈ K) (ha0 : a ≠ 0) :
    ∃ m : ℤ, V.valuation a ^ (Module.finrank ℚ K).factorial = V.valuation (p : ℂ) ^ m := by
  have h_step_40064 : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hva : V.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have h_step_24071 : IsIntegral ℚ (⟨a, ha⟩ : K) := Algebra.IsIntegral.isIntegral _
  have hint : IsIntegral ℚ a := h_step_24071.map (IsScalarTower.toAlgHom ℚ K ℂ)
  have aux_sym_8921 : (minpoly ℚ a).natDegree ≤ Module.finrank ℚ K := by
    have h := minpoly.natDegree_le (A := ℚ) (⟨a, ha⟩ : K)
    rwa [← minpoly.algebraMap_eq (algebraMap K ℂ).injective] at h
  have hsum : ∑ i ∈ Finset.range ((minpoly ℚ a).natDegree + 1),
      (((minpoly ℚ a).coeff i : ℚ) : ℂ) * a ^ i = 0 := by
    have h := minpoly.aeval ℚ a
    rw [Polynomial.aeval_eq_sum_range] at h
    simpa [Algebra.smul_def] using h
  obtain ⟨i, hi, j, hj, hij, hfi, aux_sym_1515⟩ := ne_zero_of_complex_finset_lem_2 V hsum ⟨(minpoly ℚ a).natDegree,
    Finset.self_mem_range_succ _, by rw [(minpoly.monic hint).coeff_natDegree]; simp [ha0]⟩
  have hci : (minpoly ℚ a).coeff i ≠ 0 := fun h => hfi (by simp [h])
  have hcj : (minpoly ℚ a).coeff j ≠ 0 := by
    intro h
    apply hfi
    apply (Valuation.zero_iff V.valuation).1
    rw [aux_sym_1515, h]
    simp
  obtain ⟨aux_sym_3, hmi⟩ := complex_eq_of_prime_lem_14 V aux_sym_6589 hp _ hci
  obtain ⟨aux_sym_4182, h_step_13601⟩ := complex_eq_of_prime_lem_14 V aux_sym_6589 hp _ hcj
  have h_step_3397 : j ≤ (minpoly ℚ a).natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have key : V.valuation a ^ (j - i) = V.valuation (p : ℂ) ^ (aux_sym_3 - aux_sym_4182) := by
    rw [map_mul, map_mul, map_pow, map_pow, hmi, h_step_13601] at aux_sym_1515
    have hj' : j = i + (j - i) := by omega
    rw [hj', pow_add] at aux_sym_1515
    have e1 : V.valuation (p : ℂ) ^ aux_sym_4182 * V.valuation a ^ i * V.valuation a ^ (j - i) =
        V.valuation (p : ℂ) ^ aux_sym_3 * V.valuation a ^ i := by
      rw [mul_assoc, ← aux_sym_1515]
    rw [zpow_sub₀ h_step_40064, eq_div_iff (zpow_ne_zero _ h_step_40064)]
    apply mul_right_cancel₀ (pow_ne_zero i hva)
    rw [← e1]
    ac_rfl
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (by omega : 0 < j - i) (by omega : j - i ≤ Module.finrank ℚ K)
  refine ⟨(aux_sym_3 - aux_sym_4182) * c, ?_⟩
  rw [hc, pow_mul, key, ← zpow_natCast, ← zpow_mul]

theorem ne_zero_of_intermediate_field_prime_lem {p : ℕ} (aux_sym_6589 : V.valuation (p : ℂ) < 1) (hp : p.Prime) (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] :
    ∃ π ∈ K, π ≠ 0 ∧ V.valuation π < 1 ∧ ∀ a ∈ K, V.valuation a < 1 → V.valuation a ≤ V.valuation π := by
  classical
  have h_step_40064 : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hD : 0 < (Module.finrank ℚ K).factorial := Nat.factorial_pos _
  have h_step_48447 : (p : ℂ) ∈ K := by simpa using K.algebraMap_mem (p : ℚ)
  have ex : ∃ n : ℕ, 0 < n ∧ ∃ a ∈ K, a ≠ 0 ∧ V.valuation a < 1 ∧
      V.valuation a ^ (Module.finrank ℚ K).factorial = V.valuation (p : ℂ) ^ (n : ℤ) :=
    ⟨_, hD, p, h_step_48447, Nat.cast_ne_zero.2 hp.ne_zero, aux_sym_6589, by rw [zpow_natCast]⟩
  obtain ⟨-, π, h_step_27302, aux_sym_5293, h_step_13317, h_step_34177⟩ := Nat.find_spec ex
  refine ⟨π, h_step_27302, aux_sym_5293, h_step_13317, fun a haK aux_sym_4153 => ?_⟩
  by_cases ha0 : a = 0
  · rw [ha0, map_zero]; exact zero_le
  obtain ⟨m, hm⟩ := finrank_complex_eq_of_intermediate_field_lem V aux_sym_6589 hp K a haK ha0
  have hm0 : 0 < m := by
    by_contra hc
    push Not at hc
    have h1 : 1 ≤ V.valuation (p : ℂ) ^ m :=
      one_le_zpow_of_nonpos₀ (zero_lt_iff.2 h_step_40064) aux_sym_6589.le hc
    have h2 : V.valuation a ^ (Module.finrank ℚ K).factorial < 1 := pow_lt_one₀ zero_le aux_sym_4153 hD.ne'
    rw [hm] at h2
    exact absurd h1 (not_le.2 h2)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
  have hn : 0 < n := by exact_mod_cast hm0
  have hle : Nat.find ex ≤ n := Nat.find_min' ex ⟨hn, a, haK, ha0, aux_sym_4153, hm⟩
  have hD' : V.valuation a ^ (Module.finrank ℚ K).factorial ≤ V.valuation π ^ (Module.finrank ℚ K).factorial := by
    rw [hm, h_step_34177]
    exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 h_step_40064) aux_sym_6589.le (by exact_mod_cast hle)
  exact (pow_le_pow_iff_left₀ zero_le zero_le hD.ne').1 hD'

theorem le_of_intermediate_field_complex_lem_2 (T : aux_sym_6157) {K K' : IntermediateField ℚ ℂ} (h : K ≤ K') (u : Set T.R) :
    aux_sym_10258 T K u ≤ aux_sym_10258 T K' u := by
  apply Subfield.closure_mono
  apply Set.image_mono
  apply Set.union_subset_union_left
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨b, ?_, rfl⟩
  simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf] at hb ⊢
  exact ⟨hb.1, h hb.2⟩

theorem intermediate_field_complex_mem_lem (T : aux_sym_6157) (u : Set T.R) (y : T.Ω) (hy : y ∈ aux_sym_10258 T ⊤ u) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ y ∈ aux_sym_10258 T K u := by
  let ι' := {K : IntermediateField ℚ ℂ // FiniteDimensional ℚ K}
  have hdir : Directed (· ≤ ·) (fun K : ι' => aux_sym_10258 T K.1 u) := by
    intro K1 K2
    have := K1.2
    have := K2.2
    exact ⟨⟨K1.1 ⊔ K2.1, inferInstance⟩, le_of_intermediate_field_complex_lem_2 T le_sup_left u, le_of_intermediate_field_complex_lem_2 T le_sup_right u⟩
  have hle : aux_sym_10258 T ⊤ u ≤ ⨆ K : ι', aux_sym_10258 T K.1 u := by
    apply Subfield.closure_le.2
    rintro _ ⟨c, hc, rfl⟩
    rcases hc with hc | hc
    · obtain ⟨b, -, rfl⟩ := hc
      have hb : IsAlgebraic ℚ (b : ℂ) := mem_algebraicClosure_iff.1 b.2
      have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(b : ℂ)}) :=
        IntermediateField.adjoin.finiteDimensional hb.isIntegral
      refine (le_iSup (fun K : ι' => aux_sym_10258 T K.1 u) ⟨IntermediateField.adjoin ℚ {(b : ℂ)}, inferInstance⟩)
        (Subfield.subset_closure ⟨algebraMap aux_sym_4014 T.R b, Or.inl ⟨b, ?_, rfl⟩, rfl⟩)
      simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf]
      exact ⟨ValuationSubring.mem_top _, IntermediateField.mem_adjoin_simple_self ℚ (b : ℂ)⟩
    · exact (le_iSup (fun K : ι' => aux_sym_10258 T K.1 u) ⟨⊥, inferInstance⟩)
        (Subfield.subset_closure ⟨c, Or.inr hc, rfl⟩)
  have : Nonempty ι' := ⟨⟨⊥, inferInstance⟩⟩
  obtain ⟨K, hK⟩ := (Subfield.mem_iSup_of_directed hdir).1 (hle hy)
  exact ⟨K.1, K.2, hK⟩

theorem intermediate_field_complex_le_lem (T : aux_sym_6157) (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀] (r : ℕ)
    (u : Fin r → Set T.R) (y : Fin r → T.Ω) (hy : ∀ i, y i ∈ aux_sym_10258 T ⊤ (u i)) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ K₀ ≤ K ∧ ∀ i, y i ∈ aux_sym_10258 T K (u i) := by
  choose aux_sym_9807 hKs hy' using fun i => intermediate_field_complex_mem_lem T (u i) (y i) (hy i)
  have : ∀ i, FiniteDimensional ℚ (aux_sym_9807 i) := hKs
  refine ⟨K₀ ⊔ ⨆ i, aux_sym_9807 i, inferInstance, le_sup_left, fun i => le_of_intermediate_field_complex_lem_2 T ?_ _ (hy' i)⟩
  exact le_sup_of_le_right (le_iSup aux_sym_9807 i)

theorem prime_complex_lt_lem_6 : ∀ (T : aux_sym_6157) (V : ValuationSubring ℂ) (p : ℕ) P, p.Prime → V.valuation p < 1 → aux_sym_5128 V P →
    ∀ (r : ℕ) (u : Fin r → Set T.R) (y : Fin r → T.Ω),
    (∀ i, y i ∈ aux_sym_10258 T ⊤ (u i)) → ∃ K π, P K π ∧ ∀ i, y i ∈ aux_sym_10258 T K (u i) := by
  intro T V p P hp aux_sym_6589 hL r u y hy
  obtain ⟨K₀, hK₀, hP⟩ := hL
  have := hK₀
  obtain ⟨K, hK, h_step_37584, h_step_15471⟩ := intermediate_field_complex_le_lem T K₀ r u y hy
  have := hK
  obtain ⟨π, h_step_27302, aux_sym_5293, h_step_13317, hπ⟩ := ne_zero_of_intermediate_field_prime_lem V aux_sym_6589 hp K
  have h_step_50692 : π ∈ aux_sym_4014 := by
    have hi : IsIntegral ℚ (⟨π, h_step_27302⟩ : K) := Algebra.IsIntegral.isIntegral _
    exact mem_algebraicClosure_iff'.2 (hi.map (IsScalarTower.toAlgHom ℚ K ℂ))
  refine ⟨K, ⟨π, h_step_50692⟩, hP K h_step_37584 hK ⟨π, h_step_50692⟩ h_step_27302 ?_ h_step_13317 ?_, h_step_15471⟩
  · intro h
    apply aux_sym_5293
    simpa using congrArg Subtype.val h
  · intro a ha aux_sym_4153
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hπ a ha aux_sym_4153) zero_le

end h_step_43701

section h_step_18248
open aux_sym_6157

theorem alg_hom_mem_of_intermediate_field_complex_lem {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ) {K : IntermediateField ℚ ℂ} (b : aux_sym_4014)
    (hV : (b : ℂ) ∈ V) (hK : (b : ℂ) ∈ K) : algebraMap aux_sym_4014 T.R b ∈ m.A V K :=
  Subring.subset_closure (Or.inl (Subring.mem_map.2 ⟨b, Subring.mem_comap.2 (Subring.mem_inf.2 ⟨hV, hK⟩), rfl⟩))

theorem intermediate_field_alg_hom_iff_lem {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (h_step_45755 : (m.aux_sym_251 V ⊤).IsPrime) (b : aux_sym_4014)
    (hV : (b : ℂ) ∈ V) :
    (⟨algebraMap aux_sym_4014 T.R b, alg_hom_mem_of_intermediate_field_complex_lem m V b hV IntermediateField.mem_top⟩ : m.A V ⊤) ∈ m.aux_sym_251 V ⊤ ↔
      V.valuation (b : ℂ) < 1 := by
  constructor
  · intro h
    by_contra hc
    have h1 : V.valuation (b : ℂ) = 1 := le_antisymm ((V.valuation_le_one_iff _).2 hV) (not_lt.1 hc)
    have aux_sym_989 : b ≠ 0 := by
      rintro rfl
      simp at h1
    have hinv : ((b⁻¹ : aux_sym_4014) : ℂ) ∈ V := by
      rw [← V.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, h1, inv_one]
    apply h_step_45755.ne_top
    rw [Ideal.eq_top_iff_one]
    have h2 := (m.aux_sym_251 V ⊤).mul_mem_left
      ⟨algebraMap aux_sym_4014 T.R b⁻¹, alg_hom_mem_of_intermediate_field_complex_lem m V _ hinv IntermediateField.mem_top⟩ h
    have e : (⟨algebraMap aux_sym_4014 T.R b⁻¹, alg_hom_mem_of_intermediate_field_complex_lem m V _ hinv IntermediateField.mem_top⟩ : m.A V ⊤) *
        ⟨algebraMap aux_sym_4014 T.R b, alg_hom_mem_of_intermediate_field_complex_lem m V b hV IntermediateField.mem_top⟩ = 1 := by
      apply Subtype.ext
      show algebraMap aux_sym_4014 T.R b⁻¹ * algebraMap aux_sym_4014 T.R b = 1
      rw [← map_mul, inv_mul_cancel₀ aux_sym_989, map_one]
    rwa [e] at h2
  · intro h
    exact Ideal.subset_span ⟨b, h, rfl⟩

theorem alg_hom_complex_iff_lem {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (h_step_45755 : (m.aux_sym_251 V ⊤).IsPrime)
    {w : ValuationSubring T.Ω} (hw : m.AuxNs417 V w) (b : aux_sym_4014) (hV : (b : ℂ) ∈ V) :
    w.valuation (T.ι (algebraMap aux_sym_4014 T.R b)) ≤ 1 ∧
      (w.valuation (T.ι (algebraMap aux_sym_4014 T.R b)) < 1 ↔ V.valuation (b : ℂ) < 1) := by
  obtain ⟨h1, h2⟩ := hw ⟨algebraMap aux_sym_4014 T.R b, alg_hom_mem_of_intermediate_field_complex_lem m V b hV IntermediateField.mem_top⟩
  exact ⟨(w.valuation_le_one_iff _).2 h1, h2.trans (intermediate_field_alg_hom_iff_lem m V h_step_45755 b hV)⟩

theorem alg_hom_complex_iff_lem_4 {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (h_step_45755 : (m.aux_sym_251 V ⊤).IsPrime)
    {w : ValuationSubring T.Ω} (hw : m.AuxNs417 V w) (b : aux_sym_4014) (hb : b ≠ 0) :
    (w.valuation (T.ι (algebraMap aux_sym_4014 T.R b)) ≤ 1 ↔ V.valuation (b : ℂ) ≤ 1) ∧
      (w.valuation (T.ι (algebraMap aux_sym_4014 T.R b)) < 1 ↔ V.valuation (b : ℂ) < 1) := by
  by_cases hV : V.valuation (b : ℂ) ≤ 1
  · obtain ⟨h1, h2⟩ := alg_hom_complex_iff_lem m V h_step_45755 hw b ((V.valuation_le_one_iff _).1 hV)
    exact ⟨⟨fun _ => hV, fun _ => h1⟩, h2⟩
  · push Not at hV
    have h_step_38575 : V.valuation ((b⁻¹ : aux_sym_4014) : ℂ) < 1 := by
      rw [IntermediateField.coe_inv, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hV
    obtain ⟨-, h2⟩ := alg_hom_complex_iff_lem m V h_step_45755 hw b⁻¹ ((V.valuation_le_one_iff _).1 h_step_38575.le)
    have hw1 := h2.2 h_step_38575
    have aux_sym_8200 : w.valuation (T.ι (algebraMap aux_sym_4014 T.R b⁻¹)) * w.valuation (T.ι (algebraMap aux_sym_4014 T.R b)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, inv_mul_cancel₀ hb, map_one, map_one, map_one]
    have hgt : 1 < w.valuation (T.ι (algebraMap aux_sym_4014 T.R b)) := by
      by_contra hc
      push Not at hc
      have h3 : w.valuation (T.ι (algebraMap aux_sym_4014 T.R b⁻¹)) * w.valuation (T.ι (algebraMap aux_sym_4014 T.R b)) < 1 := by
        refine lt_of_le_of_lt ?_ hw1
        simpa using mul_le_mul_of_nonneg_left hc (zero_le : 0 ≤ w.valuation (T.ι (algebraMap aux_sym_4014 T.R b⁻¹)))
      rw [aux_sym_8200] at h3
      exact lt_irrefl _ h3
    exact ⟨⟨fun h => absurd h (not_le.2 hgt), fun h => absurd h (not_le.2 hV)⟩,
      ⟨fun h => absurd h (not_lt.2 hgt.le), fun h => absurd h (not_lt.2 hV.le)⟩⟩

def submoduleComplexDef_26 {T : aux_sym_6157} (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn aux_sym_4014 id S) (x : T.R) : Prop :=
  ∃ hx : x ∈ Submodule.span aux_sym_4014 (Set.range (fun y : S => id (y : T.R))),
    ∀ s, V.valuation ((((Module.Basis.span hS.linearIndependent).repr ⟨x, hx⟩ s : aux_sym_4014)) : ℂ) < 1

theorem of_complex_lem_651 {T : aux_sym_6157} (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn aux_sym_4014 id S) :
    submoduleComplexDef_26 V hS 0 := by
  refine ⟨zero_mem _, fun s => ?_⟩
  have e : (⟨0, zero_mem _⟩ : Submodule.span aux_sym_4014 (Set.range (fun y : S => id (y : T.R)))) = 0 := rfl
  simp [e]

theorem of_complex_lem_229 {T : aux_sym_6157} {V : ValuationSubring ℂ} {S : Set T.R} (hS : LinearIndepOn aux_sym_4014 id S) {x y : T.R}
    (hx : submoduleComplexDef_26 V hS x) (hy : submoduleComplexDef_26 V hS y) : submoduleComplexDef_26 V hS (x + y) := by
  obtain ⟨hx, hx'⟩ := hx
  obtain ⟨hy, hy'⟩ := hy
  refine ⟨add_mem hx hy, fun s => ?_⟩
  have e : (⟨x + y, add_mem hx hy⟩ : Submodule.span aux_sym_4014 (Set.range (fun y : S => id (y : T.R)))) =
      ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [e, map_add, Finsupp.add_apply, IntermediateField.coe_add]
  exact Valuation.map_add_lt _ (hx' s) (hy' s)

theorem of_complex_lem_385 {T : aux_sym_6157} {V : ValuationSubring ℂ} {S : Set T.R} (hS : LinearIndepOn aux_sym_4014 id S) {s : T.R}
    (hs : s ∈ S) (e : aux_sym_4014) (he : V.valuation (e : ℂ) < 1) : submoduleComplexDef_26 V hS (e • s) := by
  classical
  have hmem : s ∈ Submodule.span aux_sym_4014 (Set.range (fun y : S => id (y : T.R))) :=
    Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
  refine ⟨Submodule.smul_mem _ e hmem, fun j => ?_⟩
  have e1 : (⟨e • s, Submodule.smul_mem _ e hmem⟩ : Submodule.span aux_sym_4014 (Set.range (fun y : S => id (y : T.R)))) =
      e • (Module.Basis.span hS.linearIndependent) ⟨s, hs⟩ := by
    rw [Module.Basis.span_apply]
    rfl
  rw [e1, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split_ifs with h
  · rw [mul_one]; exact he
  · rw [mul_zero]; simp

theorem of_submodule_complex_lem {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn aux_sym_4014 id S)
    (h_step_15628 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.aux_sym_2745 V ⊤) S) {y : T.R} (hy : y ∈ m.A V ⊤) (e : aux_sym_4014)
    (he : V.valuation (e : ℂ) < 1) : submoduleComplexDef_26 V hS (e • y) := by
  obtain ⟨F, t, htS, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.1 ((h_step_15628 y).1 hy)
  rw [← hsum, Finset.smul_sum]
  refine Finset.sum_induction _ (submoduleComplexDef_26 V hS) (fun a b ha hb => of_complex_lem_229 hS ha hb) (of_complex_lem_651 V hS)
    (fun a ha => ?_)
  obtain ⟨d, hd, h_step_23571⟩ := Subring.mem_map.1 (F a).2
  have h_step_31238 : V.valuation (d : ℂ) ≤ 1 :=
    (V.valuation_le_one_iff _).2 (Subring.mem_inf.1 (Subring.mem_comap.1 hd)).1
  have e2 : e • (F a • a) = (e * d) • a := by
    rw [Subring.smul_def, smul_eq_mul, ← h_step_23571, ← Algebra.smul_def, smul_smul]
  rw [e2]
  refine of_complex_lem_385 hS (htS ha) _ ?_
  rw [IntermediateField.coe_mul, map_mul]
  calc V.valuation (e : ℂ) * V.valuation (d : ℂ) ≤ V.valuation (e : ℂ) * 1 :=
        mul_le_mul_of_nonneg_left h_step_31238 zero_le
    _ < 1 := by rwa [mul_one]

theorem of_submodule_complex_lem_2 {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn aux_sym_4014 id S)
    (h_step_15628 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.aux_sym_2745 V ⊤) S) (x : m.A V ⊤) (hx : x ∈ m.aux_sym_251 V ⊤) :
    submoduleComplexDef_26 V hS x.1 := by
  change x ∈ Submodule.span (m.A V ⊤) _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, hxb⟩ := hx
    rw [hxb]
    have h := of_submodule_complex_lem m V hS h_step_15628 (one_mem _) b hb
    rwa [Algebra.smul_def, mul_one] at h
  | zero => exact of_complex_lem_651 V hS
  | add x y _ _ hx hy => exact of_complex_lem_229 hS hx hy
  | smul r x _ hx =>
    obtain ⟨hxW, hx'⟩ := hx
    have hrep := congrArg Subtype.val ((Module.Basis.span hS.linearIndependent).linearCombination_repr ⟨x.1, hxW⟩)
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hrep
    have hx1 : x.1 = ∑ i ∈ ((Module.Basis.span hS.linearIndependent).repr ⟨x.1, hxW⟩).support,
        ((Module.Basis.span hS.linearIndependent).repr ⟨x.1, hxW⟩ i) • (i : T.R) := by
      refine hrep.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [Submodule.coe_smul, Module.Basis.span_apply]
      rfl
    show submoduleComplexDef_26 V hS (r.1 * x.1)
    rw [hx1, Finset.mul_sum]
    refine Finset.sum_induction _ (submoduleComplexDef_26 V hS) (fun a b ha hb => of_complex_lem_229 hS ha hb) (of_complex_lem_651 V hS)
      (fun i _ => ?_)
    rw [mul_smul_comm]
    exact of_submodule_complex_lem m V hS h_step_15628 (mul_mem r.2 ((h_step_15628 _).2 (Submodule.subset_span i.2))) _ (hx' i)

theorem alg_hom_complex_ne_zero_of_intermediate_field_lem_2 {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (h_step_45755 : (m.aux_sym_251 V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn aux_sym_4014 id S) (h_step_15628 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.aux_sym_2745 V ⊤) S)
    {K : IntermediateField ℚ ℂ} (h_step_37194 : ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (T.aux_sym_2745 V K) S)
    (f : T.R) (hf : f ∈ m.A V K) (aux_sym_706 : f ≠ 0) :
    ∃ c : aux_sym_4014, c ≠ 0 ∧ (c : ℂ) ∈ V ∧ (c : ℂ) ∈ K ∧ ∃ g ∈ m.A V K, ∃ hg : g ∈ m.A V ⊤,
      f = algebraMap aux_sym_4014 T.R c * g ∧ (⟨g, hg⟩ : m.A V ⊤) ∉ m.aux_sym_251 V ⊤ := by
  classical
  obtain ⟨F, t, htS, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.1 ((h_step_37194 f).1 hf)
  choose B hB aux_sym_9408 using fun a => Subring.mem_map.1 (F a).2
  have h_step_33634 : ∀ a, (B a : ℂ) ∈ V ∧ (B a : ℂ) ∈ K := fun a => Subring.mem_inf.1 (Subring.mem_comap.1 (hB a))
  have hsum' : ∑ a ∈ t, algebraMap aux_sym_4014 T.R (B a) * a = f := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Subring.smul_def, smul_eq_mul, aux_sym_9408]
  have ht : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact aux_sym_706 (by rw [← hsum']; simp)
  obtain ⟨a₀, ha₀, hmax⟩ := t.exists_max_image (fun a => V.valuation (B a : ℂ)) ht
  have h_step_5434 : ∀ a ∈ t, V.valuation (B a : ℂ) ≤ V.valuation (B a₀ : ℂ) := hmax
  have hc0 : B a₀ ≠ 0 := by
    intro h0
    apply aux_sym_706
    rw [← hsum']
    refine Finset.sum_eq_zero fun a ha => ?_
    have h1 := h_step_5434 a ha
    rw [h0] at h1
    have h3 : B a = 0 := by simpa using h1
    rw [h3, map_zero, zero_mul]
  have hq : ∀ a ∈ t, ((B a / B a₀ : aux_sym_4014) : ℂ) ∈ V := by
    intro a ha
    rw [IntermediateField.coe_div, ← V.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (h_step_5434 a ha) zero_le
  have h_step_46873 : ∀ K' : IntermediateField ℚ ℂ, (∀ a ∈ t, ((B a / B a₀ : aux_sym_4014) : ℂ) ∈ K') →
      ∑ a ∈ t, algebraMap aux_sym_4014 T.R (B a / B a₀) * a ∈ Submodule.span (T.aux_sym_2745 V K') S := by
    intro K' hK'
    refine Submodule.sum_mem _ fun a ha => ?_
    have hm : algebraMap aux_sym_4014 T.R (B a / B a₀) ∈ T.aux_sym_2745 V K' :=
      Subring.mem_map.2 ⟨B a / B a₀, Subring.mem_comap.2 (Subring.mem_inf.2 ⟨hq a ha, hK' a ha⟩), rfl⟩
    have e : algebraMap aux_sym_4014 T.R (B a / B a₀) * a = (⟨_, hm⟩ : T.aux_sym_2745 V K') • a := by
      rw [Subring.smul_def, smul_eq_mul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (htS ha))
  have h_step_18697 : ∑ a ∈ t, algebraMap aux_sym_4014 T.R (B a / B a₀) * a ∈ m.A V K :=
    (h_step_37194 _).2 (h_step_46873 K fun a _ => by
      rw [IntermediateField.coe_div]; exact div_mem (h_step_33634 a).2 (h_step_33634 a₀).2)
  have h_step_3337 : ∑ a ∈ t, algebraMap aux_sym_4014 T.R (B a / B a₀) * a ∈ m.A V ⊤ :=
    (h_step_15628 _).2 (h_step_46873 ⊤ fun a _ => IntermediateField.mem_top)
  refine ⟨B a₀, hc0, (h_step_33634 a₀).1, (h_step_33634 a₀).2, _, h_step_18697, h_step_3337, ?_, ?_⟩
  · rw [Finset.mul_sum, ← hsum']
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : B a₀ * (B a / B a₀) = B a := by field_simp
    rw [← mul_assoc, ← map_mul, e]
  · intro aux_sym_2720
    obtain ⟨hW, aux_sym_4595⟩ := of_submodule_complex_lem_2 m V hS h_step_15628 _ aux_sym_2720
    have hlt := aux_sym_4595 ⟨a₀, htS ha₀⟩
    have e1 : (⟨_, hW⟩ : Submodule.span aux_sym_4014 (Set.range (fun y : S => id (y : T.R)))) =
        ∑ a ∈ t.attach, (B a.1 / B a₀) • (Module.Basis.span hS.linearIndependent) ⟨a.1, htS a.2⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, Module.Basis.span_apply, id, Algebra.smul_def]
      exact (Finset.sum_attach t (fun a => algebraMap aux_sym_4014 T.R (B a / B a₀) * a)).symm
    rw [e1, map_sum] at hlt
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul] at hlt
    rw [Finset.sum_eq_single ⟨a₀, ha₀⟩] at hlt
    · rw [Finsupp.single_eq_same, mul_one, div_self hc0] at hlt
      simp at hlt
    · intro b _ hb
      rw [Finsupp.single_eq_of_ne, mul_zero]
      intro h
      apply hb
      exact Subtype.ext (congrArg Subtype.val h).symm
    · intro h
      exact absurd (Finset.mem_attach _ _) h

theorem ne_zero_of_intermediate_field_complex_lem {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) (y : T.Ω)
    (hy : y ∈ aux_sym_10258 T K (Set.range m.z)) :
    ∃ f ∈ m.A V K, ∃ g ∈ m.A V K, g ≠ 0 ∧ y = T.ι f / T.ι g := by
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have aux_sym_8036 : ∀ g : T.R, g ≠ 0 → T.ι g ≠ 0 := fun g hg h => hg (hι (h.trans (map_zero _).symm))
  induction hy using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    rcases hc with hc | ⟨i, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 (SetLike.mem_coe.1 hc)
      have h_step_44602 : (b : ℂ) ∈ K := (Subring.mem_inf.1 (Subring.mem_comap.1 hb)).2
      by_cases h_step_35645 : (b : ℂ) ∈ V
      · exact ⟨_, alg_hom_mem_of_intermediate_field_complex_lem m V b h_step_35645 h_step_44602, 1, one_mem _, one_ne_zero, by rw [map_one, div_one]⟩
      · have aux_sym_989 : b ≠ 0 := by
          rintro rfl
          exact h_step_35645 (by simp)
        have hinv : ((b⁻¹ : aux_sym_4014) : ℂ) ∈ V := by
          rw [← V.valuation_le_one_iff, not_le] at h_step_35645
          rw [← V.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀]
          exact (inv_lt_one_of_one_lt₀ h_step_35645).le
        have h_step_3759 : ((b⁻¹ : aux_sym_4014) : ℂ) ∈ K := by
          rw [IntermediateField.coe_inv]
          exact inv_mem h_step_44602
        have hR1 : algebraMap aux_sym_4014 T.R b * algebraMap aux_sym_4014 T.R b⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ aux_sym_989, map_one]
        refine ⟨1, one_mem _, _, alg_hom_mem_of_intermediate_field_complex_lem m V _ hinv h_step_3759, right_ne_zero_of_mul_eq_one hR1, ?_⟩
        have h1 : T.ι (algebraMap aux_sym_4014 T.R b) * T.ι (algebraMap aux_sym_4014 T.R b⁻¹) = 1 := by
          rw [← map_mul, hR1, map_one]
        rw [map_one, eq_div_iff (right_ne_zero_of_mul_eq_one h1), h1]
    · exact ⟨m.z i, Subring.subset_closure (Or.inr ⟨i, rfl⟩), 1, one_mem _, one_ne_zero,
        by rw [map_one, div_one]⟩
  | one => exact ⟨1, one_mem _, 1, one_mem _, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f1, hf1, g1, hg1, hg10, rfl⟩ := hx
    obtain ⟨f2, hf2, g2, hg2, h_step_21265, rfl⟩ := hy
    refine ⟨f1 * g2 + f2 * g1, add_mem (mul_mem hf1 hg2) (mul_mem hf2 hg1), g1 * g2, mul_mem hg1 hg2,
      mul_ne_zero hg10 h_step_21265, ?_⟩
    have h1 := aux_sym_8036 g1 hg10
    have h2 := aux_sym_8036 g2 h_step_21265
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  | neg x _ hx =>
    obtain ⟨f, hf, g, hg, hg0, rfl⟩ := hx
    exact ⟨-f, neg_mem hf, g, hg, hg0, by rw [map_neg, neg_div]⟩
  | inv x _ hx =>
    obtain ⟨f, hf, g, hg, hg0, rfl⟩ := hx
    by_cases aux_sym_706 : f = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [aux_sym_706]⟩
    · exact ⟨g, hg, f, hf, aux_sym_706, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f1, hf1, g1, hg1, hg10, rfl⟩ := hx
    obtain ⟨f2, hf2, g2, hg2, h_step_21265, rfl⟩ := hy
    exact ⟨f1 * f2, mul_mem hf1 hf2, g1 * g2, mul_mem hg1 hg2, mul_ne_zero hg10 h_step_21265,
      by rw [map_mul, map_mul, div_mul_div_comm]⟩

theorem alg_hom_complex_ne_zero_of_intermediate_field_lem {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (h_step_45755 : (m.aux_sym_251 V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn aux_sym_4014 id S) (h_step_15628 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.aux_sym_2745 V ⊤) S)
    {K : IntermediateField ℚ ℂ} (h_step_37194 : ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (T.aux_sym_2745 V K) S)
    {w : ValuationSubring T.Ω} (hw : m.AuxNs417 V w) (y : T.Ω) (hy : y ∈ aux_sym_10258 T K (Set.range m.z)) (hy0 : y ≠ 0) :
    ∃ c : aux_sym_4014, c ≠ 0 ∧ (c : ℂ) ∈ K ∧ ∃ f' g' : T.R, ∃ hf' : f' ∈ m.A V ⊤, ∃ hg' : g' ∈ m.A V ⊤,
      (⟨g', hg'⟩ : m.A V ⊤) ∉ m.aux_sym_251 V ⊤ ∧ w.valuation (T.ι f') = 1 ∧ w.valuation (T.ι g') = 1 ∧
      y = T.ι (algebraMap aux_sym_4014 T.R c) * T.ι f' / T.ι g' := by
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have aux_sym_3753 : ∀ g (hg : g ∈ m.A V ⊤), (⟨g, hg⟩ : m.A V ⊤) ∉ m.aux_sym_251 V ⊤ → w.valuation (T.ι g) = 1 := by
    intro g hg aux_sym_2720
    obtain ⟨h1, h2⟩ := hw ⟨g, hg⟩
    exact le_antisymm ((w.valuation_le_one_iff _).2 h1) (not_lt.1 fun h => aux_sym_2720 (h2.1 h))
  obtain ⟨f, hf, g, hg, hg0, rfl⟩ := ne_zero_of_intermediate_field_complex_lem m V K y hy
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    simp at hy0
  obtain ⟨cf, h_step_14091, -, h_step_48607, f', -, h_step_11757, rfl, h_step_30168⟩ := alg_hom_complex_ne_zero_of_intermediate_field_lem_2 m V h_step_45755 hS h_step_15628 h_step_37194 f hf aux_sym_706
  obtain ⟨cg, h_step_13142, -, h_step_11856, g', -, h_step_24229, rfl, h_step_15289⟩ := alg_hom_complex_ne_zero_of_intermediate_field_lem_2 m V h_step_45755 hS h_step_15628 h_step_37194 g hg hg0
  refine ⟨cf / cg, div_ne_zero h_step_14091 h_step_13142, by rw [IntermediateField.coe_div]; exact div_mem h_step_48607 h_step_11856,
    f', g', h_step_11757, h_step_24229, h_step_15289, aux_sym_3753 f' h_step_11757 h_step_30168, aux_sym_3753 g' h_step_24229 h_step_15289, ?_⟩
  have h_step_32055 : T.ι g' ≠ 0 := fun h => by
    have h2 := aux_sym_3753 g' h_step_24229 h_step_15289
    rw [h, map_zero] at h2
    exact zero_ne_one h2
  have hcg : T.ι (algebraMap aux_sym_4014 T.R cg) ≠ 0 := fun h =>
    h_step_13142 ((algebraMap aux_sym_4014 T.R).injective ((hι (h.trans (map_zero _).symm)).trans (map_zero _).symm))
  have hc : T.ι (algebraMap aux_sym_4014 T.R cf) = T.ι (algebraMap aux_sym_4014 T.R (cf / cg)) * T.ι (algebraMap aux_sym_4014 T.R cg) := by
    rw [← map_mul, ← map_mul, div_mul_cancel₀ _ h_step_13142]
  rw [map_mul, map_mul, hc]
  field_simp

theorem eq_of_intermediate_field_submodule_lem {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (h_step_45755 : (m.aux_sym_251 V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn aux_sym_4014 id S) (h_step_15628 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.aux_sym_2745 V ⊤) S)
    (K : IntermediateField ℚ ℂ) (h_step_37194 : ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (T.aux_sym_2745 V K) S)
    (π : aux_sym_4014) (h_step_27302 : π.1 ∈ K) (aux_sym_5293 : π ≠ 0) (h_step_13317 : V.valuation π.1 < 1)
    (h_step_30697 : ∀ a ∈ K, V.valuation a < 1 → a / π.1 ∈ V)
    (w : ValuationSubring T.Ω) (hw : m.AuxNs417 V w) (h_step_26664 : ∀ y : T.Ω, ∃ j : ℕ, aux_decl_458 T π ^ j * y ∈ w) :
    AuxNs2621 (aux_sym_10258 T K (.range m.z)) w (aux_decl_458 T π) ∧ ∀ y ∈ aux_sym_10258 T K (.range m.z), y ∈ w →
            ∃ a b : m.A V ⊤, b ∉ m.aux_sym_251 V ⊤ ∧ y * T.ι b.1 = T.ι a.1 := by
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have h_step_27116 : (π : ℂ) ∈ V := (V.valuation_le_one_iff _).1 h_step_13317.le
  have h_step_31578 : ∀ (c : aux_sym_4014) (f' g' : T.R), w.valuation (T.ι f') = 1 → w.valuation (T.ι g') = 1 →
      w.valuation (T.ι (algebraMap aux_sym_4014 T.R c) * T.ι f' / T.ι g') = w.valuation (T.ι (algebraMap aux_sym_4014 T.R c)) := by
    intro c f' g' h1 h2
    rw [map_div₀, map_mul, h1, h2, mul_one, div_one]
  refine ⟨⟨Subfield.subset_closure ⟨algebraMap aux_sym_4014 T.R π, Or.inl (Subring.mem_map.2 ⟨π, Subring.mem_comap.2
      (Subring.mem_inf.2 ⟨ValuationSubring.mem_top _, h_step_27302⟩), rfl⟩), rfl⟩, ?_, ?_, ?_, h_step_26664⟩, ?_⟩
  · intro h
    apply aux_sym_5293
    exact (algebraMap aux_sym_4014 T.R).injective ((hι (h.trans (map_zero _).symm)).trans (map_zero _).symm)
  · exact (alg_hom_complex_iff_lem m V h_step_45755 hw π h_step_27116).2.2 h_step_13317
  · intro a ha aux_sym_4153
    by_cases ha0 : a = 0
    · rw [ha0, map_zero]
      exact zero_le
    obtain ⟨c, hc0, h_step_55273, f', g', hf', hg', -, h1, h2, rfl⟩ := alg_hom_complex_ne_zero_of_intermediate_field_lem m V h_step_45755 hS h_step_15628 h_step_37194 hw a ha ha0
    rw [h_step_31578 c f' g' h1 h2] at aux_sym_4153 ⊢
    have hVc : V.valuation (c : ℂ) < 1 := (alg_hom_complex_iff_lem_4 m V h_step_45755 hw c hc0).2.1 aux_sym_4153
    have hq : ((c / π : aux_sym_4014) : ℂ) ∈ V := by
      rw [IntermediateField.coe_div]
      exact h_step_30697 _ h_step_55273 hVc
    have hle := (alg_hom_complex_iff_lem m V h_step_45755 hw (c / π) hq).1
    have e : T.ι (algebraMap aux_sym_4014 T.R c) = T.ι (algebraMap aux_sym_4014 T.R (c / π)) * T.ι (algebraMap aux_sym_4014 T.R π) := by
      rw [← map_mul, ← map_mul, div_mul_cancel₀ _ aux_sym_5293]
    rw [e, map_mul]
    calc w.valuation (T.ι (algebraMap aux_sym_4014 T.R (c / π))) * w.valuation (T.ι (algebraMap aux_sym_4014 T.R π))
        ≤ 1 * w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) := mul_le_mul_of_nonneg_right hle zero_le
      _ = w.valuation (aux_decl_458 T π) := one_mul _
  · intro y hy hyw
    by_cases hy0 : y = 0
    · refine ⟨0, 1, fun h => h_step_45755.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
      rw [hy0, zero_mul]
      simp
    obtain ⟨c, hc0, h_step_55273, f', g', hf', hg', aux_sym_2720, h1, h2, rfl⟩ := alg_hom_complex_ne_zero_of_intermediate_field_lem m V h_step_45755 hS h_step_15628 h_step_37194 hw y hy hy0
    have hw1 : w.valuation (T.ι (algebraMap aux_sym_4014 T.R c)) ≤ 1 := by
      rw [← h_step_31578 c f' g' h1 h2]
      exact (w.valuation_le_one_iff _).2 hyw
    have h_step_5169 : (c : ℂ) ∈ V := (V.valuation_le_one_iff _).1 ((alg_hom_complex_iff_lem_4 m V h_step_45755 hw c hc0).1.1 hw1)
    refine ⟨⟨algebraMap aux_sym_4014 T.R c * f', mul_mem (alg_hom_mem_of_intermediate_field_complex_lem m V c h_step_5169 IntermediateField.mem_top) hf'⟩,
      ⟨g', hg'⟩, aux_sym_2720, ?_⟩
    have h_step_32055 : T.ι g' ≠ 0 := fun h => by
      rw [h, map_zero] at h2
      exact zero_ne_one h2
    show T.ι (algebraMap aux_sym_4014 T.R c) * T.ι f' / T.ι g' * T.ι g' = T.ι (algebraMap aux_sym_4014 T.R c * f')
    rw [div_mul_cancel₀ _ h_step_32055, map_mul]

def intermediateFieldComplexDef_10 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (p : ℕ), AuxStruct77 m V p → ∀ A ∈ T.Op,
  ∀ u ⊆ T.aux_sym_35 A, u.Finite → ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
    FiniteDimensional ℚ K → AuxNs6552 (aux_sym_10258 T K (.range m.z)) (aux_sym_10258 T K (.range m.z ∪ u)) (A.relIndex m.Γ)

def complexDef_384 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (p : ℕ), AuxStruct77 m V p →
  ∀ w, m.AuxNs417 V w → ∀ π : aux_sym_4014, π ≠ 0 → V.valuation (π : ℂ) < 1 → ∀ y : T.Ω, ∃ j : ℕ, aux_decl_458 T π ^ j * y ∈ w

theorem aux_decl_899 (hD : intermediateFieldComplexDef_10) (hC : complexDef_384) : AuxNs4880 := by
  refine ⟨prime_complex_lt_lem_6, ?_⟩
  intro T m V p hG A hA u hu hfin
  obtain ⟨hp, aux_sym_2821, h_step_30132, s, h_step_5478, h_step_48755⟩ := hG
  obtain ⟨K₁, hK₁, aux_sym_8921⟩ := hD T m V p ⟨hp, aux_sym_2821, h_step_30132, s, h_step_5478, h_step_48755⟩ A hA u hu hfin
  obtain ⟨S, hS, h_step_15628⟩ := h_step_48755.aux_sym_2410
  have h_step_13652 : FiniteDimensional ℚ aux_sym_2821 := h_step_5478.1
  refine ⟨K₁ ⊔ aux_sym_2821, inferInstance, fun K hK hKf π h_step_27302 aux_sym_5293 h_step_13317 h_step_30697 =>
    ⟨aux_sym_8921 K (le_sup_left.trans hK) hKf, fun w hw => ?_⟩⟩
  exact eq_of_intermediate_field_submodule_lem m V h_step_48755.aux_sym_9431 hS (h_step_15628 ⊤ le_top) K (h_step_15628 K (le_sup_right.trans hK)) π h_step_27302 aux_sym_5293 h_step_13317 h_step_30697 w hw
    (hC T m V p ⟨hp, aux_sym_2821, h_step_30132, s, h_step_5478, h_step_48755⟩ w hw π aux_sym_5293 h_step_13317)

section h_step_27269
open Polynomial

theorem aux_lem_30544 {T : aux_sym_6157} (m : T.aux_sym_6412) (f : T.R) : (Set.range (fun g : m.Γ => T.ρ g.1 f)).Finite := by
  obtain ⟨A', hA', hfix⟩ := T.aux_sym_10587 f
  have hidx : (A'.subgroupOf m.Γ).index ≠ 0 := m.op.2 A' hA'
  have : (A'.subgroupOf m.Γ).FiniteIndex := ⟨hidx⟩
  let φ : m.Γ ⧸ A'.subgroupOf m.Γ → T.R := Quotient.lift (fun g : m.Γ => T.ρ g.1 f) (by
    intro a b hab
    have hmem : ((a⁻¹ * b : m.Γ) : T.G) ∈ A' := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    have h1 : T.ρ ((a⁻¹ * b : m.Γ) : T.G) f = f := hfix _ hmem
    show T.ρ a.1 f = T.ρ b.1 f
    have hb : b.1 = a.1 * ((a⁻¹ * b : m.Γ) : T.G) := by simp
    rw [hb, map_mul, AlgEquiv.mul_apply, h1])
  have e : Set.range (fun g : m.Γ => T.ρ g.1 f) = Set.range φ := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
  rw [e]
  exact Set.finite_range φ

theorem poly_coeff_ne_zero_lem_6 {T : aux_sym_6157} (m : T.aux_sym_6412) (f : T.R) : ∃ P : Polynomial T.R, P.Monic ∧ P.eval f = 0 ∧
    (∀ i, P.coeff i ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z)) ∧ (f ≠ 0 → P.coeff 0 ≠ 0) := by
  classical
  have hO : ∀ h, h ∈ (aux_lem_30544 m f).toFinset ↔ ∃ g : m.Γ, T.ρ g.1 f = h := fun h => by
    rw [Set.Finite.mem_toFinset]
    rfl
  refine ⟨∏ h ∈ (aux_lem_30544 m f).toFinset, (Polynomial.X - Polynomial.C h), monic_prod_of_monic _ _ fun h _ => monic_X_sub_C h,
    ?_, ?_, ?_⟩
  · rw [eval_prod]
    apply Finset.prod_eq_zero ((hO f).2 ⟨1, by simp⟩)
    simp
  · intro i
    refine (m.full _).1 fun g hg => ?_
    have h_step_3546 : (∏ h ∈ (aux_lem_30544 m f).toFinset, (Polynomial.X - Polynomial.C h)).map (T.ρ g : T.R →+* T.R) =
        ∏ h ∈ (aux_lem_30544 m f).toFinset, (Polynomial.X - Polynomial.C h) := by
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      refine Finset.prod_nbij (fun h => T.ρ g h) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine (hO _).2 ⟨⟨g, hg⟩ * g', ?_⟩
        simp [map_mul, AlgEquiv.mul_apply]
      · intro a _ b _ hab
        exact (T.ρ g).injective hab
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine ⟨T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f, (hO _).2 ⟨_, rfl⟩, ?_⟩
        show T.ρ g (T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f) = T.ρ g'.1 f
        rw [← AlgEquiv.mul_apply, ← map_mul]
        simp
      · intro a _
        rfl
    have h2 := congrArg (fun P => P.coeff i) h_step_3546
    simpa [Polynomial.coeff_map] using h2
  · intro aux_sym_706
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun h hh => ?_
    obtain ⟨g', rfl⟩ := (hO h).1 hh
    simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
    exact fun h0 => aux_sym_706 ((T.ρ g'.1).injective (h0.trans (map_zero _).symm))

end h_step_27269

theorem complex_le_of_prime_lem {p : ℕ} (V : ValuationSubring ℂ) (aux_sym_6589 : V.valuation (p : ℂ) < 1) (hp : p.Prime) (π r : aux_sym_4014)
    (aux_sym_5293 : π ≠ 0) (h_step_13317 : V.valuation (π : ℂ) < 1) : ∃ J : ℕ, ∀ j ≥ J, V.valuation ((π : ℂ) ^ j * r) ≤ 1 := by
  by_cases hr : r = 0
  · exact ⟨0, fun j _ => by simp [hr]⟩
  have h_step_40064 : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hfin : ∀ x : aux_sym_4014, FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(x : ℂ)}) := fun x =>
    IntermediateField.adjoin.finiteDimensional (mem_algebraicClosure_iff'.1 x.2)
  have hr0 : (r : ℂ) ≠ 0 := fun h => hr (Subtype.ext h)
  have h_step_49412 : (π : ℂ) ≠ 0 := fun h => aux_sym_5293 (Subtype.ext h)
  obtain ⟨d, hd⟩ := finrank_complex_eq_of_intermediate_field_lem V aux_sym_6589 hp _ (r : ℂ) (IntermediateField.mem_adjoin_simple_self ℚ _) hr0
  obtain ⟨e, he⟩ := finrank_complex_eq_of_intermediate_field_lem V aux_sym_6589 hp _ (π : ℂ) (IntermediateField.mem_adjoin_simple_self ℚ _) h_step_49412
  set a := (Module.finrank ℚ (IntermediateField.adjoin ℚ {(r : ℂ)})).factorial with h_step_6211
  set c := (Module.finrank ℚ (IntermediateField.adjoin ℚ {(π : ℂ)})).factorial with h_step_12036
  have ha : 0 < a := Nat.factorial_pos _
  have hc : 0 < c := Nat.factorial_pos _
  have he0 : 0 < e := by
    by_contra h
    push Not at h
    have h1 : 1 ≤ V.valuation (p : ℂ) ^ e := one_le_zpow_of_nonpos₀ (zero_lt_iff.2 h_step_40064) aux_sym_6589.le h
    have h2 : V.valuation (π : ℂ) ^ c < 1 := pow_lt_one₀ zero_le h_step_13317 hc.ne'
    rw [he] at h2
    exact absurd h1 (not_le.2 h2)
  refine ⟨c * d.natAbs, fun j hj => ?_⟩
  have aux_sym_5336 : V.valuation (π : ℂ) ^ (j * (a * c)) = V.valuation (p : ℂ) ^ (e * ((j * a : ℕ) : ℤ)) := by
    rw [show j * (a * c) = c * (j * a) by ring, pow_mul, he, zpow_mul, zpow_natCast]
  have aux_sym_5555 : V.valuation (r : ℂ) ^ (a * c) = V.valuation (p : ℂ) ^ (d * (c : ℤ)) := by
    rw [pow_mul, hd, zpow_mul, zpow_natCast]
  have h1 : (c : ℤ) * |d| ≤ (j : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).2 hj
    push_cast at h
    exact h
  have aux_sym_4200 : 0 ≤ e * ((j * a : ℕ) : ℤ) + d * (c : ℤ) := by
    have h2 : -(d * (c : ℤ)) ≤ (c : ℤ) * |d| := by nlinarith [neg_abs_le d, abs_nonneg d]
    have aux_sym_4153 : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have hj0 : (0 : ℤ) ≤ j := by positivity
    have h4 : (j : ℤ) ≤ j * a := by nlinarith
    have h5 : (j : ℤ) * a ≤ e * (j * a) := le_mul_of_one_le_left (by positivity) (by omega)
    have h3 : (j : ℤ) ≤ e * ((j * a : ℕ) : ℤ) := by push_cast; linarith
    linarith
  have hX : V.valuation ((π : ℂ) ^ j * r) ^ (a * c) ≤ 1 ^ (a * c) := by
    rw [one_pow, map_mul, map_pow, mul_pow, ← pow_mul, aux_sym_5336, aux_sym_5555, ← zpow_add₀ h_step_40064]
    exact (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 h_step_40064) aux_sym_6589.le aux_sym_4200).trans_eq (zpow_zero _)
  exact (pow_le_pow_iff_left₀ zero_le zero_le (Nat.mul_ne_zero ha.ne' hc.ne')).1 hX

theorem mem_of_finset_sum_lem {Ω : Type} [Field Ω] (w : ValuationSubring Ω) (x : Ω) (n : ℕ) (b : ℕ → Ω)
    (hb : ∀ i < n, b i ∈ w) (h : x ^ n + ∑ i ∈ Finset.range n, b i * x ^ i = 0) : x ∈ w := by
  by_contra hx
  rw [← w.valuation_le_one_iff, not_le] at hx
  have hx0 : w.valuation x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hlt : ∀ i ∈ Finset.range n, w.valuation (b i * x ^ i) < w.valuation x ^ n := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [map_mul, map_pow]
    calc w.valuation (b i) * w.valuation x ^ i ≤ 1 * w.valuation x ^ i :=
          mul_le_mul_of_nonneg_right ((w.valuation_le_one_iff _).2 (hb i hi')) zero_le
      _ = w.valuation x ^ i := one_mul _
      _ < w.valuation x ^ n := pow_lt_pow_right₀ hx hi'
  have hs := Valuation.map_sum_lt w.valuation (pow_ne_zero n hx0) hlt
  have he : ∑ i ∈ Finset.range n, b i * x ^ i = - x ^ n := by linear_combination h
  rw [he, Valuation.map_neg, map_pow] at hs
  exact lt_irrefl _ hs

theorem alg_hom_mem_of_prime_complex_lem_2 {T : aux_sym_6157} (m : T.aux_sym_6412) {p : ℕ} (V : ValuationSubring ℂ) (aux_sym_6589 : V.valuation (p : ℂ) < 1)
    (hp : p.Prime) (π : aux_sym_4014) (aux_sym_5293 : π ≠ 0) (h_step_13317 : V.valuation (π : ℂ) < 1) (c : T.R)
    (hc : c ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z)) :
    ∃ J : ℕ, ∀ j ≥ J, algebraMap aux_sym_4014 T.R π ^ j * c ∈ m.A V ⊤ := by
  have h_step_44733 : algebraMap aux_sym_4014 T.R π ∈ m.A V ⊤ :=
    alg_hom_mem_of_intermediate_field_complex_lem m V π ((V.valuation_le_one_iff _).1 h_step_13317.le) IntermediateField.mem_top
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨0, fun j _ => mul_mem (pow_mem h_step_44733 j) (Subring.subset_closure (Or.inr ⟨i, rfl⟩))⟩
  | algebraMap r =>
    obtain ⟨J, aux_sym_5952⟩ := complex_le_of_prime_lem V aux_sym_6589 hp π r aux_sym_5293 h_step_13317
    refine ⟨J, fun j hj => ?_⟩
    rw [← map_pow, ← map_mul]
    refine alg_hom_mem_of_intermediate_field_complex_lem m V _ ?_ IntermediateField.mem_top
    rw [← V.valuation_le_one_iff]
    have h := aux_sym_5952 j hj
    push_cast
    exact h
  | add x y _ _ hx hy =>
    obtain ⟨aux_sym_6704, h1⟩ := hx
    obtain ⟨aux_sym_2033, h2⟩ := hy
    exact ⟨max aux_sym_6704 aux_sym_2033, fun j hj => by
      rw [mul_add]
      exact add_mem (h1 j (le_of_max_le_left hj)) (h2 j (le_of_max_le_right hj))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨aux_sym_6704, h1⟩ := hx
    obtain ⟨aux_sym_2033, h2⟩ := hy
    refine ⟨aux_sym_6704 + aux_sym_2033, fun j hj => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = aux_sym_6704 + k := ⟨j - aux_sym_6704, by omega⟩
    have e : algebraMap aux_sym_4014 T.R π ^ (aux_sym_6704 + k) * (x * y) =
        (algebraMap aux_sym_4014 T.R π ^ aux_sym_6704 * x) * (algebraMap aux_sym_4014 T.R π ^ k * y) := by
      rw [pow_add]
      ring
    rw [e]
    exact mul_mem (h1 aux_sym_6704 le_rfl) (h2 k (by omega))

theorem alg_hom_mem_of_prime_complex_lem {T : aux_sym_6157} (m : T.aux_sym_6412) {p : ℕ} (V : ValuationSubring ℂ) (aux_sym_6589 : V.valuation (p : ℂ) < 1)
    (hp : p.Prime) (π : aux_sym_4014) (aux_sym_5293 : π ≠ 0) (h_step_13317 : V.valuation (π : ℂ) < 1)
    {w : ValuationSubring T.Ω} (hw : m.AuxNs417 V w) (f : T.R) :
    ∃ J : ℕ, T.ι (algebraMap aux_sym_4014 T.R π ^ J * f) ∈ w := by
  classical
  obtain ⟨P, h_step_1237, hPf, hPc, -⟩ := poly_coeff_ne_zero_lem_6 m f
  choose J aux_sym_5952 using fun i => alg_hom_mem_of_prime_complex_lem_2 m V aux_sym_6589 hp π aux_sym_5293 h_step_13317 (P.coeff i) (hPc i)
  obtain ⟨t, ht⟩ : ∃ t, t = algebraMap aux_sym_4014 T.R π ^ ((Finset.range P.natDegree).sup J) := ⟨_, rfl⟩
  refine ⟨(Finset.range P.natDegree).sup J, ?_⟩
  rw [← ht]
  apply mem_of_finset_sum_lem w (T.ι (t * f)) P.natDegree (fun i => T.ι (P.coeff i * t ^ (P.natDegree - i)))
  · intro i hi
    have hle : J i ≤ (Finset.range P.natDegree).sup J * (P.natDegree - i) :=
      le_trans (Finset.le_sup (f := J) (Finset.mem_range.2 hi)) (Nat.le_mul_of_pos_right _ (by omega))
    have hmem := aux_sym_5952 i _ hle
    have e : P.coeff i * t ^ (P.natDegree - i) =
        algebraMap aux_sym_4014 T.R π ^ ((Finset.range P.natDegree).sup J * (P.natDegree - i)) * P.coeff i := by
      rw [ht, ← pow_mul, mul_comm]
    show T.ι (P.coeff i * t ^ (P.natDegree - i)) ∈ w
    rw [e]
    exact (hw ⟨_, hmem⟩).1
  · have aux_sym_398 : P.eval f = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * f ^ i := Polynomial.eval_eq_sum_range f
    have key : ∑ i ∈ Finset.range P.natDegree, P.coeff i * t ^ (P.natDegree - i) * (t * f) ^ i + (t * f) ^ P.natDegree =
        t ^ P.natDegree * P.eval f := by
      rw [aux_sym_398, Finset.sum_range_succ, h_step_1237.coeff_natDegree, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ P.natDegree := le_of_lt (Finset.mem_range.1 hi)
        have e2 : t ^ P.natDegree = t ^ (P.natDegree - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
        rw [e2]
        ring
      · ring
    have h0 : ∑ i ∈ Finset.range P.natDegree, P.coeff i * t ^ (P.natDegree - i) * (t * f) ^ i + (t * f) ^ P.natDegree = 0 := by
      rw [key, hPf, mul_zero]
    have h1 := congrArg T.ι h0
    rw [map_add, map_sum, map_zero] at h1
    rw [add_comm]
    simpa only [map_mul, map_pow] using h1

theorem alg_hom_le_of_submodule_prime_lem {T : aux_sym_6157} (m : T.aux_sym_6412) {p : ℕ} (V : ValuationSubring ℂ) (aux_sym_6589 : V.valuation (p : ℂ) < 1)
    (hp : p.Prime) (π : aux_sym_4014) (aux_sym_5293 : π ≠ 0) (h_step_13317 : V.valuation (π : ℂ) < 1)
    {w : ValuationSubring T.Ω} (hw : m.AuxNs417 V w) (h_step_45755 : (m.aux_sym_251 V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn aux_sym_4014 id S) (h_step_15628 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.aux_sym_2745 V ⊤) S)
    (b : T.R) (hb : b ≠ 0) :
    ∃ J : ℕ, w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ^ J ≤ w.valuation (T.ι b) := by
  obtain ⟨P, h_step_1237, hPb, hPc, hP0⟩ := poly_coeff_ne_zero_lem_6 m b
  have hc0 := hP0 hb
  have hQ : b * P.divX.eval b = - P.coeff 0 := by
    have h := congrArg (Polynomial.eval b) (Polynomial.X_mul_divX_add P)
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hPb] at h
    linear_combination h
  obtain ⟨aux_sym_6704, hJ1⟩ := alg_hom_mem_of_prime_complex_lem m V aux_sym_6589 hp π aux_sym_5293 h_step_13317 hw (P.divX.eval b)
  obtain ⟨aux_sym_2033, hJ2⟩ := alg_hom_mem_of_prime_complex_lem_2 m V aux_sym_6589 hp π aux_sym_5293 h_step_13317 _ (hPc 0)
  have hmem := hJ2 aux_sym_2033 le_rfl
  have h_step_54064 : algebraMap aux_sym_4014 T.R π ≠ 0 := (map_ne_zero_iff _ (algebraMap aux_sym_4014 T.R).injective).2 aux_sym_5293
  have aux_sym_8036 : algebraMap aux_sym_4014 T.R π ^ aux_sym_2033 * P.coeff 0 ≠ 0 := mul_ne_zero (pow_ne_zero _ h_step_54064) hc0
  obtain ⟨d, aux_sym_6653, h_step_31238, -, g', -, h_step_24229, aux_sym_4448, aux_sym_2720⟩ := alg_hom_complex_ne_zero_of_intermediate_field_lem_2 m V h_step_45755 hS h_step_15628 h_step_15628 _ hmem aux_sym_8036
  have h_step_19386 : w.valuation (T.ι g') = 1 := by
    obtain ⟨h1, h2⟩ := hw ⟨g', h_step_24229⟩
    exact le_antisymm ((w.valuation_le_one_iff _).2 h1) (not_lt.1 fun h => aux_sym_2720 (h2.1 h))
  obtain ⟨aux_sym_8014, aux_sym_9446⟩ := complex_le_of_prime_lem V aux_sym_6589 hp π d⁻¹ aux_sym_5293 h_step_13317
  have hq : ((π ^ aux_sym_8014 * d⁻¹ : aux_sym_4014) : ℂ) ∈ V := by
    rw [← V.valuation_le_one_iff]
    have h := aux_sym_9446 aux_sym_8014 le_rfl
    push_cast
    exact h
  have h_step_38850 := (alg_hom_complex_iff_lem m V h_step_45755 hw (π ^ aux_sym_8014 * d⁻¹) hq).1
  have hx1 : w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ≤ 1 :=
    (alg_hom_complex_iff_lem m V h_step_45755 hw π ((V.valuation_le_one_iff _).1 h_step_13317.le)).1
  have hA : w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ^ aux_sym_8014 ≤ w.valuation (T.ι (algebraMap aux_sym_4014 T.R d)) := by
    have e : T.ι (algebraMap aux_sym_4014 T.R π) ^ aux_sym_8014 = T.ι (algebraMap aux_sym_4014 T.R (π ^ aux_sym_8014 * d⁻¹)) * T.ι (algebraMap aux_sym_4014 T.R d) := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ aux_sym_6653, mul_one]
    rw [← map_pow, e, map_mul]
    calc w.valuation (T.ι (algebraMap aux_sym_4014 T.R (π ^ aux_sym_8014 * d⁻¹))) * w.valuation (T.ι (algebraMap aux_sym_4014 T.R d))
        ≤ 1 * w.valuation (T.ι (algebraMap aux_sym_4014 T.R d)) := mul_le_mul_of_nonneg_right h_step_38850 zero_le
      _ = _ := one_mul _
  have hB : w.valuation (T.ι (algebraMap aux_sym_4014 T.R d)) =
      w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ^ aux_sym_2033 * (w.valuation (T.ι b) * w.valuation (T.ι (P.divX.eval b))) := by
    have e1 := congrArg (fun x => w.valuation (T.ι x)) aux_sym_4448
    simp only [map_mul, map_pow, h_step_19386, mul_one] at e1
    rw [← e1]
    have e2 : P.coeff 0 = -(b * P.divX.eval b) := by rw [hQ, neg_neg]
    rw [e2, map_neg, Valuation.map_neg, map_mul, map_mul]
  have h1 : w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ^ aux_sym_6704 * w.valuation (T.ι (P.divX.eval b)) ≤ 1 := by
    have h := (w.valuation_le_one_iff _).2 hJ1
    simp only [map_mul, map_pow] at h
    exact h
  refine ⟨aux_sym_8014 + aux_sym_6704, ?_⟩
  calc w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ^ (aux_sym_8014 + aux_sym_6704)
      = w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ^ aux_sym_8014 * w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ^ aux_sym_6704 := pow_add _ _ _
    _ ≤ (w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ^ aux_sym_2033 * (w.valuation (T.ι b) * w.valuation (T.ι (P.divX.eval b)))) *
        w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ^ aux_sym_6704 := mul_le_mul_of_nonneg_right (hB ▸ hA) zero_le
    _ = (w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ^ aux_sym_2033 * w.valuation (T.ι b)) *
        (w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ^ aux_sym_6704 * w.valuation (T.ι (P.divX.eval b))) := by ac_rfl
    _ ≤ (w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ^ aux_sym_2033 * w.valuation (T.ι b)) * 1 :=
        mul_le_mul_of_nonneg_left h1 zero_le
    _ = w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ^ aux_sym_2033 * w.valuation (T.ι b) := mul_one _
    _ ≤ 1 * w.valuation (T.ι b) := mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hx1) zero_le
    _ = w.valuation (T.ι b) := one_mul _

theorem aux_lem_33500 : complexDef_384 := by
  intro T m V p hG w hw π aux_sym_5293 h_step_13317 y
  obtain ⟨hp, aux_sym_2821, h_step_30132, s, h_step_5478, h_step_48755⟩ := hG
  obtain ⟨S, hS, h_step_15628⟩ := h_step_48755.aux_sym_2410
  have aux_sym_6589 : V.valuation (p : ℂ) < 1 := h_step_48755.aux_sym_4978.1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := T.R) y
  have aux_sym_989 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have h_step_8747 : T.ι b ≠ 0 := fun h => aux_sym_989 (hι (h.trans (map_zero _).symm))
  obtain ⟨aux_sym_6704, hJ1⟩ := alg_hom_mem_of_prime_complex_lem m V aux_sym_6589 hp π aux_sym_5293 h_step_13317 hw a
  obtain ⟨aux_sym_2033, hJ2⟩ := alg_hom_le_of_submodule_prime_lem m V aux_sym_6589 hp π aux_sym_5293 h_step_13317 hw h_step_48755.aux_sym_9431 hS (h_step_15628 ⊤ le_top) b aux_sym_989
  refine ⟨aux_sym_6704 + aux_sym_2033, ?_⟩
  rw [← w.valuation_le_one_iff]
  have e : aux_decl_458 T π ^ (aux_sym_6704 + aux_sym_2033) * (T.ι a / T.ι b) =
      T.ι (algebraMap aux_sym_4014 T.R π ^ aux_sym_6704 * a) * (T.ι (algebraMap aux_sym_4014 T.R π) ^ aux_sym_2033 / T.ι b) := by
    rw [map_mul, map_pow, pow_add]
    ring
  rw [e, map_mul, map_div₀, map_pow]
  have h1 := (w.valuation_le_one_iff _).2 hJ1
  have h2 : w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ^ aux_sym_2033 / w.valuation (T.ι b) ≤ 1 :=
    div_le_one_of_le₀ hJ2 zero_le
  calc w.valuation (T.ι (algebraMap aux_sym_4014 T.R π ^ aux_sym_6704 * a)) *
        (w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ^ aux_sym_2033 / w.valuation (T.ι b))
      ≤ 1 * (w.valuation (T.ι (algebraMap aux_sym_4014 T.R π)) ^ aux_sym_2033 / w.valuation (T.ι b)) :=
        mul_le_mul_of_nonneg_right h1 zero_le
    _ ≤ 1 := by rw [one_mul]; exact h2

theorem aux_lem_8795 (hD : intermediateFieldComplexDef_10) : AuxNs4880 := aux_decl_899 hD aux_lem_33500

end h_step_18248

section h_step_29520
open Polynomial

theorem le_of_intermediate_field_complex_lem_10 (T : aux_sym_6157) {K K' : IntermediateField ℚ ℂ} (h : K ≤ K') (u : Set T.R) :
    aux_sym_10258 T K u ≤ aux_sym_10258 T K' u := by
  apply Subfield.closure_mono
  apply Set.image_mono
  apply Set.union_subset_union_left
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨b, ?_, rfl⟩
  simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf] at hb ⊢
  exact ⟨hb.1, h hb.2⟩

theorem intermediate_field_complex_mem_lem_3 (T : aux_sym_6157) (u : Set T.R) (y : T.Ω) (hy : y ∈ aux_sym_10258 T ⊤ u) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ y ∈ aux_sym_10258 T K u := by
  let ι' := {K : IntermediateField ℚ ℂ // FiniteDimensional ℚ K}
  have hdir : Directed (· ≤ ·) (fun K : ι' => aux_sym_10258 T K.1 u) := by
    intro K1 K2
    have := K1.2
    have := K2.2
    exact ⟨⟨K1.1 ⊔ K2.1, inferInstance⟩, le_of_intermediate_field_complex_lem_10 T le_sup_left u, le_of_intermediate_field_complex_lem_10 T le_sup_right u⟩
  have hle : aux_sym_10258 T ⊤ u ≤ ⨆ K : ι', aux_sym_10258 T K.1 u := by
    apply Subfield.closure_le.2
    rintro _ ⟨c, hc, rfl⟩
    rcases hc with hc | hc
    · obtain ⟨b, -, rfl⟩ := hc
      have hb : IsAlgebraic ℚ (b : ℂ) := mem_algebraicClosure_iff.1 b.2
      have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(b : ℂ)}) :=
        IntermediateField.adjoin.finiteDimensional hb.isIntegral
      refine (le_iSup (fun K : ι' => aux_sym_10258 T K.1 u) ⟨IntermediateField.adjoin ℚ {(b : ℂ)}, inferInstance⟩)
        (Subfield.subset_closure ⟨algebraMap aux_sym_4014 T.R b, Or.inl ⟨b, ?_, rfl⟩, rfl⟩)
      simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf]
      exact ⟨ValuationSubring.mem_top _, IntermediateField.mem_adjoin_simple_self ℚ (b : ℂ)⟩
    · exact (le_iSup (fun K : ι' => aux_sym_10258 T K.1 u) ⟨⊥, inferInstance⟩)
        (Subfield.subset_closure ⟨c, Or.inr hc, rfl⟩)
  have : Nonempty ι' := ⟨⟨⊥, inferInstance⟩⟩
  obtain ⟨K, hK⟩ := (Subfield.mem_iSup_of_directed hdir).1 (hle hy)
  exact ⟨K.1, K.2, hK⟩

theorem intermediate_field_complex_mem_lem_4 (T : aux_sym_6157) (u : Set T.R) (Y : Set T.Ω) (hY : Y.Finite) (h : Y ⊆ aux_sym_10258 T ⊤ u) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ y ∈ Y, y ∈ aux_sym_10258 T K u := by
  haveI : Finite Y := hY.to_subtype
  choose aux_sym_9807 hKs hy' using fun y : Y => intermediate_field_complex_mem_lem_3 T u y.1 (h y.2)
  haveI : ∀ y, FiniteDimensional ℚ (aux_sym_9807 y) := hKs
  exact ⟨⨆ y, aux_sym_9807 y, inferInstance, fun y hy => le_of_intermediate_field_complex_lem_10 T (le_iSup aux_sym_9807 ⟨y, hy⟩) u (hy' ⟨y, hy⟩)⟩

theorem le_of_intermediate_field_complex_lem (T : aux_sym_6157) (K : IntermediateField ℚ ℂ) (z u : Set T.R) : aux_sym_10258 T K z ≤ aux_sym_10258 T K (z ∪ u) :=
  Subfield.closure_mono (Set.image_mono (Set.union_subset_union_right _ Set.subset_union_left))

theorem aux_lem_28892 {T : aux_sym_6157} (m : T.aux_sym_6412) (f : T.R) : (Set.range (fun g : m.Γ => T.ρ g.1 f)).Finite := by
  obtain ⟨A', hA', hfix⟩ := T.aux_sym_10587 f
  have hidx : (A'.subgroupOf m.Γ).index ≠ 0 := m.op.2 A' hA'
  have : (A'.subgroupOf m.Γ).FiniteIndex := ⟨hidx⟩
  let φ : m.Γ ⧸ A'.subgroupOf m.Γ → T.R := Quotient.lift (fun g : m.Γ => T.ρ g.1 f) (by
    intro a b hab
    have hmem : ((a⁻¹ * b : m.Γ) : T.G) ∈ A' := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    have h1 : T.ρ ((a⁻¹ * b : m.Γ) : T.G) f = f := hfix _ hmem
    show T.ρ a.1 f = T.ρ b.1 f
    have hb : b.1 = a.1 * ((a⁻¹ * b : m.Γ) : T.G) := by simp
    rw [hb, map_mul, AlgEquiv.mul_apply, h1])
  have e : Set.range (fun g : m.Γ => T.ρ g.1 f) = Set.range φ := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
  rw [e]
  exact Set.finite_range φ

theorem card_le_of_subgroup_lem {T : aux_sym_6157} (m : T.aux_sym_6412) (A : Subgroup T.G) (hA : A ∈ T.Op) (f : T.R)
    (hf : ∀ g ∈ m.Γ, g ∈ A → T.ρ g f = f) :
    (aux_lem_28892 m f).toFinset.card ≤ A.relIndex m.Γ := by
  classical
  have hidx : (A.subgroupOf m.Γ).index ≠ 0 := m.op.2 A hA
  have : (A.subgroupOf m.Γ).FiniteIndex := ⟨hidx⟩
  letI := (A.subgroupOf m.Γ).fintypeQuotientOfFiniteIndex
  let φ : m.Γ ⧸ A.subgroupOf m.Γ → T.R := Quotient.lift (fun g : m.Γ => T.ρ g.1 f) (by
    intro a b hab
    have hmem : ((a⁻¹ * b : m.Γ) : T.G) ∈ A := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    have h1 : T.ρ ((a⁻¹ * b : m.Γ) : T.G) f = f := hf _ (a⁻¹ * b).2 hmem
    show T.ρ a.1 f = T.ρ b.1 f
    have hb : b.1 = a.1 * ((a⁻¹ * b : m.Γ) : T.G) := by simp
    rw [hb, map_mul, AlgEquiv.mul_apply, h1])
  have e : (aux_lem_28892 m f).toFinset = Finset.univ.image φ := by
    ext x
    rw [Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, Finset.mem_univ _, rfl⟩
    · rintro ⟨q, -, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
  rw [e]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  exact le_rfl

theorem poly_card_ne_zero_lem {T : aux_sym_6157} (m : T.aux_sym_6412) (f : T.R) : ∃ P : Polynomial T.R, P.Monic ∧ P.eval f = 0 ∧
    (∀ i, P.coeff i ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z)) ∧ (f ≠ 0 → P.coeff 0 ≠ 0) ∧
    P.natDegree = (aux_lem_28892 m f).toFinset.card := by
  classical
  have hO : ∀ h, h ∈ (aux_lem_28892 m f).toFinset ↔ ∃ g : m.Γ, T.ρ g.1 f = h := fun h => by
    rw [Set.Finite.mem_toFinset]
    rfl
  refine ⟨∏ h ∈ (aux_lem_28892 m f).toFinset, (Polynomial.X - Polynomial.C h), monic_prod_of_monic _ _ fun h _ => monic_X_sub_C h,
    ?_, ?_, ?_, ?_⟩
  · rw [eval_prod]
    apply Finset.prod_eq_zero ((hO f).2 ⟨1, by simp⟩)
    simp
  · intro i
    refine (m.full _).1 fun g hg => ?_
    have h_step_3546 : (∏ h ∈ (aux_lem_28892 m f).toFinset, (Polynomial.X - Polynomial.C h)).map (T.ρ g : T.R →+* T.R) =
        ∏ h ∈ (aux_lem_28892 m f).toFinset, (Polynomial.X - Polynomial.C h) := by
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      refine Finset.prod_nbij (fun h => T.ρ g h) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine (hO _).2 ⟨⟨g, hg⟩ * g', ?_⟩
        simp [map_mul, AlgEquiv.mul_apply]
      · intro a _ b _ hab
        exact (T.ρ g).injective hab
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine ⟨T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f, (hO _).2 ⟨_, rfl⟩, ?_⟩
        show T.ρ g (T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f) = T.ρ g'.1 f
        rw [← AlgEquiv.mul_apply, ← map_mul]
        simp
      · intro a _
        rfl
    have h2 := congrArg (fun P => P.coeff i) h_step_3546
    simpa [Polynomial.coeff_map] using h2
  · intro aux_sym_706
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun h hh => ?_
    obtain ⟨g', rfl⟩ := (hO h).1 hh
    simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
    exact fun h0 => aux_sym_706 ((T.ρ g'.1).injective (h0.trans (map_zero _).symm))
  · rw [natDegree_prod_of_monic]
    · simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    · intro h _
      exact monic_X_sub_C h

def algHomSubalgebraSubgroupDef {T : aux_sym_6157} (m : T.aux_sym_6412) (A : Subgroup T.G) : Subalgebra aux_sym_4014 T.R where
  carrier := {f | ∀ g ∈ m.Γ, g ∈ A → T.ρ g f = f}
  mul_mem' := by
    intro a b ha hb g hg hgA
    rw [map_mul, ha g hg hgA, hb g hg hgA]
  add_mem' := by
    intro a b ha hb g hg hgA
    rw [map_add, ha g hg hgA, hb g hg hgA]
  algebraMap_mem' := by
    intro c g _ _
    exact AlgEquiv.commutes _ c

theorem le_of_subgroup_lem_2 {T : aux_sym_6157} (m : T.aux_sym_6412) (A : Subgroup T.G) :
    Algebra.adjoin aux_sym_4014 (Set.range m.z) ≤ algHomSubalgebraSubgroupDef m A := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩ g hg _
  exact (m.full (m.z i)).2 (Algebra.subset_adjoin ⟨i, rfl⟩) g hg

theorem eval_mem_of_poly_subalgebra_lem {T : aux_sym_6157} (S : Subalgebra aux_sym_4014 T.R) (P : Polynomial T.R) (hP : ∀ i, P.coeff i ∈ S)
    (x : T.R) (hx : x ∈ S) : P.eval x ∈ S := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hx _)

theorem ne_zero_of_subgroup_lem {T : aux_sym_6157} (m : T.aux_sym_6412) (A : Subgroup T.G) (b : T.R) (hb : b ∈ algHomSubalgebraSubgroupDef m A) (aux_sym_989 : b ≠ 0) :
    ∃ c ∈ algHomSubalgebraSubgroupDef m A, b * c ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z) ∧ b * c ≠ 0 := by
  obtain ⟨P, -, hP, hc, h0, -⟩ := poly_card_ne_zero_lem m b
  have h2 := congrArg (eval b) (divX_mul_X_add P)
  rw [eval_add, eval_mul, eval_X, eval_C, hP] at h2
  have h3 : b * -(P.divX.eval b) = P.coeff 0 := by linear_combination -h2
  refine ⟨-(P.divX.eval b), neg_mem (eval_mem_of_poly_subalgebra_lem _ _ ?_ b hb), ?_, ?_⟩
  · intro i
    rw [coeff_divX]
    exact le_of_subgroup_lem_2 m A (hc _)
  · rw [h3]; exact hc 0
  · rw [h3]; exact h0 aux_sym_989

theorem aux_mem_lem_884 {T : aux_sym_6157} (m : T.aux_sym_6412) (x : T.R) (hx : x ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z)) :
    T.ι x ∈ aux_sym_10258 T ⊤ (Set.range m.z) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Subfield.subset_closure ⟨x, Or.inr hx, rfl⟩
  | algebraMap r =>
    refine Subfield.subset_closure ⟨algebraMap aux_sym_4014 T.R r, Or.inl ⟨r, ?_, rfl⟩, rfl⟩
    simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf]
    exact ⟨ValuationSubring.mem_top _, IntermediateField.mem_top (F := ℚ) (E := ℂ)⟩
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem poly_coeff_eq_zero_of_subgroup_lem {T : aux_sym_6157} (m : T.aux_sym_6412) (A : Subgroup T.G) (hA : A ∈ T.Op) (u : Set T.R) (hu : u ⊆ T.aux_sym_35 A)
    (θ : T.Ω) (hθ : θ ∈ aux_sym_10258 T ⊤ (Set.range m.z ∪ u)) :
    ∃ p : Polynomial T.Ω, p.Monic ∧ p.natDegree ≤ A.relIndex m.Γ ∧ p.eval θ = 0 ∧
      ∀ i, p.coeff i ∈ aux_sym_10258 T ⊤ (Set.range m.z) := by
  have hN : 1 ≤ A.relIndex m.Γ := Nat.one_le_iff_ne_zero.2 (m.op.2 A hA)
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have hX : (T.aux_sym_2745 ⊤ ⊤ : Set T.R) ∪ (Set.range m.z ∪ u) ⊆ algHomSubalgebraSubgroupDef m A := by
    rintro x (hx | hx | hx)
    · obtain ⟨r, -, rfl⟩ := Subring.mem_map.1 (SetLike.mem_coe.1 hx)
      exact Subalgebra.algebraMap_mem _ r
    · exact le_of_subgroup_lem_2 m A (Algebra.subset_adjoin hx)
    · intro g _ hgA
      exact hu hx g hgA
  have aux_sym_446 : Subring.closure (T.ι '' ((T.aux_sym_2745 ⊤ ⊤ : Set T.R) ∪ (Set.range m.z ∪ u))) ≤
      (algHomSubalgebraSubgroupDef m A).toSubring.map T.ι := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Subring.mem_map.2 ⟨x, hX hx, rfl⟩
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hθ
  obtain ⟨a, ha, rfl⟩ := Subring.mem_map.1 (aux_sym_446 hy)
  obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 (aux_sym_446 hw)
  by_cases aux_sym_989 : b = 0
  · subst aux_sym_989
    refine ⟨X, monic_X, by rw [natDegree_X]; exact hN, by simp, fun i => ?_⟩
    rw [coeff_X]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  obtain ⟨c, hc, hn, aux_sym_1930⟩ := ne_zero_of_subgroup_lem m A b hb aux_sym_989
  have hc0 : c ≠ 0 := fun h => aux_sym_1930 (by rw [h, mul_zero])
  have hfx : a * c ∈ algHomSubalgebraSubgroupDef m A := mul_mem ha hc
  obtain ⟨P, h_step_1237, hP, hPc, -, h_step_28935⟩ := poly_card_ne_zero_lem m (a * c)
  have hcard := card_le_of_subgroup_lem m A hA (a * c) hfx
  have h_step_55591 : T.ι (b * c) ≠ 0 := fun h => aux_sym_1930 (hι (h.trans (map_zero _).symm))
  have h_step_47313 : T.ι c ≠ 0 := fun h => hc0 (hι (h.trans (map_zero _).symm))
  have h_step_10715 : T.ι a / T.ι b = (T.ι (b * c))⁻¹ * T.ι (a * c) := by
    rw [inv_mul_eq_div, map_mul, map_mul, mul_div_mul_right _ _ h_step_47313]
  refine ⟨scaleRoots (P.map T.ι) (T.ι (b * c))⁻¹, (monic_scaleRoots_iff _).2 (h_step_1237.map _), ?_, ?_, ?_⟩
  · rw [natDegree_scaleRoots, natDegree_map_eq_of_injective hι, h_step_28935]
    exact hcard
  · rw [h_step_10715]
    have h := scaleRoots_eval₂_mul (RingHom.id T.Ω) (T.ι (a * c)) (T.ι (b * c))⁻¹ (p := P.map T.ι)
    have h' : eval ((T.ι (b * c))⁻¹ * T.ι (a * c)) (scaleRoots (P.map T.ι) (T.ι (b * c))⁻¹) =
        (T.ι (b * c))⁻¹ ^ (P.map T.ι).natDegree * eval (T.ι (a * c)) (P.map T.ι) := h
    rw [h', eval_map, eval₂_hom, hP, map_zero, mul_zero]
  · intro i
    rw [coeff_scaleRoots, coeff_map]
    exact mul_mem (aux_mem_lem_884 m _ (hPc i)) (pow_mem (inv_mem (aux_mem_lem_884 m _ hn)) _)

theorem poly_le_of_subgroup_lem {T : aux_sym_6157} (m : T.aux_sym_6412) (A : Subgroup T.G) (hA : A ∈ T.Op) (u : Set T.R) (hu : u ⊆ T.aux_sym_35 A)
    (θ : T.Ω) (hθ : θ ∈ aux_sym_10258 T ⊤ (Set.range m.z ∪ u)) :
    IsIntegral (aux_sym_10258 T ⊤ (Set.range m.z)) θ ∧ (minpoly (aux_sym_10258 T ⊤ (Set.range m.z)) θ).natDegree ≤ A.relIndex m.Γ := by
  obtain ⟨p, aux_sym_6094, hpd, hp0, hpc⟩ := poly_coeff_eq_zero_of_subgroup_lem m A hA u hu θ hθ
  have hl : p ∈ Polynomial.lifts (algebraMap (aux_sym_10258 T ⊤ (Set.range m.z)) T.Ω) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hpc n⟩, rfl⟩
  obtain ⟨q, hqp, h_step_8192, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl aux_sym_6094
  have aux_sym_2439 : Polynomial.aeval θ q = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hqp, hp0]
  refine ⟨⟨q, hqm, by rw [← Polynomial.aeval_def]; exact aux_sym_2439⟩, ?_⟩
  refine le_trans (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hqm.ne_zero aux_sym_2439)) ?_
  rw [h_step_8192]
  exact hpd


theorem intermediate_field_complex_le_of_subgroup_lem {T : aux_sym_6157} (m : T.aux_sym_6412) (A : Subgroup T.G) (hA : A ∈ T.Op) (u : Set T.R) (hu : u ⊆ T.aux_sym_35 A)
    (hfin : u.Finite) : ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
    FiniteDimensional ℚ K → AuxNs6552 (aux_sym_10258 T K (.range m.z)) (aux_sym_10258 T K (.range m.z ∪ u)) (A.relIndex m.Γ) := by
  classical
  haveI : CharZero T.Ω := charZero_of_injective_ringHom
    (f := ((algebraMap T.R T.Ω).comp (algebraMap aux_sym_4014 T.R)).comp (algebraMap ℚ aux_sym_4014)) (RingHom.injective _)
  set F := aux_sym_10258 T ⊤ (Set.range m.z) with hF
  haveI : CharZero F := charZero_of_inj_zero fun n h => by
    have h' := congrArg F.subtype h
    rw [map_natCast, map_zero] at h'
    exact Nat.cast_eq_zero.1 h'
  have hmem : ∀ x ∈ u, T.ι x ∈ aux_sym_10258 T ⊤ (Set.range m.z ∪ u) := fun x hx =>
    Subfield.subset_closure ⟨x, Or.inr (Or.inr hx), rfl⟩
  let E : IntermediateField F T.Ω := IntermediateField.adjoin F (T.ι '' u)
  haveI : Finite (T.ι '' u) := (hfin.image _).to_subtype
  have hint : ∀ x ∈ T.ι '' u, IsIntegral F x := by
    rintro _ ⟨x, hx, rfl⟩
    exact (poly_le_of_subgroup_lem m A hA u hu _ (hmem x hx)).1
  haveI : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin hint
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  have h_step_1497 : IntermediateField.adjoin F {(α : T.Ω)} = E := by
    simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
      congrArg IntermediateField.lift hα
  have aux_sym_2575 : ∀ x : F, algebraMap F T.Ω x ∈ aux_sym_10258 T ⊤ (Set.range m.z ∪ u) := fun x =>
    le_of_intermediate_field_complex_lem T ⊤ _ u x.2
  have h_step_54773 : E ≤ (aux_sym_10258 T ⊤ (Set.range m.z ∪ u)).toIntermediateField aux_sym_2575 := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmem x hx
  have h_step_8430 : (α : T.Ω) ∈ aux_sym_10258 T ⊤ (Set.range m.z ∪ u) := h_step_54773 α.2
  obtain ⟨h_step_12877, h_step_54590⟩ := poly_le_of_subgroup_lem m A hA u hu _ h_step_8430
  have hq : ∀ x ∈ u, ∃ q : Polynomial F, Polynomial.aeval (α : T.Ω) q = T.ι x := by
    intro x hx
    have h1 : T.ι x ∈ IntermediateField.adjoin F {(α : T.Ω)} := by
      rw [h_step_1497]
      exact IntermediateField.subset_adjoin F _ ⟨x, hx, rfl⟩
    have h2 : T.ι x ∈ (IntermediateField.adjoin F {(α : T.Ω)}).toSubalgebra := h1
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_step_12877.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at h2
    obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 h2
    exact ⟨q, hq⟩
  choose! q hq using hq
  set μ := minpoly F (α : T.Ω) with hμ
  let Y : Set T.Ω := Set.range (fun i : Fin (μ.natDegree + 1) => ((μ.coeff i : F) : T.Ω)) ∪
    ⋃ x ∈ u, Set.range (fun i : Fin ((q x).natDegree + 1) => (((q x).coeff i : F) : T.Ω))
  have h_step_10042 : Y.Finite := (Set.finite_range _).union (hfin.biUnion fun x _ => Set.finite_range _)
  have h_step_52333 : Y ⊆ aux_sym_10258 T ⊤ (Set.range m.z) := by
    rintro y (⟨i, rfl⟩ | hy)
    · exact (μ.coeff i).2
    · obtain ⟨x, -, i, rfl⟩ := Set.mem_iUnion₂.1 hy
      exact ((q x).coeff i).2
  obtain ⟨K₀, h_step_39077, hK₀⟩ := intermediate_field_complex_mem_lem_4 T _ Y h_step_10042 h_step_52333
  refine ⟨K₀, h_step_39077, fun K hK _ => ?_⟩
  set aux_sym_9203 := aux_sym_10258 T K (Set.range m.z) with h_step_34492
  have h_step_13760 : ∀ y ∈ Y, y ∈ aux_sym_9203 := fun y hy => le_of_intermediate_field_complex_lem_10 T hK _ (hK₀ y hy)
  have h_step_34323 : ∀ n, ((μ.coeff n : F) : T.Ω) ∈ aux_sym_9203 := by
    intro n
    by_cases hn : n ≤ μ.natDegree
    · exact h_step_13760 _ (Or.inl ⟨⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
      exact zero_mem _
  have h_step_40341 : ∀ x ∈ u, ∀ n, (((q x).coeff n : F) : T.Ω) ∈ aux_sym_9203 := by
    intro x hx n
    by_cases hn : n ≤ (q x).natDegree
    · exact h_step_13760 _ (Or.inr (Set.mem_iUnion₂.2 ⟨x, hx, ⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
      exact zero_mem _
  have hl : μ.map (algebraMap F T.Ω) ∈ Polynomial.lifts (algebraMap aux_sym_9203 T.Ω) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h_step_34323 n⟩, by rw [coeff_map]; rfl⟩
  obtain ⟨h_step_32945, h_step_31207, h_step_53673, h_step_15079⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((minpoly.monic h_step_12877).map _)
  have h_step_32213 : Polynomial.aeval (α : T.Ω) h_step_32945 = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_step_31207, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval F (α : T.Ω)
  have h_step_1779 : IsIntegral aux_sym_9203 (α : T.Ω) := ⟨h_step_32945, h_step_15079, by rw [← Polynomial.aeval_def]; exact h_step_32213⟩
  have hdk : h_step_32945.natDegree = μ.natDegree := by
    rw [h_step_53673, natDegree_map]
  have h_step_21006 : 0 < μ.natDegree := minpoly.natDegree_pos h_step_12877
  have hsub : aux_sym_10258 T K (Set.range m.z ∪ u) ≤ (IntermediateField.adjoin aux_sym_9203 {(α : T.Ω)}).toSubfield := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hx | hx | hx
    · exact IntermediateField.algebraMap_mem _ (⟨T.ι x, Subfield.subset_closure ⟨x, Or.inl hx, rfl⟩⟩ : aux_sym_9203)
    · exact IntermediateField.algebraMap_mem _ (⟨T.ι x, Subfield.subset_closure ⟨x, Or.inr hx, rfl⟩⟩ : aux_sym_9203)
    · show T.ι x ∈ IntermediateField.adjoin aux_sym_9203 {(α : T.Ω)}
      rw [← hq x hx, Polynomial.aeval_eq_sum_range]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      refine mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self aux_sym_9203 _) _)
      exact IntermediateField.algebraMap_mem _ (⟨_, h_step_40341 x hx i⟩ : aux_sym_9203)
  refine ⟨le_of_intermediate_field_complex_lem T K _ u, fun i : Fin (A.relIndex m.Γ) => (α : T.Ω) ^ (i : ℕ), fun y hy => ?_⟩
  have h2 : y ∈ (IntermediateField.adjoin aux_sym_9203 {(α : T.Ω)}).toSubalgebra := hsub hy
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_step_1779.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at h2
  obtain ⟨r, rfl⟩ := (AlgHom.mem_range _).1 h2
  have aux_sym_8036 : h_step_32945 ≠ 1 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_one, hdk] at this
    omega
  have hlt := natDegree_modByMonic_lt r h_step_15079 aux_sym_8036
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root h_step_32213, Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ?_⟩, rfl⟩)
  rw [Finset.mem_range] at hi
  omega

end h_step_29520

theorem aux_lem_26410 : AuxNs4880 :=
  aux_lem_8795 fun _ m _ _ _ A hA u hu hfin => intermediate_field_complex_le_of_subgroup_lem m A hA u hu hfin

end aux_sym_6671.AuxNs64
