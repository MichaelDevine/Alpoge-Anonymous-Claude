import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.CoreArithmeticNs640Ideal82

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private lemma witt_subspace_mem_of_ideal_prime_lem (q : Ideal (𝓞 K)) (hq : q.IsPrime) (I J J' : Ideal (𝓞 K))
    (a b a' b' : 𝓞 K) (u u' : Kˣ) (hI : I ≠ ⊥) (ha : a ≠ 0) (ha' : a' ≠ 0) (h_le_hyp_14648 : ¬ J ≤ q)
    (h_le_hyp_7352 : ¬ J' ≤ q) (h1 : Ideal.span {a} * I = Ideal.span {b} * J)
    (h2 : Ideal.span {a'} * I = Ideal.span {b'} * J') (hu : (u : K) * (a : K) = (b : K))
    (hu' : (u' : K) * (a' : K) = (b' : K)) :
    u⁻¹ * u' ∈ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K q 0 := by
  obtain ⟨j, h_mem_hyp_632, h_mem_hyp_2638⟩ := SetLike.not_le_iff_exists.mp h_le_hyp_14648
  obtain ⟨j', h_step_hyp_1222, h_step_hyp_12998⟩ := SetLike.not_le_iff_exists.mp h_le_hyp_7352
  have hb : b ≠ 0 := by
    rintro rfl
    have : Ideal.span {a} * I = ⊥ := by rw [h1, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.bot_mul]
    rcases Ideal.mul_eq_bot.mp this with h | h
    · exact ha (Ideal.span_singleton_eq_bot.mp h)
    · exact hI h
  have hb' : b' ≠ 0 := by
    rintro rfl
    have : Ideal.span {a'} * I = ⊥ := by rw [h2, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.bot_mul]
    rcases Ideal.mul_eq_bot.mp this with h | h
    · exact ha' (Ideal.span_singleton_eq_bot.mp h)
    · exact hI h
  have m1 : b * j ∈ Ideal.span {a} * I := by
    rw [h1]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b) h_mem_hyp_632
  obtain ⟨i, h_mem_hyp_3908, hi⟩ := Ideal.mem_span_singleton_mul.mp m1
  have log_sum_prod_exists_lem : a' * i ∈ Ideal.span {b'} * J' := by
    rw [← h2]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a') h_mem_hyp_3908
  obtain ⟨c, -, hc⟩ := Ideal.mem_span_singleton_mul.mp log_sum_prod_exists_lem
  have abelian_heights_eq_lem_2914 : b' * j' ∈ Ideal.span {a'} * I := by
    rw [h2]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b') h_step_hyp_1222
  obtain ⟨i', h_step_hyp_63076, hi'⟩ := Ideal.mem_span_singleton_mul.mp abelian_heights_eq_lem_2914
  have val_fld_1812 : a * i' ∈ Ideal.span {b} * J := by
    rw [← h1]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) h_step_hyp_63076
  obtain ⟨d, -, hd⟩ := Ideal.mem_span_singleton_mul.mp val_fld_1812
  have e1 : b * a' * j = a * b' * c := by
    calc b * a' * j = a' * (b * j) := by ring
      _ = a' * (a * i) := by rw [hi]
      _ = a * (a' * i) := by ring
      _ = a * b' * c := by rw [← hc]; ring
  have e2 : a * b' * j' = b * a' * d := by
    calc a * b' * j' = a * (b' * j') := by ring
      _ = a * (a' * i') := by rw [hi']
      _ = a' * (a * i') := by ring
      _ = b * a' * d := by rw [← hd]; ring
  have coeff_ne_zero_of_val_lem : a * b * a' * b' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) ha') hb'
  have matrix_linear_eq_lem_9940 : j * j' = c * d := by
    apply mul_left_cancel₀ coeff_ne_zero_of_val_lem
    calc a * b * a' * b' * (j * j') = (b * a' * j) * (a * b' * j') := by ring
      _ = (a * b' * c) * (b * a' * d) := by rw [e1, e2]
      _ = a * b * a' * b' * (c * d) := by ring
  have h_diff_hyp_96 : d ∉ q := by
    intro h_diff_hyp_96
    have : j * j' ∈ q := by rw [matrix_linear_eq_lem_9940]; exact Ideal.mul_mem_left q c h_diff_hyp_96
    rcases hq.mem_or_mem this with h | h
    · exact h_mem_hyp_2638 h
    · exact h_step_hyp_12998 h
  have hK : ((a : K) * b' * j') = (b : K) * a' * d := by
    have := congrArg (algebraMap (𝓞 K) K) e2
    simpa only [map_mul] using this
  have ha0 : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  have h_ne_zero_hyp_982 : (a' : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha'
  have key : (u' : K) * j' = (u : K) * d := by
    apply mul_left_cancel₀ (mul_ne_zero ha0 h_ne_zero_hyp_982)
    calc (a : K) * a' * ((u' : K) * j') = a * ((u' : K) * a') * j' := by ring
      _ = a * b' * j' := by rw [hu']
      _ = b * a' * d := hK
      _ = a * a' * ((u : K) * d) := by rw [← hu]; ring
  apply Subgroup.subset_closure
  refine ⟨d, j', h_diff_hyp_96, h_step_hyp_12998, ?_, by simp⟩
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc, key, ← mul_assoc,
    inv_mul_cancel₀ u.ne_zero, one_mul]

theorem zmod_le_lem_62 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (hS : ∀ p ∈ S, p.IsMaximal)
    (polynomial_rings_eq_lem_148 : ArtinGaloisNs1706.WittSubspaceNs1036.IsIdealIdealExistsPred12 K (· ∈ S)) :
    ∃ ρ : Ideal (𝓞 K) → Kˣ ⧸ idealIdealDef_18 K n S k, IsIdealPropPred2 K n S k ρ ∧
      ∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ → ρ (I * J) = ρ I * ρ J := by
  classical
  have witt_subspace_eq_lem_1808 : ∀ (a b : 𝓞 K), a ≠ 0 → b ≠ 0 → ∃ u : Kˣ, (u : K) * (a : K) = (b : K) := by
    intro a b ha hb
    refine ⟨Units.mk0 ((b : K) / a) (div_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr hb)
      (RingOfIntegers.coe_ne_zero_iff.mpr ha)), ?_⟩
    rw [Units.val_mk0, div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.mpr ha)]
  have rep : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ (J : Ideal (𝓞 K)) (a b : 𝓞 K) (u : Kˣ), J ≠ ⊥ ∧
      a ≠ 0 ∧ LinearRecurrenceNs148 K S J ∧ Ideal.span {a} * I = Ideal.span {b} * J ∧
      (u : K) * (a : K) = (b : K) := by
    intro I hI
    obtain ⟨J, a, b, ha, hb, matrix_eq_zero_lem_168, h_mem_hyp_2074, hsupp⟩ := polynomial_rings_eq_lem_148 I hI
    obtain ⟨u, hu⟩ := witt_subspace_eq_lem_1808 a b ha hb
    exact ⟨J, a, b, u, matrix_eq_zero_lem_168, ha, hsupp, h_mem_hyp_2074, hu⟩
  let ρ : Ideal (𝓞 K) → Kˣ ⧸ idealIdealDef_18 K n S k := fun I =>
    if h : I ≠ ⊥ then QuotientGroup.mk (s := idealIdealDef_18 K n S k) (Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (rep I h))))) else 1
  have h_step_hyp_45502 : IsIdealPropPred2 K n S k ρ := by
    intro I J a b u hI matrix_eq_zero_lem_168 ha hsupp h_mem_hyp_2074 hu
    simp only [ρ, ne_eq, hI, not_false_eq_true, dite_true]
    obtain ⟨-, ha₀, h_step_hyp_52330, h_submodule_hyp_48, h_ne_zero_hyp_810⟩ := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (rep I hI))))
    rw [QuotientGroup.eq]
    apply le_sup_right (a := idealDef_82 K n ⊔ idealIdealDef_50 K S k)
    rw [ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨h_step_hyp_48790, h_mem_hyp_2486⟩
    exact witt_subspace_mem_of_ideal_prime_lem q h_step_hyp_48790.isPrime I _ J _ _ a b _ u hI ha₀ ha
      (fun h => h_mem_hyp_2486 (h_step_hyp_52330 q h_step_hyp_48790 h)) (fun h => h_mem_hyp_2486 (hsupp q h_step_hyp_48790 h)) h_submodule_hyp_48 h_mem_hyp_2074 h_ne_zero_hyp_810 hu
  refine ⟨ρ, h_step_hyp_45502, ?_⟩
  intro I J hI matrix_eq_zero_lem_168
  obtain ⟨J₁, a, b, u, hJ₁, ha, hs₁, h_step_hyp_39474, hu⟩ := rep I hI
  obtain ⟨J₂, a', b', u', h_le_hyp_5118, ha', hs₂, h_submodule_hyp_18, hu'⟩ := rep J matrix_eq_zero_lem_168
  have hIJ : I * J ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hI h
    · exact matrix_eq_zero_lem_168 h
  have h_le_hyp_4674 : J₁ * J₂ ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hJ₁ h
    · exact h_le_hyp_5118 h
  have hsupp : LinearRecurrenceNs148 K S (J₁ * J₂) := by
    intro Q hQ hle
    rcases hQ.isPrime.mul_le.mp hle with h | h
    · exact hs₁ Q hQ h
    · exact hs₂ Q hQ h
  have h_mem_hyp_2074 : Ideal.span {a * a'} * (I * J) = Ideal.span {b * b'} * (J₁ * J₂) := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
    calc Ideal.span {a} * Ideal.span {a'} * (I * J)
        = (Ideal.span {a} * I) * (Ideal.span {a'} * J) := by ring
      _ = (Ideal.span {b} * J₁) * (Ideal.span {b'} * J₂) := by rw [h_step_hyp_39474, h_submodule_hyp_18]
      _ = Ideal.span {b} * Ideal.span {b'} * (J₁ * J₂) := by ring
  have h_step_hyp_24928 : ((u * u' : Kˣ) : K) * ((a * a' : 𝓞 K) : K) = ((b * b' : 𝓞 K) : K) := by
    calc ((u * u' : Kˣ) : K) * ((a * a' : 𝓞 K) : K) = ((u : K) * a) * ((u' : K) * a') := by
          push_cast; ring
      _ = ((b * b' : 𝓞 K) : K) := by rw [hu, hu']; push_cast; ring
  rw [h_step_hyp_45502 (I * J) (J₁ * J₂) (a * a') (b * b') (u * u') hIJ h_le_hyp_4674 (mul_ne_zero ha ha') hsupp h_mem_hyp_2074
    h_step_hyp_24928, h_step_hyp_45502 I J₁ a b u hI hJ₁ ha hs₁ h_step_hyp_39474 hu, h_step_hyp_45502 J J₂ a' b' u' matrix_eq_zero_lem_168 h_le_hyp_5118 ha' hs₂ h_submodule_hyp_18 hu',
    QuotientGroup.mk_mul]

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
