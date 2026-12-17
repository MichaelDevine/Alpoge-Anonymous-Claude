import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private lemma mem_of_ideal_lem_24 (q : Ideal (𝓞 K)) (hq : q.IsPrime) (I J J' : Ideal (𝓞 K))
    (a b a' b' : 𝓞 K) (u u' : Kˣ) (hI : I ≠ ⊥) (ha : a ≠ 0) (ha' : a' ≠ 0) (h_step_53014 : ¬ J ≤ q)
    (h_step_26299 : ¬ J' ≤ q) (h1 : Ideal.span {a} * I = Ideal.span {b} * J)
    (h2 : Ideal.span {a'} * I = Ideal.span {b'} * J') (hu : (u : K) * (a : K) = (b : K))
    (hu' : (u' : K) * (a' : K) = (b' : K)) :
    u⁻¹ * u' ∈ AuxNs3766.AuxNs5869.idealSubgroupDef K q 0 := by
  obtain ⟨j, h_step_7750, h_step_33973⟩ := SetLike.not_le_iff_exists.mp h_step_53014
  obtain ⟨j', h_step_1047, h_step_11462⟩ := SetLike.not_le_iff_exists.mp h_step_26299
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
    rw [h1]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b) h_step_7750
  obtain ⟨i, h_step_50391, hi⟩ := Ideal.mem_span_singleton_mul.mp m1
  have aux_sym_1112 : a' * i ∈ Ideal.span {b'} * J' := by
    rw [← h2]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a') h_step_50391
  obtain ⟨c, -, hc⟩ := Ideal.mem_span_singleton_mul.mp aux_sym_1112
  have aux_sym_9946 : b' * j' ∈ Ideal.span {a'} * I := by
    rw [h2]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b') h_step_1047
  obtain ⟨i', h_step_55846, hi'⟩ := Ideal.mem_span_singleton_mul.mp aux_sym_9946
  have aux_sym_3185 : a * i' ∈ Ideal.span {b} * J := by
    rw [← h1]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) h_step_55846
  obtain ⟨d, -, hd⟩ := Ideal.mem_span_singleton_mul.mp aux_sym_3185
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
  have aux_sym_8036 : a * b * a' * b' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) ha') hb'
  have aux_sym_7858 : j * j' = c * d := by
    apply mul_left_cancel₀ aux_sym_8036
    calc a * b * a' * b' * (j * j') = (b * a' * j) * (a * b' * j') := by ring
      _ = (a * b' * c) * (b * a' * d) := by rw [e1, e2]
      _ = a * b * a' * b' * (c * d) := by ring
  have h_step_49406 : d ∉ q := by
    intro h_step_49406
    have : j * j' ∈ q := by rw [aux_sym_7858]; exact Ideal.mul_mem_left q c h_step_49406
    rcases hq.mem_or_mem this with h | h
    · exact h_step_33973 h
    · exact h_step_11462 h
  have hK : ((a : K) * b' * j') = (b : K) * a' * d := by
    have := congrArg (algebraMap (𝓞 K) K) e2
    simpa only [map_mul] using this
  have ha0 : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  have h_step_27332 : (a' : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha'
  have key : (u' : K) * j' = (u : K) * d := by
    apply mul_left_cancel₀ (mul_ne_zero ha0 h_step_27332)
    calc (a : K) * a' * ((u' : K) * j') = a * ((u' : K) * a') * j' := by ring
      _ = a * b' * j' := by rw [hu']
      _ = b * a' * d := hK
      _ = a * a' * ((u : K) * d) := by rw [← hu]; ring
  apply Subgroup.subset_closure
  refine ⟨d, j', h_step_49406, h_step_11462, ?_, by simp⟩
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc, key, ← mul_assoc,
    inv_mul_cancel₀ u.ne_zero, one_mul]

theorem aux_lem_16549 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (hS : ∀ p ∈ S, p.IsMaximal)
    (aux_sym_446 : AuxNs3766.AuxNs5869.numberFieldIdealDef_4 K (· ∈ S)) :
    ∃ ρ : Ideal (𝓞 K) → Kˣ ⧸ idealSubgroupFinsetDef_2 K n S k, idealFinsetDef_2 K n S k ρ ∧
      ∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ → ρ (I * J) = ρ I * ρ J := by
  classical
  have aux_sym_5723 : ∀ (a b : 𝓞 K), a ≠ 0 → b ≠ 0 → ∃ u : Kˣ, (u : K) * (a : K) = (b : K) := by
    intro a b ha hb
    refine ⟨Units.mk0 ((b : K) / a) (div_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr hb)
      (RingOfIntegers.coe_ne_zero_iff.mpr ha)), ?_⟩
    rw [Units.val_mk0, div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.mpr ha)]
  have rep : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ (J : Ideal (𝓞 K)) (a b : 𝓞 K) (u : Kˣ), J ≠ ⊥ ∧
      a ≠ 0 ∧ AuxNs5840 K S J ∧ Ideal.span {a} * I = Ideal.span {b} * J ∧
      (u : K) * (a : K) = (b : K) := by
    intro I hI
    obtain ⟨J, a, b, ha, hb, aux_sym_5952, h_step_26873, hsupp⟩ := aux_sym_446 I hI
    obtain ⟨u, hu⟩ := aux_sym_5723 a b ha hb
    exact ⟨J, a, b, u, aux_sym_5952, ha, hsupp, h_step_26873, hu⟩
  let ρ : Ideal (𝓞 K) → Kˣ ⧸ idealSubgroupFinsetDef_2 K n S k := fun I =>
    if h : I ≠ ⊥ then QuotientGroup.mk (s := idealSubgroupFinsetDef_2 K n S k) (Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (rep I h))))) else 1
  have h_step_40165 : idealFinsetDef_2 K n S k ρ := by
    intro I J a b u hI aux_sym_5952 ha hsupp h_step_26873 hu
    simp only [ρ, ne_eq, hI, not_false_eq_true, dite_true]
    obtain ⟨-, ha₀, h_step_46311, h_step_37728, h_step_22970⟩ := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (rep I hI))))
    rw [QuotientGroup.eq]
    apply le_sup_right (a := subgroupDef_19 K n ⊔ idealSubgroupFinsetDef_4 K S k)
    rw [AuxNs3766.AuxNs5869.idealSubgroupFinsetDef, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨h_step_43181, h_step_32101⟩
    exact mem_of_ideal_lem_24 q h_step_43181.isPrime I _ J _ _ a b _ u hI ha₀ ha
      (fun h => h_step_32101 (h_step_46311 q h_step_43181 h)) (fun h => h_step_32101 (hsupp q h_step_43181 h)) h_step_37728 h_step_26873 h_step_22970 hu
  refine ⟨ρ, h_step_40165, ?_⟩
  intro I J hI aux_sym_5952
  obtain ⟨J₁, a, b, u, hJ₁, ha, hs₁, h_step_34877, hu⟩ := rep I hI
  obtain ⟨J₂, a', b', u', h_step_18401, ha', hs₂, h_step_13417, hu'⟩ := rep J aux_sym_5952
  have hIJ : I * J ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hI h
    · exact aux_sym_5952 h
  have h_step_16957 : J₁ * J₂ ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hJ₁ h
    · exact h_step_18401 h
  have hsupp : AuxNs5840 K S (J₁ * J₂) := by
    intro Q hQ hle
    rcases hQ.isPrime.mul_le.mp hle with h | h
    · exact hs₁ Q hQ h
    · exact hs₂ Q hQ h
  have h_step_26873 : Ideal.span {a * a'} * (I * J) = Ideal.span {b * b'} * (J₁ * J₂) := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
    calc Ideal.span {a} * Ideal.span {a'} * (I * J)
        = (Ideal.span {a} * I) * (Ideal.span {a'} * J) := by ring
      _ = (Ideal.span {b} * J₁) * (Ideal.span {b'} * J₂) := by rw [h_step_34877, h_step_13417]
      _ = Ideal.span {b} * Ideal.span {b'} * (J₁ * J₂) := by ring
  have h_step_22072 : ((u * u' : Kˣ) : K) * ((a * a' : 𝓞 K) : K) = ((b * b' : 𝓞 K) : K) := by
    calc ((u * u' : Kˣ) : K) * ((a * a' : 𝓞 K) : K) = ((u : K) * a) * ((u' : K) * a') := by
          push_cast; ring
      _ = ((b * b' : 𝓞 K) : K) := by rw [hu, hu']; push_cast; ring
  rw [h_step_40165 (I * J) (J₁ * J₂) (a * a') (b * b') (u * u') hIJ h_step_16957 (mul_ne_zero ha ha') hsupp h_step_26873
    h_step_22072, h_step_40165 I J₁ a b u hI hJ₁ ha hs₁ h_step_34877 hu, h_step_40165 J J₂ a' b' u' aux_sym_5952 h_step_18401 ha' hs₂ h_step_13417 hu',
    QuotientGroup.mk_mul]

end

end AuxNs288.AuxNs3937.AuxNs1215
