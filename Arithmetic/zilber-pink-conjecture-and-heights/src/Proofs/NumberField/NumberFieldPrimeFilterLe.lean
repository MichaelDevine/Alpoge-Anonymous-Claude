module
public import Proofs.Topology.PrimeEventuallyFilterMem2
public import Proofs.NumberField.NumberFieldMatrixFinrank49

@[expose] public section

noncomputable section

namespace aux_sym_9833.Field.AuxNs305.NumberFieldPrimeNs2

theorem prod_le_of_finset_lem_16 {α : Type*} [DecidableEq α] (f : α → ℝ) (B X : ℝ) (hB : 1 ≤ B)
    (hX : 1 ≤ X) (s : Finset α) (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ B) (h : X ≤ ∏ a ∈ s, f a) :
    ∃ t ⊆ s, X ≤ ∏ a ∈ t, f a ∧ ∏ a ∈ t, f a ≤ B * X := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, subset_refl _, h, ?_⟩
    simp only [Finset.prod_empty] at h ⊢
    nlinarith
  | insert a s ha ih =>
    have hf' : ∀ b ∈ s, 0 ≤ f b ∧ f b ≤ B := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    by_cases hs : X ≤ ∏ b ∈ s, f b
    · obtain ⟨t, aux_sym_1270, h1, h2⟩ := ih hf' hs
      exact ⟨t, aux_sym_1270.trans (Finset.subset_insert a s), h1, h2⟩
    · push_neg at hs
      refine ⟨insert a s, subset_refl _, h, ?_⟩
      rw [Finset.prod_insert ha]
      have ha0 := hf a (Finset.mem_insert_self a s)
      have hp : 0 ≤ ∏ b ∈ s, f b := Finset.prod_nonneg fun b hb => (hf' b hb).1
      nlinarith [ha0.1, ha0.2]

end aux_sym_9833.Field.AuxNs305.NumberFieldPrimeNs2

namespace aux_sym_9833.Field.AuxNs305
open aux_sym_9833.Field

theorem log_finset_le_of_number_field_lem (L : Type) [Field L] [NumberField L] :
    ∃ Z₀ : ℝ, ∀ Z X : ℝ, Z₀ ≤ Z → 1 ≤ X → Real.log X ≤ Z →
      ∃ Qs : Finset Nat.Primes, (∀ Q ∈ Qs, aux_sym_8606 L Q ∧ Z < (Q : ℝ) ∧ (Q : ℝ) ≤ 4 * Z) ∧
        X ≤ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ∧ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ≤ 4 * Z * X := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 aux_sym_9833.eventually_filter_le_lem_65
  refine ⟨max a (max ((NumberField.discr L).natAbs : ℝ) 1), ?_⟩
  intro Z X aux_sym_5944 hX aux_sym_5417
  have h_step_37252 : a ≤ Z := le_of_max_le_left aux_sym_5944
  have h_step_38057 : ((NumberField.discr L).natAbs : ℝ) ≤ Z :=
    (le_max_left _ _).trans ((le_max_right _ _).trans aux_sym_5944)
  have aux_sym_1266 : 1 ≤ Z := (le_max_right _ _).trans ((le_max_right _ _).trans aux_sym_5944)
  have h_step_1054 : 0 ≤ Z := by linarith
  set s : Finset Nat.Primes := (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).subtype Nat.Prime with h_step_18713
  have hmem : ∀ Q ∈ s, Z < ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ 4 * Z := by
    intro Q hQ
    have hQ' := Finset.mem_Ioc.1 (Finset.mem_subtype.1 (h_step_18713 ▸ hQ :
      Q ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).subtype Nat.Prime))
    exact ⟨(Nat.floor_lt h_step_1054).1 hQ'.1, (Nat.le_floor_iff (by linarith)).1 hQ'.2⟩
  have h_step_52168 : ∀ Q ∈ s, aux_sym_8606 L Q := by
    intro Q hQ
    unfold aux_sym_8606
    intro hdvd
    have aux_sym_8036 : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : (Q : ℕ) ∣ (NumberField.discr L).natAbs := Int.ofNat_dvd_left.1 hdvd
    have h2 : (Q : ℕ) ≤ (NumberField.discr L).natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 aux_sym_8036) h1
    have h3 : ((Q : ℕ) : ℝ) ≤ ((NumberField.discr L).natAbs : ℝ) := by exact_mod_cast h2
    linarith [(hmem Q hQ).1]
  have h_step_16856 : ∏ Q ∈ s, ((Q : ℕ) : ℝ) =
      ∏ p ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, (p : ℝ) := by
    rw [h_step_18713]
    exact Finset.prod_subtype_eq_prod_filter _
  have h_step_54353 : 0 < X := by linarith
  have h_step_34892 : X ≤ ∏ Q ∈ s, ((Q : ℕ) : ℝ) := by
    rw [h_step_16856]
    have hpos : ∀ p ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, (0 : ℝ) < p := fun p hp => by
      exact_mod_cast (Finset.mem_filter.1 hp).2.pos
    have hP : 0 < ∏ p ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, (p : ℝ) := Finset.prod_pos hpos
    rw [← Real.log_le_log_iff h_step_54353 hP, Real.log_prod (fun p hp => (hpos p hp).ne'),
      prime_log_mem_lem Z h_step_1054]
    linarith [ha Z h_step_37252]
  obtain ⟨t, aux_sym_1270, h1, h2⟩ := NumberFieldPrimeNs2.prod_le_of_finset_lem_16 (fun Q : Nat.Primes => ((Q : ℕ) : ℝ))
    (4 * Z) X (by linarith) hX s (fun Q hQ => ⟨by positivity, (hmem Q hQ).2⟩) h_step_34892
  refine ⟨t, fun Q hQ => ⟨h_step_52168 Q (aux_sym_1270 hQ), hmem Q (aux_sym_1270 hQ)⟩, ?_, ?_⟩
  · push_cast
    exact h1
  · push_cast
    exact h2

end aux_sym_9833.Field.AuxNs305
