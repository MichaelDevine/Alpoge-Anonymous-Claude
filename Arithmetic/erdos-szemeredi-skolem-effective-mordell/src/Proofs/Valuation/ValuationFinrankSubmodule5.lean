import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

theorem aux_lem_18761 : auxDef_4651 := by
  intro standard aux_sym_6411 parts aux_sym_7738 aux_sym_2536 k K _ _ _ _ h_step_17529 h_step_36822 Q hQ h_step_36830
  classical
  obtain ⟨u, hu⟩ : ∃ u : K, u ∉ Q := by
    by_contra hc
    push Not at hc
    exact h_step_36830 (eq_top_iff.mpr fun x _ => hc x)
  have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ Q.zero_mem)
  have h_step_19783 : u⁻¹ ∈ Q := (Q.mem_or_inv_mem u).resolve_left hu
  have h_step_11660 : Transcendental k u⁻¹ := by
    intro halg
    exact hu (((aux_sym_7738 k K h_step_17529).2.1 u).mpr (IsAlgebraic.inv_iff.mp halg) Q hQ)
  obtain ⟨hcov, hsub, hsup, -, -⟩ := standard k K h_step_17529 u⁻¹ h_step_11660
  set t : K := u⁻¹ with ht
  set A := aux_sym_354 k t with hA
  set B := aux_sym_354 k t⁻¹ with hB
  have h_step_43385 : (A : Set K) ⊆ Q := (hsub Q hQ).mpr h_step_19783
  have h_step_43811 := hcov.1
  have h_step_21187 : IsDedekindDomain A.toSubring := h_step_43811.fld_1644
  have h_step_14418 : IsFractionRing A.toSubring K := h_step_43811.fraction
  have aux_sym_7634 : FiniteDimensional k (H A B) := (aux_sym_2536 k K h_step_17529 h_step_36822 t h_step_11660).1
  have h_step_21121 : ∀ j : ℕ, ∃ f : K, f - u ^ (j + 1) ∈ Q ∧
      ∀ W : ValuationSubring K, W ≠ Q → (A : Set K) ⊆ W → f ∈ W := by
    intro j
    obtain ⟨f, hf1, hf2⟩ := parts K A.toSubring h_step_21187 h_step_14418 {Q} (fun _ => u ^ (j + 1)) 1
      (by intro P hP; rw [Finset.mem_singleton] at hP; subst hP; exact h_step_43385)
    refine ⟨f, by simpa using hf1 Q (Finset.mem_singleton_self Q), fun W hW h_step_25723 => ?_⟩
    exact hf2 W (by simpa using hW) h_step_25723
  choose f h_step_34161 h_step_44254 using h_step_21121
  have h_step_10264 : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → Over k W :=
    fun W hW c => hW (A.algebraMap_mem c)
  have hmem : ∀ j : ℕ, f j ∈ A ⊔ B := by
    intro j
    refine (hsup (f j)).mpr ⟨j + 1, ?_⟩
    have := (aux_sym_6411 K A.toSubring h_step_21187 h_step_14418).1 A.toSubring le_rfl (t ^ (j + 1) * f j) ?_
    · exact this
    intro W hW
    by_cases h_step_25255 : W = Q
    · subst h_step_25255
      have h1 : t ^ (j + 1) * f j = t ^ (j + 1) * (f j - u ^ (j + 1)) + 1 := by
        rw [ht, mul_sub, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hu0)]; ring
      rw [h1]
      exact W.add_mem _ _ (W.mul_mem _ _ (W.pow_mem h_step_19783 _) (h_step_34161 j)) W.one_mem
    · have h_step_26790 : t ∈ W := (hsub W (h_step_10264 W hW)).mp hW
      exact W.mul_mem _ _ (W.pow_mem h_step_26790 _) (h_step_44254 j W h_step_25255 hW)
  let v : Fin (Module.finrank k (H A B) + 1) → H A B := fun i =>
    Submodule.Quotient.mk ⟨f i, hmem i⟩
  have h_step_32633 : ¬ LinearIndependent k v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg0, i0, aux_sym_8999⟩ := Fintype.not_linearIndependent_iff.mp h_step_32633
  set s : K := ∑ i, g i • f i with hs
  have hsN : s ∈ A.toSubmodule ⊔ B.toSubmodule := by
    have hq : Submodule.Quotient.mk (p := (A.toSubmodule ⊔ B.toSubmodule).submoduleOf
        (A ⊔ B).toSubmodule) (∑ i, g i • (⟨f i, hmem i⟩ : (A ⊔ B).toSubmodule)) = 0 := by
      rw [← Submodule.mkQ_apply, map_sum, ← hg0]
      simp only [map_smul, Submodule.mkQ_apply, v]
    have := (Submodule.Quotient.mk_eq_zero _).mp hq
    change ((∑ i, g i • (⟨f i, hmem i⟩ : (A ⊔ B).toSubmodule) : (A ⊔ B).toSubmodule) : K) ∈
      A.toSubmodule ⊔ B.toSubmodule at this
    simpa [hs, Submodule.coe_sum] using this
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hsN
  have h_step_43564 : a ∈ A := ha
  have h_step_12549 : b ∈ B := hb
  refine ⟨b, ?_, ?_⟩
  ·
    intro h_step_53993
    have h_step_1917 : s ∈ Q := by rw [← hab]; exact Q.add_mem _ _ (h_step_43385 h_step_43564) h_step_53993
    have hdiff : s - ∑ i, g i • u ^ ((i : ℕ) + 1) ∈ Q := by
      rw [hs, ← Finset.sum_sub_distrib]
      refine Q.sum_mem fun i _ => ?_
      rw [← smul_sub, Algebra.smul_def]
      exact Q.mul_mem _ _ (hQ _) (h_step_34161 i)
    have hpQ : ∑ i, g i • u ^ ((i : ℕ) + 1) ∈ Q := by
      have := sub_mem h_step_1917 hdiff
      simpa using this
    have aux_sym_8036 : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := ⟨i0, by simp [aux_sym_8999]⟩
    set m := (Finset.univ.filter fun i => g i ≠ 0).max' aux_sym_8036 with hm
    have h_step_11822 : g m ≠ 0 := by
      have := (Finset.univ.filter fun i => g i ≠ 0).max'_mem aux_sym_8036
      simpa [hm] using this
    have hvu : 1 < Q.valuation u := by
      rw [← not_le, Q.valuation_le_one_iff]; exact hu
    have hvc : ∀ c : k, c ≠ 0 → Q.valuation (algebraMap k K c) = 1 := by
      intro c hc
      have hx : algebraMap k K c ≠ 0 := by simpa using hc
      apply le_antisymm ((Q.valuation_le_one_iff _).mpr (hQ c))
      have h2 := (Q.valuation_le_one_iff _).mpr (hQ c⁻¹)
      rw [map_inv₀, map_inv₀] at h2
      exact (inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))).mp h2
    have h_step_12338 : ∀ i, g i ≠ 0 →
        Q.valuation (g i • u ^ ((i : ℕ) + 1)) = Q.valuation u ^ ((i : ℕ) + 1) := by
      intro i hi
      rw [Algebra.smul_def, map_mul, hvc _ hi, one_mul, map_pow]
    have aux_sym_10642 : Q.valuation u ≠ 0 := (Valuation.ne_zero_iff _).mpr hu0
    have hsum := Valuation.map_sum_eq_of_lt (v := Q.valuation) (s := Finset.univ)
      (f := fun i => g i • u ^ ((i : ℕ) + 1)) (Finset.mem_univ m) (by
        intro i hi
        have aux_sym_6739 : i ≠ m := by simpa using hi
        rw [h_step_12338 m h_step_11822]
        by_cases hgi : g i = 0
        · rw [hgi, zero_smul, map_zero]
          exact zero_lt_iff.mpr (pow_ne_zero _ aux_sym_10642)
        · rw [h_step_12338 i hgi]
          have hle : i ≤ m := Finset.le_max' _ i (by simp [hgi])
          have hlt : (i : ℕ) < m := lt_of_le_of_ne hle (fun h => aux_sym_6739 (Fin.ext h))
          exact pow_lt_pow_right₀ hvu (by omega))
    have := (Q.valuation_le_one_iff _).mpr hpQ
    rw [hsum] at this
    rw [h_step_12338 m h_step_11822] at this
    exact absurd this (not_le.mpr (one_lt_pow₀ hvu (by omega)))
  · intro Q' hQ' h_step_54029
    rcases hcov.2.2 Q' h_step_54029 with hA' | hB'
    · have hs' : s ∈ Q' := by
        rw [hs]
        refine Q'.sum_mem fun i _ => ?_
        rw [Algebra.smul_def]
        exact Q'.mul_mem _ _ (h_step_54029 _) (h_step_44254 i Q' hQ' hA')
      have : b = s - a := by rw [← hab]; ring
      rw [this]
      exact sub_mem hs' (hA' h_step_43564)
    · exact hB' h_step_12549

end aux_sym_5167.AuxNs2369
