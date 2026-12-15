import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

theorem matrix_linear_exists_lem_828 : IsCoreArithmeticEqPred986 := by
  intro standard val_fld_3836 parts card_le_lem_860 schemes_curves_prop_lem_330 k K _ _ _ _ h_step_hyp_19804 h_mem_hyp_2840 Q hQ h_ne_hyp_302
  classical
  obtain ⟨u, hu⟩ : ∃ u : K, u ∉ Q := by
    by_contra hc
    push Not at hc
    exact h_ne_hyp_302 (eq_top_iff.mpr fun x _ => hc x)
  have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ Q.zero_mem)
  have h_step_hyp_22374 : u⁻¹ ∈ Q := (Q.mem_or_inv_mem u).resolve_left hu
  have h_not_hyp_46 : Transcendental k u⁻¹ := by
    intro halg
    exact hu (((card_le_lem_860 k K h_step_hyp_19804).2.1 u).mpr (IsAlgebraic.inv_iff.mp halg) Q hQ)
  obtain ⟨hcov, hsub, hsup, -, -⟩ := standard k K h_step_hyp_19804 u⁻¹ h_not_hyp_46
  set t : K := u⁻¹ with ht
  set A := convex_measure_eq_lem_122 k t with hA
  set B := convex_measure_eq_lem_122 k t⁻¹ with hB
  have h_eq_hyp_7572 : (A : Set K) ⊆ Q := (hsub Q hQ).mpr h_step_hyp_22374
  have h_step_hyp_49488 := hcov.1
  have h_step_hyp_23908 : IsDedekindDomain A.toSubring := h_step_hyp_49488.val_fld_3698
  have h_step_hyp_16372 : IsFractionRing A.toSubring K := h_step_hyp_49488.fraction
  have cardDef_78 : FiniteDimensional k (H A B) := (schemes_curves_prop_lem_330 k K h_step_hyp_19804 h_mem_hyp_2840 t h_not_hyp_46).1
  have h_exp_eq_hyp_10 : ∀ j : ℕ, ∃ f : K, f - u ^ (j + 1) ∈ Q ∧
      ∀ W : ValuationSubring K, W ≠ Q → (A : Set K) ⊆ W → f ∈ W := by
    intro j
    obtain ⟨f, hf1, hf2⟩ := parts K A.toSubring h_step_hyp_23908 h_step_hyp_16372 {Q} (fun _ => u ^ (j + 1)) 1
      (by intro P hP; rw [Finset.mem_singleton] at hP; subst hP; exact h_eq_hyp_7572)
    refine ⟨f, by simpa using hf1 Q (Finset.mem_singleton_self Q), fun W hW h_le_hyp_7178 => ?_⟩
    exact hf2 W (by simpa using hW) h_le_hyp_7178
  choose f h_mem_hyp_2654 h_mem_hyp_3396 using h_exp_eq_hyp_10
  have h_step_hyp_11668 : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → Over k W :=
    fun W hW c => hW (A.algebraMap_mem c)
  have hmem : ∀ j : ℕ, f j ∈ A ⊔ B := by
    intro j
    refine (hsup (f j)).mpr ⟨j + 1, ?_⟩
    have := (val_fld_3836 K A.toSubring h_step_hyp_23908 h_step_hyp_16372).1 A.toSubring le_rfl (t ^ (j + 1) * f j) ?_
    · exact this
    intro W hW
    by_cases h_le_hyp_7042 : W = Q
    · subst h_le_hyp_7042
      have h1 : t ^ (j + 1) * f j = t ^ (j + 1) * (f j - u ^ (j + 1)) + 1 := by
        rw [ht, mul_sub, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hu0)]; ring
      rw [h1]
      exact W.add_mem _ _ (W.mul_mem _ _ (W.pow_mem h_step_hyp_22374 _) (h_mem_hyp_2654 j)) W.one_mem
    · have h_step_hyp_30354 : t ∈ W := (hsub W (h_step_hyp_11668 W hW)).mp hW
      exact W.mul_mem _ _ (W.pow_mem h_step_hyp_30354 _) (h_mem_hyp_3396 j W h_le_hyp_7042 hW)
  let v : Fin (Module.finrank k (H A B) + 1) → H A B := fun i =>
    Submodule.Quotient.mk ⟨f i, hmem i⟩
  have h_lin_indep_not_hyp : ¬ LinearIndependent k v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg0, i0, matrix_linear_eq_zero_lem_1390⟩ := Fintype.not_linearIndependent_iff.mp h_lin_indep_not_hyp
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
  have h_le_hyp_12114 : a ∈ A := ha
  have h_le_hyp_3448 : b ∈ B := hb
  refine ⟨b, ?_, ?_⟩
  ·
    intro h_eq_hyp_9456
    have h_le_hyp_532 : s ∈ Q := by rw [← hab]; exact Q.add_mem _ _ (h_eq_hyp_7572 h_le_hyp_12114) h_eq_hyp_9456
    have hdiff : s - ∑ i, g i • u ^ ((i : ℕ) + 1) ∈ Q := by
      rw [hs, ← Finset.sum_sub_distrib]
      refine Q.sum_mem fun i _ => ?_
      rw [← smul_sub, Algebra.smul_def]
      exact Q.mul_mem _ _ (hQ _) (h_mem_hyp_2654 i)
    have hpQ : ∑ i, g i • u ^ ((i : ℕ) + 1) ∈ Q := by
      have := sub_mem h_le_hyp_532 hdiff
      simpa using this
    have coeff_ne_zero_of_val_lem : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := ⟨i0, by simp [matrix_linear_eq_zero_lem_1390]⟩
    set m := (Finset.univ.filter fun i => g i ≠ 0).max' coeff_ne_zero_of_val_lem with hm
    have h_step_hyp_13410 : g m ≠ 0 := by
      have := (Finset.univ.filter fun i => g i ≠ 0).max'_mem coeff_ne_zero_of_val_lem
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
    have h_abs_hyp_36 : ∀ i, g i ≠ 0 →
        Q.valuation (g i • u ^ ((i : ℕ) + 1)) = Q.valuation u ^ ((i : ℕ) + 1) := by
      intro i hi
      rw [Algebra.smul_def, map_mul, hvc _ hi, one_mul, map_pow]
    have abs_sum_le_lem_246 : Q.valuation u ≠ 0 := (Valuation.ne_zero_iff _).mpr hu0
    have hsum := Valuation.map_sum_eq_of_lt (v := Q.valuation) (s := Finset.univ)
      (f := fun i => g i • u ^ ((i : ℕ) + 1)) (Finset.mem_univ m) (by
        intro i hi
        have core_arithmetic_eq_of_has_deriv_lem : i ≠ m := by simpa using hi
        rw [h_abs_hyp_36 m h_step_hyp_13410]
        by_cases hgi : g i = 0
        · rw [hgi, zero_smul, map_zero]
          exact zero_lt_iff.mpr (pow_ne_zero _ abs_sum_le_lem_246)
        · rw [h_abs_hyp_36 i hgi]
          have hle : i ≤ m := Finset.le_max' _ i (by simp [hgi])
          have hlt : (i : ℕ) < m := lt_of_le_of_ne hle (fun h => core_arithmetic_eq_of_has_deriv_lem (Fin.ext h))
          exact pow_lt_pow_right₀ hvu (by omega))
    have := (Q.valuation_le_one_iff _).mpr hpQ
    rw [hsum] at this
    rw [h_abs_hyp_36 m h_step_hyp_13410] at this
    exact absurd this (not_le.mpr (one_lt_pow₀ hvu (by omega)))
  · intro Q' hQ' h_step_hyp_61058
    rcases hcov.2.2 Q' h_step_hyp_61058 with hA' | hB'
    · have hs' : s ∈ Q' := by
        rw [hs]
        refine Q'.sum_mem fun i _ => ?_
        rw [Algebra.smul_def]
        exact Q'.mul_mem _ _ (h_step_hyp_61058 _) (h_mem_hyp_3396 i Q' hQ' hA')
      have : b = s - a := by rw [← hab]; ring
      rw [this]
      exact sub_mem hs' (hA' h_le_hyp_12114)
    · exact hB' h_le_hyp_3448

end Arithmetic2.SmoothCurve
