module

public import Proofs.Finset.SubgroupFinset2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4959
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset auxDef_9505} {E : Finset ℝ} {j n : ℕ}
  {s : aux_sym_10109 auxDef_9505 ρ κ} {τ : finsetDef_450 E → κ ⊕ ρ → ℕ}

abbrev auxDef_2940 (s : aux_sym_10109 auxDef_9505 ρ κ) (r : ρ) (i : κ) : ℝ := |(s.v r i : ℝ)|

theorem sum_le_lem_452 {M : ℝ} (aux_sym_7333 : 0 ≤ M)
    (hM : ∀ (r : Fin n → ρ) (U : Finset (Fin n → κ)), (∀ i ∈ U, AuxNs2533 s τ r i) →
      ∑ i ∈ U, ∏ k, auxDef_2940 s (r k) (i k) ≤ M)
    (a : Fin n → finsetDef_84 ρ κ I j) (W : Finset (finsetDef_450 E → Fin n → finsetDef_84 ρ κ I j))
    (hW : ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(aux_sym_1848 s I E j n τ x : ℝ)| ≤ M := by
  classical
  by_cases h0 : ∃ x ∈ W, aux_sym_1848 s I E j n τ x ≠ 0
  · obtain ⟨x₀, hx₀, h₀⟩ := h0
    obtain ⟨r, i₀, ω, -, rfl⟩ := aux_eq_lem_6876 h₀
    rw [← sum_filter_ne_zero]
    refine (sum_le_sum_of_subset_of_nonneg
      (t := (univ.filter (AuxNs2533 s τ r)).image (aux_sym_201 s E r · ω)) ?_
      fun _ _ _ => abs_nonneg _).trans ?_
    · intro x hx
      obtain ⟨hxW, aux_sym_8036⟩ := mem_filter.1 hx
      obtain ⟨r', i, ω', ho, rfl⟩ := aux_eq_lem_6876 (Rat.cast_ne_zero.1 (abs_ne_zero.1 aux_sym_8036))
      obtain ⟨rfl, rfl⟩ := aux_eq_lem_9855 ((hW _ hxW).trans (hW _ hx₀).symm)
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ho⟩)
    rw [sum_image fun i _ i' _ h => (aux_eq_lem_9888 (congrFun h (.inl false))).1]
    refine (sum_congr rfl fun i hi => ?_).trans_le (hM r _ fun i hi => (mem_filter.1 hi).2)
    rw [(mem_filter.1 hi).2.prod_eq_lem_48]
    push_cast
    exact abs_prod _ _
  · push_neg at h0
    rw [sum_eq_zero fun x hx => by simp [h0 x hx]]
    exact aux_sym_7333

theorem exp_log_le_lem_50 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), AuxNs2533 s τ r₀ i₀ ∧ ∀ (a : Fin n → finsetDef_84 ρ κ I j)
      (W : Finset (finsetDef_450 E → Fin n → finsetDef_84 ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(aux_sym_1848 s I E j n τ x : ℝ)| ≤
        Real.exp (logSumDef_17 (auxDef_2940 s) n (aux_sym_9001 r₀ i₀) +
          Fintype.card ρ * Fintype.card κ * Real.log (n + 1)) := by
  classical
  obtain ⟨r, i, -, ho⟩ := aux_exists_lem_334 h
  obtain ⟨⟨r₀, i₀⟩, hm, hmax⟩ :=
    (univ.filter fun p : (Fin n → ρ) × (Fin n → κ) => AuxNs2533 s τ p.1 p.2).exists_max_image
      (fun p => logSumDef_17 (auxDef_2940 s) n (aux_sym_9001 p.1 p.2)) ⟨(r, i), mem_filter.2 ⟨mem_univ _, ho⟩⟩
  refine ⟨r₀, i₀, (mem_filter.1 hm).2, fun a W hW =>
    sum_le_lem_452 (by positivity) (fun r U hU => ?_) a W hW⟩
  refine (card_sum_le_of_finset_lem_11 r U (fun i => ∏ k, auxDef_2940 s (r k) (i k))
    (Real.exp_nonneg (logSumDef_17 (auxDef_2940 s) n (aux_sym_9001 r₀ i₀))) fun i hi => ?_).trans_eq ?_
  · refine (exp_sum_le_of_finset_lem_7 (auxDef_2940 s) hn r (aux_sym_9001 r i) _ (fun i' hi' => (mem_filter.1 hi').2)
      fun i' hi' k => ?_).trans
      (Real.exp_le_exp.2 (hmax (r, i) (mem_filter.2 ⟨mem_univ _, hU i hi⟩)))
    exact abs_pos.2 (by exact_mod_cast (hU i' (mem_filter.1 hi').1).ne k)
  · rw [add_comm (logSumDef_17 _ _ _), Real.exp_add, mul_comm (_ * _ : ℝ) (Real.log _), Real.exp_mul,
      Real.exp_log (by positivity)]
    norm_cast

end aux_sym_4249.AuxNs65.AuxNs4959
