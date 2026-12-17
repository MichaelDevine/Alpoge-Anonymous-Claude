module

public import Proofs.Finset.SubgroupFinset

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4959
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset auxDef_9505} {E : Finset ℝ} {j n : ℕ}
  {s : aux_sym_10109 auxDef_9505 ρ κ} {τ : finsetDef_450 E → κ ⊕ ρ → ℕ}

abbrev auxDef_2940 (s : aux_sym_10109 auxDef_9505 ρ κ) (r : ρ) (i : κ) : ℝ := |(s.v r i : ℝ)|

theorem sum_le_lem_452 {M : ℝ} (aux_sym_7333 : 0 ≤ M)
    (hM : ∀ (r : Fin n → ρ) (U : Finset (Fin n → κ)), (∀ i ∈ U, AuxNs2533 s τ r i) → ∑ i ∈ U, ∏ k, auxDef_2940 s (r k) (i k) ≤ M)
    (a : Fin n → finsetDef_84 ρ κ I j) (W : Finset (finsetDef_450 E → Fin n → finsetDef_84 ρ κ I j)) (hW : ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(aux_sym_1848 s I E j n τ x : ℝ)| ≤ M := by
  classical
  by_cases h : ∀ x ∈ W, aux_sym_1848 s I E j n τ x = 0
  · rwa [sum_eq_zero fun x hx => by rw [h x hx, Rat.cast_zero, abs_zero]]
  push Not at h
  obtain ⟨x₀, hx₀, aux_sym_8036⟩ := h
  obtain ⟨r, i₀, ω, -, rfl⟩ := aux_eq_lem_6876 aux_sym_8036
  let U : Finset (Fin n → κ) := {i | AuxNs2533 s τ r i}
  have hU (i) (hi : i ∈ U) : AuxNs2533 s τ r i := (mem_filter.1 hi).2
  calc ∑ x ∈ W, |(aux_sym_1848 s I E j n τ x : ℝ)|
      ≤ ∑ x ∈ U.image fun i => aux_sym_201 s E r i ω, |(aux_sym_1848 s I E j n τ x : ℝ)| := by
        rw [← sum_filter_ne_zero W]
        refine sum_le_sum_of_subset_of_nonneg (fun x hx' => ?_) fun _ _ _ => abs_nonneg _
        obtain ⟨hx, hx0⟩ := mem_filter.1 hx'
        obtain ⟨r', i, ω', ho, rfl⟩ := aux_eq_lem_6876 (Rat.cast_ne_zero.1 (abs_ne_zero.1 hx0))
        obtain ⟨rfl, rfl⟩ := aux_eq_lem_9855 ((hW _ hx).trans (hW _ hx₀).symm)
        exact mem_image_of_mem _ (by simpa [U] using ho)
    _ = ∑ i ∈ U, ∏ k, auxDef_2940 s (r k) (i k) := by
        rw [sum_image fun i _ i' _ e => (aux_eq_lem_9888 (congrFun e _)).1]
        refine sum_congr rfl fun i hi => ?_
        rw [(hU i hi).prod_eq_lem_48, Rat.cast_prod, abs_prod]
        simp only [Rat.cast_intCast]
    _ ≤ M := hM r U hU

theorem exp_log_le_lem_50 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), AuxNs2533 s τ r₀ i₀ ∧ ∀ (a : Fin n → finsetDef_84 ρ κ I j)
      (W : Finset (finsetDef_450 E → Fin n → finsetDef_84 ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(aux_sym_1848 s I E j n τ x : ℝ)| ≤
        Real.exp (logSumDef_17 (auxDef_2940 s) n (aux_sym_9001 r₀ i₀) + Fintype.card ρ * Fintype.card κ * Real.log (n + 1)) := by
  classical
  obtain ⟨r₁, i₁, -, h₁⟩ := aux_exists_lem_334 h
  obtain ⟨⟨r₀, i₀⟩, h₀, hmax⟩ := exists_max_image
    (univ.filter fun p : (Fin n → ρ) × (Fin n → κ) => AuxNs2533 s τ p.1 p.2)
    (fun p => logSumDef_17 (auxDef_2940 s) n (aux_sym_9001 p.1 p.2)) ⟨(r₁, i₁), by simpa using h₁⟩
  refine ⟨r₀, i₀, (mem_filter.1 h₀).2, sum_le_lem_452 (Real.exp_pos _).le fun r U hU => ?_⟩
  rw [Real.exp_add, mul_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (by positivity)]
  refine card_sum_le_of_finset_lem_11 r U _ (Real.exp_pos _).le fun i hi => ?_
  refine (exp_sum_le_of_finset_lem_7 (auxDef_2940 s) hn r (aux_sym_9001 r i) _ (fun i' hi' => (mem_filter.1 hi').2) fun i' hi' k => ?_).trans
    (Real.exp_le_exp.2 (hmax (r, i) (by simpa using hU i hi)))
  exact abs_pos.2 (Int.cast_ne_zero.2 ((hU i' (mem_filter.1 hi').1).ne k))

end aux_sym_4249.AuxNs65.AuxNs4959
