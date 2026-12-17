module
public import Proofs.NumberField.NumberFieldDerivationMatrix

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs2419
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228

private theorem sum_eq_lem_489 {α β : Type} (f : α ⊕ β → ℝ) (hf : f.support.Finite) :
    ∑ᶠ x, f x = ∑ᶠ a, f (.inl a) + ∑ᶠ b, f (.inr b) := by
  rw [← finsum_mem_univ, ← Set.range_inl_union_range_inr,
    finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (hf.inter_of_right _) (hf.inter_of_right _),
    finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective]

theorem finrank_log_le_of_number_field_lem_40 (hPL : AuxNs1230) {F B ι : Type} [Field F] [NumberField F] [Finite B] [Finite ι]
    (j : B → F) (u : B → ι → F) (hj : ∀ β, j β ≠ 0) (hu : ∀ β i, u β i ≠ 0) (c : aux_sym_9762 F → B) (N : ℕ+)
    (ℓ : aux_sym_9762 F → ℝ) (hℓ : ℓ.support.Finite)
    (h : ∀ w, ℓ w ≤ Real.log (w.norm (j (c w))) - normDef_23 w (u (c w)) + Real.log (w.bound N)) :
    ∑ᶠ w, ℓ w ≤ aux_sym_5267 j u (fun v => c (.inl v)) (fun v => c (.inr v)) + 2 * finrank ℚ F * Real.log (N : ℕ) := by
  classical
  obtain ⟨-, -, hfin, hsum, -⟩ := hPL F
  let A : aux_sym_9762 F → ℝ := fun w => Real.log (w.norm (j (c w))) - normDef_23 w (u (c w))
  let aux_sym_5701 : aux_sym_9762 F → ℝ := fun w => Real.log (w.bound N)
  have h_step_2914 : A.support.Finite := by
    refine (Set.finite_iUnion fun β : B => (hfin _ (hj β)).1.union
      (Set.finite_iUnion fun i : ι => (hfin _ (hu β i)).1)).subset ?_
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨c w, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    exact hw (by simp [A, normDef_23, h1, h2])
  have hN : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have h_step_19817 : aux_sym_5701.support.Finite := by
    refine (hfin _ hN).1.subset fun w hw => ?_
    simp only [Set.mem_ofPred_eq]
    intro h1
    exact hw (by simp [aux_sym_5701, aux_sym_9762.bound, h1])
  have hframe : ∑ᶠ w, A w = aux_sym_5267 j u (fun v => c (.inl v)) (fun v => c (.inr v)) := by
    rw [sum_eq_lem_489 A h_step_2914, finsum_eq_sum_of_fintype]
    unfold aux_sym_5267
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      have hc (x : ι → F) : normDef_23 (.inl v : aux_sym_9762 F) x = 0 := by
        unfold normDef_23
        split <;> rfl
      simp [A, hc, aux_sym_9762.norm, Real.log_pow]
  calc ∑ᶠ w, ℓ w ≤ ∑ᶠ w, (A w + aux_sym_5701 w) :=
        finsum_le_finsum hℓ ((h_step_2914.union h_step_19817).subset (Function.support_add A aux_sym_5701)) fun w => h w
    _ = ∑ᶠ w, A w + ∑ᶠ w, aux_sym_5701 w := finsum_add_distrib h_step_2914 h_step_19817
    _ = _ := by rw [hframe, hsum N]

end aux_sym_5167.AuxNs416.AuxNs2419
