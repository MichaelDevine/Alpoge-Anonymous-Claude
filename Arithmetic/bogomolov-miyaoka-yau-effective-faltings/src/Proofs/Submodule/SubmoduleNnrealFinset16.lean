import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_15878 : auxDef_3946 := by
  intro cl hK h_step_10895 k F _ _ _ _ X b i hg
  have h_step_25692 : (2 : ℤ) ≤ aux_sym_2928 k F := by exact_mod_cast hg
  have : FiniteDimensional k (X.R b 0) := cl.fld_1753 k F _
  have : Module.Free k (X.R b 0) := Module.Free.of_divisionRing _ _
  let aux_sym_5581 := Module.finBasis k (X.R b 0)
  let M0 : Submodule F (F ⊗[k] F) := Submodule.span F (Set.range fun m => (1 : F) ⊗ₜ[k] (aux_sym_5581 m : F))
  have aux_sym_7333 : FiniteDimensional F M0 := FiniteDimensional.span_of_finite F (Set.finite_range _)
  have h_step_45880 : ∀ q ∈ X.R b 0, (1 : F) ⊗ₜ[k] q ∈ M0 := by
    intro q hq
    have hq' : (⟨q, hq⟩ : X.R b 0) ∈ Submodule.span k (Set.range aux_sym_5581) := by
      rw [aux_sym_5581.span_eq]
      exact Submodule.mem_top
    have h_step_26873 := Submodule.mem_map_of_mem (f := (TensorProduct.mk k F F 1).comp (X.R b 0).subtype) hq'
    rw [Submodule.map_span, ← Set.range_comp] at h_step_26873
    exact Submodule.span_le_restrictScalars k F _ h_step_26873
  set W : Submodule k (F ⊗[k] F) := box ⊤ (X.R b 0) ⊓ aux_sym_7754 X.D i with hW
  have aux_sym_6324 : ∀ e ∈ W, e ∈ M0 := by
    intro e he
    refine of_submodule_lem_39 (p := fun e => e ∈ M0) (fun u _ q hq => ?_) (fun s t hs ht => M0.add_mem hs ht) he.1
    have : u ⊗ₜ[k] q = u • ((1 : F) ⊗ₜ[k] q) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact M0.smul_mem u (h_step_45880 q hq)
  let N : Submodule F (F ⊗[k] F) := Submodule.span F (W : Set (F ⊗[k] F))
  have hNM : N ≤ M0 := Submodule.span_le.2 aux_sym_6324
  have : FiniteDimensional F N := Submodule.finiteDimensional_of_le hNM
  have : Module.Free F N := Module.Free.of_divisionRing _ _
  have aux_sym_2739 : ∀ x ∈ N, x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact W.zero_mem
    | add x y _ _ hx hy => exact W.add_mem hx hy
    | smul f x _ hx => exact ⟨mem_of_submodule_lem_49 (fun g _ => Submodule.mem_top) hx.1, mem_of_derivation_lem_10 f hx.2⟩
  let bN := Module.finBasis F N
  choose r u q hui h_step_42409 h_step_25903 h_step_14299 hsum using fun j => h_step_10895 k F F ⊤ (X.R b 0) (bN j : F ⊗[k] F) (aux_sym_2739 _ (bN j).2).1
  let aux_sym_5432 : AuxNs84 k F := ∑ x : (Σ j, Fin (r j)), Finsupp.mapRange (fun z : ℤ => |z|) abs_zero (aux_decl_448 k (u x.1 x.2))
  have h_step_4308 : ∀ (x : Σ j, Fin (r j)) Q, |aux_decl_448 k (u x.1 x.2) Q| ≤ aux_sym_5432 Q := by
    intro x Q
    have hQ : aux_sym_5432 Q = ∑ y : (Σ j, Fin (r j)), |aux_decl_448 k (u y.1 y.2) Q| := by
      simp only [aux_sym_5432, Finsupp.finset_sum_apply, Finsupp.mapRange_apply]
    rw [hQ]
    exact Finset.single_le_sum (f := fun y : (Σ j, Fin (r j)) => |aux_decl_448 k (u y.1 y.2) Q|)
      (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  have h_step_54707 : ∀ x : (Σ j, Fin (r j)), u x.1 x.2 ∈ aux_sym_2217 k aux_sym_5432 := by
    intro x
    rw [cl.aux_sym_3971]
    intro Q
    by_cases h0 : u x.1 x.2 = 0
    · rw [h0]
      exact Q.aux_sym_10205 _
    · refine Or.inr ?_
      have h1 := h_step_4308 x Q
      rw [aux_sym_171 cl.fld_2726 h0] at h1
      linarith [neg_abs_le (Q.aux_sym_61 (u x.1 x.2))]
  refine ⟨max 0 (aux_sym_5432.aux_sym_377 + aux_sym_2928 k F), fun a ha e he => ?_⟩
  have ha0 : 0 ≤ a := le_trans (le_max_left _ _) ha
  have aux_sym_4153 : aux_sym_5432.aux_sym_377 + aux_sym_2928 k F ≤ a := le_trans (le_max_right _ _) ha
  obtain ⟨η, hη, h_step_25833⟩ := ((hK k F X).2 (a • X.K - aux_sym_5432)).2.2.2.1 (by
    rw [aux_lem_22815, aux_eq_lem_11932, cl.fld_1093 k F X]
    nlinarith [mul_nonneg ha0 (by linarith : (0 : ℤ) ≤ aux_sym_2928 k F - 2)])
  have aux_sym_10652 : ∀ j, (bN j : F ⊗[k] F) ∈ Submodule.span F (aux_sym_8373 X a b i : Set (F ⊗[k] F)) := by
    intro j
    have hw : η • (bN j : F ⊗[k] F) ∈ aux_sym_8373 X a b i := by
      refine ⟨?_, mem_of_derivation_lem_10 η (aux_sym_2739 _ (bN j).2).2⟩
      rw [hsum j, Finset.smul_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      refine mem_of_submodule_lem_48 ?_ (h_step_14299 j l)
      have := ((hK k F X).2 (a • X.K - aux_sym_5432)).2.1 aux_sym_5432 η hη (u j l) (h_step_54707 ⟨j, l⟩)
      simpa [Frame.R] using this
    have := Submodule.smul_mem (Submodule.span F (aux_sym_8373 X a b i : Set (F ⊗[k] F))) η⁻¹ (Submodule.subset_span hw)
    rwa [smul_smul, inv_mul_cancel₀ h_step_25833, one_smul] at this
  have heN : e ∈ N := Submodule.subset_span he
  have hb : (⟨e, heN⟩ : N) ∈ Submodule.span F (Set.range bN) := by
    rw [bN.span_eq]
    exact Submodule.mem_top
  have aux_sym_5060 := Submodule.mem_map_of_mem (f := N.subtype) hb
  rw [Submodule.map_span, ← Set.range_comp] at aux_sym_5060
  exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact aux_sym_10652 j) aux_sym_5060

end aux_sym_5167.AuxNs6291.AuxNs417
