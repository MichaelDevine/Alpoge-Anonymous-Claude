import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_4872 : auxDef_808 := by
  intro hc hSK aux_sym_10652 aux_sym_9857 k F _ _ _ _ X hg Q Δ hΔ a b i hb aux_sym_2720 f hf
  have hK0 : Q.Y.K Δ = 0 := ((hSK k F X hg Q).2 Δ hΔ.1).1
  have hfi : Δ.aux_decl_218 i f := by
    have := (hc.aux_sym_3971 _ _ _ f).1 hf Δ
    rwa [Finsupp.add_apply, Finsupp.smul_apply, hK0, Finsupp.neg_apply, Finsupp.single_eq_same, smul_zero,
      zero_add, neg_neg] at this
  have aux_sym_706 : f ∈ Q.Y.R b 0 := by
    refine aux_le_lem_9854 hc.aux_sym_3971 ?_ hf
    rw [Finsupp.le_def]
    intro P
    have h0 : (0 : ℤ) ≤ Finsupp.single Δ (i : ℤ) P := by
      rw [Finsupp.single_apply]; split_ifs <;> simp
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.coe_zero, Pi.zero_apply]
    linarith
  rw [(aux_sym_10652 k F X hg Q).2.2 b hb, Submodule.mem_span_set'] at aux_sym_706
  obtain ⟨r, cf, g, hfg⟩ := aux_sym_706
  have hg' : ∀ l, ∃ q, q ∈ X.R b 0 ∧ Q.j q = (g l : Q.G) := fun l => (g l).2
  choose q h_step_14299 h_step_12684 using hg'
  have hfq : f = ∑ l, cf l • Q.j (q l) := by rw [← hfg]; simp only [h_step_12684]
  have h_step_28198 := ((aux_sym_9857 k F X hg Q Δ hΔ i).2 r cf q).1 (hfq ▸ hfi)
  let alg : Algebra F Q.Φ := Q.i.toRingHom.toAlgebra
  have aux_sym_2955 : ∀ (x : F) (y : Q.Φ), x • y = Q.i x * y := fun x y => by
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]; rfl
  obtain ⟨W, hW⟩ : ∃ W : Submodule F Q.Φ, W = Submodule.span F (Set.range cf) := ⟨_, rfl⟩
  have h_step_40416 : FiniteDimensional F W := hW ▸ FiniteDimensional.span_of_finite F (Set.finite_range cf)
  have h_step_37944 : ∀ l, cf l ∈ W := fun l => hW ▸ Submodule.subset_span ⟨l, rfl⟩
  obtain ⟨s, β⟩ : Σ s, Basis (Fin s) F W := ⟨_, Module.finBasis F W⟩
  obtain ⟨α, hα⟩ : ∃ α : Fin r → Fin s → F, ∀ l t, α l t = β.repr ⟨cf l, h_step_37944 l⟩ t := ⟨_, fun _ _ => rfl⟩
  have hcf : ∀ l, cf l = ∑ t, Q.i (α l t) * (β t : Q.Φ) := by
    intro l
    have := congrArg Subtype.val (β.sum_repr ⟨cf l, h_step_37944 l⟩)
    rw [Submodule.coe_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun t _ => ?_)
    rw [Submodule.coe_smul, aux_sym_2955, hα]
  have hind : LinearIndependent F fun t => (β t : Q.Φ) :=
    β.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have h_step_17180 : ∀ t, (∑ l, α l t ⊗ₜ[k] q l) ∈ box ⊤ (X.R b 0) ⊓ aux_sym_7754 X.D i := by
    intro t
    refine Submodule.mem_inf.2 ⟨Submodule.sum_mem _ fun l _ => mem_of_submodule_lem_48 trivial (h_step_14299 l), ?_⟩
    rw [aux_iff_lem_205]
    intro m hm
    rw [map_sum]
    simp only [eq_of_derivation_lem_311]
    have h := h_step_28198 m hm
    have hz : ∑ t', (∑ l, α l t' * X.D^[m] (q l)) • (β t' : Q.Φ) = 0 := by
      rw [← h]
      simp only [aux_sym_2955, map_sum, map_mul, Finset.sum_mul, hcf]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t' _ => ?_
      ring
    exact Fintype.linearIndependent_iff.1 hind _ hz t
  have hι : ∀ e ∈ Submodule.span F (aux_sym_8373 X a b i : Set (F ⊗[k] F)),
      Q.ι e ∈ Submodule.span Q.Φ (Q.ι '' aux_sym_8373 X a b i) := by
    intro e he
    induction he using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [AuxNs161.aux_eq_lem_205]; exact Submodule.smul_mem _ _ hx
  have hfe : f = ∑ t, (β t : Q.Φ) • Q.ι (∑ l, α l t ⊗ₜ[k] q l) := by
    rw [hfq]
    simp only [map_sum, AuxNs161.alg_hom_eq_lem_187, hcf, Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Algebra.smul_def, map_mul]
    ring
  rw [hfe]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hι _ (aux_sym_2720 _ (h_step_17180 t)))

end aux_sym_5167.AuxNs6291.AuxNs417
