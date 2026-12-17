import Proofs.IntermediateField.IntermediateFieldDerivationFinrankDefs
import Proofs.Finset.FinsetCardCoeff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs3425
open MvPowerSeries Set

section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] {τ : F →ₐ[k] MvPowerSeries σ F}

theorem aux_mem_lem_1439 {ι : Type} [Fintype ι] {U : Set K} (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : aux_decl_349 τ u c ∈ aux_sym_4509 τ U := by
  refine ⟨Fintype.card ι, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact h _
  · exact ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * map (algebraMap F K) (τ (c i))).symm

theorem aux_lem_12812 {U U' : Submodule k K} {s s' : MvPowerSeries σ K} (h : s ∈ aux_sym_4509 τ (U : Set K)) (h' : s' ∈ aux_sym_4509 τ (U' : Set K)) :
    s * s' ∈ aux_sym_4509 τ ((U * U' :) : Set K) := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  obtain ⟨n', u', c', hu', rfl⟩ := h'
  have e : aux_decl_349 τ u c * aux_decl_349 τ u' c' = aux_decl_349 τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [aux_decl_349, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  exact aux_mem_lem_1439 _ _ fun p => Submodule.mul_mem_mul (hu ⟨_, rfl⟩) (hu' ⟨_, rfl⟩)

theorem aux_sym_511 : (1 : MvPowerSeries σ K) ∈ aux_sym_4509 τ ((1 : Submodule k K) : Set K) := by
  have e : (1 : MvPowerSeries σ K) = aux_decl_349 τ (fun _ : Unit => (1 : K)) fun _ => 1 := by simp [aux_decl_349]
  rw [e]
  exact aux_mem_lem_1439 _ _ fun _ => Submodule.one_le.1 le_rfl

theorem prod_lem_35 {ι : Type} (T : Finset ι) {U : Submodule k K} {s : ι → MvPowerSeries σ K} (h : ∀ i, s i ∈ aux_sym_4509 τ (U : Set K)) :
    ∏ i ∈ T, s i ∈ aux_sym_4509 τ ((U ^ T.card :) : Set K) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, pow_zero]; exact aux_sym_511
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']; exact aux_lem_12812 (h a) ih

theorem coeff_finsupp_eq_of_derivation_lem [Fintype σ] [DecidableEq σ] {t : σ → F} {D : σ → Derivation k F F} (T : aux_decl_553 t D τ) {ι : Type} [Fintype ι] (u : ι → K) (c : ι → F) (i : σ) (α : σ →₀ ℕ) :
    coeff α (aux_decl_349 τ u fun j => D i (c j)) = (α i + 1) * coeff (α + Finsupp.single i 1) (aux_decl_349 τ u c) := by
  simp only [aux_decl_349, map_sum, coeff_C_mul, coeff_map, T.aux_sym_1508, Finset.mul_sum, map_mul, map_add, map_natCast, map_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
end

theorem sum_prod_of_finset_lem {K ι : Type} [Field K] {q : ℕ} (T : Finset ι) {s : ι → MvPowerSeries (Fin q) K} {γ : ι → Fin q →₀ ℕ} (h : ∀ i, AuxNs5705 (s i) (γ i)) :
    AuxNs5705 (∏ i ∈ T, s i) (∑ i ∈ T, γ i) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact aux_lem_29572
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha]; exact (h a).mul ih

theorem aux_sym_10406 : aux_sym_9017.aux_sym_10207 := by
  intro k F K _ _ _ _ _ _ _ _ _ _ q t D τ U T _
  haveI := aux_sym_7755 k K
  have low : IsLowerSet (coeffDef_5 τ (U : Set K)) := by
    refine aux_decl_171 ?_
    rintro γ i ⟨_, ⟨n, u, c, hu, rfl⟩, h⟩
    exact ⟨_, ⟨n, u, fun j => D i (c j), hu, rfl⟩, AuxNs5705.aux_sym_1508 h (coeff_finsupp_eq_of_derivation_lem T u c i)⟩
  refine ⟨low, fun s hs h0 => ?_, fun B N hB hN => ?_⟩
  · obtain ⟨γ, h⟩ := aux_exists_lem_294 h0
    exact ⟨γ, ⟨s, hs, h⟩, h.order⟩
  have aux_sym_3354 : ∀ i, ∃ s ∈ aux_sym_4509 τ (U : Set K), AuxNs5705 s (Finsupp.single i N) := by
    intro i
    obtain ⟨γ, hγ, l⟩ := aux_decl_1015 hB hN i
    exact low (Finsupp.single_le_iff.2 l) hγ
  choose s hs hl using aux_sym_3354
  have L := sum_prod_of_finset_lem Finset.univ hl
  have S := prod_lem_35 Finset.univ hs
  rw [Finset.card_univ, Fintype.card_fin] at S
  obtain ⟨ω, hω, hw⟩ := aux_lt_lem_1067 (∑ i : Fin q, Finsupp.single i N)
  refine ⟨Fin q, inferInstance, inferInstance, t, D, τ, ω, _, T, fun i => ⟨hω i, ?_⟩, _, S, L.1, fun γ' aux_sym_8036 h => hw γ' ?_⟩
  · simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  · exact lt_of_le_of_ne (L.2 γ' h) fun e => aux_sym_8036 (toDegLex.injective e).symm

end aux_sym_9017.AuxNs3425
