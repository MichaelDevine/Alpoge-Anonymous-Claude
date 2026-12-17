import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

namespace AuxNs2077
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem sum_le_of_valuation_submodule_lem_2 {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {g : Fin r → V} (hg : AuxNs3290 b ν g)
    {v : V} (aux_sym_6589 : v ∈ Submodule.span k (Set.range g)) (h1 : ν v ≤ 1) :
    ∃ a : Fin r → k, (∀ i, b (a i) ≤ 1) ∧ v = ∑ i, a i • g i := by
  obtain ⟨a, rfl⟩ := AuxNs3290.aux_sym_143 (e := g) v aux_sym_6589
  exact ⟨a, fun i => (aux_lem_31098 hg a i).trans h1, rfl⟩

theorem submodule_le_lem_32 {r : ℕ} {f : Fin r → V} {c : Fin r → k} (hc : ∀ i, c i ≠ 0) :
    Submodule.span k (Set.range f) ≤ Submodule.span k (Set.range fun i => c i • f i) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  have : f i = (c i)⁻¹ • (c i • f i) := by rw [smul_smul, inv_mul_cancel₀ (hc i), one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem aux_ne_zero_lem_212 {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {f : Fin r → V} {c : Fin r → k}
    (h : AuxNs3290 b ν fun i => c i • f i) (i : Fin r) : c i ≠ 0 := by
  intro h0
  have h1 := aux_eq_lem_14122 h i
  simp only [h0, zero_smul] at h1
  rw [aux_eq_zero_lem_229 h] at h1
  exact zero_ne_one h1

theorem sum_le_of_valuation_submodule_lem_3 {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {W : Submodule k V}
    {W' : Submodule k V'} {r r' : ℕ} {g : Fin r → V} {g' : Fin r' → V'} (hg : AuxNs3290 b ν g) (hg' : AuxNs3290 b ν' g')
    (hW : W ≤ Submodule.span k (Set.range g)) (hW' : W' ≤ Submodule.span k (Set.range g'))
    {s : V ⊗[k] V'} (hs : s ∈ aux_sym_10018 k (aux_decl_65 ν W) (aux_decl_65 ν' W')) :
    ∃ β : Fin r → Fin r' → k, (∀ l l', b (β l l') ≤ 1) ∧ s = ∑ l, ∑ l', β l l' • (g l ⊗ₜ[k] g' l') := by
  refine aux_lem_19310 (p := fun s => ∃ β : Fin r → Fin r' → k, (∀ l l', b (β l l') ≤ 1) ∧
    s = ∑ l, ∑ l', β l l' • (g l ⊗ₜ[k] g' l')) ?_ ?_ ?_ ?_ hs
  · intro u hu q hq
    obtain ⟨a, ha, rfl⟩ := sum_le_of_valuation_submodule_lem_2 hg (hW hu.1) hu.2
    obtain ⟨a', ha', rfl⟩ := sum_le_of_valuation_submodule_lem_2 hg' (hW' hq.1) hq.2
    refine ⟨fun l l' => a l * a' l', fun l l' => ?_, ?_⟩
    · rw [map_mul]; exact mul_le_one' (ha l) (ha' l')
    · rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul]
  · exact ⟨0, fun _ _ => by simp, by simp⟩
  · rintro s t ⟨β, hβ, rfl⟩ ⟨β', hβ', rfl⟩
    refine ⟨β + β', fun l l' => (Valuation.map_add b _ _).trans (max_le (hβ l l') (hβ' l l')), ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · rintro s ⟨β, hβ, rfl⟩
    refine ⟨-β, fun l l' => by simpa using hβ l l', ?_⟩
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

end AuxNs2077

theorem aux_lem_3699 : auxDef_2290 := by
  intro hA k V V' _ _ _ _ _ b ν μ ν' μ' W W' hν hμ hν' hμ' hle hle' s hs hs0
  obtain ⟨r, f, c, aux_sym_2720, hfμ, hgν, -⟩ := (hA.norm k V V' b).common μ ν W hμ hν
  obtain ⟨r', f', c', h_step_33386, h_step_3093, h_step_52302, -⟩ := (hA.norm k V' V b).common μ' ν' W' hμ' hν'
  have hc := AuxNs2077.aux_ne_zero_lem_212 hgν
  have hc' := AuxNs2077.aux_ne_zero_lem_212 h_step_52302
  have h_step_44254 : ∀ l, f l ∈ W := fun l => aux_sym_2720 ▸ Submodule.subset_span ⟨l, rfl⟩
  have h_step_52106 : ∀ l, f' l ∈ W' := fun l => h_step_33386 ▸ Submodule.subset_span ⟨l, rfl⟩
  have hcb : ∀ l, b (c l) ≤ 1 := fun l => by
    calc b (c l) = μ (c l • f l) := (aux_lem_4613 hfμ _ _).symm
      _ ≤ ν (c l • f l) := hle _ (W.smul_mem _ (h_step_44254 l))
      _ = 1 := aux_eq_lem_14122 hgν l
  have h_step_44413 : ∀ l, b (c' l) ≤ 1 := fun l => by
    calc b (c' l) = μ' (c' l • f' l) := (aux_lem_4613 h_step_3093 _ _).symm
      _ ≤ ν' (c' l • f' l) := hle' _ (W'.smul_mem _ (h_step_52106 l))
      _ = 1 := aux_eq_lem_14122 h_step_52302 l
  have hW : W ≤ Submodule.span k (Set.range fun i => c i • f i) := by
    rw [← aux_sym_2720]; exact AuxNs2077.submodule_le_lem_32 hc
  have hW' : W' ≤ Submodule.span k (Set.range fun i => c' i • f' i) := by
    rw [← h_step_33386]; exact AuxNs2077.submodule_le_lem_32 hc'
  obtain ⟨β, hβ, h_step_9443⟩ := AuxNs2077.sum_le_of_valuation_submodule_lem_3 hgν h_step_52302 hW hW' hs
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin r → Fin r' → k, ∀ l l', δ l l' = β l l' * (c l * c' l') := ⟨_, fun _ _ => rfl⟩
  have hsδ : s = ∑ l, ∑ l', δ l l' • (f l ⊗ₜ[k] f' l') := by
    rw [h_step_9443]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    simp only [hδ, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    congr 1
    ring
  have aux_sym_8036 : ∃ l l', δ l l' ≠ 0 := by
    by_contra h
    push Not at h
    apply hs0
    rw [hsδ]
    simp [h]
  obtain ⟨l1, h_step_47956, aux_sym_2961⟩ := aux_sym_8036
  obtain ⟨p0, -, hp0⟩ := Finset.exists_max_image Finset.univ (fun p : Fin r × Fin r' => b (δ p.1 p.2))
    ⟨(l1, h_step_47956), Finset.mem_univ _⟩
  have hc0 : δ p0.1 p0.2 ≠ 0 := by
    intro h0
    have := hp0 (l1, h_step_47956) (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact aux_sym_2961 ((Valuation.zero_iff b).1 (le_antisymm this zero_le))
  have h_step_1230 : b (δ p0.1 p0.2) ≠ 0 := (Valuation.ne_zero_iff b).2 hc0
  have hνf : ∀ l, ν (f l) = b (c l)⁻¹ := fun l => by
    have := aux_lem_4613 hgν (c l)⁻¹ l
    simp only [smul_smul, inv_mul_cancel₀ (hc l), one_smul] at this
    exact this
  have h_step_36795 : ∀ l, ν' (f' l) = b (c' l)⁻¹ := fun l => by
    have := aux_lem_4613 h_step_52302 (c' l)⁻¹ l
    simp only [smul_smul, inv_mul_cancel₀ (hc' l), one_smul] at this
    exact this
  refine ⟨r, r', f, f', fun l l' => δ l l' / δ p0.1 p0.2, δ p0.1 p0.2, h_step_44254, h_step_52106, hfμ, h_step_3093, hc0, ?_, ?_,
    ⟨p0.1, p0.2, ?_⟩, ?_⟩
  · rw [hsδ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [← TensorProduct.smul_tmul', smul_smul]
    congr 1
    field_simp
  · intro l l'
    dsimp only
    rw [map_div₀]
    exact div_le_one_of_le₀ (hp0 (l, l') (Finset.mem_univ _)) zero_le
  · dsimp only
    rw [div_self hc0, map_one]
  · intro l l' h1
    dsimp only at h1
    rw [map_div₀, div_eq_one_iff_eq h_step_1230] at h1
    have hbl : b (c l) ≠ 0 := (Valuation.ne_zero_iff b).2 (hc l)
    have h_step_22171 : b (c' l') ≠ 0 := (Valuation.ne_zero_iff b).2 (hc' l')
    constructor
    · rw [← h1, hνf, hδ, map_mul, map_mul, map_inv₀, mul_comm (b (c l)), ← mul_assoc, mul_inv_cancel_right₀ hbl]
      exact mul_le_one' (hβ l l') (h_step_44413 l')
    · rw [← h1, h_step_36795, hδ, map_mul, map_mul, map_inv₀, ← mul_assoc, mul_inv_cancel_right₀ h_step_22171]
      exact mul_le_one' (hβ l l') (hcb l)

end aux_sym_5167.AuxNs6291.AuxNs417
