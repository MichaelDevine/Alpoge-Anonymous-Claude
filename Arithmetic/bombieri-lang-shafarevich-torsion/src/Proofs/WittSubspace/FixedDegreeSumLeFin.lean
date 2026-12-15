import Proofs.WittSubspace.FixedDegreeDefsMatrixMatrix268

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix

namespace WittSubspaceNs942

variable {F : Type} [Field F] [NumberField F]

theorem sum_le_of_fin_place_lem_10 {α : Type} (v : FinitePlace F) (s : Finset α) (f : α → F)
    (h : ∀ a ∈ s, v (f a) ≤ 1) : v (∑ a ∈ s, f a) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem witt_subspace_le_of_fin_place_matrix_lem_2 {ι κ : Type} [Fintype κ] (v : FinitePlace F) (A : Matrix ι κ F) (a : κ → F)
    (hA : ∀ i k, v (A i k) ≤ 1) (ha : ∀ k, v (a k) ≤ 1) (l : ι) : v ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sum_le_of_fin_place_lem_10 v _ _ fun k _ => ?_
  rw [MulHomClass.map_mul v]
  exact (mul_le_mul (hA l k) (ha k) (apply_nonneg v _) zero_le_one).trans_eq (one_mul 1)

theorem matrix_linear_le_of_fin_place_lem_2 (v : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 F, (y : F) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F _ y

theorem witt_subspace_eq_of_fin_place_lem_34 {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x fun v => by
      have core_arithmetic_eq_lem_15176 := h (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at core_arithmetic_eq_lem_15176
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 (by exact_mod_cast core_arithmetic_eq_lem_15176)
  exact RingOfIntegers.isIntegral_coe y

end WittSubspaceNs942

open scoped Classical in
open WittSubspaceNs942 in
theorem witt_subspace_iff_lem_74 : WittSubspaceNs942 := by
  intro F ι _ _ _ _ n M Φ T w G₁ G₂ G₃ hw hΦ h₁ h₂ h₃ hfin
  have m₁ : ∀ a, a ∈ G₁ ↔ a ∈ finPlaceMatrixDef M Φ T := fun a => by rw [← SetLike.mem_coe, h₁]
  have m₂ : ∀ a, a ∈ G₂ ↔ a ∈ finPlaceMatrixDef M Φ {w} := fun a => by rw [← SetLike.mem_coe, h₂]
  have m₃ : ∀ a, a ∈ G₃ ↔ a ∈ finPlaceMatrixDef M Φ (insert w T) := fun a => by
    rw [← SetLike.mem_coe, h₃]
  have h_mem_hyp_3222 : ∀ v ∈ T, v ≠ w := fun v core_arithmetic_eq_lem_15176 h => hw (h ▸ core_arithmetic_eq_lem_15176)
  have h_cont_hyp_218 := hΦ w (Finset.mem_insert_self w T)
  have h_mem_hyp_2332 : ∀ v ∈ T, ∀ i l, v ((Φ v * M) i l) ≤ 1 := fun v core_arithmetic_eq_lem_15176 =>
    hΦ v (Finset.mem_insert_of_mem core_arithmetic_eq_lem_15176)
  have hint : ∀ a ∈ wittSubspaceDef_674 F n, ∀ (v : FinitePlace F) k, v (a k) ≤ 1 := fun a ha v k =>
    matrix_linear_le_of_fin_place_lem_2 v (ha k)
  have hA₁ : wittSubspaceDef_674 F n ≤ G₁ := fun a ha => (m₁ a).2
    ⟨fun v core_arithmetic_eq_lem_15176 l => witt_subspace_le_of_fin_place_matrix_lem_2 v _ a (h_mem_hyp_2332 v core_arithmetic_eq_lem_15176) (hint a ha v) l, fun v _ k => hint a ha v k⟩
  have hA₂ : wittSubspaceDef_674 F n ≤ G₂ := fun a ha => (m₂ a).2
    ⟨fun v core_arithmetic_eq_lem_15176 l => by
      rw [Finset.mem_singleton.1 core_arithmetic_eq_lem_15176]
      exact witt_subspace_le_of_fin_place_matrix_lem_2 w _ a h_cont_hyp_218 (hint a ha w) l, fun v _ k => hint a ha v k⟩
  have h13 : G₁ ≤ G₃ := fun a ha => by
    obtain ⟨core_arithmetic_prop_lem_2620, hout⟩ := (m₁ a).1 ha
    refine (m₃ a).2 ⟨fun v core_arithmetic_eq_lem_15176 l => ?_, fun v core_arithmetic_eq_lem_15176 k => hout v (fun h => core_arithmetic_eq_lem_15176
      (Finset.mem_insert_of_mem h)) k⟩
    rcases Finset.mem_insert.1 core_arithmetic_eq_lem_15176 with rfl | core_arithmetic_eq_lem_15176
    · exact witt_subspace_le_of_fin_place_matrix_lem_2 v _ a h_cont_hyp_218 (hout v hw) l
    · exact core_arithmetic_prop_lem_2620 v core_arithmetic_eq_lem_15176 l
  have h23 : G₂ ≤ G₃ := fun a ha => by
    obtain ⟨core_arithmetic_prop_lem_2620, hout⟩ := (m₂ a).1 ha
    refine (m₃ a).2 ⟨fun v core_arithmetic_eq_lem_15176 l => ?_, fun v core_arithmetic_eq_lem_15176 k => hout v (fun h => core_arithmetic_eq_lem_15176
      (Finset.mem_singleton.1 h ▸ Finset.mem_insert_self w T)) k⟩
    rcases Finset.mem_insert.1 core_arithmetic_eq_lem_15176 with rfl | core_arithmetic_eq_lem_15176
    · exact core_arithmetic_prop_lem_2620 v (Finset.mem_singleton_self v) l
    · exact witt_subspace_le_of_fin_place_matrix_lem_2 v _ a (h_mem_hyp_2332 v core_arithmetic_eq_lem_15176)
        (hout v fun h => h_mem_hyp_3222 v core_arithmetic_eq_lem_15176 (Finset.mem_singleton.1 h)) l
  have hinf : G₂ ⊓ G₁ = wittSubspaceDef_674 F n := by
    refine le_antisymm (fun a ha k => witt_subspace_eq_of_fin_place_lem_34 fun v => ?_) (le_inf hA₂ hA₁)
    obtain ⟨-, h_step_hyp_4506⟩ := (m₂ a).1 ha.1
    obtain ⟨-, h_le_hyp_712⟩ := (m₁ a).1 ha.2
    by_cases core_arithmetic_eq_lem_15176 : v ∈ T
    · exact h_step_hyp_4506 v (fun h => h_mem_hyp_3222 v core_arithmetic_eq_lem_15176 (Finset.mem_singleton.1 h)) k
    · exact h_le_hyp_712 v core_arithmetic_eq_lem_15176 k
  change (wittSubspaceDef_674 F n).relIndex G₁ * (wittSubspaceDef_674 F n).relIndex G₂ ≤
    (wittSubspaceDef_674 F n).relIndex G₃
  have e₁ : (wittSubspaceDef_674 F n).relIndex G₁ = G₂.relIndex (G₁ ⊔ G₂) := by
    rw [AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right G₂ G₁, hinf]
  calc (wittSubspaceDef_674 F n).relIndex G₁ * (wittSubspaceDef_674 F n).relIndex G₂
      = (wittSubspaceDef_674 F n).relIndex (G₁ ⊔ G₂) := by
        rw [e₁, mul_comm, AddSubgroup.relIndex_mul_relIndex _ _ _ hA₂ le_sup_right]
    _ ≤ (wittSubspaceDef_674 F n).relIndex G₃ :=
        AddSubgroup.relIndex_le_of_le_right (sup_le h13 h23) hfin

end Arithmetic2.FixedDegree
