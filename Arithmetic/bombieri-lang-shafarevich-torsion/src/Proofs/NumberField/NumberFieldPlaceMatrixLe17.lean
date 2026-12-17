import Proofs.NumberField.NumberFieldPlaceMatrix2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix

namespace AuxNs5406

variable {F : Type} [Field F] [NumberField F]

theorem sum_le_lem_184 {α : Type} (v : FinitePlace F) (s : Finset α) (f : α → F)
    (h : ∀ a ∈ s, v (f a) ≤ 1) : v (∑ a ∈ s, f a) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem le_of_place_matrix_lem_4 {ι κ : Type} [Fintype κ] (v : FinitePlace F) (A : Matrix ι κ F) (a : κ → F)
    (hA : ∀ i k, v (A i k) ≤ 1) (ha : ∀ k, v (a k) ≤ 1) (l : ι) : v ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sum_le_lem_184 v _ _ fun k _ => ?_
  rw [MulHomClass.map_mul v]
  exact (mul_le_mul (hA l k) (ha k) (apply_nonneg v _) zero_le_one).trans_eq (one_mul 1)

theorem aux_le_lem_8623 (v : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 F, (y : F) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F _ y

theorem of_place_lem_11 {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x fun v => by
      have aux_sym_6589 := h (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at aux_sym_6589
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 (by exact_mod_cast aux_sym_6589)
  exact RingOfIntegers.isIntegral_coe y

end AuxNs5406

open scoped Classical in
open AuxNs5406 in
theorem aux_lem_15908 : AuxNs5406 := by
  intro F ι _ _ _ _ n M Φ T w G₁ G₂ G₃ hw hΦ h₁ h₂ h₃ hfin
  have m₁ : ∀ a, a ∈ G₁ ↔ a ∈ placeMatrixFinsetDef_2 M Φ T := fun a => by rw [← SetLike.mem_coe, h₁]
  have m₂ : ∀ a, a ∈ G₂ ↔ a ∈ placeMatrixFinsetDef_2 M Φ {w} := fun a => by rw [← SetLike.mem_coe, h₂]
  have m₃ : ∀ a, a ∈ G₃ ↔ a ∈ placeMatrixFinsetDef_2 M Φ (insert w T) := fun a => by
    rw [← SetLike.mem_coe, h₃]
  have h_step_41654 : ∀ v ∈ T, v ≠ w := fun v aux_sym_6589 h => hw (h ▸ aux_sym_6589)
  have h_step_43393 := hΦ w (Finset.mem_insert_self w T)
  have h_step_30361 : ∀ v ∈ T, ∀ i l, v ((Φ v * M) i l) ≤ 1 := fun v aux_sym_6589 =>
    hΦ v (Finset.mem_insert_of_mem aux_sym_6589)
  have hint : ∀ a ∈ auxDef_8717 F n, ∀ (v : FinitePlace F) k, v (a k) ≤ 1 := fun a ha v k =>
    aux_le_lem_8623 v (ha k)
  have hA₁ : auxDef_8717 F n ≤ G₁ := fun a ha => (m₁ a).2
    ⟨fun v aux_sym_6589 l => le_of_place_matrix_lem_4 v _ a (h_step_30361 v aux_sym_6589) (hint a ha v) l, fun v _ k => hint a ha v k⟩
  have hA₂ : auxDef_8717 F n ≤ G₂ := fun a ha => (m₂ a).2
    ⟨fun v aux_sym_6589 l => by
      rw [Finset.mem_singleton.1 aux_sym_6589]
      exact le_of_place_matrix_lem_4 w _ a h_step_43393 (hint a ha w) l, fun v _ k => hint a ha v k⟩
  have h13 : G₁ ≤ G₃ := fun a ha => by
    obtain ⟨aux_sym_7472, hout⟩ := (m₁ a).1 ha
    refine (m₃ a).2 ⟨fun v aux_sym_6589 l => ?_, fun v aux_sym_6589 k => hout v (fun h => aux_sym_6589
      (Finset.mem_insert_of_mem h)) k⟩
    rcases Finset.mem_insert.1 aux_sym_6589 with rfl | aux_sym_6589
    · exact le_of_place_matrix_lem_4 v _ a h_step_43393 (hout v hw) l
    · exact aux_sym_7472 v aux_sym_6589 l
  have h23 : G₂ ≤ G₃ := fun a ha => by
    obtain ⟨aux_sym_7472, hout⟩ := (m₂ a).1 ha
    refine (m₃ a).2 ⟨fun v aux_sym_6589 l => ?_, fun v aux_sym_6589 k => hout v (fun h => aux_sym_6589
      (Finset.mem_singleton.1 h ▸ Finset.mem_insert_self w T)) k⟩
    rcases Finset.mem_insert.1 aux_sym_6589 with rfl | aux_sym_6589
    · exact aux_sym_7472 v (Finset.mem_singleton_self v) l
    · exact le_of_place_matrix_lem_4 v _ a (h_step_30361 v aux_sym_6589)
        (hout v fun h => h_step_41654 v aux_sym_6589 (Finset.mem_singleton.1 h)) l
  have hinf : G₂ ⊓ G₁ = auxDef_8717 F n := by
    refine le_antisymm (fun a ha k => of_place_lem_11 fun v => ?_) (le_inf hA₂ hA₁)
    obtain ⟨-, h_step_3953⟩ := (m₂ a).1 ha.1
    obtain ⟨-, h_step_2649⟩ := (m₁ a).1 ha.2
    by_cases aux_sym_6589 : v ∈ T
    · exact h_step_3953 v (fun h => h_step_41654 v aux_sym_6589 (Finset.mem_singleton.1 h)) k
    · exact h_step_2649 v aux_sym_6589 k
  change (auxDef_8717 F n).relIndex G₁ * (auxDef_8717 F n).relIndex G₂ ≤
    (auxDef_8717 F n).relIndex G₃
  have e₁ : (auxDef_8717 F n).relIndex G₁ = G₂.relIndex (G₁ ⊔ G₂) := by
    rw [AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right G₂ G₁, hinf]
  calc (auxDef_8717 F n).relIndex G₁ * (auxDef_8717 F n).relIndex G₂
      = (auxDef_8717 F n).relIndex (G₁ ⊔ G₂) := by
        rw [e₁, mul_comm, AddSubgroup.relIndex_mul_relIndex _ _ _ hA₂ le_sup_right]
    _ ≤ (auxDef_8717 F n).relIndex G₃ :=
        AddSubgroup.relIndex_le_of_le_right (sup_le h13 h23) hfin

end aux_sym_5167.AuxNs1036
