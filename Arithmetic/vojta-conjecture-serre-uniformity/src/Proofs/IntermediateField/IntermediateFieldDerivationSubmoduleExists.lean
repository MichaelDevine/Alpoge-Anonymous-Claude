module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly109
public import Proofs.Derivation.DerivationKaehlerMvpoly6
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly6

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3151.AuxNs4317

open Module

variable {K : Type} [Field K] [CharZero K]

theorem exists_of_intermediate_field_lem_3 (hK : (⊤ : IntermediateField ℚ K).FG) :
    ∃ (n : ℕ) (T : Fin n → K), IsTranscendenceBasis ℚ T := by
  obtain ⟨s, hs⟩ := hK
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (s : Set K)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, aux_sym_1270, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (s : Set K)
  have : Finite t := (s.finite_toSet.subset aux_sym_1270).to_subtype
  exact ⟨Nat.card t, _, ht.comp_equiv (Finite.equivFin t).symm⟩

theorem eq_zero_of_intermediate_field_derivation_lem_12 (d : Derivation ℚ K K) {x : K} (hx : x ∈ (⊥ : IntermediateField ℚ K)) :
    d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

theorem sum_eq_of_derivation_lem_32 {n : ℕ} (g : Fin n → K) (D : Fin n → Derivation ℚ K K) (x : K) :
    (∑ i, g i • D i) x = ∑ i, g i * D i x := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

theorem derivation_nonempty_lem {n : ℕ} {T : Fin n → K} (hT : IsTranscendenceBasis ℚ T) :
    Nonempty (Basis (Fin n) K (Derivation ℚ K K)) := by
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hT
  obtain ⟨D, -, hD⟩ := aux_sym_5167.V.AuxNs5957.aux_lem_7385 K ⊥ (Fin n) T hbot
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ K K => d (T i)) hg
    simpa [sum_eq_of_derivation_lem_32, hD, Finset.sum_ite_eq'] using h
  have aux_sym_2720 : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have aux_sym_6647 : d - ∑ i, d (T i) • D i = 0 := by
      refine aux_sym_5167.V.AuxNs5957.aux_lem_4631 K ⊥ K (Fin n) T hbot _ (fun x hx => ?_) (fun j => ?_)
      · rw [Derivation.sub_apply, sum_eq_of_derivation_lem_32, eq_zero_of_intermediate_field_derivation_lem_12 d hx]
        simp [eq_zero_of_intermediate_field_derivation_lem_12 _ hx]
      · rw [Derivation.sub_apply, sum_eq_of_derivation_lem_32]
        simp [hD, Finset.sum_ite_eq']
    rw [sub_eq_zero.1 aux_sym_6647]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli aux_sym_2720⟩

theorem aux_decl_570 : AuxNs3759 := by
  intro K _ _ hK
  obtain ⟨n, T, hT⟩ := exists_of_intermediate_field_lem_3 hK
  obtain ⟨b⟩ := derivation_nonempty_lem hT
  refine ⟨n, b, fun hn => ?_⟩
  subst hn
  exact hT.isEmpty_iff_isAlgebraic.1 inferInstance

end aux_sym_5167.AuxNs3151.AuxNs4317
