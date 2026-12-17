module

public import Proofs.Matrix.MatrixTendstoEventually2
import Proofs.Finset.FinsetMultisetSumEq
import Proofs.Matrix.MatrixLogFinset
import Proofs.Matrix.MatrixFinset2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65

open AuxNs5798 in
theorem aux_lem_29288 (I : Finset auxDef_9505) (E : Finset ℝ) (J : auxDef_6965 auxDef_9505) (aux_sym_1264 : auxDef_8683 I E J)
    (hdiag : sumDef_174 I E J) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (q : ℕ → auxDef_6965 auxDef_9505)
    (hq : ∀ ℓ ∈ P, AuxStruct60 I E (q ℓ) J ℓ ∧ auxDef_11615 I E (q ℓ) ∧ auxDef_4622 I E (q ℓ)) (h_step_14244 : logFinsetSumDef_16 I E J P q) :
    ∃ Δ : ℕ → auxDef_6965 auxDef_9505, (∀ ℓ ∈ P, AuxStruct60 I E (Δ ℓ) J ℓ ∧ auxDef_8683 I E (Δ ℓ) ∧ sumDef_174 I E (Δ ℓ)) ∧
      logFinsetSumDef_16 I E J P Δ := by
  classical
  have hw : ∀ ℓ : P, 0 < Real.log (ℓ : ℕ) := fun ℓ => Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  have hW : ∑ ℓ : P, Real.log (ℓ : ℕ) = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ => Real.log ℓ
  have hmono : ∀ ℓ : P, matrixDef_257 I E (q ℓ) := fun ℓ => (hq ℓ ℓ.2).1.mono
  have aux_sym_4448 : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x : ρ → aux_sym_1917 auxDef_9505} (hx : ∀ j, aux_sym_141 I E (x j)) (β : ρ → ℝ),
      (AuxNs5798.aux_sym_205 (aux_lem_4578 hx β), (∑ ℓ : P, Real.log (ℓ : ℕ)) * ∑ j, β j) ∈
        auxDef_11975 aux_sym_1264 hdiag (∑ ℓ ∈ P, Real.log ℓ) ∧ ∀ ℓ : P, q ℓ (aux_sym_10109.aux_decl_431 x β) ≤ ∑ j, β j := fun hx β =>
    ⟨⟨⟨aux_lem_4578 hx β⟩, rfl, hW ▸ sum_lem_218 hdiag hx β⟩,
      fun ℓ => ((hq ℓ ℓ.2).1.le _ (aux_lem_4578 hx β)).trans_eq (hdiag _ β hx)⟩
  obtain ⟨D, hrel, hB⟩ := sum_le_lem_29 (B := auxDef_11975 aux_sym_1264 hdiag (∑ ℓ ∈ P, Real.log ℓ)) hw
    (fun ℓ => auxDef_7510 (q ℓ))
    (fun ℓ a b => a.aux_sym_294 fun hs => b.aux_sym_294 fun ht => by
      rw [aux_eq_lem_623, aux_eq_lem_5045 (hmono ℓ), aux_eq_lem_5045 (hmono ℓ), aux_eq_lem_5045 (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.1 _ _ hs ht)
    (fun ℓ a => a.aux_sym_294 fun hs => by
      rw [aux_eq_lem_623, aux_eq_lem_5045 (hmono ℓ), aux_eq_lem_5045 (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.aux_sym_294 fun hs => by
      obtain ⟨x, β, hx, h⟩ := AuxNs5798.aux_lem_28873 hs
      exact ⟨_, _, (aux_sym_4448 hx β).1, fun ℓ => (aux_eq_lem_5045 (hmono ℓ) _).trans_le ((aux_sym_4448 hx β).2 ℓ),
        fun ℓ => h _ (hmono ℓ)⟩)
    (by
      rintro ⟨_, r⟩ ⟨a, rfl, h⟩
      refine (log_sum_iff_of_finset_lem.1 h_step_14244 _ a.valid r h).trans_eq ?_
      rw [← sum_coe_sort P]
      exact sum_congr rfl fun ℓ _ => by rw [aux_eq_lem_5045 (hmono ℓ)])
  let D' : ℕ → AuxNs2220 I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD : ∀ ℓ : P, D' ℓ = D ℓ := fun ℓ => dite_eq_left ℓ.2
  refine ⟨fun ℓ => auxDef_2995 (D' ℓ), fun ℓ hℓ => ?_, log_sum_iff_of_finset_lem.2 fun s hs r hr => ?_⟩
  · beta_reduce
    rw [hD ⟨ℓ, hℓ⟩]
    refine ⟨aux_lem_21536 (hrel _) (hq ℓ hℓ).1 (hq ℓ hℓ).2.1, aux_lem_4380 _, fun x β hx => ?_⟩
    refine (aux_eq_lem_1566 _ (aux_lem_4578 hx β)).trans (eq_of_sum_lem_19 hw (fun ℓ => ?_) (hB _ (aux_sym_4448 hx β).1) _)
    rw [← aux_eq_lem_1566 (D ℓ) (aux_lem_4578 hx β)]
    exact (aux_le_lem_3205 (hrel ℓ) (hmono ℓ) (hq ℓ ℓ.2).2.1 (aux_lem_4578 hx β)).trans ((aux_sym_4448 hx β).2 ℓ)
  · refine (hB (AuxNs5798.aux_sym_205 hs, r) ⟨⟨hs⟩, rfl, hr⟩).trans_eq ?_
    rw [← sum_coe_sort P]
    exact sum_congr rfl fun ℓ _ => by rw [hD, aux_eq_lem_1566 _ hs]

end aux_sym_4249.AuxNs65
