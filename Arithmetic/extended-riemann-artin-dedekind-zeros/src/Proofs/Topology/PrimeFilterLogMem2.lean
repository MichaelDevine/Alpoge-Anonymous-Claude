module

public import Proofs.Matrix.MatrixTendstoEventually11
import Proofs.Finset.FinsetSumEq26
import Proofs.Matrix.MatrixLogFinset7
import Proofs.Matrix.MatrixFinset9

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65

open AuxNs5798 in
theorem aux_lem_29288 (I : Finset auxDef_9505) (E : Finset ℝ) (J : auxDef_6965 auxDef_9505) (aux_sym_1264 : auxDef_8683 I E J)
    (hdiag : sumDef_174 I E J) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (q : ℕ → auxDef_6965 auxDef_9505)
    (hq : ∀ ℓ ∈ P, AuxStruct60 I E (q ℓ) J ℓ ∧ auxDef_11615 I E (q ℓ) ∧ auxDef_4622 I E (q ℓ))
    (h_step_14244 : logFinsetSumDef_16 I E J P q) :
    ∃ Δ : ℕ → auxDef_6965 auxDef_9505, (∀ ℓ ∈ P, AuxStruct60 I E (Δ ℓ) J ℓ ∧ auxDef_8683 I E (Δ ℓ) ∧ sumDef_174 I E (Δ ℓ)) ∧
      logFinsetSumDef_16 I E J P Δ := by
  classical
  have hm : ∀ ℓ ∈ P, matrixDef_257 I E (q ℓ) := fun ℓ h => (hq ℓ h).1.mono
  set W : ℝ := ∑ ℓ : P, Real.log ((ℓ : ℕ) : ℝ)
  have hW : W = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ : ℕ => Real.log ℓ
  have hw : ∀ ℓ : P, 0 < Real.log ((ℓ : ℕ) : ℝ) := fun ℓ =>
    Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  obtain ⟨D, hD, hB⟩ := sum_le_lem_29 (B := auxDef_11975 aux_sym_1264 hdiag W) hw
    (fun ℓ => auxDef_7510 (q ℓ))
    (fun ℓ a b => a.aux_sym_294 fun hs => b.aux_sym_294 fun hs' => by
      simpa only [aux_eq_lem_623, aux_eq_lem_5045 (hm ℓ ℓ.2)] using (hq ℓ ℓ.2).2.1 _ _ hs hs')
    (fun ℓ a => a.aux_sym_294 fun hs => by
      simpa only [aux_eq_lem_623, aux_eq_lem_5045 (hm ℓ ℓ.2)] using (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.aux_sym_294 fun hs => by
      obtain ⟨x, β, hx, hrel⟩ := AuxNs5798.aux_lem_28873 hs
      refine ⟨AuxNs5798.aux_sym_205 (aux_lem_4578 hx β), ∑ j, β j,
        ⟨⟨aux_lem_4578 hx β⟩, rfl, sum_lem_218 hdiag hx β⟩, fun ℓ => ?_, fun ℓ => hrel _ (hm ℓ ℓ.2)⟩
      rw [aux_eq_lem_5045 (hm ℓ ℓ.2)]
      exact ((hq ℓ ℓ.2).1.le _ (aux_lem_4578 hx β)).trans_eq (hdiag x β hx))
    (fun x hx => by
      obtain ⟨a, ha, h⟩ := hx
      rw [ha]
      exact (log_sum_iff_of_finset_lem.1 h_step_14244 a.s a.valid x.2 (hW ▸ h)).trans_eq ((sum_coe_sort P _).symm.trans
        (sum_congr rfl fun ℓ _ => by rw [aux_eq_lem_5045 (hm ℓ ℓ.2)])))
  let D' : ℕ → AuxNs2220 I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD' : ∀ ℓ (h : ℓ ∈ P), D' ℓ = D ⟨ℓ, h⟩ := fun ℓ h => dite_eq_left h
  have hΔ : ∀ ℓ ∈ P, ∀ a b c, AuxNs297 (auxDef_7510 (q ℓ)) a b c → D' ℓ a ≤ D' ℓ b + c := fun ℓ h =>
    hD' ℓ h ▸ hD ⟨ℓ, h⟩
  have hS : logFinsetSumDef_16 I E J P fun ℓ => auxDef_2995 (D' ℓ) := log_sum_iff_of_finset_lem.2 fun s hs r hr =>
    (hB (AuxNs5798.aux_sym_205 hs, r) ⟨⟨hs⟩, rfl, hW ▸ hr⟩).trans_eq ((sum_congr rfl fun ℓ _ => by
      rw [aux_eq_lem_1566 _ hs, hD' ℓ ℓ.2]).trans (sum_coe_sort P fun ℓ => Real.log ℓ * auxDef_2995 (D' ℓ) s))
  refine ⟨_, fun ℓ h => ⟨aux_lem_21536 (hΔ ℓ h) (hq ℓ h).1 (hq ℓ h).2.1, aux_lem_4380 _,
    fun x β hx => ?_⟩, hS⟩
  have hd := aux_lem_4578 hx β
  refine eq_of_sum_lem_19 hw (t := fun ℓ : P => auxDef_2995 (D' ℓ) (aux_sym_10109.aux_decl_431 x β)) (fun ℓ => ?_) ?_ ⟨ℓ, h⟩
  · exact ((aux_le_lem_3205 (hΔ ℓ ℓ.2) (hm ℓ ℓ.2) (hq ℓ ℓ.2).2.1 hd).trans
      ((hq ℓ ℓ.2).1.le _ hd)).trans_eq (hdiag x β hx)
  · exact (log_sum_iff_of_finset_lem.1 hS _ hd (W * ∑ j, β j) (hW ▸ sum_lem_218 hdiag hx β)).trans_eq
      (sum_coe_sort P _).symm

end aux_sym_4249.AuxNs65
