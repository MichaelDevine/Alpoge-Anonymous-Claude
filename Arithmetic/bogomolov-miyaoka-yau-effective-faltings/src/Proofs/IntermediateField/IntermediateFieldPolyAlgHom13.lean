import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.IntermediateField.IntermediateFieldPolyAlgHom5

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_32713 : auxDef_3890 := by
  intro hC hK h_step_24630 hO L Ω F _ _ _ _ _ _ b S V hb hV f β y hn hβ hy
  have k := hK L Ω F b S V hb hV
  have ch := h_step_24630 L Ω F b S V hb hV f hn.full
  have aux_sym_1139 := (hO L Ω F b S V hb hV f hn).2.1
  let Y : ∀ i, S.K i := Function.update (fun i => algebraMap L _ (β.2.val y)) β.1 y
  have aux_sym_6754 : Y β.1 = y := Function.update_self ..
  have aux_sym_10151 : ∀ i, i ≠ β.1 → Y i = algebraMap L _ (β.2.val y) := fun i h => Function.update_of_ne h ..
  have aux_sym_7821 : ∀ γ : S.aux_sym_10325, γ = β ∨ γ = S.aux_sym_2786 β → γ.2.aux_decl_218 0 (Y γ.1) ∧ γ.2.val (Y γ.1) = β.2.val y := by
    have h0 : β.2.aux_decl_218 0 (Y β.1) ∧ β.2.val (Y β.1) = β.2.val y := by rw [aux_sym_6754]; exact ⟨hy, rfl⟩
    rintro γ (rfl | rfl)
    · exact h0
    · by_cases h : S.aux_sym_2786 β = β
      · rw [h]; exact h0
      · rw [aux_sym_10151 _ (S.other β h)]
        exact ⟨aux_sym_9762.aux_sym_1816 _ hC.fld_124 _, aux_sym_9762.alg_hom_eq_lem_71 _ hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 _⟩
  let χ : S.aux_sym_10325 → L := fun γ => if γ = β ∨ γ = S.aux_sym_2786 β then 1 else 0
  have : ∀ i, ∃ q : S.K i, (i ≠ β.1 → i ≠ (S.aux_sym_2786 β).1 → q = 0) ∧ ∀ P, V.aux_sym_8954 f ⟨i, P⟩ → P.aux_decl_218 0 q ∧ P.aux_decl_218 0 (Y i * q) ∧
      (⟨i, P⟩ ∈ insert β S.aux_decl_114 → P.val q = χ ⟨i, P⟩ ∧ P.val (Y i * q) = β.2.val y * χ ⟨i, P⟩) := fun i => by
    by_cases hi : i ≠ β.1 ∧ i ≠ (S.aux_sym_2786 β).1
    · have v0 : ∀ P : aux_sym_9762 L (S.K i), P.val 0 = 0 := fun P => (P.aux_iff_lem_8 hC (Or.inl rfl)).2 (Or.inl rfl)
      refine ⟨0, fun _ _ => rfl, fun P _ => ⟨Or.inl rfl, Or.inl (mul_zero _), fun _ => ?_⟩⟩
      have : χ ⟨i, P⟩ = 0 := if_neg fun h => h.elim (fun h => hi.1 (congrArg Sigma.fst h)) fun h =>
        hi.2 (congrArg Sigma.fst h)
      simp [this, v0]
    obtain ⟨Q, hQ⟩ := aux_lem_24872 hC ((k.aux_sym_3533 i f).1 (ch.aux_sym_3533 i)).2
    have fin : {P : aux_sym_9762 L (S.K i) | V.aux_sym_8954 f ⟨i, P⟩ ∧ (⟨i, P⟩ ∈ insert β S.aux_decl_114 ∨ ¬P.aux_decl_218 0 (Y i))}.Finite := by
      refine (((insert β S.aux_decl_114).finite_toSet.preimage
        (sigma_mk_injective (β := fun i => aux_sym_9762 L (S.K i)) (i := i)).injOn).union
        (t := {P : aux_sym_9762 L (S.K i) | ¬P.aux_decl_218 0 (Y i)}) ?_).subset fun P h => h.2.imp Finset.mem_coe.2 id
      by_cases h0 : Y i = 0
      · simp [h0, aux_sym_9762.aux_decl_218]
      · exact (hC.fld_2726 _ _ _ h0).subset fun x h h1 => h (Or.inr h1.ge)
    obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := hC.fld_2416 L (S.K i) fin.toFinset Q (fun P => algebraMap L _ (χ ⟨i, P⟩))
      (fun P => 1 + |P.aux_sym_61 (Y i)|) fun hh => hQ (fin.mem_toFinset.1 hh).1
    refine ⟨q, fun h1 h2 => absurd ⟨h1, h2⟩ hi, fun P hP => ?_⟩
    by_cases hT : P ∈ fin.toFinset
    · have h1 := (aux_iff_lem_631 hC P _ _).1 (P.aux_lem_27824 (le_add_of_nonneg_right (abs_nonneg _)) (aux_sym_1323 P hT))
      suffices P.aux_decl_218 0 (Y i * q) ∧ P.val (Y i * q) = β.2.val y * χ ⟨i, P⟩ from ⟨h1.1, this.1, fun _ => ⟨h1.2, this.2⟩⟩
      by_cases h : (⟨i, P⟩ : S.aux_sym_10325) = β ∨ ⟨i, P⟩ = S.aux_sym_2786 β
      · have h2 := aux_sym_7821 _ h
        exact ⟨by simpa using P.aux_sym_1014 hC.aux_sym_7194 h2.1 h1.1, by
          rw [P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 h2.1 h1.1, h1.2, ← h2.2]⟩
      · have h2 := P.aux_sym_1014 hC.aux_sym_7194 (Or.inr (le_refl (P.aux_sym_61 (Y i)))) (aux_sym_1323 P hT)
        rw [← aux_iff_lem_631 hC]
        simp only [χ, if_neg h, map_zero, sub_zero, mul_zero] at h2 ⊢
        exact P.aux_lem_27824 (by have := neg_abs_le (P.aux_sym_61 (Y i)); omega) h2
    · have h1 := aux_sym_1492 P hT (by rintro rfl; exact hQ hP)
      have h2 := not_or.1 fun h => hT (fin.mem_toFinset.2 ⟨hP, h⟩)
      exact ⟨h1, by simpa using P.aux_sym_1014 hC.aux_sym_7194 (not_not.1 h2.2) h1, fun h => absurd h h2.1⟩
  choose q q0 hq using this
  have sym : ∀ γ, χ γ = χ (S.aux_sym_2786 γ) := fun γ => by
    refine if_congr (or_comm.trans (or_congr ?_ S.aux_sym_9172.eq_iff.symm)) rfl rfl
    exact ⟨fun h => by rw [h]; exact S.aux_sym_5386 β, fun h => by rw [← h]; exact (S.aux_sym_5386 γ).symm⟩
  have nd := fun γ (hγ : γ ∈ S.aux_decl_114) => (hq γ.1 γ.2 (hn.glue γ hγ).1).2.2 (Finset.mem_insert_of_mem hγ)
  obtain ⟨s, hs, e1⟩ := aux_sym_1139 q (fun γ hγ => (hq _ _ hγ).1) fun γ hγ => by
    rw [(nd γ hγ).1, (nd _ (S.aux_sym_1375.2 hγ)).1]; exact sym γ
  obtain ⟨a, ha, e2⟩ := aux_sym_1139 (fun i => Y i * q i) (fun γ hγ => (hq _ _ hγ).2.1) fun γ hγ => by
    rw [(nd γ hγ).2, (nd _ (S.aux_sym_1375.2 hγ)).2]; exact congrArg _ (sym γ)
  refine ⟨s, hs, a, ha, ?_, fun i h1 h2 => (hV.aux_sym_2057 _ _ (hs.2 i)).1 (by rw [e1, q0 i h1 h2]), by rw [e1, e2, aux_sym_6754],
    fun h => by rw [e1, e2, aux_sym_10151 _ (S.other β (S.aux_iff_lem_1779.1 h)), Algebra.smul_def]⟩
  unfold AuxStruct285.ev
  rw [e1, ((hq β.1 β.2 hβ).2.2 (Finset.mem_insert_self _ _)).1]
  exact if_pos (Or.inl rfl)

end aux_sym_5167.AuxNs6291.AuxNs6813
