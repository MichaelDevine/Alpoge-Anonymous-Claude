import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs3152AbsEq1306

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_10356 : IsArtinGaloisEqPred634 := by
  intro hC hK h_card_hyp_78 hO L Ω F _ _ _ _ _ _ b S V hb hV f β y hn hβ hy
  have k := hK L Ω F b S V hb hV
  have ch := h_card_hyp_78 L Ω F b S V hb hV f hn.full
  have combinatorics_graph_eq_lem_462 := (hO L Ω F b S V hb hV f hn).2.1
  let Y : ∀ i, S.K i := Function.update (fun i => algebraMap L _ (β.2.val y)) β.1 y
  have MatrixLinearNs1718 : Y β.1 = y := Function.update_self ..
  have WittSubspaceNs1126 : ∀ i, i ≠ β.1 → Y i = algebraMap L _ (β.2.val y) := fun i h => Function.update_of_ne h ..
  have abelianHeightsDef_604 : ∀ γ : S.CoreArithmeticNs3758, γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β → γ.2.suppSumProdDef 0 (Y γ.1) ∧ γ.2.val (Y γ.1) = β.2.val y := by
    have h0 : β.2.suppSumProdDef 0 (Y β.1) ∧ β.2.val (Y β.1) = β.2.val y := by rw [MatrixLinearNs1718]; exact ⟨hy, rfl⟩
    rintro γ (rfl | rfl)
    · exact h0
    · by_cases h : S.matrix_linear_eq_lem_3368 β = β
      · rw [h]; exact h0
      · rw [WittSubspaceNs1126 _ (S.other β h)]
        exact ⟨Place.artin_galois_eq_lem_1500 _ hC.val_fld_270 _, Place.val_iff_lem_102 _ hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 _⟩
  let χ : S.CoreArithmeticNs3758 → L := fun γ => if γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β then 1 else 0
  have : ∀ i, ∃ q : S.K i, (i ≠ β.1 → i ≠ (S.matrix_linear_eq_lem_3368 β).1 → q = 0) ∧ ∀ P, V.MatrixLinearNs2330 f ⟨i, P⟩ → P.suppSumProdDef 0 q ∧ P.suppSumProdDef 0 (Y i * q) ∧
      (⟨i, P⟩ ∈ insert β S.convexMeasureDef_14 → P.val q = χ ⟨i, P⟩ ∧ P.val (Y i * q) = β.2.val y * χ ⟨i, P⟩) := fun i => by
    by_cases hi : i ≠ β.1 ∧ i ≠ (S.matrix_linear_eq_lem_3368 β).1
    · have v0 : ∀ P : Place L (S.K i), P.val 0 = 0 := fun P => (P.matrix_linear_iff_lem_4 hC (Or.inl rfl)).2 (Or.inl rfl)
      refine ⟨0, fun _ _ => rfl, fun P _ => ⟨Or.inl rfl, Or.inl (mul_zero _), fun _ => ?_⟩⟩
      have : χ ⟨i, P⟩ = 0 := if_neg fun h => h.elim (fun h => hi.1 (congrArg Sigma.fst h)) fun h =>
        hi.2 (congrArg Sigma.fst h)
      simp [this, v0]
    obtain ⟨Q, hQ⟩ := matrix_linear_exists_lem_1142 hC ((k.matrix_linear_dvd_of_ideal_prime_lem i f).1 (ch.matrix_linear_dvd_of_ideal_prime_lem i)).2
    have fin : {P : Place L (S.K i) | V.MatrixLinearNs2330 f ⟨i, P⟩ ∧ (⟨i, P⟩ ∈ insert β S.convexMeasureDef_14 ∨ ¬P.suppSumProdDef 0 (Y i))}.Finite := by
      refine (((insert β S.convexMeasureDef_14).finite_toSet.preimage
        (sigma_mk_injective (β := fun i => Place L (S.K i)) (i := i)).injOn).union
        (t := {P : Place L (S.K i) | ¬P.suppSumProdDef 0 (Y i)}) ?_).subset fun P h => h.2.imp Finset.mem_coe.2 id
      by_cases h0 : Y i = 0
      · simp [h0, Place.suppSumProdDef]
      · exact (hC.val_fld_6160 _ _ _ h0).subset fun x h h1 => h (Or.inr h1.ge)
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := hC.val_fld_5480 L (S.K i) fin.toFinset Q (fun P => algebraMap L _ (χ ⟨i, P⟩))
      (fun P => 1 + |P.nat_deg_exists_lem (Y i)|) fun hh => hQ (fin.mem_toFinset.1 hh).1
    refine ⟨q, fun h1 h2 => absurd ⟨h1, h2⟩ hi, fun P hP => ?_⟩
    by_cases hT : P ∈ fin.toFinset
    · have h1 := (artin_galois_iff_lem_208 hC P _ _).1 (P.sum_mem_lem_1812 (le_add_of_nonneg_right (abs_nonneg _)) (witt_subspace_eq_lem_336 P hT))
      suffices P.suppSumProdDef 0 (Y i * q) ∧ P.val (Y i * q) = β.2.val y * χ ⟨i, P⟩ from ⟨h1.1, this.1, fun _ => ⟨h1.2, this.2⟩⟩
      by_cases h : (⟨i, P⟩ : S.CoreArithmeticNs3758) = β ∨ ⟨i, P⟩ = S.matrix_linear_eq_lem_3368 β
      · have h2 := abelianHeightsDef_604 _ h
        exact ⟨by simpa using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 h2.1 h1.1, by
          rw [P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 h2.1 h1.1, h1.2, ← h2.2]⟩
      · have h2 := P.matrix_linear_le_lem_176 hC.val_eq_lem_308 (Or.inr (le_refl (P.nat_deg_exists_lem (Y i)))) (witt_subspace_eq_lem_336 P hT)
        rw [← artin_galois_iff_lem_208 hC]
        simp only [χ, if_neg h, map_zero, sub_zero, mul_zero] at h2 ⊢
        exact P.sum_mem_lem_1812 (by have := neg_abs_le (P.nat_deg_exists_lem (Y i)); omega) h2
    · have h1 := core_arithmetic_exists_lem_182 P hT (by rintro rfl; exact hQ hP)
      have h2 := not_or.1 fun h => hT (fin.mem_toFinset.2 ⟨hP, h⟩)
      exact ⟨h1, by simpa using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 (not_not.1 h2.2) h1, fun h => absurd h h2.1⟩
  choose q q0 hq using this
  have sym : ∀ γ, χ γ = χ (S.matrix_linear_eq_lem_3368 γ) := fun γ => by
    refine if_congr (or_comm.trans (or_congr ?_ S.inj_bij_eq_lem_2.eq_iff.symm)) rfl rfl
    exact ⟨fun h => by rw [h]; exact S.prop_fld_1118 β, fun h => by rw [← h]; exact (S.prop_fld_1118 γ).symm⟩
  have nd := fun γ (hγ : γ ∈ S.convexMeasureDef_14) => (hq γ.1 γ.2 (hn.glue γ hγ).1).2.2 (Finset.mem_insert_of_mem hγ)
  obtain ⟨s, hs, e1⟩ := combinatorics_graph_eq_lem_462 q (fun γ hγ => (hq _ _ hγ).1) fun γ hγ => by
    rw [(nd γ hγ).1, (nd _ (S.artin_galois_ne_zero_lem_92.2 hγ)).1]; exact sym γ
  obtain ⟨a, ha, e2⟩ := combinatorics_graph_eq_lem_462 (fun i => Y i * q i) (fun γ hγ => (hq _ _ hγ).2.1) fun γ hγ => by
    rw [(nd γ hγ).2, (nd _ (S.artin_galois_ne_zero_lem_92.2 hγ)).2]; exact congrArg _ (sym γ)
  refine ⟨s, hs, a, ha, ?_, fun i h1 h2 => (hV.core_arithmetic_eq_zero_lem_196 _ _ (hs.2 i)).1 (by rw [e1, q0 i h1 h2]), by rw [e1, e2, MatrixLinearNs1718],
    fun h => by rw [e1, e2, WittSubspaceNs1126 _ (S.other β (S.inj_iff_lem_34.1 h)), Algebra.smul_def]⟩
  unfold CoreArithmeticNs3360.ev
  rw [e1, ((hq β.1 β.2 hβ).2.2 (Finset.mem_insert_self _ _)).1]
  exact if_pos (Or.inl rfl)

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
