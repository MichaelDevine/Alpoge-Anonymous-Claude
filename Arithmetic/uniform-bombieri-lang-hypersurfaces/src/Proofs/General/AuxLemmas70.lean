import Proofs.Computability.Computable28
import Proofs.General.AuxLemmas232
import Proofs.Computability.Computable30
import Proofs.NumberField.NumberFieldMvpolyFinrankLe22
import Proofs.NumberField.NumberFieldMvpolyMatrix30
import Proofs.NumberField.NumberFieldMvpolyLe2
import Proofs.General.AuxLeLemmas21
import Proofs.NumberField.NumberFieldLogFinset2
import Proofs.General.AuxLemmas255
import Proofs.General.AuxLemmas416

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.E aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

theorem aux_lem_18596 {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop} (hG : aux_sym_8606 G) {k n : ℕ} (hk : k ≤ n)
    (h : AuxNs5983 (aux_sym_1727^[k] G) P) : AuxNs5983 (aux_sym_1727^[n] G) P := fun G' h' => h G' fun b => by
  have := hG.aux_sym_4452 k (n - k) b
  rw [Nat.add_sub_cancel' hk] at this
  exact this.trans (h' b)

theorem aux_lem_12414 (gate : auxDef_6664) (aux_sym_5867 : auxDef_14199) (all : auxDef_10162)
    (quot : AuxNs6051) (field : AuxNs4257) (product : auxDef_13401) (next : auxDef_4122)
    (aux_sym_4530 : AuxNs4976) (zero : AuxNs5126) (aux_sym_4531 : auxDef_6528) (aux_sym_7738 : auxDef_5883)
    (aux_sym_7374 : auxDef_13244) (root : auxDef_8793) (lang : AuxNs996) (good : auxDef_4194)
    (aux_sym_7016 : computableDef_33) (le : auxDef_13859) : computableDef_40 := by
  refine ⟨good, aux_sym_7016, fun G' hG' => ?_⟩
  obtain ⟨h₀, hc⟩ := aux_decl_698 aux_sym_9577 aux_sym_10515 aux_lem_1948 aux_lem_2367
  have above : ∀ b, aux_sym_1727^[8] (finsetSumDef_54 aux_sym_9577 aux_sym_10515) b ≤ G' b := fun b => (le b).trans (hG' b)
  generalize finsetSumDef_54 aux_sym_9577 aux_sym_10515 = G at h₀ hc above
  have h_step_23539 : ∀ {k : ℕ} {P : (ℕ → ℕ) → Prop}, AuxNs519 k P → k ≤ 8 → P G' := fun hP hk =>
    aux_lem_18596 h₀ hk (hP G h₀ hc) G' above
  exact ⟨h_step_23539 aux_sym_5867 (by norm_num), h_step_23539 all (by norm_num), h_step_23539 quot le_rfl, h_step_23539 field le_rfl, h_step_23539 gate (by norm_num),
    h_step_23539 product le_rfl, h_step_23539 next le_rfl, h_step_23539 aux_sym_4530 le_rfl, h_step_23539 zero le_rfl, h_step_23539 aux_sym_4531 le_rfl, h_step_23539 aux_sym_7738 le_rfl,
    h_step_23539 aux_sym_7374 le_rfl, h_step_23539 root le_rfl, h_step_23539 lang le_rfl⟩

theorem aux_lem_7040 (mono : AuxNs932) : auxDef_13840 := by
  intro blocks G G' hL quot aux_sym_7738 aux_sym_7374 d
  have hN := aux_sym_5167.AuxNs105.AuxNs3439.AuxNs3104.aux_lem_25208 blocks G G^[99] ⟨hL.1, fun _ => le_rfl⟩ quot aux_sym_7738
    aux_sym_7374
  exact mono d _ _ _ _ (fun n => hL.2 (n + d)) (fun n => hL.2 (n + d))
    (aux_sym_5167.AuxNs105.AuxNs3439.AuxNs3104.aux_lem_22135 aux_sym_5167.AuxNs105.AuxNs3439.AuxNs3104.aux_lem_18737 _ d
      (hL.1.iterate (by norm_num)) hN)

theorem aux_lem_31311 (base : AuxNs2824) (aux_sym_7016 : computableDef_179) (adjoin : auxDef_13681)
    (pole : auxDef_13743) (aux_sym_8097 : auxDef_3784) (all : auxDef_9066) (quot : AuxNs3098)
    (field : AuxNs748) (aux_sym_3533 : auxDef_10124) (lang : auxDef_4892) (aux_sym_9085 : auxDef_7963)
    (root : auxDef_9076) (minpoly : auxDef_6109) (transfer : auxDef_12163) (kernel : auxDef_2932)
    (relative : auxDef_5129) (push : AuxNs1949) : computableDef_67 := by
  have hconst : auxDef_12757 = aux_sym_1727^[10] auxDef_4463 := rfl
  refine ⟨hconst ▸ base.1.aux_sym_9103 10, aux_sym_7016, ?_⟩
  rw [hconst]
  have hA : auxDef_7986 auxDef_4463 := base
  generalize auxDef_4463 = A at hA
  intro G hG
  have h_step_40634 : ∀ {k : ℕ} {P : (ℕ → ℕ) → Prop}, auxDef_13410 k P → k ≤ 10 → P G := fun hP hk =>
    aux_lem_18596 hA.1 hk (hP A hA) G hG
  have aux_sym_6150 : ∀ {P : (ℕ → ℕ) → Prop}, AuxNs5983 A P → P G := fun hP =>
    aux_lem_18596 (k := 0) hA.1 (Nat.zero_le 10) hP G hG
  exact ⟨aux_sym_6150 hA.2.1, aux_sym_6150 hA.2.2.1, h_step_40634 adjoin (by norm_num), aux_sym_6150 hA.2.2.2, h_step_40634 pole (by norm_num),
    h_step_40634 aux_sym_8097 (by norm_num), h_step_40634 all (by norm_num), h_step_40634 quot le_rfl, h_step_40634 field le_rfl, h_step_40634 aux_sym_3533 le_rfl,
    h_step_40634 (P := fun G => AuxNs5666.numberFieldFinrankLogDef_85 G G) lang le_rfl, h_step_40634 aux_sym_9085 (by norm_num), h_step_40634 root (by norm_num), h_step_40634 minpoly (by norm_num),
    h_step_40634 transfer (by norm_num), h_step_40634 kernel (by norm_num), h_step_40634 relative (by norm_num), h_step_40634 push (by norm_num)⟩

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
