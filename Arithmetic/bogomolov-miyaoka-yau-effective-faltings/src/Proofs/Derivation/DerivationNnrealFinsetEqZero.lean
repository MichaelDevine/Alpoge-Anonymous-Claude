import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

namespace AuxNs2012

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (hC : AuxNs2638) (P : aux_sym_9762 k F)
include hC

theorem aux_sym_290 : P.val (0 : F) = 0 :=
  P.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (c := 0) (Or.inl (by simp))

theorem aux_eq_zero_lem_556 (z : F) (j : ℤ) : P.aux_decl_4 z j 0 = 0 := by
  have hr : ∀ m, P.aux_decl_320 z 0 m = 0 := by
    intro m
    induction m with
    | zero => simp [aux_sym_9762.aux_decl_320]
    | succ m ih => simp [aux_sym_9762.aux_decl_320, ih, aux_sym_290 hC P]
  unfold aux_sym_9762.aux_decl_4
  split_ifs
  · rfl
  · rw [hr, aux_sym_290 hC P]

theorem aux_lem_1954 {z g : F} {m : ℤ} (hz : P.aux_sym_61 z = 1) (h : ∀ i < m, P.aux_decl_4 z i g = 0) : P.aux_decl_218 m g := by
  by_cases hg : g = 0
  · exact Or.inl hg
  refine Or.inr ?_
  by_contra hlt
  push Not at hlt
  exact (hC.fld_1823 k F P z g hz hg).2 (h _ hlt)

theorem aux_sym_8007 {z g : F} {m i : ℤ} (hz : P.aux_sym_61 z = 1) (hg : P.aux_decl_218 m g) (hi : i < m) : P.aux_decl_4 z i g = 0 := by
  by_cases h0 : g = 0
  · rw [h0]; exact aux_eq_zero_lem_556 hC P z i
  · exact (hC.fld_1823 k F P z g hz h0).1 i (lt_of_lt_of_le hi ((P.aux_iff_lem_967 h0).1 hg))

end AuxNs2012

open AuxNs2012 in
theorem aux_lem_27421 : auxDef_4573 := by
  intro hC k F _ _ _ _ X P z hz
  have aux_sym_9800 : ∀ (d : Derivation ℤ k k) a, AuxNs1031 d a →
      (∀ e ≤ (1 : ℤ), P.aux_decl_218 e (a z) → ∀ n f, P.aux_decl_218 n f → P.aux_decl_218 (n + e - 1) (a f)) ∧
      (P.aux_decl_218 0 (a z) → ∀ f, P.aux_decl_218 0 f → P.aux_decl_218 0 (a f)) ∧
      (a z ≠ 0 → P.aux_sym_61 (a z) = 0 → ∀ f, P.aux_sym_61 f ≠ 0 → a f ≠ 0 ∧ P.aux_sym_61 (a f) = P.aux_sym_61 f - 1) := by
    intro d a hl
    have h_step_10826 := hC.fld_264 k F P z a d hz hl
    have hi : ∀ e ≤ (1 : ℤ), P.aux_decl_218 e (a z) → ∀ n f, P.aux_decl_218 n f → P.aux_decl_218 (n + e - 1) (a f) := by
      intro e he hae n f hf
      apply aux_lem_1954 hC P hz
      intro i hi
      rw [h_step_10826.2 f i, aux_sym_8007 hC P hz hf (show i < n by omega), map_zero, zero_add]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Icc] at hj
      by_cases h_step_48051 : a z = 0
      · rw [h_step_48051, aux_eq_zero_lem_556 hC P, zero_mul, zero_mul]
      · have hj' : e ≤ j := ((P.aux_iff_lem_967 h_step_48051).1 hae).trans hj.1
        rw [aux_sym_8007 hC P hz hf (show i - j + 1 < n by omega), mul_zero]
    refine ⟨hi, ?_, ?_⟩
    · intro h0 f hf
      have := h_step_10826.1.2 ((hC.aux_sym_1768 k F P _).2 h0)
      exact (hC.aux_sym_1768 k F P _).1 (this f ((hC.aux_sym_1768 k F P f).2 hf))
    · intro h_step_48051 h_step_26621 f hf
      have aux_sym_706 : f ≠ 0 := fun h => hf (by rw [h, P.aux_sym_210])
      have : CharZero k := AuxNs699.fld_2218 (k := k) (F := F)
      have hc : P.aux_decl_4 z (P.aux_sym_61 f - 1) (a f) ≠ 0 := by
        rw [h_step_10826.2 f (P.aux_sym_61 f - 1), aux_sym_8007 hC P hz ((P.aux_iff_lem_967 aux_sym_706).2 le_rfl) (by omega), map_zero, zero_add,
          h_step_26621, show P.aux_sym_61 f - 1 + 1 - P.aux_sym_61 f = 0 by ring, Finset.Icc_self, Finset.sum_singleton,
          show P.aux_sym_61 f - 1 - 0 + 1 = P.aux_sym_61 f by ring]
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
        · have := (hC.fld_1823 k F P z (a z) hz h_step_48051).2
          rwa [h_step_26621] at this
        · exact_mod_cast hf
        · exact (hC.fld_1823 k F P z f hz aux_sym_706).2
      have aux_sym_8036 : a f ≠ 0 := fun h => hc (by rw [h, aux_eq_zero_lem_556 hC P])
      refine ⟨aux_sym_8036, le_antisymm ?_ ?_⟩
      · by_contra hlt
        push Not at hlt
        exact hc (aux_sym_8007 hC P hz ((P.aux_iff_lem_967 aux_sym_8036).2 le_rfl) hlt)
      · have h1 := hi 0 (by norm_num) (Or.inr (by rw [h_step_26621])) (P.aux_sym_61 f) f ((P.aux_iff_lem_967 aux_sym_706).2 le_rfl)
        have := (P.aux_iff_lem_967 aux_sym_8036).1 h1
        omega
  refine ⟨aux_sym_9800, fun f hf => ?_⟩
  set δ : Derivation k F F := (X.D z)⁻¹ • X.D with h_step_52427
  have hDz := X.aux_ne_zero_lem_598 hC.fld_124 hC.aux_sym_4124 hC.fld_949 P hz
  have h_step_1962 : δ z = 1 := by
    rw [h_step_52427, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hDz]
  obtain ⟨h1, h2, h3⟩ := aux_sym_9800 0 _ (derivation_lem_2 δ)
  have hR : ∀ g, (δ.restrictScalars ℤ) g = δ g := fun _ => rfl
  simp only [hR] at h1 h2 h3
  have h_step_18726 : P.aux_decl_218 0 (δ z) := by rw [h_step_1962]; exact Or.inr (by rw [P.aux_lem_603 hC.aux_sym_7194])
  have hreg : ∀ (j : ℕ) g, P.aux_decl_218 0 g → P.aux_decl_218 0 (δ^[j] g) := by
    intro j
    induction j with
    | zero => intro g hg; simpa using hg
    | succ j ih =>
      intro g hg
      rw [Function.iterate_succ_apply']
      exact h2 h_step_18726 _ (ih g hg)
  have h_step_7145 : ∀ (m : ℤ) g, P.aux_decl_218 m g → P.aux_decl_218 (m - 1) (δ g) := fun m g hg => by
    simpa using h1 0 (by norm_num) h_step_18726 m g hg
  have h_step_49974 : ∀ g, P.aux_sym_61 g ≠ 0 → δ g ≠ 0 ∧ P.aux_sym_61 (δ g) = P.aux_sym_61 g - 1 :=
    h3 (by rw [h_step_1962]; exact one_ne_zero) (by rw [h_step_1962, P.aux_lem_603 hC.aux_sym_7194])
  refine ⟨fun j => hreg j f hf, fun n => ⟨fun hn j hj => ?_, ?_⟩⟩
  · have aux_sym_6565 : ∀ j : ℕ, P.aux_decl_218 ((n : ℤ) - j) (δ^[j] f) := by
      intro j
      induction j with
      | zero => simpa using hn
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have := h_step_7145 _ _ ih
        push_cast
        rwa [sub_sub] at this
    apply P.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
    rw [map_zero, sub_zero]
    exact P.aux_lem_27824 (by omega) (aux_sym_6565 j)
  · induction n generalizing f with
    | zero => intro _; simpa using hf
    | succ n ih =>
      intro h
      have hn : P.aux_decl_218 n f := ih f hf (fun j hj => h j (by omega))
      by_cases aux_sym_706 : f = 0
      · exact Or.inl aux_sym_706
      rw [P.aux_iff_lem_967 aux_sym_706] at hn ⊢
      by_contra hlt
      push Not at hlt
      have heq : P.aux_sym_61 f = n := by push_cast at hlt; omega
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have aux_sym_6589 : P.val f = 0 := by simpa using h 0 (by omega)
        have := P.aux_sym_1310 hC.aux_sym_7926      hf
        rw [aux_sym_6589, map_zero, sub_zero, P.aux_iff_lem_967 aux_sym_706] at this
        omega
      · obtain ⟨aux_sym_8036, h_step_26621⟩ := h_step_49974 f (by omega)
        have h_step_12766 := ih (δ f) (h2 h_step_18726 f hf) (fun j hj => by
          rw [← Function.iterate_succ_apply]; exact h (j + 1) (by omega))
        have := (P.aux_iff_lem_967 aux_sym_8036).1 h_step_12766
        omega

end aux_sym_5167.AuxNs6291.AuxNs417
