import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

namespace CoreArithmeticNs1114

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (hC : LinearRecurrenceNs64) (P : Place k F)
include hC

theorem artin_galois_eq_zero_lem_6 : P.val (0 : F) = 0 :=
  P.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (c := 0) (Or.inl (by simp))

theorem core_arithmetic_eq_zero_lem_272 (z : F) (j : ℤ) : P.mvpoly_poly_tot_deg_exists_lem z j 0 = 0 := by
  have hr : ∀ m, P.norm_exists_of_submodule_lem z 0 m = 0 := by
    intro m
    induction m with
    | zero => simp [Place.norm_exists_of_submodule_lem]
    | succ m ih => simp [Place.norm_exists_of_submodule_lem, ih, artin_galois_eq_zero_lem_6 hC P]
  unfold Place.mvpoly_poly_tot_deg_exists_lem
  split_ifs
  · rfl
  · rw [hr, artin_galois_eq_zero_lem_6 hC P]

theorem core_arithmetic_eq_zero_lem_64 {z g : F} {m : ℤ} (hz : P.nat_deg_exists_lem z = 1) (h : ∀ i < m, P.mvpoly_poly_tot_deg_exists_lem z i g = 0) : P.suppSumProdDef m g := by
  by_cases hg : g = 0
  · exact Or.inl hg
  refine Or.inr ?_
  by_contra hlt
  push Not at hlt
  exact (hC.val_fld_4136 k F P z g hz hg).2 (h _ hlt)

theorem coeff_eq_zero_lem_272 {z g : F} {m i : ℤ} (hz : P.nat_deg_exists_lem z = 1) (hg : P.suppSumProdDef m g) (hi : i < m) : P.mvpoly_poly_tot_deg_exists_lem z i g = 0 := by
  by_cases h0 : g = 0
  · rw [h0]; exact core_arithmetic_eq_zero_lem_272 hC P z i
  · exact (hC.val_fld_4136 k F P z g hz h0).1 i (lt_of_lt_of_le hi ((P.matrix_linear_iff_lem_570 h0).1 hg))

end CoreArithmeticNs1114

open CoreArithmeticNs1114 in
theorem core_arithmetic_ne_zero_lem_644 : IsMatrixLinearEqPred568 := by
  intro hC k F _ _ _ _ X P z hz
  have finrank_card_le_lem_54 : ∀ (d : Derivation ℤ k k) a, ConvexMeasureNs256 d a →
      (∀ e ≤ (1 : ℤ), P.suppSumProdDef e (a z) → ∀ n f, P.suppSumProdDef n f → P.suppSumProdDef (n + e - 1) (a f)) ∧
      (P.suppSumProdDef 0 (a z) → ∀ f, P.suppSumProdDef 0 f → P.suppSumProdDef 0 (a f)) ∧
      (a z ≠ 0 → P.nat_deg_exists_lem (a z) = 0 → ∀ f, P.nat_deg_exists_lem f ≠ 0 → a f ≠ 0 ∧ P.nat_deg_exists_lem (a f) = P.nat_deg_exists_lem f - 1) := by
    intro d a hl
    have h_le_hyp_2940 := hC.val_fld_568 k F P z a d hz hl
    have hi : ∀ e ≤ (1 : ℤ), P.suppSumProdDef e (a z) → ∀ n f, P.suppSumProdDef n f → P.suppSumProdDef (n + e - 1) (a f) := by
      intro e he hae n f hf
      apply core_arithmetic_eq_zero_lem_64 hC P hz
      intro i hi
      rw [h_le_hyp_2940.2 f i, coeff_eq_zero_lem_272 hC P hz hf (show i < n by omega), map_zero, zero_add]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Icc] at hj
      by_cases h_eventually_hyp_194 : a z = 0
      · rw [h_eventually_hyp_194, core_arithmetic_eq_zero_lem_272 hC P, zero_mul, zero_mul]
      · have hj' : e ≤ j := ((P.matrix_linear_iff_lem_570 h_eventually_hyp_194).1 hae).trans hj.1
        rw [coeff_eq_zero_lem_272 hC P hz hf (show i - j + 1 < n by omega), mul_zero]
    refine ⟨hi, ?_, ?_⟩
    · intro h0 f hf
      have := h_le_hyp_2940.1.2 ((hC.val_fld_892 k F P _).2 h0)
      exact (hC.val_fld_892 k F P _).1 (this f ((hC.val_fld_892 k F P f).2 hf))
    · intro h_eventually_hyp_194 h_step_hyp_30152 f hf
      have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => hf (by rw [h, P.artin_galois_eq_zero_lem_4])
      have : CharZero k := MatrixLinearNs232.val_fld_5046 (k := k) (F := F)
      have hc : P.mvpoly_poly_tot_deg_exists_lem z (P.nat_deg_exists_lem f - 1) (a f) ≠ 0 := by
        rw [h_le_hyp_2940.2 f (P.nat_deg_exists_lem f - 1), coeff_eq_zero_lem_272 hC P hz ((P.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46).2 le_rfl) (by omega), map_zero, zero_add,
          h_step_hyp_30152, show P.nat_deg_exists_lem f - 1 + 1 - P.nat_deg_exists_lem f = 0 by ring, Finset.Icc_self, Finset.sum_singleton,
          show P.nat_deg_exists_lem f - 1 - 0 + 1 = P.nat_deg_exists_lem f by ring]
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
        · have := (hC.val_fld_4136 k F P z (a z) hz h_eventually_hyp_194).2
          rwa [h_step_hyp_30152] at this
        · exact_mod_cast hf
        · exact (hC.val_fld_4136 k F P z f hz core_arithmetic_eq_zero_lem_46).2
      have coeff_ne_zero_of_val_lem : a f ≠ 0 := fun h => hc (by rw [h, core_arithmetic_eq_zero_lem_272 hC P])
      refine ⟨coeff_ne_zero_of_val_lem, le_antisymm ?_ ?_⟩
      · by_contra hlt
        push Not at hlt
        exact hc (coeff_eq_zero_lem_272 hC P hz ((P.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem).2 le_rfl) hlt)
      · have h1 := hi 0 (by norm_num) (Or.inr (by rw [h_step_hyp_30152])) (P.nat_deg_exists_lem f) f ((P.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46).2 le_rfl)
        have := (P.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem).1 h1
        omega
  refine ⟨finrank_card_le_lem_54, fun f hf => ?_⟩
  set δ : Derivation k F F := (X.D z)⁻¹ • X.D with h_step_hyp_59250
  have hDz := X.matrix_linear_ne_zero_lem_434 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 P hz
  have h_ne_zero_hyp_66 : δ z = 1 := by
    rw [h_step_hyp_59250, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hDz]
  obtain ⟨h1, h2, h3⟩ := finrank_card_le_lem_54 0 _ (matrix_linear_eq_lem_294 δ)
  have hR : ∀ g, (δ.restrictScalars ℤ) g = δ g := fun _ => rfl
  simp only [hR] at h1 h2 h3
  have h_step_hyp_21172 : P.suppSumProdDef 0 (δ z) := by rw [h_ne_zero_hyp_66]; exact Or.inr (by rw [P.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308])
  have hreg : ∀ (j : ℕ) g, P.suppSumProdDef 0 g → P.suppSumProdDef 0 (δ^[j] g) := by
    intro j
    induction j with
    | zero => intro g hg; simpa using hg
    | succ j ih =>
      intro g hg
      rw [Function.iterate_succ_apply']
      exact h2 h_step_hyp_21172 _ (ih g hg)
  have h_step_hyp_8128 : ∀ (m : ℤ) g, P.suppSumProdDef m g → P.suppSumProdDef (m - 1) (δ g) := fun m g hg => by
    simpa using h1 0 (by norm_num) h_step_hyp_21172 m g hg
  have h_step_hyp_56470 : ∀ g, P.nat_deg_exists_lem g ≠ 0 → δ g ≠ 0 ∧ P.nat_deg_exists_lem (δ g) = P.nat_deg_exists_lem g - 1 :=
    h3 (by rw [h_ne_zero_hyp_66]; exact one_ne_zero) (by rw [h_ne_zero_hyp_66, P.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308])
  refine ⟨fun j => hreg j f hf, fun n => ⟨fun hn j hj => ?_, ?_⟩⟩
  · have core_arithmetic_le_of_exp_norm_lem : ∀ j : ℕ, P.suppSumProdDef ((n : ℤ) - j) (δ^[j] f) := by
      intro j
      induction j with
      | zero => simpa using hn
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have := h_step_hyp_8128 _ _ ih
        push_cast
        rwa [sub_sub] at this
    apply P.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
    rw [map_zero, sub_zero]
    exact P.sum_mem_lem_1812 (by omega) (core_arithmetic_le_of_exp_norm_lem j)
  · induction n generalizing f with
    | zero => intro _; simpa using hf
    | succ n ih =>
      intro h
      have hn : P.suppSumProdDef n f := ih f hf (fun j hj => h j (by omega))
      by_cases core_arithmetic_eq_zero_lem_46 : f = 0
      · exact Or.inl core_arithmetic_eq_zero_lem_46
      rw [P.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46] at hn ⊢
      by_contra hlt
      push Not at hlt
      have heq : P.nat_deg_exists_lem f = n := by push_cast at hlt; omega
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have core_arithmetic_eq_lem_15176 : P.val f = 0 := by simpa using h 0 (by omega)
        have := P.matrix_linear_prop_lem_254 hC.val_fld_4816      hf
        rw [core_arithmetic_eq_lem_15176, map_zero, sub_zero, P.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46] at this
        omega
      · obtain ⟨coeff_ne_zero_of_val_lem, h_step_hyp_30152⟩ := h_step_hyp_56470 f (by omega)
        have h_le_hyp_3512 := ih (δ f) (h2 h_step_hyp_21172 f hf) (fun j hj => by
          rw [← Function.iterate_succ_apply]; exact h (j + 1) (by omega))
        have := (P.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem).1 h_le_hyp_3512
        omega

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
