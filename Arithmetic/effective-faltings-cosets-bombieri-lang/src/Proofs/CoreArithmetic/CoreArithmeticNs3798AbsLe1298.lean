module

public import Proofs.CoreArithmetic.CoreArithmeticNs3798CombinatoricsGraphLe
public import Proofs.CoreArithmetic.CoreArithmeticNs762CoreArithmeticEq

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762.CoreArithmeticNs3798
variable {H : CoreArithmeticNs2198} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

omit [Fintype K] in
theorem abs_le_lem_1298 (A B C : CoreArithmeticNs3798 H K) : (A ⊞ B ⊞ C).TensorRestricts (B ⊞ A ⊞ C) :=
  .core_arithmetic_prop_lem_984 (Sum.elim (.inr ∘ .inl) (Sum.map id .inr)) (Sum.elim (.inr ∘ .inl) (Sum.map id .inr))
    (by rintro (_ | _ | _) (_ | _ | _) <;> rfl) (by rintro (_ | _ | _) <;> exact le_rfl)

theorem Le.iterate {A B C : CoreArithmeticNs3798 H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c) (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (card_eq_lem_300 (Fin n) A ⊞ C) (card_eq_lem_300 (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (TensorRestricts.core_arithmetic_eq_lem_238 (A := card_eq_lem_300 (Fin 0) A) (B := card_eq_lem_300 (Fin 0) B) (.core_arithmetic_prop_lem_984 (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0)
      fun a => a.1.elim0) C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hn' := mul_nonneg hn hc
    have step : Le F h s G (c ^ n * c) (A ⊞ card_eq_lem_300 (Fin n) A ⊞ C) (B ⊞ card_eq_lem_300 (Fin n) B ⊞ C) :=
      (((ih.core_arithmetic_prop_lem_10 A hn hG).core_arithmetic_lt_lem_524 (abs_le_lem_1298 _ _ _) hn hG).trans (h₁.core_arithmetic_prop_lem_10 _ hc hG) hn).core_arithmetic_lt_lem_524
        (abs_le_lem_1298 _ _ _) hn' hG
    rw [pow_succ]
    refine ((core_arithmetic_eq_of_inj_lem_20 A _ (finSuccEquiv n).injective).core_arithmetic_eq_lem_238 C).core_arithmetic_le_lem_34 ?_ hG
    refine ((abs_lt_lem_26 A).core_arithmetic_eq_lem_238 C).core_arithmetic_le_lem_34 ((abs_lt_lem_294 _ _ _).core_arithmetic_le_lem_34 ?_ hG) hG
    refine Le.core_arithmetic_lt_lem_524 ?_ ((core_arithmetic_eq_of_inj_lem_20 B _ (finSuccEquiv n).symm.injective).core_arithmetic_eq_lem_238 C) hn' hG
    exact (step.core_arithmetic_lt_lem_524 (abs_lt_lem_504 _ _ _) hn' hG).core_arithmetic_lt_lem_524 ((abs_le_lem_1324 B).core_arithmetic_eq_lem_238 C) hn' hG

variable [Nonempty K] {Y : CoreArithmeticNs3798 H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem convex_measure_prop_lem_1456 (k₀ : K) (hY : (coreArithmeticDef_8 H K).TensorRestricts Y) (hg : Y.ex F h h h ≤ (Y.core_arithmetic_prop_lem_12 J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (combinatorics_graph_le_lem_538 R G ^ 2) (coreArithmeticDef_8 H K ⊞ (Y.core_arithmetic_prop_lem_12 J).matrixDef_316 K) ((Y.core_arithmetic_prop_lem_12 J ⊞ (IsConvexMeasureExistsPred2 H k₀ g).matrixDef_316 K) ⊞ (Y.core_arithmetic_prop_lem_12 J).matrixDef_316 K) := by
  have hc : 0 ≤ combinatorics_graph_le_lem_538 R G ^ 2 := sq_nonneg _
  have h0 : (Y.coreArithmeticDef_2640 h h).T ≠ 0 := fun e =>
    (Real.exp_pos _).not_ge (((log_exp_card_le_lem_30 F hh hh.le).trans (hY.combinatorics_graph_le_lem_722 F hh)).trans_eq (ite_eq_left e))
  have core_arithmetic_eq_lem_15176 : Y.ex F h h h ≤ (Y.core_arithmetic_prop_lem_12 J ⊞ IsConvexMeasureExistsPred2 H k₀ g).ex F h h h :=
    hg.trans (exp_eq_lem_34 F k₀ g hh ▸ core_arithmetic_le_lem_1582 F (Y.core_arithmetic_prop_lem_12 J) (IsConvexMeasureExistsPred2 H k₀ g) hh le_rfl)
  have h1 : Le F h s G (combinatorics_graph_le_lem_538 R G ^ 2) (Y.matrixDef_316 K) ((IsConvexMeasureExistsPred2 H k₀ g).matrixDef_316 K ⊞ (Y.core_arithmetic_prop_lem_12 J).matrixDef_316 K) :=
    ((core_arithmetic_prop_of_norm_lem F h0 core_arithmetic_eq_lem_15176 hG hh hR hd).core_arithmetic_lt_lem_524 (abs_lt_lem_62 _ _) hc hG).core_arithmetic_lt_lem_524 (abs_lt_lem_462 _ _) hc hG
  have h2 := (convexMeasureDef_12 Y J hG).trans (h1.core_arithmetic_eq_lem_238 (Y.core_arithmetic_prop_lem_12 J) hc hG) zero_le_one
  rw [one_mul] at h2
  exact (hY.core_arithmetic_eq_lem_238 _).core_arithmetic_le_lem_34 ((h2.core_arithmetic_lt_lem_524 (abs_lt_lem_462 _ _) hc hG).core_arithmetic_lt_lem_524 (abs_lt_lem_504 _ _ _) hc hG) hG

theorem log_exp_le_of_norm_lem_12 (hY : (coreArithmeticDef_8 H K).TensorRestricts Y) (hg : Y.ex F h h h ≤ (Y.core_arithmetic_prop_lem_12 J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G) (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤ (combinatorics_graph_le_lem_538 R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.core_arithmetic_prop_lem_12 J).ex F h s G + Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.core_arithmetic_prop_lem_12 J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have h_ne_zero_hyp_1506 : 0 < G := by nlinarith [Real.pi_pos]
  have hV := (H.core_arithmetic_le_of_norm_lem_8 hh.le hs hR hd).trans hG
  have key := (convex_measure_prop_lem_1456 (s := s) k₀ hY hg h_ne_zero_hyp_1506 hh hR hd).iterate (sq_nonneg _) h_ne_zero_hyp_1506 (n + 1) ((Y.core_arithmetic_prop_lem_12 J).matrixDef_316 K)
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
  have low : Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (card_eq_lem_300 (Fin (n + 1)) (coreArithmeticDef_8 H K)).ex F h s G := by
    rw [log_exp_card_eq_lem F _ h_ne_zero_hyp_1506 hh.le, hcard]
    exact mul_le_mul_of_nonneg_left (log_exp_card_le_lem_30 F h_ne_zero_hyp_1506 (hh.le.trans hs)) (Real.exp_pos _).le
  have hD := log_exp_card_le_lem_18 (K := K) F (Y.core_arithmetic_prop_lem_12 J) h_ne_zero_hyp_1506 hs
  have hp := log_exp_card_le_lem_18 (K := K) F (IsConvexMeasureExistsPred2 H k₀ g) h_ne_zero_hyp_1506 hs
  rw [exp_eq_lem_34 F k₀ g h_ne_zero_hyp_1506] at hp
  have hX := (core_arithmetic_le_lem_4176 F (Y.core_arithmetic_prop_lem_12 J) ((IsConvexMeasureExistsPred2 H k₀ g).matrixDef_316 K) h_ne_zero_hyp_1506 hV).trans (add_le_add le_rfl hp)
  have hC := mul_le_mul_of_nonneg_left hX (Real.exp_pos (h * Real.log (n + 1) / G)).le
  rw [← hcard, ← log_exp_card_eq_lem F _ h_ne_zero_hyp_1506 hh.le, hcard] at hC
  refine low.trans ((((core_arithmetic_eq_lem_11912 _ _).combinatorics_graph_le_lem_722 F h_ne_zero_hyp_1506).trans ((core_arithmetic_eq_lem_11912 _ _).combinatorics_graph_le_lem_722 F h_ne_zero_hyp_1506)).trans (key.trans ?_))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  refine (core_arithmetic_le_lem_4176 F _ _ h_ne_zero_hyp_1506 hV).trans ((add_le_add (core_arithmetic_le_lem_4176 F _ _ h_ne_zero_hyp_1506 hV) le_rfl).trans ?_)
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762.CoreArithmeticNs3798
