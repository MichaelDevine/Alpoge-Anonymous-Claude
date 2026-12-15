module

public import Proofs.CoreArithmetic.CoreArithmeticNs3798CombinatoricsGraphLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs762CoreArithmeticEqPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762.CoreArithmeticNs3798
variable {H : CoreArithmeticNs2198} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

private def artin_galois_eq_lem_88 {α β γ : Type} : α ⊕ β ⊕ γ → β ⊕ α ⊕ γ
  | .inl a => .inr (.inl a) | .inr (.inl b) => .inl b | .inr (.inr c) => .inr (.inr c)

omit [Fintype K] in
theorem abs_le_lem_1298 (A B C : CoreArithmeticNs3798 H K) : (A ⊞ B ⊞ C).TensorRestricts (B ⊞ A ⊞ C) := by
  refine TensorRestricts.core_arithmetic_prop_lem_984 artin_galois_eq_lem_88 artin_galois_eq_lem_88 ?_ ?_ <;> rintro (_ | _ | _) <;> (try rintro (_ | _ | _)) <;>
    first | rfl | exact le_rfl

theorem Le.iterate {A B C : CoreArithmeticNs3798 H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c)
    (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (card_eq_lem_300 (Fin n) A ⊞ C) (card_eq_lem_300 (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ((TensorRestricts.core_arithmetic_prop_lem_984 (A := card_eq_lem_300 (Fin 0) A) (B := card_eq_lem_300 (Fin 0) B) (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0) fun a => a.1.elim0).core_arithmetic_eq_lem_238 C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hm : 0 ≤ c ^ n * c := mul_nonneg hn hc
    have e := finSuccEquiv n
    have L := ((ih.core_arithmetic_prop_lem_10 A hn hG).core_arithmetic_lt_lem_524 (abs_le_lem_1298 _ _ _) hn hG).trans
      (h₁.core_arithmetic_prop_lem_10 (card_eq_lem_300 (Fin n) B) hc hG) hn
    rw [pow_succ]
    refine ((core_arithmetic_eq_of_inj_lem_20 A e e.injective).core_arithmetic_eq_lem_238 C).core_arithmetic_le_lem_34
      (((abs_lt_lem_26 A).core_arithmetic_eq_lem_238 C).core_arithmetic_le_lem_34 ((abs_lt_lem_294 _ _ _).core_arithmetic_le_lem_34 ?_ hG) hG) hG
    exact (((L.core_arithmetic_lt_lem_524 (abs_le_lem_1298 _ _ _) hm hG).core_arithmetic_lt_lem_524 (abs_lt_lem_504 _ _ _) hm hG).core_arithmetic_lt_lem_524
      ((abs_le_lem_1324 (J := Fin n) B).core_arithmetic_eq_lem_238 C) hm hG).core_arithmetic_lt_lem_524
      ((core_arithmetic_eq_of_inj_lem_20 B e.symm e.symm.injective).core_arithmetic_eq_lem_238 C) hm hG

variable [Nonempty K] {Y : CoreArithmeticNs3798 H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem convex_measure_prop_lem_1456 (k₀ : K) (hY : (coreArithmeticDef_8 H K).TensorRestricts Y)
    (hg : Y.ex F h h h ≤ (Y.core_arithmetic_prop_lem_12 J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (combinatorics_graph_le_lem_538 R G ^ 2) (coreArithmeticDef_8 H K ⊞ (Y.core_arithmetic_prop_lem_12 J).matrixDef_316 K)
      ((Y.core_arithmetic_prop_lem_12 J ⊞ (IsConvexMeasureExistsPred2 H k₀ g).matrixDef_316 K) ⊞ (Y.core_arithmetic_prop_lem_12 J).matrixDef_316 K) := by
  have hP : (Y.coreArithmeticDef_2640 h h).T ≠ 0 := fun h0 => by
    obtain ⟨P, Q, hT, -⟩ := hY
    have h1 : ∀ a b, Y.T a b k₀ H.blank = 0 := fun a b =>
      congrFun h0 (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a b k₀ H.blank)
    simpa [coreArithmeticDef_8, h1] using hT k₀ () k₀ H.blank
  have core_arithmetic_eq_lem_15176 : Y.ex F h h h ≤ (Y.core_arithmetic_prop_lem_12 J ⊞ IsConvexMeasureExistsPred2 H k₀ g).ex F h h h := by
    have := core_arithmetic_le_lem_1582 F (s := h) (Y.core_arithmetic_prop_lem_12 J) (IsConvexMeasureExistsPred2 H k₀ g) hh le_rfl
    rw [exp_eq_lem_34 F k₀ g hh] at this
    linarith
  have hp : (0 : ℝ) ≤ 1 * combinatorics_graph_le_lem_538 R G ^ 2 := by positivity
  rw [← one_mul (combinatorics_graph_le_lem_538 R G ^ 2)]
  exact (hY.core_arithmetic_eq_lem_238 _).core_arithmetic_le_lem_34 ((((((convexMeasureDef_12 Y J hG).trans
    ((core_arithmetic_prop_of_norm_lem F hP core_arithmetic_eq_lem_15176 hG hh hR hd).core_arithmetic_eq_lem_238 (Y.core_arithmetic_prop_lem_12 J) (sq_nonneg _)
    hG) zero_le_one).core_arithmetic_lt_lem_524 ((abs_lt_lem_62 _ _).core_arithmetic_eq_lem_238 _) hp hG).core_arithmetic_lt_lem_524 (abs_lt_lem_462 _ _) hp
    hG).core_arithmetic_lt_lem_524 (abs_le_lem_1298 _ _ _) hp hG).core_arithmetic_lt_lem_524 (abs_lt_lem_462 _ _) hp hG) hG

theorem log_exp_le_of_norm_lem_12 (hY : (coreArithmeticDef_8 H K).TensorRestricts Y)
    (hg : Y.ex F h h h ≤ (Y.core_arithmetic_prop_lem_12 J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (combinatorics_graph_le_lem_538 R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.core_arithmetic_prop_lem_12 J).ex F h s G +
          Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.core_arithmetic_prop_lem_12 J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have h_ne_zero_hyp_1506 : 0 < G := by linarith [mul_nonneg Real.pi_pos.le hR]
  have hV := (H.core_arithmetic_le_of_norm_lem_8 hh.le hs hR hd).trans hG
  set D := (Y.core_arithmetic_prop_lem_12 J).matrixDef_316 K
  have L := (convex_measure_prop_lem_1456 (s := s) k₀ hY hg h_ne_zero_hyp_1506 hh hR hd).iterate (sq_nonneg _) h_ne_zero_hyp_1506 (n + 1) D
  have c0 := log_exp_card_eq_lem F (coreArithmeticDef_8 H K) (J := Fin (n + 1)) (s := s) h_ne_zero_hyp_1506 hh.le
  set cp := card_eq_lem_300 (Fin (n + 1)) (Y.core_arithmetic_prop_lem_12 J ⊞ (IsConvexMeasureExistsPred2 H k₀ g).matrixDef_316 K)
  have c1 := log_exp_card_eq_lem F (Y.core_arithmetic_prop_lem_12 J ⊞ (IsConvexMeasureExistsPred2 H k₀ g).matrixDef_316 K) (J := Fin (n + 1)) (s := s) h_ne_zero_hyp_1506 hh.le
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at c0 c1
  have core_arithmetic_eq_lem_18972 := log_exp_card_le_lem_18 F (K := K) (IsConvexMeasureExistsPred2 H k₀ g) h_ne_zero_hyp_1506 hs
  rw [exp_eq_lem_34 F k₀ g h_ne_zero_hyp_1506] at core_arithmetic_eq_lem_18972
  have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left
    ((core_arithmetic_le_lem_4176 F (Y.core_arithmetic_prop_lem_12 J) _ h_ne_zero_hyp_1506 hV).trans (add_le_add le_rfl core_arithmetic_eq_lem_18972))
    (Real.exp_pos (h * Real.log (n + 1) / G)).le
  calc _ ≤ (card_eq_lem_300 (Fin (n + 1)) (coreArithmeticDef_8 H K)).ex F h s G := by
          rw [c0]
          exact mul_le_mul_of_nonneg_left (log_exp_card_le_lem_30 F h_ne_zero_hyp_1506 (hh.le.trans hs)) (by positivity)
    _ ≤ ((card_eq_lem_300 (Fin (n + 1)) (coreArithmeticDef_8 H K) ⊞ D) ⊞ D).ex F h s G :=
          ((core_arithmetic_eq_lem_11912 _ D).combinatorics_graph_le_lem_722 F h_ne_zero_hyp_1506).trans ((core_arithmetic_eq_lem_11912 _ D).combinatorics_graph_le_lem_722 F h_ne_zero_hyp_1506)
    _ ≤ _ := L
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
          linarith [core_arithmetic_le_lem_4176 F (cp ⊞ D) D h_ne_zero_hyp_1506 hV, core_arithmetic_le_lem_4176 F cp D h_ne_zero_hyp_1506 hV,
            log_exp_card_le_lem_18 F (K := K) (Y.core_arithmetic_prop_lem_12 J) h_ne_zero_hyp_1506 hs]) (pow_nonneg (sq_nonneg _) _)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762.CoreArithmeticNs3798
