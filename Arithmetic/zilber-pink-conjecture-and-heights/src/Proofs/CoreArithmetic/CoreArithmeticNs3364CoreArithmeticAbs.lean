import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

private theorem core_arithmetic_prop_of_abs_lem_4 {α : Type} (f : α → ℕ) : ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.map_cons, List.sum_cons]
      exact (core_arithmetic_prop_of_abs_lem_4 f h).trans (Nat.le_add_left _ _)

private theorem abs_mem_lem_106 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (h_step_hyp_34918 : IsPrimeLePred84) (hAnd : IsPrimeEqPred62)
    (zmodZmodDef_176 : IsPrimeMemPred12) {α : Type} (sz : α → ℕ) (c : ℝ) (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.ConvexMeasureNs2124 (sz x * c) (r x)) → S.ConvexMeasureNs2124 ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P
  | [], _ => h_step_hyp_34918 S 0 _ (fun _ => True) _ (zmodZmodDef_176 S _ fun _ _ => trivial) (by simp)
      (fun _ _ _ x hx => absurd hx (by simp))
  | x :: l, h => by
    refine h_step_hyp_34918 S _ _ _ _ (hAnd S _ _ _ _ (h x (List.mem_cons.2 (Or.inl rfl)))
      (abs_mem_lem_106 S h_step_hyp_34918 hAnd zmodZmodDef_176 sz c r l fun y hy => h y (List.mem_cons.2 (Or.inr hy))))
      (le_of_eq (by simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring)) ?_
    intro P _ hP y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hP.1, hP.2 y hy]

theorem core_arithmetic_eq_lem_9586 : ArtinGaloisNs2312 := by
  intro core_arithmetic_prop_lem_3032 h_step_hyp_58596 lin_indep_exists_lem val_fld_5810 val_fld_5406 A d n ι _ _ K dep τ a hK hS V 𝒲 M h_step_hyp_2238 hsum hM h_step_hyp_26600
  obtain ⟨-, -, -, -, -, -, -, h_step_hyp_34918, hAnd, -, h_step_hyp_10822, zmodZmodDef_176, -, h_step_hyp_6154, -⟩ := core_arithmetic_prop_lem_3032.coprimeDef_2
  have hμ : 0 ≤ K.μ := hK.core_arithmetic_le_lem_5734
  have h_step_hyp_38392 : ∀ x ∈ 𝒲, K.S.ConvexMeasureNs2124 (absDef_456 x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, IsZmodZmodExistsPred4 ((P : ℕ) ^ n) a.F E (90 * K.π) →
        ConvexMeasureNs2062.convexMeasureDef_34 (A.red P (x.eval V.val)) (x.eval fun i => a.abs_sum_eq_lem_10 i.y i.s i.t (i.β * K.sig) P E) ≤
          absDef_456 x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : absDef_456 x ≤ K.Q := (core_arithmetic_prop_of_abs_lem_4 absDef_456 hx).trans hsum
    have h_eq_hyp_32 : 100 * K.Q ^ 1 ≤ K.Q ^ 9 := hK.core_arithmetic_le_lem_4868 (by norm_num)
    have log_height_finrank_log_le_lem_8 : absDef_456 x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h_eq_hyp_32; omega
    have h_eq_hyp_5894 := (val_fld_5810 a hK hS).1 V.val (fun i => a.abs_sum_eq_lem_10 i.y i.s i.t (i.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3 x
      (ArtinGaloisJoinNs.CoreArithmeticNs186.mono (fun i hi => ((val_fld_5406 a hK hS V).2 i hi).2) (h_step_hyp_2238 x hx)) log_height_finrank_log_le_lem_8
    exact h_step_hyp_34918 K.S _ _ _ _ h_eq_hyp_5894.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have core_arithmetic_eq_lem_7230 := abs_mem_lem_106 K.S h_step_hyp_34918 hAnd zmodZmodDef_176 absDef_456 (4 * K.μ) _ 𝒲 h_step_hyp_38392
  have hdvd := h_step_hyp_6154 K.S M (K.Q * K.J) hM h_step_hyp_26600
  have coeff_ne_zero_of_val_lem : K.S.ConvexMeasureNs2124 1 fun P => P ≠ a.q :=
    ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have sumDef_588 := (lin_indep_exists_lem K hK a.F a.F a.IsMatrixLinearExistsPred640 1 a.val_fld_160 (fun α => (a.size α).2) (h_step_hyp_58596 K dep τ hK hS).card.2.2).1
  obtain ⟨P, h_step_hyp_48220, ⟨⟨h_step_hyp_19640, h_eq_hyp_5400⟩, h_eq_hyp_1520⟩, E, hE⟩ :=
    h_step_hyp_10822 K.S _ _ (hAnd K.S _ _ _ _ (hAnd K.S _ _ _ _ (hAnd K.S _ _ _ _ core_arithmetic_eq_lem_7230 hdvd) coeff_ne_zero_of_val_lem) sumDef_588) (hK.card_le_lem_334 (by
      have h1 : ((𝒲.map absDef_456).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by linarith)
      have h2 : (K.Q : ℝ) * K.J ≤ K.μ := by
        have := mul_le_mul_of_nonneg_right (hK.core_arithmetic_le_lem_48 (i := 1) (j := 20) (by norm_num)) hK.core_arithmetic_le_lem_4924.le
        rw [pow_one] at this
        exact this.trans hK.core_arithmetic_le_lem_3890
      have h3 : 1 ≤ K.μ := hK.card_le_lem_364
      have h4 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.witt_subspace_le_of_submodule_lem_4 (by norm_num)
      rw [pow_one] at h4
      have h5 : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
        mul_le_mul_of_nonneg_right (by linarith [hK.core_arithmetic_le_lem_2252]) hμ
      linarith))
  refine ⟨P, h_step_hyp_48220, h_eq_hyp_1520, h_eq_hyp_5400.1, E, hE.1, fun x hx => ?_⟩
  have hd := (h_step_hyp_19640 x hx).2 E ⟨hE.1, hE.2.trans (by linarith [hK.normDef_24.1])⟩
  have core_arithmetic_eq_lem_15176 : ConvexMeasureNs2062.val (A.red P (x.eval V.val)) = ConvexMeasureNs2062.val (x.eval V.val) := A.convex_measure_eq_lem_6836 P _
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.core_arithmetic_le_lem_4584 4) (hK.core_arithmetic_le_lem_48 (by norm_num))
  rw [← core_arithmetic_eq_lem_15176]
  refine (ConvexMeasureNs2062.abs_le_lem_772 _ _).trans (hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  linarith

end Arithmetic2.E.CoreArithmeticNs3364
