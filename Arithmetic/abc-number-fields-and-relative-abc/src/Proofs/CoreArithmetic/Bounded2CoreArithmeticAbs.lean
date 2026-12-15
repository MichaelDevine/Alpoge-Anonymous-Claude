import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (IsZmodZmodExistsPred4)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

private theorem core_arithmetic_prop_of_abs_lem_4 {α : Type} (f : α → ℕ) :
    ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.map_cons, List.sum_cons]
      exact (core_arithmetic_prop_of_abs_lem_4 f h).trans (Nat.le_add_left _ _)

private theorem abs_mem_lem_106 {A : ConvexMeasureReductionNs} {n : ℕ} {S : CoreArithmeticNs106 A n} (hS : CardStruct28 S) {α : Type}
    (sz : α → ℕ) (c : ℝ) (r : α → A.CoreArithmeticInjNs2 → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.ConvexMeasureNs2124 (sz x * c) (r x)) →
      S.ConvexMeasureNs2124 ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P
  | [], _ => hS.mono (hS.of_forall (q := fun _ => True) fun _ _ => trivial) (by simp)
      fun _ _ _ x hx => absurd hx (by simp)
  | x :: l, h => by
    refine hS.mono (hS.and (h x (List.mem_cons.2 (Or.inl rfl)))
      (abs_mem_lem_106 hS sz c r l fun y hy => h y (List.mem_cons.2 (Or.inr hy))))
      (le_of_eq (by simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring)) ?_
    intro P _ hP y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hP.1, hP.2 y hy]

theorem core_arithmetic_eq_lem_9586 : ArtinGaloisNs2312 := by
  intro core_arithmetic_prop_lem_3032 house h_step_hyp_58596 core_arithmetic_prop_lem_420 val_fld_5810 val_fld_5406 A n ι _ _ K dep τ a hK hS V 𝒲 M h_step_hyp_2238 hsum hM h_log_hyp_104
    M' hM' h_step_hyp_41052
  have hL := core_arithmetic_prop_lem_3032 K.S
  have hμ : 0 ≤ K.μ := hK.core_arithmetic_le_lem_5734
  have h_step_hyp_38392 : ∀ x ∈ 𝒲, K.S.ConvexMeasureNs2124 (absDef_456 x * (4 * K.μ)) fun P =>
      ∀ E, IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) a.F E (90 * K.π) →
        ConvexMeasureNs2062.convexMeasureDef_34 (A.zmodZmodDef P (x.eval V.val)) (x.eval fun i => abs_sum_eq_lem_10 K i.y i.s i.t (i.β * K.sig) P E) ≤
          absDef_456 x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : absDef_456 x ≤ K.Q := (core_arithmetic_prop_of_abs_lem_4 absDef_456 hx).trans hsum
    have h_eq_hyp_32 : 100 * K.Q ^ 1 ≤ K.Q ^ 9 := hK.core_arithmetic_le_lem_4868 (by norm_num)
    have log_height_finrank_log_le_lem_8 : absDef_456 x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h_eq_hyp_32; omega
    have h_eq_hyp_5894 := (val_fld_5810 a hK hS).1 V.val (fun i => abs_sum_eq_lem_10 K i.y i.s i.t (i.β * K.sig))
      (5 / (K.Q : ℝ) ^ 4) 3 x
      (ArtinGaloisJoinNs.CoreArithmeticNs186.mono (fun i hi => ((val_fld_5406 a hK hS V).2 i hi).2) (h_step_hyp_2238 x hx)) log_height_finrank_log_le_lem_8
    exact hL.mono h_eq_hyp_5894.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have core_arithmetic_eq_lem_7230 := abs_mem_lem_106 hL absDef_456 (4 * K.μ) _ 𝒲 h_step_hyp_38392
  have hunit := hL.unit M (K.Q * K.J) hM h_log_hyp_104
  have h_eq_hyp_4464 := hL.unit M' K.J hM' ((house M' M').2.1.trans h_step_hyp_41052)
  obtain ⟨P, h_step_hyp_48220, ⟨⟨h_step_hyp_19640, h_eq_hyp_5400⟩, h_step_hyp_7276⟩, h_eq_hyp_1520⟩ :=
    hL.card_exists_fld (hL.and (hL.and (hL.and core_arithmetic_eq_lem_7230 hunit) h_eq_hyp_4464) (hL.ne a.q)) (hK.card_le_lem_334 (by
      have h1 : ((𝒲.map absDef_456).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by linarith)
      have matrix_eq_zero_lem_168 : (K.Q : ℝ) * K.J ≤ K.μ := by
        have := mul_le_mul_of_nonneg_right (hK.core_arithmetic_le_lem_48 (i := 1) (j := 20) (by norm_num))
          hK.core_arithmetic_le_lem_4924.le
        rw [pow_one] at this
        exact this.trans hK.core_arithmetic_le_lem_3890
      have hJ' : K.J ≤ (K.Q : ℝ) * K.J := le_mul_of_one_le_left hK.core_arithmetic_le_lem_4924.le hK.core_arithmetic_le_lem_3718
      have h3 : 1 ≤ K.μ := hK.card_le_lem_364
      have h4 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.witt_subspace_le_of_submodule_lem_4 (by norm_num)
      rw [pow_one] at h4
      have h5 : (4 * (K.Q : ℝ) + 5) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
        mul_le_mul_of_nonneg_right (by linarith [hK.core_arithmetic_le_lem_2252]) hμ
      linarith))
  have hcard := (h_step_hyp_58596 K dep τ hK hS).card.2.2
  obtain ⟨E, hE⟩ :=
    ((core_arithmetic_prop_lem_420 K hK).2 a.F a.IsMatrixLinearExistsPred640 a.val_fld_160 hcard).1 (fun α => (a.size α).2) 90 (by norm_num) P h_step_hyp_48220
  have h_exp_le_hyp_114 : IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  refine ⟨P, h_step_hyp_48220, h_eq_hyp_1520, h_eq_hyp_5400, h_step_hyp_7276, E, h_exp_le_hyp_114.1, fun x hx => ?_⟩
  have hd := h_step_hyp_19640 x hx E h_exp_le_hyp_114
  have core_arithmetic_eq_lem_15176 : ConvexMeasureNs2062.val (A.zmodZmodDef P (x.eval V.val)) = ConvexMeasureNs2062.val (x.eval V.val) := A.convex_measure_eq_lem_6836 P _
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.core_arithmetic_le_lem_4584 4) (hK.core_arithmetic_le_lem_48 (by norm_num))
  rw [← core_arithmetic_eq_lem_15176]
  refine (ConvexMeasureNs2062.abs_le_lem_772 _ _).trans
    (hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
