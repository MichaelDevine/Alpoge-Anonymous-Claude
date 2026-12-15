import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart20
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart16
import Proofs.ConvexMeasure.FilteredRingGradingConvexMeasureLe

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem combinatorics_graph_le_lem_3042 {L : Type*} [CoreArithmeticExtendNs4 L] (c : ℝ≥0) (x : FilteredRingGrading L) {S : L}
    (h : S ≤ x.step 0) : S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, FilteredRingGrading.convex_measure_ne_zero_lem_168]
  · rwa [FilteredRingGrading.convex_measure_eq_lem_7182 hc, zero_div]

private theorem combinatorics_graph_le_lem_812 {L : Type*} [CoreArithmeticExtendNs4 L] (x y : FilteredRingGrading L) {S : L}
    (hx : S ≤ x.step 0) (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  simpa using (le_inf hx hy).trans (FilteredRingGrading.convex_measure_le_lem_2156 x y 0 0)

private theorem combinatorics_graph_le_of_sum_lem_12 (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type}

private theorem combinatorics_graph_prop_lem_1442 [DecidableEq ι] {dep : ι → ℕ} (r : WittSubspaceNs122 dep → ℝ≥0) (c : WittSubspaceNs122 dep)
    (s : Finset (WittSubspaceNs122 dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext ⟨⟨β, core_arithmetic_eq_lem_13698⟩, j⟩
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem combinatorics_graph_mem_of_card_lem [DecidableEq ι] {K : CombinatoricsGraphNs514 d n}
    {dep : ι → ℕ} [Fintype (WittSubspaceNs122 dep)] (h : K.CombinatoricsGraphNs1010) (Z : MatrixLinearNs1586 dep → convexMeasureDef_228) (x : WittSubspaceNs122 dep →
        A.M.F)
    (r : WittSubspaceNs122 dep → ℕ) (N : ℕ) {e : ℝ} (he : 0 ≤ e)
    (hx : ∀ b, K.CoreArithmeticNs3568 Z (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1)
    (hr : ∀ b, r b ≤ N) (s : Finset (WittSubspaceNs122 dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.CoreArithmeticNs3568 Z (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => by simp [FilteredRingGrading.convex_measure_ne_zero_lem_168]⟩
    have hw : (G.wt (n := n) dep 0 fun _ => (0 : ℝ≥0)) = 0 := by
      funext q
      simp [G.wt]
    simpa [hw] using CombinatoricsGraphNs514.inj_eq_zero_lem h Z 100
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.CoreArithmeticNs3568 Z ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c)
        (N * e) 100 (N + 1) :=
      ((hx c).polynomial_rings_eq_zero_lem_4 h (r c)).mono h (by gcongr; exact_mod_cast hr c) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [combinatorics_graph_prop_lem_1442 (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine (h₁.abs_eq_zero_lem_246 h hy hle).mono h (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact combinatorics_graph_le_lem_812 _ _ (combinatorics_graph_le_lem_3042 _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem abs_le_of_sum_lem_8 {dep : ι → ℕ} (N : ℕ) (t : WittSubspaceNs122 dep → ℝ≥0)
    (α : MatrixLinearNs1586 dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  refine (Finset.sum_le_sum fun j _ => ?_).trans (combinatorics_graph_le_of_sum_lem_12 n (G.WittSubspaceNs122.coreArithmeticDef_96 α.1))
  obtain ⟨β, core_arithmetic_eq_lem_13698⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs
  · have h₁ := Nat.floor_le (by positivity : (0 : ℝ) ≤ N * t β)
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  all_goals simp

namespace CoreArithmeticLawsNs2.CoreArithmeticNs64
variable [Fintype ι] [DecidableEq ι] {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : CoreArithmeticLawsNs2 K dep τ} (V : a.CoreArithmeticNs64)

theorem combinatorics_graph_le_lem_1090 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (t : WittSubspaceNs122 dep → ℝ≥0)
    (ht : ∀ β, t β ≤ 1) :
    ∃ x' : A.M.F, dist (V.rep 0 t) x' ≤ K.mvpolyPolyFinrankDef 10 ∧
      ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.matrixDef_172 ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0 := by
  have hQ := h.prop_fld_278
  have h_eq_hyp_1912 : Fintype.card (MatrixLinearNs1586 dep) ≤ K.Q ^ 15 := (card_le_lem_654 h hs).2.2
  have h_card_hyp_12 : Fintype.card (WittSubspaceNs122 dep) ≤ K.Q ^ 15 := by
    rw [Fintype.card_prod, Fintype.card_bool] at h_eq_hyp_1912
    omega
  set N : ℕ := K.Q ^ 20 with hN
  have hN1 : 1 ≤ N := h.core_arithmetic_le_lem_418 20
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hc : (Fintype.card (WittSubspaceNs122 dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h_norm_lt_hyp_22 := h.core_arithmetic_le_lem_5590 (i := 15) (j := 16) (by norm_num)
    have h21 := h.core_arithmetic_le_lem_5590 (i := 20) (j := 21) (by norm_num)
    have h_norm_lt_hyp_10 := h.core_arithmetic_le_lem_418 15
    calc _ ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul (by omega) (by omega)
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_hyp_11872 : (Finset.univ : Finset (WittSubspaceNs122 dep)).card * (N + 2) ≤ K.Q ^ 60 := by
    have := Nat.pow_le_pow_right (n := K.Q) (by omega) (show 59 ≤ 60 by norm_num)
    rw [Finset.card_univ]
    nlinarith
  let r : WittSubspaceNs122 dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b =>
    Nat.floor_le_of_le (mul_le_of_le_one_right h_le_hyp_1950.le (by exact_mod_cast ht b))
  have hx : ∀ b, K.CoreArithmeticNs3568 a.frame (G.wt dep 0 (Pi.single b 1)) (V.rep 0 (Pi.single b 1))
      (K.mvpolyPolyFinrankDef 60) 100 1 := fun b =>
    (V.rep_spec 0 _ fun β => ⟨by simp, by rw [Pi.single_apply]; split_ifs <;> simp⟩).2.1
  obtain ⟨y, hy, core_arithmetic_exists_lem_630⟩ := combinatorics_graph_mem_of_card_lem h a.frame
    (fun b => V.rep 0 (Pi.single b 1)) r N (h.core_arithmetic_le_lem_6698 60).le hx hr Finset.univ h_le_hyp_11872
  simp only [Finset.mem_univ, ite_true, Finset.card_univ] at hy
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS => combinatorics_graph_le_lem_3042 _ _ (core_arithmetic_exists_lem_630 S fun b _ => ?_)⟩
  ·
    have h_abs_le_hyp_118 := (V.rep_spec 0 t fun β => ⟨by simp, ht β⟩).2.1.polynomial_rings_eq_zero_lem_4 h N
    have lin_indep_exists_lem :=
      (CombinatoricsGraphNs514.core_arithmetic_prop_of_card_lem_42 (Z' := a.frame) h 1 a.val_fld_160 (fun α => (a.size α).2) h_eq_hyp_1912).2.1
    have hd := (abs_sub_le_iff.1 (h_abs_le_hyp_118.abs_le_lem_2208 h lin_indep_exists_lem hy (by norm_num) (by norm_num)
      (by nlinarith)).1).1
    set u := K.mvpolyPolyFinrankDef 10
    have val_fld_4140 : K.coreArithmeticDef_152 = (K.Q : ℝ) ^ 10 * u := by
      rw [h.core_arithmetic_eq_lem_7064 (a := 10) (i := 0) rfl, CombinatoricsGraphNs514.core_arithmetic_eq_lem_9314]
    have hsum : ∑ α : MatrixLinearNs1586 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => (r b : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ (K.Q : ℝ) ^ 15 := by
      refine (Finset.sum_le_sum fun α _ => pow_le_one₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (abs_le_of_sum_lem_8 N t α)).trans ?_
      simpa using (show (Fintype.card (MatrixLinearNs1586 dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 by exact_mod_cast h_eq_hyp_1912)
    have hgd : CoreArithmeticNs3958.coreArithmeticDef_1642 K.level ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0
        fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      refine (abs_le_of_sq_le_sq' ((CoreArithmeticNs3958.core_arithmetic_eq_lem_12862.2.2.2.2.2.2.1 K.level _
          _).trans ?_)
        (mul_pos (h.core_arithmetic_le_lem_914 18) (h.core_arithmetic_le_lem_6698 10)).le).2
      refine (mul_le_mul h.core_arithmetic_le_lem_2000 hsum (by positivity) (by positivity)).trans ?_
      rw [val_fld_4140]
      nlinarith [h.core_arithmetic_le_lem_914 36, sq_nonneg u]
    have h_eq_hyp_5498 : (N : ℝ) * K.mvpolyPolyFinrankDef 60 = K.mvpolyPolyFinrankDef 40 := by
      rw [hN, Nat.cast_pow]
      exact h.core_arithmetic_eq_lem_7064 rfl
    have h_le_hyp_6742 : (K.Q : ℝ) ^ 15 * K.mvpolyPolyFinrankDef 40 = K.mvpolyPolyFinrankDef 25 := h.core_arithmetic_eq_lem_7064 rfl
    have hcard : (Fintype.card (WittSubspaceNs122 dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast h_card_hyp_12
    have h_le_hyp_8804 : K.mvpolyPolyFinrankDef 40 ≤ u := h.core_arithmetic_le_lem_1632 (by norm_num)
    have h_le_hyp_3696 : K.mvpolyPolyFinrankDef 25 ≤ u := h.core_arithmetic_le_lem_1632 (by norm_num)
    have hu1 : 1 ≤ u := h.core_arithmetic_le_lem_5662 (by norm_num)
    have h_step_hyp_41014 := mul_le_mul_of_nonneg_right
      (h.core_arithmetic_le_lem_3370 (i := 18) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have h_norm_lt_hyp_10 := mul_le_mul_of_nonneg_right
      (h.core_arithmetic_le_lem_3370 (i := 15) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have h_le_hyp_1164 : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u :=
      le_mul_of_one_le_right (h.core_arithmetic_le_lem_914 15).le hu1
    have h_le_hyp_12666 : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) (h.core_arithmetic_le_lem_3050 15)
    have h_card_le_hyp_198 := mul_le_mul_of_nonneg_right hcard
      (by linarith [h.core_arithmetic_le_lem_6698 40] : (0 : ℝ) ≤ K.mvpolyPolyFinrankDef 40 + 1)
    have h_ne_zero_hyp_118 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [hN, Nat.cast_pow]
    have hdist : dist ((N : ℝ≥0) • V.rep 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      rw [h_eq_hyp_5498] at hd
      linarith
    have hx0 : V.rep 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.rep 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [hx0, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ h_le_hyp_1950, h_ne_zero_hyp_118]
    exact hdist
  ·
    have zmodDef_48 : V.matrixDef_172 ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.rep 0 (Pi.single b 1)).step (V.level 0 (Pi.single b 1) 0) := by
      change (A.act.hom (a.move 0)).app Unit _ = _
      rw [a.combinatorics_graph_eq_lem_5764]
      exact A.act.one Unit _
    have hl : (0 : ℝ) ≤ V.level 0 (Pi.single b 1) 0 := by
      simpa using (V.prop_fld_656 0 (Pi.single b 1) 0).1
    exact (zmodDef_48 ▸ hS b).trans ((V.rep 0 (Pi.single b 1)).anti hl)

end CoreArithmeticLawsNs2.CoreArithmeticNs64

end ExplicitBounds.CoreArithmeticNs3364
