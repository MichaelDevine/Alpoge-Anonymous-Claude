import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem combinatorics_graph_le_lem_3042 {L : Type*} [CoreArithmeticExtendNs4 L] (c : ℝ≥0) (x : FilteredRingGrading L) {S : L}
    (h : S ≤ x.step 0) :
    S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, FilteredRingGrading.convex_measure_ne_zero_lem_168]
    simp
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 hc, zero_div]
    exact h

private theorem combinatorics_graph_le_lem_812 {L : Type*} [CoreArithmeticExtendNs4 L] (x y : FilteredRingGrading L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  have h := FilteredRingGrading.convex_measure_le_lem_2156 x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h

private theorem combinatorics_graph_le_of_sum_lem_12 (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

private theorem combinatorics_graph_prop_lem_1442 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : WittSubspaceNs122 dep → ℝ≥0) (c : WittSubspaceNs122 dep) (s : Finset (WittSubspaceNs122 dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, core_arithmetic_eq_lem_13698⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem combinatorics_graph_prop_of_card_lem_8 {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {F : 𝒜 → convexMeasureDef_52}
    {w : MatrixLinearNs1586 dep → 𝒜 → A.CoreArithmeticNs16} (hR : CoreArithmeticStruct292 K F w) (hfr : ∀ P, ConvexMeasureNs2250 P w) (x : WittSubspaceNs122 dep → A.M.F)
    (r : WittSubspaceNs122 dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ b, K.CoreArithmeticNs3162 F w (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1) (hr : ∀ b, r b ≤ N)
    (s : Finset (WittSubspaceNs122 dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.CoreArithmeticNs3162 F w (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => ?_⟩
    · have hw : (G.wt (n := n) dep 0 fun b =>
          if b ∈ (∅ : Finset (WittSubspaceNs122 dep)) then (r b : ℝ≥0) else 0) = 0 := by
        funext q
        simp [G.wt]
      rw [hw, Finset.card_empty]
      simpa using hR.zero 100 hfr
    · rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
      simp
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.CoreArithmeticNs3162 F w ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c) (N * e) 100
        (N + 1) :=
      hR.mono _ _ _ _ _ _ _ _ (hR.smul _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    have h₂ := hR.box _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [combinatorics_graph_prop_lem_1442 (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact combinatorics_graph_le_lem_812 _ _ (combinatorics_graph_le_lem_3042 _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem abs_le_of_sum_lem_8 {ι : Type} {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : WittSubspaceNs122 dep → ℝ≥0) (α : MatrixLinearNs1586 dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (combinatorics_graph_le_of_sum_lem_12 n (G.WittSubspaceNs122.coreArithmeticDef_96 α.1))
  obtain ⟨β, core_arithmetic_eq_lem_13698⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs with hj hb
  · have h₀ : 0 ≤ (N : ℝ) * t β := by positivity
    have h₁ := Nat.floor_le h₀
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · simp
  · simp

theorem combinatorics_graph_eq_lem_4276 : IsCoreArithmeticEqPred1662 := by
  intro val_fld_3620 val_fld_5784 val_fld_5506 val_fld_6054 val_fld_4644 val_fld_2834 A n ι _ _ K dep τ a hN hS V t ht
  have h_step_hyp_21180 := val_fld_5784 K dep τ hN hS
  have hR : CoreArithmeticStruct292 K a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) := val_fld_5506 K hN a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep))
  have hw : ∀ P, ConvexMeasureNs2250 P (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) := ((val_fld_6054 K).1 (MatrixLinearNs1586 dep)).frame
  have h_eq_hyp_1912 : Fintype.card (MatrixLinearNs1586 dep) ≤ K.Q ^ 15 := h_step_hyp_21180.card.2.2
  have h_card_hyp_12 : Fintype.card (WittSubspaceNs122 dep) ≤ K.Q ^ 15 := by
    have h := h_eq_hyp_1912
    rw [Fintype.card_prod, Fintype.card_bool] at h
    omega
  set N : ℕ := K.Q ^ 20 with h_step_hyp_57466
  have hN1 : 1 ≤ N := hN.core_arithmetic_le_lem_702 20
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h_le_hyp_10308 : N + 2 ≤ K.Q ^ 21 := by
    have h₁ := hN.core_arithmetic_le_lem_4868 (i := 20) (j := 21) (by norm_num)
    omega
  have h_card_le_hyp_272 : (Fintype.card (WittSubspaceNs122 dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h₁ : Fintype.card (WittSubspaceNs122 dep) + 1 ≤ K.Q ^ 16 := by
      have := hN.core_arithmetic_le_lem_4868 (i := 15) (j := 16) (by norm_num)
      have := hN.core_arithmetic_le_lem_702 15
      omega
    calc (Fintype.card (WittSubspaceNs122 dep) + 1) * (N + 2) ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul h₁ h_le_hyp_10308
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by have := hN.prop_fld_278; omega) (by norm_num)
  have h_le_hyp_11872 : Fintype.card (WittSubspaceNs122 dep) * (N + 2) ≤ K.Q ^ 60 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (h_card_le_hyp_272.trans (Nat.pow_le_pow_right (by have := hN.prop_fld_278; omega) (by norm_num)))
  let r : WittSubspaceNs122 dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_right h_le_hyp_1950.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.CoreArithmeticNs3162 a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1))
      (K.coreArithmeticDef_1504 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [h]⟩).2.1
  obtain ⟨y, hy, core_arithmetic_exists_lem_630⟩ := combinatorics_graph_prop_of_card_lem_8 hR hw (fun b => V.x 0 (Pi.single b 1)) r N
    (K.coreArithmeticDef_1504 60) (hN.convex_measure_lt_lem_126 60).le hx hr Finset.univ (by rw [Finset.card_univ]; exact h_le_hyp_11872)
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.CoreArithmeticNs3162 a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (G.wt dep 0 t) (V.x 0 t) (K.coreArithmeticDef_1504 60) 100 1 :=
      (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have h_abs_le_hyp_118 := hR.smul _ _ _ _ _ N hxt
    have lin_indep_exists_lem : K.S.ConvexMeasureNs1988 a.F ((10 : ℕ) * K.π) :=
      ((val_fld_4644 K hN).2 a.F a.IsMatrixLinearExistsPred640 a.val_fld_160 h_eq_hyp_1912).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hd := (val_fld_2834 K hN a.F _ _ _ _ _ _ _ _ _ _ _ lin_indep_exists_lem h_abs_le_hyp_118 hy (by norm_num) (by norm_num)
      (by rw [Finset.card_univ]; nlinarith)).1
    have hdist := (abs_sub_le_iff.1 hd).1
    have hgd := (val_fld_3620 K.S ((N : ℝ≥0) • G.wt dep 0 t)
      (G.wt dep 0 fun b => if b ∈ Finset.univ then (r b : ℝ≥0) else 0)).1
    simp only [Finset.mem_univ, ite_true] at hgd
    have hsum : ∑ α : MatrixLinearNs1586 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ K.Q ^ 15 := by
      refine le_trans (Finset.sum_le_sum fun α _ =>
        pow_le_one₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (abs_le_of_sum_lem_8 N t α)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast h_eq_hyp_1912
    set u := K.coreArithmeticDef_1504 10 with hu
    have hu1 : 1 ≤ u := hN.core_arithmetic_le_lem_5704 (by norm_num)
    have val_fld_4140 : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.core_arithmetic_eq_lem_15244 (a := 10) (i := 0) (j := 10) rfl, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878]
    have h_step_hyp_18534 : tac_step_4 K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : tac_step_4 K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤
          ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.core_arithmetic_le_lem_758
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : MatrixLinearNs1586 dep,
            (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤
            2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [val_fld_4140]
        have hQ := hN.core_arithmetic_le_lem_6550
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 =
            2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
        rw [this]
        have : ((K.Q : ℝ) ^ 18 * u) ^ 2 = (K.Q : ℝ) ^ 36 * u ^ 2 := by ring
        rw [this]
        have : 0 ≤ (K.Q : ℝ) ^ 36 * u ^ 2 := by positivity
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hM))
    have h_eq_hyp_7556 : (N : ℝ) * K.coreArithmeticDef_1504 60 = K.coreArithmeticDef_1504 40 := by
      rw [h_step_hyp_57466, Nat.cast_pow]
      exact hN.core_arithmetic_eq_lem_15244 (a := 20) rfl
    have h_eq_hyp_2440 : (K.Q : ℝ) ^ 15 * K.coreArithmeticDef_1504 40 = K.coreArithmeticDef_1504 25 := hN.core_arithmetic_eq_lem_15244 (a := 15) rfl
    have h_card_le_hyp_260 : (Fintype.card (WittSubspaceNs122 dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast h_card_hyp_12
    have hE : ((Finset.univ : Finset (WittSubspaceNs122 dep)).card : ℝ) * (N * K.coreArithmeticDef_1504 60 + 1) ≤
        K.coreArithmeticDef_1504 25 + (K.Q : ℝ) ^ 15 := by
      rw [Finset.card_univ, h_eq_hyp_7556, ← h_eq_hyp_2440]
      have := mul_le_mul_of_nonneg_right h_card_le_hyp_260 (by linarith [hN.convex_measure_lt_lem_126 40] : (0 : ℝ) ≤ K.coreArithmeticDef_1504 40 + 1)
      linarith
    have h_eq_hyp_5498 : K.coreArithmeticDef_1504 40 ≤ u := hN.convex_measure_le_lem_3740 (by norm_num)
    have h_le_hyp_6742 : K.coreArithmeticDef_1504 25 ≤ u := hN.convex_measure_le_lem_3740 (by norm_num)
    have h_le_hyp_9480 : 1 ≤ (K.Q : ℝ) ^ 15 := hN.convex_measure_le_lem_26 15
    have hA : 100 * ((K.Q : ℝ) ^ 18 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.witt_subspace_le_of_submodule_lem_4 (i := 18) (j := 20) (by norm_num)
      nlinarith
    have hB : 100 * ((K.Q : ℝ) ^ 15 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.witt_subspace_le_of_submodule_lem_4 (i := 15) (j := 20) (by norm_num)
      nlinarith
    have hC : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_right (by linarith) hu1
    have h_prod_le_hyp_10 : dist ((N : ℝ≥0) • V.x 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      have hD : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) h_le_hyp_9480
      have h_log_le_hyp_648 : dist ((N : ℝ≥0) • V.x 0 t) y ≤
          tac_step_4 K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.coreArithmeticDef_1504 60 + ((Finset.univ : Finset (WittSubspaceNs122 dep)).card : ℝ) * (N * K.coreArithmeticDef_1504 60 + 1) +
            1) := by
        simp only [Finset.mem_univ, ite_true] at hdist
        linarith
      rw [h_eq_hyp_7556] at h_log_le_hyp_648
      rw [h_eq_hyp_7556] at hE
      linarith
    have hx0 : V.x 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.x 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega) : (N : ℝ≥0) ≠ 0), one_smul]
    rw [hx0, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ h_le_hyp_1950]
    have h_le_hyp_11796 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [h_step_hyp_57466, Nat.cast_pow]
    rw [h_le_hyp_11796]
    exact h_prod_le_hyp_10
  ·
    refine combinatorics_graph_le_lem_3042 _ _ (core_arithmetic_exists_lem_630 S fun b _ => ?_)
    have h := hS' b
    have zmodDef_48 : V.val ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.x 0 (Pi.single b 1)).step (V.core_arithmetic_eq_of_matrix_lem_476 0 (Pi.single b 1) 0) := by
      change A.convexMeasureDef_344 (a.mv 0) _ = _
      rw [a.convex_measure_eq_zero_lem_490]
      exact A.arithmeticAction.one Unit _
    rw [zmodDef_48] at h
    have hl : (0 : ℝ) ≤ (V.core_arithmetic_eq_of_matrix_lem_476 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.coreArithmeticDef_804 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
