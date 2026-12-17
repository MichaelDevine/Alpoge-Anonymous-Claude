module
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodLogLe10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

open Classical

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs5561

theorem aux_lem_24601 {η : ℝ} {m : ℕ} {f : ℤ → ℕ} (hη : 0 < η) (hm : ∀ k, f k ≤ m)
    (hs : ∀ k, f k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (aux_sym_2427.aux_decl_583 f).AuxNs149 m 0 (AuxNs5455.logDef_54 η) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k a b hab
    show aux_sym_2427.aux_decl_583 f b k ≤ aux_sym_2427.aux_decl_583 f a k
    unfold aux_sym_2427.aux_decl_583
    split_ifs <;> first | exact le_rfl | (exfalso; omega) | norm_num
  · intro j k
    unfold aux_sym_2427.aux_decl_583
    split_ifs <;> simp
  · intro j k hj
    have := hm k
    unfold aux_sym_2427.aux_decl_583
    rw [if_neg (by omega)]
  · intro j k aux_sym_8036
    have hf : f k ≠ 0 := by
      intro h0
      apply aux_sym_8036
      simp [aux_sym_2427.aux_decl_583, h0]
    obtain ⟨h1, h2⟩ := hs k hf
    have hk : (0 : ℝ) < k := by
      by_contra hc
      push_neg at hc
      have h_step_20961 : (k : ℝ) * η ≤ 0 := by nlinarith
      have := Real.exp_le_one_iff.2 h_step_20961
      linarith
    constructor
    · exact_mod_cast hk.le
    · unfold AuxNs5455.logDef_54
      rw [Int.lt_ceil, lt_div_iff₀ hη]
      have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        rw [← Real.log_exp (((k : ℝ) + 1) * η)]
        exact Real.log_le_log (Real.exp_pos _) h2
      have h4 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      nlinarith

theorem aux_eq_lem_7626 {P : aux_sym_2427} {m : ℕ} {k₁ : ℤ} (hP : P.AuxNs149 m 0 k₁) (η : ℝ) :
    P.aux_sym_3831 0 η = fun _ _ => 0 := by
  funext j μ
  unfold aux_sym_2427.aux_sym_3831
  split_ifs
  · simp only [div_zero, Real.log_zero, zero_div, Int.ceil_zero, zero_sub]
    by_contra aux_sym_8036
    have := (hP.2.2.2 j (-1) aux_sym_8036).1
    omega
  · rfl

theorem aux_eq_lem_14608 (P : aux_sym_2427) (h η : ℝ) : P.aux_sym_3831 h η = P.aux_sym_3831 (-h) η := by
  funext j μ
  unfold aux_sym_2427.aux_sym_3831
  split_ifs
  · rw [div_neg, Real.log_neg_eq_log]
  · rfl

theorem aux_le_lem_2338 {P : aux_sym_2427} {m n : ℕ} {h η : ℝ} (hη : 0 < η) (h_step_21851 : η ≤ 1 / 50)
    (hP : P.AuxNs149 m 0 (AuxNs5455.logDef_54 η)) : integralNnrealFinsetDef n (P.aux_sym_3831 h η) (P.aux_sym_3831 h η) ≤ m := by
  have pos : ∀ h' : ℝ, 0 < h' → integralNnrealFinsetDef n (P.aux_sym_3831 h' η) (P.aux_sym_3831 h' η) ≤ m := by
    intro h' hh'
    have hmono : integralNnrealFinsetDef n (P.aux_sym_3831 h' η) (P.aux_sym_3831 h' η) ≤
        integralNnrealFinsetDef (max n m) (P.aux_sym_3831 h' η) (P.aux_sym_3831 h' η) := by
      unfold integralNnrealFinsetDef
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left n m)) fun j _ _ => ?_
      refine setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
      exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (Set.mem_Ioi.1 hμ).le
    exact hmono.trans (MeasureZmodNs34.aux_le_lem_9049 hh' hη h_step_21851 (le_max_right n m) hP)
  rcases lt_trichotomy h 0 with hn | h0 | hp
  · rw [aux_eq_lem_14608 P h η]
    exact pos (-h) (neg_pos.2 hn)
  · subst h0
    rw [aux_eq_lem_7626 hP η]
    simp [integralNnrealFinsetDef]
  · exact pos h hp

theorem card_le_of_zmod_lem_2 {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {a : σ → aux_sym_2427} {m : ℕ} (hT : 1 ≤ sc.T) (hη : 0 < η) (h_step_21851 : η ≤ 1 / 50)
    (ha : ∀ α, (a α).AuxNs149 m 0 (AuxNs5455.logDef_54 η)) (ζ : ∀ α, ZmodDistLogStruct2 w sc q ((a α).aux_sym_3831 h η))
    (hζ : ∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) (X : aux_sym_1797 → ∀ _ : σ, ZMod q) (hX : AuxNs2909 X) :
    aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X) ^ 2 ≤ (m + 1) * Fintype.card σ := by
  have hBc := (aux_iff_lem_1763 (E := fun α ω => X ω α)).1 hX
  have h_step_20234 : ∀ α, (ζ α).Y (fun o => X o α) ∈ auxDef_11741 w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (hBc.1 α), (ζ α).mean _ (hBc.1 α)⟩
  have P : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X) ^ 2 = ∑ α, aux_sym_2804 ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← aux_sym_2604]
    simp only [← aux_sym_2604]
    exact aux_sym_7357.aux_sym_7504.finset_sum_eq_lem_75 hBc.2 h_step_20234 h_step_20234
  have aux_sym_9572 : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hT
  have aux_sym_805 : ∀ α, aux_sym_2804 ((ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
    intro α
    have e1 := (abs_le.1 ((hζ α).aux_sym_9005 _ (hBc.1 α))).2
    have e2 := aux_le_lem_2338 (n := sc.n) (h := h) hη h_step_21851 (ha α)
    linarith
  rw [P]
  calc ∑ α, aux_sym_2804 ((ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => aux_sym_805 α
    _ = (m + 1) * Fintype.card σ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end AuxNs5561

theorem sqrt_card_le_lem_9 {sc : AuxStruct286} {h η : ℝ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀] {g : σ₀ → ℤ → ℕ} {q : ℕ}
    [NeZero q] {D R o ε lo U δ : ℝ} {m : ℕ} (hη : 0 < η) (h_step_21851 : η ≤ 1 / 100) (hT : 1 ≤ sc.T)
    (hg : expDef_21 η m g) (hε : 0 ≤ ε) (S : AuxStruct309 w sc h η σ₀ g q D R o ε lo U δ) :
    aux_sym_1607 S.st.y ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt (Fintype.card σ₀) := by
  have h_step_5704 : η ≤ 1 / 50 := by linarith
  have ha : ∀ α, (aux_sym_2427.aux_decl_583 (g α)).AuxNs149 m 0 (AuxNs5455.logDef_54 η) := fun α =>
    AuxNs5561.aux_lem_24601 hη (fun k => hg.1 α k) (fun k => hg.2 α k)
  have hc : 0 ≤ Real.sqrt (Fintype.card σ₀) := Real.sqrt_nonneg _
  by_cases hX : ∃ X : aux_sym_1797 → Box (fun _ : σ₀ => q), AuxNs2909 X
  · obtain ⟨X, hX⟩ := hX
    rw [aux_eq_lem_14495 _ X hX]
    have hn := S.st.aux_sym_3679 X hX
    have hp := AuxNs5561.card_le_of_zmod_lem_2 hT hη h_step_5704 ha S.st.ζ S.st.good X hX
    have hp' : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (S.st.ζ α).toAuxStruct302).Y X) ≤
        Real.sqrt (m + 1) * Real.sqrt (Fintype.card σ₀) := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hp)
    have aux_sym_9805 : aux_sym_2804 (S.st.y.Y X) ≤ dist (S.st.y.Y X) ((AuxStruct302.aux_decl_151 fun α => (S.st.ζ α).toAuxStruct302).Y X) +
        aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (S.st.ζ α).toAuxStruct302).Y X) := by
      unfold aux_sym_2804
      exact dist_triangle _ _ _
    nlinarith
  · have h0 : aux_sym_1607 S.st.y = 0 := by
      unfold aux_sym_1607
      rw [dif_neg hX]
    rw [h0]
    exact mul_nonneg (by positivity) hc

end aux_sym_10207.AuxNs259.AuxNs1498
