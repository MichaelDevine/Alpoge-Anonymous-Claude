module

public import Proofs.Finset.ExpLogNnreal10
public import Proofs.Measure.MeasurableMeasureIntegralIff4
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodNnrealDefs
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasurableMeasureIntegrableMem4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.MeasureZmodNs34

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_le_lem_9049 {P : aux_sym_2427} {m n : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (h_step_21851 : η ≤ 1 / 50)
    (hmn : m ≤ n) (hP : P.AuxNs149 m 0 (AuxNs5455.logDef_54 η)) : integralNnrealFinsetDef n (P.aux_sym_3831 h η) (P.aux_sym_3831 h η) ≤ m := by
  have aux_sym_6778 : integralNnrealFinsetDef n (P.aux_sym_3831 h η) (P.aux_sym_3831 h η) = integralNnrealFinsetDef m (P.aux_sym_3831 h η) (P.aux_sym_3831 h η) := by
    unfold integralNnrealFinsetDef
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    have hz : ∀ μ, P.aux_sym_3831 h η j μ = 0 := by
      intro μ
      unfold aux_sym_2427.aux_sym_3831
      split_ifs
      · exact hP.2.2.1 j _ hj'
      · rfl
    simp [hz]
  rw [aux_sym_6778]
  let g : aux_sym_9833.aux_sym_6503 := ⟨h, η, (AuxNs5455.logDef_54 η).toNat, hh, hη, h_step_21851⟩
  have h_step_44133 : g.AuxNs4445 (P.aux_sym_3831 h η) := aux_sym_2427.aux_lem_25197 hP g le_rfl (Int.self_le_toNat _)
  have h1 : ∀ j μ, P.aux_sym_3831 h η j μ ≤ 1 := by
    intro j μ
    unfold aux_sym_2427.aux_sym_3831
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  have hmeas := (aux_sym_2427.aux_lem_32991 hP h η).1
  refine (le_of_measurable_nnreal_lem_7 h_step_44133 h1 hmeas).trans ?_
  have h0 : 0 ≤ Real.log 1.8 / η := div_nonneg (Real.log_nonneg (by norm_num)) hη.le
  have hK : ((AuxNs5455.logDef_54 η).toNat : ℝ) < Real.log 1.8 / η + 1 := by
    unfold AuxNs5455.logDef_54
    rw [Int.ceil_toNat]
    exact Nat.ceil_lt_add_one h0
  have hl : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h_step_27655 : ((AuxNs5455.logDef_54 η).toNat : ℝ) * η ≤ 1 := by
    have e1 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by
      field_simp
    have := mul_lt_mul_of_pos_right hK hη
    rw [e1] at this
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  show (m : ℝ) * (((AuxNs5455.logDef_54 η).toNat : ℝ) * η) ≤ m
  nlinarith

theorem card_le_of_zmod_lem_4 {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {a : σ → aux_sym_2427} {m : ℕ} (hT : 1 ≤ sc.T) (hh : 0 < h) (hη : 0 < η) (h_step_21851 : η ≤ 1 / 50) (hmn : m ≤ sc.n)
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
    have e2 := aux_le_lem_9049 (n := sc.n) hh hη h_step_21851 hmn (ha α)
    linarith
  rw [P]
  calc ∑ α, aux_sym_2804 ((ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => aux_sym_805 α
    _ = (m + 1) * Fintype.card σ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end aux_sym_10207.AuxNs259.MeasureZmodNs34
