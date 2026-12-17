module
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureZmodDistLe61
public import Proofs.NumberField.NumberFieldRingHomAlgHomLe3
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasureLogFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs3961

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

theorem zmod_dist_le_of_log_lem_14 (hT : auxDef_12108 sc) {q Q : ℕ} [NeZero q] [NeZero Q]
    (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) {a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc Q a) {Δ : Type} [Fintype Δ] {A : aux_sym_1797 → ZMod Q} {X : aux_sym_1797 → ZMod q} {β : aux_sym_1797 → Δ}
    (hA : AuxNs2909 A) (hX : AuxNs2909 X) (hβ : Loc β) (h_step_52649 : Indep A (aux_sym_352 X β)) (h_step_14973 : Indep X β) (κ : Δ → ℤ)
    (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ q) :
    dist (J.Y fun o => A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q))
      (J.Y fun o => A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q)) ≤ 2 * aux_decl_302 sc 1 := by
  classical
  have h_step_42554 : (100 : ℝ) ≤ 10 ^ 5000 := by
    calc (100 : ℝ) = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h_step_49552 : (100 : ℝ) ≤ sc.T := le_trans h_step_42554 hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_53770 : AuxNs2909 (fun o => A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q)) := by
    have := (Indep.aux_sym_4519 hA h_step_52649 fun c : ZMod q × Δ =>
      Equiv.addRight ((((c.1).val : ℕ) : ZMod Q) + ((κ c.2 : ℤ) : ZMod Q))).1
    simpa only [aux_sym_352, Equiv.coe_addRight, add_assoc] using this
  have h_step_11954 : AuxNs2909 (fun o => A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q)) := by
    have := (Indep.aux_sym_4519 hA h_step_52649 fun c : ZMod q × Δ =>
      Equiv.addRight ((((c.1 + ((κ c.2 : ℤ) : ZMod q)).val : ℕ) : ZMod Q))).1
    simpa only [aux_sym_352, Equiv.coe_addRight] using this
  generalize h_step_18648 : (fun o => A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q)) = B at h_step_53770 ⊢
  generalize h_step_9051 : (fun o => A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q)) = B' at h_step_11954 ⊢
  have hno : ∀ o, (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ℤ) = ((X o).val : ℤ) + κ (β o) →
      B o = B' o := by
    intro o h
    have e1 : B o = A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q) := by rw [← h_step_18648]
    have e2 : B' o = A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q) := by rw [← h_step_9051]
    rw [e1, e2, add_assoc]
    congr 1
    rw [← Int.cast_natCast (R := ZMod Q) ((X o + ((κ (β o) : ℤ) : ZMod q)).val), h]
    push_cast
    ring
  have hmem : ∀ o, aux_sym_1850 B o - aux_sym_1850 B' o ∈ Finset.Ioo (-(Q : ℤ)) (Q : ℤ) := by
    intro o
    have h1 : (B o).val < Q := ZMod.val_lt _
    have h2 : (B' o).val < Q := ZMod.val_lt _
    simp only [Finset.mem_Ioo, aux_sym_1850]
    constructor <;> omega
  let β' : aux_sym_1797 → ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) := fun o => ⟨aux_sym_1850 B o - aux_sym_1850 B' o, hmem o⟩
  have h_step_20301 : (0 : ℤ) ∈ Finset.Ioo (-(Q : ℤ)) (Q : ℤ) := by
    have : (0 : ℤ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    simp only [Finset.mem_Ioo]; constructor <;> omega
  let c₀ : ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) := ⟨0, h_step_20301⟩
  have h_step_409 : Loc β' := by
    obtain ⟨I, hI⟩ := AuxNs325.aux_sym_9630 h_step_53770.1 h_step_11954.1 fun b b' : ZMod Q => ((b.val : ℤ) - (b'.val : ℤ))
    refine ⟨I, ?_⟩
    intro x y hxy
    exact Subtype.ext (hI hxy)
  have h_step_45713 : ∀ d, aux_sym_297 (fun o => ((X o + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ d) ≤
      (sc.T ^ 4)⁻¹ := by
    intro d
    rw [aux_sym_1069.aux_eq_lem_2616 hX (fun x => ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d)]
    unfold aux_sym_10343.aux_sym_297
    rw [ZMod.card, div_le_iff₀ aux_sym_2439]
    have hc := aux_sym_9833.Field.card_lem_12 q (κ d)
    have hc' : ((Finset.univ.filter fun x : ZMod q =>
        ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d).card : ℝ) ≤ ((κ d).natAbs : ℝ) := by
      exact_mod_cast (by convert hc)
    have habs : ((κ d).natAbs : ℝ) = |(κ d : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hk := hκ d
    have aux_sym_2708 : (0 : ℝ) < sc.T ^ 4 := by positivity
    have hfin : ((Finset.univ.filter fun x : ZMod q =>
        ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d).card : ℝ) ≤ (sc.T ^ 4)⁻¹ * q :=
      (hc'.trans habs.le).trans (by rw [le_inv_mul_iff₀ aux_sym_2708, mul_comm]; exact hk)
    convert hfin
  have h_step_39682 : ∑ d, aux_sym_297 (fun o => β o = d) ≤ 1 := by
    have h := AuxNs325.sum_eq_of_finset_lem_107 (A := fun _ => True) (W := β) (AuxNs325.aux_lem_10750 True) hβ (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    simp only [true_and] at h
    rw [← h]
    exact AuxNs325.aux_sym_607 _
  have h_step_3873 : aux_sym_297 (fun o => ((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ (β o)) ≤
      (sc.T ^ 4)⁻¹ := by
    rw [AuxNs325.sum_eq_of_finset_lem_107 (W := β) (AuxNs325.aux_sym_9630 hX.1 hβ
      (fun x d => ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d)) hβ (s := Finset.univ)
      (fun _ => Finset.mem_univ _)]
    calc ∑ d, aux_sym_297 (fun o => (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ (β o)) ∧ β o = d)
        = ∑ d, aux_sym_297 (fun o => ((X o + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ d) *
            aux_sym_297 (fun o => β o = d) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← AuxNs325.aux_eq_lem_13949 h_step_14973 (fun x => ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d) d]
          congr 1
          funext o
          apply propext
          constructor
          · rintro ⟨h, h'⟩; subst h'; exact ⟨h, rfl⟩
          · rintro ⟨h, h'⟩; subst h'; exact ⟨h, rfl⟩
      _ ≤ ∑ d, (sc.T ^ 4)⁻¹ * aux_sym_297 (fun o => β o = d) := by
          refine Finset.sum_le_sum fun d _ => ?_
          exact mul_le_mul_of_nonneg_right (h_step_45713 d) (AuxNs325.aux_sym_9130 _)
      _ = (sc.T ^ 4)⁻¹ * ∑ d, aux_sym_297 (fun o => β o = d) := by rw [Finset.mul_sum]
      _ ≤ (sc.T ^ 4)⁻¹ * 1 := mul_le_mul_of_nonneg_left h_step_39682 (by positivity)
      _ = (sc.T ^ 4)⁻¹ := mul_one _
  have hp : aux_sym_297 (fun o => β' o ≠ c₀) ≤ (sc.T ^ 4)⁻¹ := by
    refine le_trans (AuxNs325.aux_le_lem_3747 fun o h => ?_) h_step_3873
    intro heq
    apply h
    apply Subtype.ext
    show aux_sym_1850 B o - aux_sym_1850 B' o = 0
    simp only [aux_sym_1850, hno o heq, sub_self]
  have hH := log_card_le_lem_33 h_step_409 c₀
  have hp0 : 0 ≤ aux_sym_297 (fun o => β' o ≠ c₀) := AuxNs325.aux_sym_9130 _
  set x : ℝ := (sc.T ^ 4)⁻¹ with hx
  have hx0 : 0 < x := by positivity
  clear_value x
  have h_step_17829 : sc.T * x = (sc.T ^ 3)⁻¹ := by
    rw [hx, show sc.T ^ 4 = sc.T * sc.T ^ 3 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ aux_sym_4786.ne', one_mul]
  have hx12 : x ≤ 2⁻¹ := by
    rw [hx]
    have : (2 : ℝ) ≤ sc.T ^ 4 := by
      have := le_self_pow₀ aux_sym_9572 (by norm_num : (4 : ℕ) ≠ 0); linarith
    have h2 : (sc.T ^ 4)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
    exact h2
  have h_step_24100 : Real.binEntropy (aux_sym_297 fun o => β' o ≠ c₀) ≤ Real.binEntropy x :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨hx0.le, hx12⟩ hp
  have h_step_45389 : Real.binEntropy x ≤ 4 * sc.T * x + x := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    show -x * Real.log x + -(1 - x) * Real.log (1 - x) ≤ 4 * sc.T * x + x
    have e1 : -x * Real.log x = x * Real.log x⁻¹ := by rw [Real.log_inv, mul_neg, neg_mul]
    have aux_sym_7858 : -(1 - x) * Real.log (1 - x) = (1 - x) * Real.log (1 - x)⁻¹ := by
      rw [Real.log_inv, mul_neg, neg_mul]
    rw [e1, aux_sym_7858]
    have aux_sym_2961 : Real.log x⁻¹ ≤ 4 * sc.T := by
      rw [hx, inv_inv, Real.log_pow]
      have := Real.log_le_sub_one_of_pos aux_sym_4786
      push_cast; linarith
    have h1x : 0 < 1 - x := by linarith
    have aux_sym_7560 : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have e2 : (1 - x) * ((1 - x)⁻¹ - 1) = x := by field_simp; ring
    have a1 : x * Real.log x⁻¹ ≤ 4 * sc.T * x :=
      calc x * Real.log x⁻¹ ≤ x * (4 * sc.T) := mul_le_mul_of_nonneg_left aux_sym_2961 hx0.le
        _ = 4 * sc.T * x := by ring
    have a2 : (1 - x) * Real.log (1 - x)⁻¹ ≤ (1 - x) * ((1 - x)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left aux_sym_7560 h1x.le
    linarith
  have hcard : Real.log (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ))) ≤ 2 * sc.T := by
    have aux_sym_514 : (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) : ℝ) ≤ 2 * Q := by
      rw [Fintype.card_coe, Int.card_Ioo]
      exact_mod_cast (by omega : (((Q : ℤ) - -(Q : ℤ) - 1).toNat) ≤ 2 * Q)
    have hcpos : (0 : ℝ) < Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨c₀⟩
    have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hl := Real.log_le_log hcpos aux_sym_514
    rw [Real.log_mul (by norm_num) h_step_17208.ne'] at hl
    have h_step_11388 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have h_step_19766 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      have := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    linarith
  have hcard0 : 0 ≤ Real.log (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨c₀⟩)
  have aux_sym_7039 : (aux_sym_297 fun o => β' o ≠ c₀) * Real.log (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ))) ≤
      x * (2 * sc.T) := mul_le_mul hp hcard hcard0 hx0.le
  have h_step_39941 : H β' ≤ 7 * (sc.T ^ 3)⁻¹ := by
    have : H β' ≤ 6 * (sc.T * x) + x := by linarith
    have h_step_14262 : x ≤ sc.T * x := by nlinarith
    rw [h_step_17829] at this h_step_14262
    linarith
  set E : ℝ := aux_decl_302 sc 1 with hE
  have h_step_4308 : 0 < E := by rw [hE, aux_decl_302]; exact Real.rpow_pos_of_pos aux_sym_4786 _
  have aux_sym_2947 : sc.T⁻¹ ≤ E ^ 2 := by
    rw [hE, aux_decl_302, pow_one, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_41736 : 7 * (sc.T ^ 3)⁻¹ ≤ sc.T⁻¹ / 16 := by
    have h2 : (sc.T ^ 2)⁻¹ ≤ (112 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith [h_step_49552])
    have hTi : 0 < sc.T⁻¹ := inv_pos.mpr aux_sym_4786
    have e : (sc.T ^ 3)⁻¹ = sc.T⁻¹ * (sc.T ^ 2)⁻¹ := by rw [← mul_inv]; ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left h2 hTi.le
    have h4 : (112 : ℝ)⁻¹ = 1 / 112 := by norm_num
    rw [h4] at h3
    linarith
  have h_step_45991 : H β' ≤ (E / 4) ^ 2 := by
    have : (E / 4) ^ 2 = E ^ 2 / 16 := by ring
    linarith
  have hsq : Real.sqrt (H β') ≤ E / 4 := by
    calc Real.sqrt (H β') ≤ Real.sqrt ((E / 4) ^ 2) := Real.sqrt_le_sqrt h_step_45991
      _ = E / 4 := Real.sqrt_sq (by positivity)
  have hHT : H β' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
    have h2 : 7 * (sc.T ^ 3)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos aux_sym_4786 3)]; have := le_self_pow₀ aux_sym_9572 (by norm_num : (3 : ℕ) ≠ 0); linarith
    linarith
  have key := dist_le_of_zmod_log_lem_12 hT h_step_49029 J (β := β') (fun z => (z : ℤ)) h_step_53770 h_step_11954 h_step_409 hHT (fun o => rfl)
  linarith
end aux_sym_10207.aux_sym_7357.AuxNs3961
