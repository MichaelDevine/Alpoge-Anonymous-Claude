module

public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.ZMod.ZmodNnrealFinsetEqZero
public import Proofs.Measure.MeasureZmodDistLe13
public import Proofs.Measure.MeasurableMeasureIntegrableEq28
public import Proofs.Measure.MeasurableMeasureZmod49
public import Proofs.Measure.MeasureZmodFilter11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

def logCardDef_3 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {h_step_49424 Q₂ Q q₁ aux_sym_4692 : ℕ} [NeZero h_step_49424] [NeZero Q₂] [NeZero Q] [NeZero q₁] [NeZero aux_sym_4692],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q₂ ≤ h_step_49424 → h_step_38513 ≤ Real.log h_step_49424 → Real.log h_step_49424 + 10 * Real.log sc.T ≤ US →
    Real.log Q ≤ US → zc ≤ Real.log q₁ → Real.log q₁ ≤ z →
    ∀ J₂ : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc h_step_49424 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
      ∀ ζ : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc q₁ ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η), (∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x)) →
        ∀ (v : Fin 3) (A : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂) (B' : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q)
          (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692), AuxNs2909 (fun o => (A o, (B' o, Z o))) →
          aux_sym_2804 ((aux_sym_9018 (some (auxDef_8627 v)) Q₂ (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302)).Y A) ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ∧
            aux_sym_2804 ((aux_sym_9018 (some (auxDef_8627 v)) aux_sym_4692 (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)).Y Z) ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ∧
            aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (aux_sym_4585 Φ β r) : ℝ)

namespace MeasureZmodNs86

theorem card_sum_le_lem_67 {c : ℕ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 : ℕ} [NeZero aux_sym_3342]
    (hR : AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0)
    (J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)) :
    (∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)) ≤
      Θ * (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := by
  obtain ⟨X, Y, hXY, -⟩ := aux_sym_9833.AuxNs4253.aux_exists_lem_75 aux_sym_3342 aux_sym_3342
  have hX : AuxNs2909 X := aux_sym_4249.aux_sym_1256.AuxNs2909.aux_decl_90 hXY
  calc (∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η))
        ≤ ∑ _x : aux_sym_4585 Φ β r, Θ :=
        Finset.sum_le_sum fun x _ => (aux_sym_10207.aux_sym_7357.MeasurableMeasureNs100.log_le_of_zmod_nnreal_lem_2 (J x) hX).trans hR.env.log_fld_55
    _ = Θ * (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl


theorem eq_of_nnreal_lem_265 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : AuxStruct302 w Γ) :
    aux_sym_1607 (AuxStruct302.smul c y) = c * aux_sym_1607 y := by
  unfold aux_sym_1607
  split_ifs with h
  · exact aux_eq_lem_14871 _ _
  · simp

theorem aux_le_lem_6106 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] (y : AuxStruct302 w Γ) : 0 ≤ aux_sym_1607 y := by
  unfold aux_sym_1607
  split_ifs
  · exact aux_sym_6881 _
  · exact le_refl _

theorem aux_le_lem_2403 {w : aux_sym_9833.AuxNs1686} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q aux_sym_4692 : ℕ} [NeZero q]
    [NeZero aux_sym_4692] (v : Fin 3) (P : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q)) :
    aux_sym_1607 (aux_sym_9018 (β := β) (some (auxDef_8627 v)) aux_sym_4692 P) ≤ aux_sym_1607 P := by
  unfold aux_sym_9018
  rw [eq_of_nnreal_lem_265]
  have h1 := aux_sym_86.le_of_zmod_nnreal_lem_15 (q' := fun _ : aux_sym_4585 Φ β r => aux_sym_4692) (some (auxDef_8627 v)) (2 * r : ℝ≥0)
    (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) P)
  rw [eq_of_nnreal_lem_265] at h1
  by_cases hρ : (aux_sym_3513 β r : ℝ≥0) = 0
  · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
    exact aux_le_lem_6106 _
  · calc ((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) * aux_sym_1607 _ ≤ ((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) * ((aux_sym_3513 β r : ℝ≥0) * aux_sym_1607 P) :=
          mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
      _ = aux_sym_1607 P := by
          rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]

theorem sum_le_of_zmod_lem_7 {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ x, NeZero (q x)]
    (F : ∀ x, AuxStruct302 w (ZMod (q x))) (b : σ → ℝ) (aux_sym_989 : ∀ x, 0 ≤ b x)
    (hb : ∀ x (X : aux_sym_1797 → ZMod (q x)), AuxNs2909 X → aux_sym_2804 ((F x).Y X) ^ 2 ≤ b x) :
    aux_sym_1607 (AuxStruct302.aux_decl_151 F) ^ 2 ≤ ∑ x, b x := by
  have h_step_12408 : 0 ≤ ∑ x, b x := Finset.sum_nonneg fun x _ => aux_sym_989 x
  unfold aux_sym_1607
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (aux_iff_lem_1763 (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((F x).Y fun o => h.choose o x).aux_sym_181 = 0 ∧ aux_sym_34 (fun o => h.choose o x) ((F x).Y fun o => h.choose o x) :=
      fun x => ⟨(F x).mean _ (hU x), (F x).fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := aux_sym_2044 hI hx hx
    show aux_sym_2804 (aux_sym_4518 Finset.univ fun x => (F x).Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    exact Finset.sum_le_sum fun x _ => hb x _ (hU x)
  · simpa using h_step_12408

theorem aux_le_lem_3602 {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 1000 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have h_step_47979 : Θ ^ (1000 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have h_step_23845 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_23845]
          norm_num
      _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h_step_47979 (by norm_num)

theorem le_of_nnreal_lem_205 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ integralNnrealFinsetDef n a b := by
  unfold integralNnrealFinsetDef
  exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)

end MeasureZmodNs86

open MeasureZmodNs86 in
theorem aux_sym_5639 : logCardDef_3 := by
  refine ⟨1000, 101, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc h_step_49424 Q₂ Q q₁ aux_sym_4692 _ _ _ _ _ hN hR h_step_31429 aux_sym_2961 aux_sym_7560 h_step_27671 h_step_2231 h_step_20083
    J₂ ζ hζ v A B' Z hU
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hΘ : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := aux_le_lem_3602 aux_sym_9572 (le_refl _) hR.env.fld_1300
  have hu1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
  set M : ℝ := (Fintype.card (aux_sym_4585 Φ β r) : ℝ) with h_step_43575
  have aux_sym_7333 : 0 ≤ M := Nat.cast_nonneg _
  have h_step_8739 := card_sum_le_lem_67 hR J₂
  obtain ⟨hA, h_step_10233, -⟩ := aux_sym_3104.1 hU
  obtain ⟨hB', aux_sym_5944, -⟩ := aux_sym_3104.1 h_step_10233
  have h_step_14050 : sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ 1000)⁻¹ := hR.env.aux_sym_2272
    have h2 : (sc.T ^ 1000)⁻¹ ≤ sc.T⁻¹ :=
      inv_anti₀ aux_sym_4786 (le_self_pow₀ aux_sym_9572 (by norm_num))
    have h3 : sc.e * sc.T ≤ sc.T⁻¹ * sc.T := mul_le_mul_of_nonneg_right (h1.trans h2) aux_sym_4786.le
    rwa [inv_mul_cancel₀ aux_sym_4786.ne'] at h3
  have he0 : 0 ≤ sc.e := sc.aux_sym_1729.le
  set G := ∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)
    ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) with h_step_21613
  have h_step_38792 : ∀ t : ℝ, ∑ x : aux_sym_4585 Φ β r, (integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)
      ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) + t) = G + M * t := by
    intro t
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_50085 : Θ * M ≤ sc.T ^ (1 / 1000 : ℝ) * M := mul_le_mul_of_nonneg_right hΘ aux_sym_7333
  refine ⟨?_, ?_, ?_⟩
  · rw [← aux_eq_lem_14495 _ A hA]
    refine le_trans (pow_le_pow_left₀ (aux_le_lem_6106 _) (aux_le_lem_2403 v _) 2) ?_
    refine le_trans (sum_le_of_zmod_lem_7 (fun x => (J₂ x).toAuxStruct96.toAuxStruct302)
      (fun x => integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) +
        100 * sc.e * sc.T) (fun x => add_nonneg (le_of_nnreal_lem_205 _ _ _) (by positivity))
      (fun x X hX => sub_le_iff_le_add'.1 (abs_le.1 ((J₂ x).le_of_nnreal_lem_24 w hX)).2)) ?_
    rw [h_step_38792]
    nlinarith
  · rw [← aux_eq_lem_14495 _ Z aux_sym_5944]
    refine le_trans (pow_le_pow_left₀ (aux_le_lem_6106 _) (aux_le_lem_2403 v _) 2) ?_
    refine le_trans (sum_le_of_zmod_lem_7 (fun x => (ζ x).toAuxStruct302)
      (fun x => integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) +
        1 / sc.T) (fun x => add_nonneg (le_of_nnreal_lem_205 _ _ _) (by positivity))
      (fun x X hX => sub_le_iff_le_add'.1 (abs_le.1 ((hζ x).aux_sym_9005 _ hX)).2)) ?_
    rw [h_step_38792]
    have h_step_53592 : 1 / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; exact aux_sym_9572
    nlinarith
  · have h1 := aux_eq_lem_12804 (W := w.A.toAuxStruct53) hB'.1
    rw [AuxNs2909.H hB', Fintype.card_pi] at h1
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ] at h1
    rw [Nat.cast_pow, Real.log_pow] at h1
    rw [h1]
    have hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_27671.trans hR.fld_2164
    have h2 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * Real.log Q ≤ M * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hQ aux_sym_7333
    nlinarith

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682
