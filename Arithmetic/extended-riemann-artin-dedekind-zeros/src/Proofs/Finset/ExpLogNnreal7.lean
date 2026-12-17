module
public import Proofs.Measure.MeasureLogSqrtDefs
public import Proofs.Finset.NnrealFinsetCard17
public import Proofs.General.Nnreal36
public import Proofs.Measure.MeasureExpLog20
public import Proofs.Finset.ExpLogNnrealLe10
public import Proofs.Measure.MeasureZmodEventuallyEq6
public import Proofs.Finset.NnrealFinsetCardEq4
public import Proofs.Finset.ExpLogNnreal11
public import Proofs.Finset.NnrealFinsetCardIff2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs6208

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs200 aux_sym_10207.AuxNs200.AuxNs386 aux_sym_10207.AuxNs200.AuxNs5531

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem aux_lem_25254 {P : aux_sym_2427} {m : ℕ} {a b a' b' : ℤ} (hP : P.AuxNs149 m a b)
    (hs : ∀ j k, P j k ≠ 0 → a' ≤ k ∧ k < b') : P.AuxNs149 m a' b' :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hs⟩

theorem aux_lem_22355 {P : aux_sym_2427} {m : ℕ} {a b a' b' : ℤ} (hP : P.AuxNs149 m a b) (ha : a' ≤ a) (hb : b ≤ b') :
    P.AuxNs149 m a' b' :=
  aux_lem_25254 hP fun j k aux_sym_8036 => ⟨ha.trans (hP.2.2.2 j k aux_sym_8036).1, lt_of_lt_of_le (hP.2.2.2 j k aux_sym_8036).2 hb⟩

theorem aux_le_lem_10460 (hη : 0 < η) : AuxNs5455.logDef_54 η ≤ logDef_79 η := by
  unfold AuxNs5455.logDef_54 logDef_79
  exact Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) hη.le)

theorem lt_of_exp_lem_4 (hη : 0 < η) {k : ℤ} (he : Real.exp ((k + 1) * η) ≤ 8 / 5) : k < AuxNs5455.logDef_54 η := by
  have h_step_25985 : (8 / 5 : ℝ) < 1.8 := by norm_num
  have h_step_36220 : Real.exp ((k + 1) * η) < Real.exp (Real.log 1.8) := by
    rw [Real.exp_log (by norm_num)]
    linarith
  have h3 : ((k : ℝ) + 1) * η < Real.log 1.8 := Real.exp_lt_exp.1 h_step_36220
  have h4 : (k : ℝ) < Real.log 1.8 / η := by
    rw [lt_div_iff₀ hη]
    linarith
  unfold AuxNs5455.logDef_54
  exact Int.lt_ceil.2 h4

theorem aux_le_lem_10221 (hη : 0 < η) {k : ℤ} (hk : AuxNs259.expDef_75 η k) : 0 ≤ k ∧ k < AuxNs5455.logDef_54 η := by
  obtain ⟨h1, h2⟩ := hk
  refine ⟨?_, lt_of_exp_lem_4 hη h2⟩
  have e : Real.exp 0 < Real.exp (k * η) := by
    rw [Real.exp_zero]
    linarith
  have e' : (0 : ℝ) < k * η := Real.exp_lt_exp.1 e
  have aux_sym_6142 : (0 : ℝ) < k := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact_mod_cast aux_sym_6142.le

theorem aux_le_lem_10224 (hN : aux_sym_25 h η β r k₀) {k : ℤ} (hk : expDef_20 h η β k) : 0 ≤ k ∧ k < AuxNs5455.logDef_54 η := by
  refine ⟨(AuxNs4322.aux_le_lem_9191 hN hk).1.1, ?_⟩
  have hh := hN.h_pos
  have hη := hN.fld_2681
  have hβ' := hN.fld_1526
  have h2 := hk.2
  unfold aux_sym_9400 aux_sym_8062 at h2
  have hb := mul_le_mul_of_nonneg_left hβ' hh.le
  have e1 : h * Real.exp ((k + 1) * η) ≤ h * (8 / 5) := by nlinarith
  exact lt_of_exp_lem_4 hη (le_of_mul_le_mul_left e1 hh)

theorem aux_eq_zero_lem_560 (hh : 0 < h) {ω : aux_sym_2427} {l j : ℕ} {k : ℤ} (h0 : ω j k = 0) : aux_sym_9073 h η β r ω l j k = 0 := by
  have hμ : 0 < aux_sym_8062 h η k := mul_pos hh (Real.exp_pos _)
  unfold aux_sym_9073 auxDef_14038 auxDef_8924
  rw [Real.toNNReal_eq_zero]
  simp only [h0, NNReal.coe_zero, NNReal.coe_mul, mul_zero, zero_mul, add_zero, zero_add, zero_div, sub_zero,
    zero_sub, min_eq_left hμ.le]
  rw [max_eq_left (by linarith)]
  simp

theorem aux_le_lem_9078 (i j : ℕ) (k : ℤ) : AuxNs259.aux_sym_165 r i j k ≤ 1 := by
  unfold AuxNs259.aux_sym_165
  rw [Real.toNNReal_le_one]
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  linarith

theorem eq_of_nnreal_lem_315 {a : ℝ≥0} {t : ℝ} (ht : 0 ≤ t) : Real.toNNReal ((a : ℝ) - t) = a - t.toNNReal := by
  apply NNReal.eq
  rw [Real.coe_toNNReal', NNReal.coe_sub_def, Real.coe_toNNReal _ ht]

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs6208

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs200.AuxNs386 aux_sym_10207.AuxNs200.AuxNs5531

open Classical

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {q q₁ : ℕ} [NeZero q] [NeZero q₁] {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {k₀ : ℤ}
  {D R o ν lo U δ δ₁ S Λ e : ℝ}

theorem aux_lem_20993 (hN : aux_sym_25 h η β r k₀)
    (hc : AuxNs259.AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e) (α : Φ × Fin (r + 1)) :
    (h_step_51540 α).AuxNs149 r 0 (AuxNs5455.logDef_54 η) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (by have := hN.fld_2639; omega)
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · have hs := hc.fld_1735 α j k
    have h0 : (0 : ℝ) ≤ h_step_51540 α (j + 1) k := (h_step_51540 α (j + 1) k).2
    have : ((h_step_51540 α (j + 1) k : ℝ)) ≤ h_step_51540 α j k := by nlinarith
    exact_mod_cast this
  · exact (hc.fld_497 α j k).trans (MeasureZmodNs44.aux_le_lem_8143 r η k₀ α.2 j k)
  · exact le_antisymm ((hc.fld_497 α j k).trans_eq ((AuxNs4322.aux_lem_29277 hN α.2).2.2.1 j k hj)) zero_le
  · by_cases hb : AuxNs259.expDef_75 η k
    · exact AuxNs6208.aux_le_lem_10221 hN.fld_2681 hb
    · exact absurd (hc.fld_2099 α j k hb) aux_sym_8036

theorem aux_lem_30289 (hN : aux_sym_25 h η β r k₀) (hω : ∀ α, (h_step_51540 α).AuxNs149 r 0 (AuxNs5455.logDef_54 η)) (x : aux_sym_4585 Φ β r) :
    (auxDef_6766 (β := β) h η h_step_51540 x).AuxNs149 r 0 (AuxNs5455.logDef_54 η) := by
  have h_step_6258 := aux_lem_12938 hN (AuxNs6208.aux_lem_22355 (hω x.1) hN.fld_2185 (AuxNs6208.aux_le_lem_10460 hN.fld_2681)) (Fin.is_le x.2)
  refine AuxNs6208.aux_lem_25254 h_step_6258 fun j k aux_sym_8036 => ?_
  by_cases h0 : h_step_51540 x.1 j k = 0
  · exact absurd (AuxNs6208.aux_eq_zero_lem_560 hN.h_pos h0) aux_sym_8036
  · exact (hω x.1).2.2.2 j k h0

theorem of_nnreal_lem_258 {σ : Type} {P : σ → aux_sym_2427} {m : ℕ} {k₁ k₂ : ℤ} (θ : ℝ≥0) (hP : ∀ x, (P x).AuxNs149 m k₁ k₂)
    (x : σ) : (nnrealDef_87 θ P x).AuxNs149 m k₁ k₂ := by
  obtain ⟨ha, h1, hz, hs⟩ := hP x
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · exact min_le_min_right θ (ha k hj)
  · exact (min_le_left _ _).trans (h1 j k)
  · show min (P x j k) θ = 0
    rw [hz j k hj]
    exact min_eq_left zero_le
  · refine hs j k fun h0 => aux_sym_8036 ?_
    show min (P x j k) θ = 0
    rw [h0]
    exact min_eq_left zero_le

theorem aux_lem_15050 (hN : aux_sym_25 h η β r k₀) (x : aux_sym_4585 Φ β r) :
    (auxDef_13411 (Φ := Φ) (β := β) (r := r) h η x).AuxNs149 r 0 (AuxNs5455.logDef_54 η) := by
  have h_step_6258 := aux_lem_3597 (Φ := Φ) hN.h_pos hN.fld_2681 hN.fld_2271 hN.fld_1526 hN.fld_2639 hN.fld_2185 x
  refine AuxNs6208.aux_lem_25254 h_step_6258 fun j k aux_sym_8036 => ?_
  by_cases hI : expDef_20 h η β k
  · exact AuxNs6208.aux_le_lem_10224 hN hI
  · exact absurd (show auxDef_13411 (Φ := Φ) (β := β) (r := r) h η x j k = 0 by
      unfold auxDef_13411 aux_sym_8100
      rw [if_neg hI]) aux_sym_8036

theorem aux_le_lem_2926 (hN : aux_sym_25 h η β r k₀) : 1 / 2 ≤ auxDef_7852 β r ∧ auxDef_7852 β r ≤ 1 := by
  have hβ := hN.fld_2271
  have hβ' := hN.fld_1526
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have hW : 60 * (r : ℝ) / β ≤ aux_sym_637 β r := Nat.le_ceil _
  have hW' : 1200 * (r : ℝ) ≤ aux_sym_637 β r := by
    have : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    linarith
  have hρ : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by
    unfold aux_sym_3513
    push_cast
    ring
  have h_step_30850 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have h_step_4685 : (0 : ℝ) < 3 * aux_sym_3513 β r := by
    rw [hρ]
    linarith
  unfold auxDef_7852
  constructor
  · rw [le_div_iff₀ h_step_4685, hρ]
    nlinarith [mul_le_mul_of_nonneg_right hβ' h_step_30850]
  · rw [div_le_one h_step_4685, hρ]
    nlinarith [mul_nonneg hβ.le h_step_30850]

theorem sum_lem_14 (hN : aux_sym_25 h η β r k₀) (h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427) :
    ∑ x : aux_sym_4585 Φ β r, aux_sym_2427.wt (auxDef_6766 (β := β) h η h_step_51540 x) η r 0 (AuxNs5455.logDef_54 η) =
      (∑ l, (nnrealDef_89 β r l : ℝ)) * ∑ α, aux_sym_2427.wt (h_step_51540 α) η r 0 (AuxNs5455.logDef_54 η) := by
  unfold aux_sym_2427.wt
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [auxDef_6766]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, sum_eq_lem_232 hN, ← Finset.sum_mul, mul_assoc]

theorem aux_eq_lem_14264 (hN : aux_sym_25 h η β r k₀)
    (hc : AuxNs259.AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e) (x : aux_sym_4585 Φ β r) (j : ℕ) (k : ℤ) :
    auxDef_6766 (β := β) h η h_step_51540 x j k - (auxDef_7852 β r).toNNReal = auxDef_13411 (Φ := Φ) (β := β) (r := r) h η x j k := by
  have hθ : 0 ≤ auxDef_7852 β r := le_trans (by norm_num) (aux_le_lem_2926 hN).1
  have e := (aux_eq_lem_7022 hN (ω := h_step_51540 x.1) (i := x.1.2)
    (fun j k => (hc.fld_497 x.1 j k).trans (MeasureZmodNs44.aux_le_lem_8143 r η k₀ x.1.2 j k))
    (fun j k hk => hc.fld_1798 x.1 j k hk) (Fin.is_le x.2) j k).1
  rw [AuxNs6208.eq_of_nnreal_lem_315 hθ] at e
  exact e

theorem aux_lem_7832 (hN : aux_sym_25 h η β r k₀) (x : aux_sym_4585 Φ β r) (j : ℕ) (k : ℤ) :
    auxDef_1082 (Φ := Φ) (β := β) (r := r) h η k₀ x j k - (auxDef_7852 β r).toNNReal =
      auxDef_13411 (Φ := Φ) (β := β) (r := r) h η x j k := by
  have hθ : 0 ≤ auxDef_7852 β r := le_trans (by norm_num) (aux_le_lem_2926 hN).1
  have e := (aux_eq_lem_7022 hN (ω := AuxNs259.aux_sym_165 r x.1.2) (i := x.1.2) (fun j k => AuxNs6208.aux_le_lem_9078 _ j k)
    (fun j k _ => rfl) (Fin.is_le x.2) j k).2
  rw [AuxNs6208.eq_of_nnreal_lem_315 hθ] at e
  exact e

theorem sum_lem_144 (hN : aux_sym_25 h η β r k₀)
    (hc : AuxNs259.AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e) :
    ∑ x : aux_sym_4585 Φ β r, aux_sym_2427.wt (nnrealDef_87 (auxDef_7852 β r).toNNReal (auxDef_6766 (β := β) h η h_step_51540) x) η r 0 (AuxNs5455.logDef_54 η) +
        ∑ x : aux_sym_4585 Φ β r, aux_sym_2427.wt (auxDef_13411 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (AuxNs5455.logDef_54 η) =
      ∑ x : aux_sym_4585 Φ β r, aux_sym_2427.wt (auxDef_6766 (β := β) h η h_step_51540 x) η r 0 (AuxNs5455.logDef_54 η) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold aux_sym_2427.wt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← add_mul, ← aux_eq_lem_14264 hN hc x j k]
  congr 1
  have : min (auxDef_6766 (β := β) h η h_step_51540 x j k) (auxDef_7852 β r).toNNReal +
      (auxDef_6766 (β := β) h η h_step_51540 x j k - (auxDef_7852 β r).toNNReal) = auxDef_6766 (β := β) h η h_step_51540 x j k := by
    rw [add_comm]
    exact tsub_add_min
  exact_mod_cast this

theorem log_eq_lem_45 (hN : aux_sym_25 h η β r k₀)
    (hc : AuxNs259.AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e) (α : Φ × Fin (r + 1)) :
    aux_sym_2427.wt (h_step_51540 α) η r 0 (AuxNs5455.logDef_54 η) = aux_sym_2427.wt (h_step_51540 α) η r 0 ⌈Real.log 1.9 / η⌉ := by
  unfold aux_sym_2427.wt
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : Finset.Ico 0 (AuxNs5455.logDef_54 η) ⊆ Finset.Ico 0 ⌈Real.log 1.9 / η⌉ :=
    Finset.Ico_subset_Ico le_rfl (Int.ceil_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by norm_num) (by norm_num)) hN.fld_2681.le))
  refine Finset.sum_subset hsub fun k hk hk' => ?_
  have hz : h_step_51540 α j k = 0 := by
    by_contra aux_sym_8036
    have := (aux_lem_20993 hN hc α).2.2.2 j k aux_sym_8036
    exact hk' (Finset.mem_Ico.2 ⟨this.1, this.2⟩)
  rw [hz]
  simp

theorem aux_le_lem_6234 {P : aux_sym_2427} {m : ℕ} (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 10 ^ 4) (hP : ∀ j k, P j k ≤ 1) :
    0 ≤ aux_sym_2427.wt P η m 0 (AuxNs5455.logDef_54 η) ∧ aux_sym_2427.wt P η m 0 (AuxNs5455.logDef_54 η) ≤ m := by
  refine ⟨Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _)
    (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))), ?_⟩
  exact AuxNs259.ExpLogNs26.aux_le_lem_978 P hP hη (le_of_le_of_eq aux_sym_600 (by norm_num)) m

theorem sum_le_lem_372 (hN : aux_sym_25 h η β r k₀) : ∑ l, (nnrealDef_89 β r l : ℝ) ≤ aux_sym_637 β r + 1 := by
  have h1 : ∀ l : Fin (aux_sym_637 β r + 1), (nnrealDef_89 β r l : ℝ) ≤ 1 := by
    intro l
    have hle : (aux_sym_637 β r - l + r : ℕ) ≤ aux_sym_3513 β r := by
      unfold aux_sym_3513
      omega
    have hle' : ((aux_sym_637 β r - l + r : ℕ) : ℝ≥0) ≤ (aux_sym_3513 β r : ℝ≥0) := by exact_mod_cast hle
    have hw : nnrealDef_89 β r l ≤ 1 := div_le_one_of_le₀ hle' zero_le
    exact_mod_cast hw
  calc ∑ l, (nnrealDef_89 β r l : ℝ) ≤ ∑ _l : Fin (aux_sym_637 β r + 1), (1 : ℝ) := Finset.sum_le_sum fun l _ => h1 l
    _ = aux_sym_637 β r + 1 := by simp

theorem aux_lem_25134 {h₀ : ℕ} (hN : aux_sym_25 h η β r k₀) (φ : Φ) (i : Fin (r + 1)) (l : Fin (aux_sym_637 β r + 1))
    (lv : Fin (2 ^ h₀)) :
    nnrealDef_14 h₀ (auxDef_13411 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), l), lv) =
      aux_sym_2427.aux_decl_583 (fun k => nnrealFinsetCardDef_2 η β r h₀ (l, lv) k - i) := by
  exact NnrealFinsetNs9.aux_lem_6898 hN φ i l lv

end aux_sym_10207.AuxNs200.AuxNs1625
