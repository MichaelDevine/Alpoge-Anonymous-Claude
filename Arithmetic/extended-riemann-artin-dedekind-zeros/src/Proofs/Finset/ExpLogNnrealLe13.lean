module

public import Proofs.General.LogNnreal3
public import Proofs.Finset.NnrealFinsetCardEq4
public import Proofs.Measure.MeasureExpLog20
public import Proofs.Finset.ExpLogNnrealEq4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxStruct21

open aux_sym_9833 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs200.AuxNs5531 aux_sym_10207.ExpLogNs40

open Classical

theorem aux_le_lem_3826 (η β : ℝ) (r h₀ : ℕ) (t : Fin (aux_decl_913 β r h₀)) (k : ℤ) : auxDef_2240 η β r h₀ t k ≤ r :=
  aux_le_lem_4099 η β r h₀ _ k

theorem aux_lem_19346 {η β : ℝ} {r h₀ : ℕ} {x : Fin (aux_sym_637 β r + 1) × Fin (2 ^ h₀)} {k : ℤ}
    (hk : nnrealFinsetCardDef_2 η β r h₀ x k ≠ 0) : expDef_20 1 η β k := by
  by_contra hI
  apply hk
  unfold nnrealFinsetCardDef_2
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ν _
  simp [aux_sym_8100, hI]

private lemma log_le_lem_14 {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    Real.log (7 / 5 * (1 + β)) - Real.log (7 / 5 * (1 - β)) ≤ 3 * β := by
  rw [Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + β by linarith)
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - β by linarith)
  have h3 : (1 - β)⁻¹ ≤ 1 + 2 * β := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem aux_lem_16618 {η β : ℝ} {r h₀ : ℕ} (hη : 0 < η) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    AuxNs6111 η (auxDef_2240 η β r h₀) := by
  intro t k aux_sym_8036
  obtain ⟨hk, -, he, -⟩ := aux_le_lem_9191 one_pos hη (by linarith) (aux_lem_19346 (x := auxDef_6018 β r h₀ t) aux_sym_8036)
  exact ⟨hk.le, he.trans (by norm_num)⟩

theorem aux_le_lem_7211 {η β β₀ : ℝ} {r h₀ : ℕ} (hη : 0 < η) (hβ : 0 ≤ β) (hβ₀ : 3 * β ≤ β₀) (hβ' : β ≤ 1 / 500)
    (t : Fin (aux_decl_913 β r h₀)) (k : ℤ) (hk : auxDef_2240 η β r h₀ t k ≠ 0) :
    0 ≤ k - logDef_76 η β ∧ (k - logDef_76 η β + 1) * η ≤ β₀ := by
  have hI := aux_lem_19346 (x := auxDef_6018 β r h₀ t) hk
  simp only [expDef_20, aux_sym_9400, aux_sym_8062, one_mul, mul_one] at hI
  obtain ⟨h1, h2⟩ := hI
  have hP : (0 : ℝ) < 7 / 5 * (1 - β) := by nlinarith
  have h_step_50216 : Real.log (7 / 5 * (1 - β)) ≤ k * η := (Real.log_le_iff_le_exp hP).2 h1
  have aux_sym_6640 : ((k : ℝ) + 1) * η ≤ Real.log (7 / 5 * (1 + β)) :=
    (Real.le_log_iff_exp_le (by nlinarith)).2 h2
  have aux_sym_6142 : Real.log (7 / 5 * (1 - β)) ≤ logDef_76 η β * η := by
    have := Int.le_ceil (Real.log (7 / 5 * (1 - β)) / η)
    rw [div_le_iff₀ hη] at this
    exact this
  have hle : logDef_76 η β ≤ k := by
    unfold logDef_76
    exact Int.ceil_le.2 ((div_le_iff₀ hη).2 h_step_50216)
  have aux_sym_5417 := log_le_lem_14 hβ hβ'
  refine ⟨by omega, ?_⟩
  nlinarith

theorem aux_le_lem_7519 {η β : ℝ} (hη : 0 < η) (hβ' : β ≤ 1 / 500) : 0 ≤ logDef_76 η β := by
  unfold logDef_76
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hη.le)

theorem aux_le_lem_848 {η β : ℝ} (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 100) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    |(logDef_76 η β : ℝ) * η| ≤ 1 := by
  have h0 := aux_le_lem_7519 hη hβ'
  have h_step_51736 : (0 : ℝ) ≤ logDef_76 η β := by exact_mod_cast h0
  have hc := Int.ceil_lt_add_one (Real.log (7 / 5 * (1 - β)) / η)
  have hc' : (logDef_76 η β : ℝ) * η < Real.log (7 / 5 * (1 - β)) + η := by
    have := mul_lt_mul_of_pos_right hc hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 5 * (1 - β) by nlinarith)
  rw [abs_le]
  constructor <;> nlinarith

private lemma finset_card_le_lem_19 (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy : y < n) :
    ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ ((Finset.univ.filter fun l : Fin n => ((l : ℕ) : ℝ) ≤ y).card : ℝ) := by
  have hfl : ⌊y⌋₊ < n := by
    have : (⌊y⌋₊ : ℝ) < n := (Nat.floor_le hy0).trans_lt hy
    exact_mod_cast this
  have hle : ⌊y⌋₊ + 1 ≤ n := hfl
  have key := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (⌊y⌋₊ + 1))))
    (t := Finset.univ.filter fun l : Fin n => ((l : ℕ) : ℝ) ≤ y) (Fin.castLE hle)
    (fun i _ => by
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have hi : (i : ℕ) ≤ ⌊y⌋₊ := Nat.lt_succ_iff.1 i.isLt
      simp only [Fin.val_castLE]
      exact (Nat.cast_le.2 hi).trans (Nat.floor_le hy0))
    (Fin.castLE_injective hle).injOn
  simp only [Finset.card_univ, Fintype.card_fin] at key
  exact_mod_cast key

private lemma aux_le_lem_6659 {η β : ℝ} {r h₀ : ℕ} (hN : aux_sym_25 1 η β r 0) (x : Fin (aux_sym_637 β r + 1) × Fin (2 ^ h₀))
    (hl : ((x.1 : ℕ) : ℝ) ≤ β * aux_sym_637 β r / 20) (aux_sym_6589 : ((x.2 : ℕ) : ℝ) + 1 ≤ β * 2 ^ h₀ / 70) {k : ℤ}
    (hk : 7 / 5 * (1 - β / 20) ≤ Real.exp (k * η))
    (hk' : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β / 20)) :
    β * r / 20 ≤ (nnrealFinsetCardDef_2 η β r h₀ x k : ℝ) := by
  have hβ := hN.fld_2271
  have hβ' := hN.fld_1526
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have hy0 : 0 ≤ β * r / 20 := by positivity
  have hylt : β * r / 20 < r := by nlinarith
  have hfl : ⌊β * r / 20⌋₊ < r := by
    have : (⌊β * r / 20⌋₊ : ℝ) < r := (Nat.floor_le hy0).trans_lt hylt
    exact_mod_cast this
  have hcard : ⌊β * r / 20⌋₊ + 1 ≤ nnrealFinsetCardDef_2 η β r h₀ x k := by
    unfold nnrealFinsetCardDef_2
    rw [← Finset.card_range (⌊β * r / 20⌋₊ + 1)]
    apply Finset.card_le_card
    intro ν hν
    rw [Finset.mem_range] at hν
    have h_step_54919 : (ν : ℝ) ≤ β * r / 20 := (Nat.cast_le.2 (Nat.lt_succ_iff.1 hν)).trans (Nat.floor_le hy0)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have aux_sym_1561 := le_of_exp_lem_28 (k := k) (l := (x.1 : ℕ)) (ν := ν) hN h_step_54919 hl
      (by unfold aux_sym_9400; linarith) (by unfold aux_sym_8062 aux_sym_9400; linarith)
    rw [← NNReal.coe_le_coe]
    push_cast
    have h2 : (0 : ℝ) ≤ 2 ^ h₀ := by positivity
    nlinarith
  have h1 : β * r / 20 < (⌊β * r / 20⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : ((⌊β * r / 20⌋₊ + 1 : ℕ) : ℝ) ≤ (nnrealFinsetCardDef_2 η β r h₀ x k : ℝ) := by exact_mod_cast hcard
  push_cast at h2
  linarith

private lemma sum_le_of_exp_lem_2 {η β : ℝ} {r h₀ : ℕ} (hN : aux_sym_25 1 η β r 0) (hh : 2 ≤ β * 2 ^ h₀ / 70) {k : ℤ}
    (hk : 7 / 5 * (1 - β / 20) ≤ Real.exp (k * η))
    (hk' : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β / 20)) :
    β ^ 3 * r / 112000 ≤ (∑ t, (auxDef_2240 η β r h₀ t k : ℝ)) / aux_decl_913 β r h₀ := by
  have hβ := hN.fld_2271
  have hβ' := hN.fld_1526
  have hsum : ∑ t, (auxDef_2240 η β r h₀ t k : ℝ) = ∑ x, (nnrealFinsetCardDef_2 η β r h₀ x k : ℝ) :=
    Equiv.sum_comp (auxDef_6018 β r h₀) (fun x => (nnrealFinsetCardDef_2 η β r h₀ x k : ℝ))
  rw [hsum]
  set n := aux_sym_637 β r with hn
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (0 : ℝ) < 2 ^ h₀ := by positivity
  set A := Finset.univ.filter fun l : Fin (n + 1) => ((l : ℕ) : ℝ) ≤ β * n / 20 with hA
  set B := Finset.univ.filter fun v : Fin (2 ^ h₀) => ((v : ℕ) : ℝ) ≤ β * 2 ^ h₀ / 70 - 1 with hB
  have h_step_54585 := finset_card_le_lem_19 (n + 1) (y := β * n / 20) (by positivity) (by push_cast; nlinarith)
  have h_step_30259 := finset_card_le_lem_19 (2 ^ h₀) (y := β * 2 ^ h₀ / 70 - 1) (by linarith) (by push_cast; nlinarith)
  rw [← hA] at h_step_54585
  rw [← hB] at h_step_30259
  push_cast at h_step_54585 h_step_30259
  have hfA := Nat.lt_floor_add_one (β * n / 20)
  have h_step_28862 : (0 : ℝ) ≤ ⌊β * n / 20⌋₊ := Nat.cast_nonneg _
  have hfB := Nat.lt_floor_add_one (β * 2 ^ h₀ / 70 - 1)
  have hA' : β * (n + 1) / 40 ≤ (A.card : ℝ) := by nlinarith
  have hB' : β * 2 ^ h₀ / 140 ≤ (B.card : ℝ) := by nlinarith
  have hD : ∀ x ∈ A ×ˢ B, β * r / 20 ≤ (nnrealFinsetCardDef_2 η β r h₀ x k : ℝ) := fun x hx => by
    rw [Finset.mem_product] at hx
    have h1 := (Finset.mem_filter.1 hx.1).2
    have h2 := (Finset.mem_filter.1 hx.2).2
    exact aux_le_lem_6659 hN x h1 (by linarith) hk hk'
  have hS : ((A ×ˢ B).card : ℝ) * (β * r / 20) ≤ ∑ x, (nnrealFinsetCardDef_2 η β r h₀ x k : ℝ) := by
    calc ((A ×ˢ B).card : ℝ) * (β * r / 20) ≤ ∑ x ∈ A ×ˢ B, (nnrealFinsetCardDef_2 η β r h₀ x k : ℝ) := by
          have := Finset.card_nsmul_le_sum (A ×ˢ B) (fun x => (nnrealFinsetCardDef_2 η β r h₀ x k : ℝ)) (β * r / 20) hD
          simpa [nsmul_eq_mul] using this
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  rw [Finset.card_product] at hS
  push_cast at hS
  have hN' : (aux_decl_913 β r h₀ : ℝ) = (n + 1) * 2 ^ h₀ := by simp only [aux_decl_913]; push_cast; ring
  rw [hN', le_div_iff₀ (by positivity)]
  have hr0 : (0 : ℝ) ≤ β * r / 20 := by positivity
  calc β ^ 3 * r / 112000 * ((n + 1) * 2 ^ h₀)
        = (β * (n + 1) / 40) * (β * 2 ^ h₀ / 140) * (β * r / 20) := by ring
    _ ≤ (A.card : ℝ) * (B.card : ℝ) * (β * r / 20) := by gcongr
    _ ≤ _ := hS

theorem finset_sum_le_lem_55 : ∃ c : ℝ, 0 < c ∧ ∀ {η β₀ : ℝ} {r h₀ : ℕ}, 0 < β₀ → β₀ ≤ 1 / 100 → 0 < η →
    η ≤ β₀ ^ 2 / 10 ^ 6 → 10 ^ 6 / β₀ ≤ r → 10 ^ 6 / β₀ ≤ 2 ^ h₀ →
    c * β₀ ^ 4 * r ≤ η * ∑ k ∈ Finset.Ico (logDef_76 η (auxDef_8163 β₀)) (logDef_76 η (auxDef_8163 β₀) + ⌈β₀ / η⌉),
      (∑ t, (auxDef_2240 η (auxDef_8163 β₀) r h₀ t k : ℝ)) / aux_decl_913 (auxDef_8163 β₀) r h₀ := by
  refine ⟨1 / 10 ^ 10, by norm_num, ?_⟩
  intro η β₀ r h₀ h0 h1 hη aux_sym_600 hr hh
  have hb1 : β₀ / 5 ≤ auxDef_8163 β₀ := le_min (by linarith) (by linarith)
  have hb2 : 3 * auxDef_8163 β₀ ≤ β₀ := by
    have := min_le_left (β₀ / 3) (1 / 500)
    unfold auxDef_8163
    linarith
  have h_step_52102 : auxDef_8163 β₀ ≤ 1 / 500 := min_le_right _ _
  set β := auxDef_8163 β₀ with h_step_28129
  have hβ : 0 < β := by linarith
  have hsq : β₀ ^ 2 ≤ β₀ / 100 := by nlinarith
  have h_step_18742 : η ≤ β / 100 := by linarith
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ 10 ^ 6 / β₀ := (one_le_div h0).2 (by linarith)
    exact_mod_cast this.trans hr
  have hN : aux_sym_25 1 η β r 0 := ⟨one_pos, hβ, by linarith, hη, h_step_18742, hr1, le_rfl⟩
  have h_step_269 : 2 ≤ β * 2 ^ h₀ / 70 := by
    have aux_sym_10106 : 10 ^ 6 ≤ β₀ * (2 : ℝ) ^ h₀ := by
      rw [div_le_iff₀ h0] at hh
      linarith
    have := mul_le_mul_of_nonneg_right hb1 (show (0 : ℝ) ≤ 2 ^ h₀ by positivity)
    nlinarith
  set x := β / 20 with hx
  have hx0 : 0 < x := by positivity
  have h_step_55359 : x ≤ 1 / 10000 := by linarith
  set AuxStruct291 := Real.log (7 / 5 * (1 - x)) with h_step_20551
  set aux_sym_1288 := Real.log (7 / 5 * (1 + x)) with h_step_47151
  set h_step_43083 := Real.log (7 / 5 * (1 - β)) with h_step_14704
  set aux_sym_5336 : ℤ := ⌈AuxStruct291 / η⌉ with aux_sym_6640
  set m : ℕ := ⌊β / 40 / η⌋₊ with hm
  set aux_sym_5270 := logDef_76 η β with aux_sym_6142
  have h_step_20368 : AuxStruct291 + 3 * β / 40 ≤ aux_sym_1288 := by
    rw [h_step_20551, h_step_47151, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have e1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + x by linarith)
    have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith)
    have aux_sym_7858 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have h_step_42862 : AuxStruct291 ≤ h_step_43083 + 2 * β := by
    rw [h_step_20551, h_step_14704, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have e1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - β by linarith)
    have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith)
    have aux_sym_7858 : (1 - β)⁻¹ ≤ 1 + 2 * β := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have h_step_8193 : AuxStruct291 ≤ aux_sym_5336 * η := by
    have := Int.le_ceil (AuxStruct291 / η)
    rwa [div_le_iff₀ hη] at this
  have h_step_3200 : (aux_sym_5336 : ℝ) * η < AuxStruct291 + η := by
    have := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (AuxStruct291 / η)) hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h_step_49110 : h_step_43083 ≤ aux_sym_5270 * η := by
    have := Int.le_ceil (h_step_43083 / η)
    rwa [div_le_iff₀ hη] at this
  have h_step_694 : (m : ℝ) * η ≤ β / 40 := (le_div_iff₀ hη).1 (Nat.floor_le (by positivity))
  have h_step_19958 : β / 40 - η ≤ (m : ℝ) * η := by
    have := Nat.sub_one_lt_floor (β / 40 / η)
    have := mul_lt_mul_of_pos_right this hη
    rw [sub_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    linarith
  have h_step_37288 : aux_sym_5270 ≤ aux_sym_5336 := by
    rw [aux_sym_6142, aux_sym_6640]
    unfold logDef_76
    exact Int.ceil_mono ((div_le_div_iff_of_pos_right hη).2
      (Real.log_le_log (by linarith) (by linarith)))
  have aux_sym_9899 : aux_sym_5336 + m ≤ aux_sym_5270 + ⌈β₀ / η⌉ := by
    have aux_sym_8919 : ((aux_sym_5336 + m - aux_sym_5270 : ℤ) : ℝ) ≤ β₀ / η := by
      rw [le_div_iff₀ hη]
      push_cast
      rw [sub_mul, add_mul]
      linarith
    have := aux_sym_8919.trans (Int.le_ceil (β₀ / η))
    have : aux_sym_5336 + m - aux_sym_5270 ≤ ⌈β₀ / η⌉ := by exact_mod_cast this
    omega
  have hsub : Finset.Ico aux_sym_5336 (aux_sym_5336 + m) ⊆ Finset.Ico aux_sym_5270 (aux_sym_5270 + ⌈β₀ / η⌉) := Finset.Ico_subset_Ico h_step_37288 aux_sym_9899
  have hT : ∀ k ∈ Finset.Ico aux_sym_5336 (aux_sym_5336 + m),
      β ^ 3 * r / 112000 ≤ (∑ t, (auxDef_2240 η β r h₀ t k : ℝ)) / aux_decl_913 β r h₀ := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have h_step_20869 : (aux_sym_5336 : ℝ) ≤ k := by exact_mod_cast hk.1
    have h_step_22148 : (k : ℝ) + 1 ≤ aux_sym_5336 + m := by
      have : k + 1 ≤ aux_sym_5336 + m := hk.2
      exact_mod_cast this
    refine sum_le_of_exp_lem_2 hN h_step_269 ?_ ?_
    · refine (Real.log_le_iff_le_exp (by linarith)).1 ?_
      have := mul_le_mul_of_nonneg_right h_step_20869 hη.le
      linarith
    · refine (Real.le_log_iff_exp_le (by linarith)).1 ?_
      have := mul_le_mul_of_nonneg_right h_step_22148 hη.le
      rw [add_mul] at this
      linarith
  have hS1 := Finset.card_nsmul_le_sum _ _ _ hT
  rw [Int.card_Ico, show aux_sym_5336 + (m : ℤ) - aux_sym_5336 = m by ring, Int.toNat_natCast, nsmul_eq_mul] at hS1
  have hS2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k => (∑ t, (auxDef_2240 η β r h₀ t k : ℝ)) / aux_decl_913 β r h₀) (fun _ _ _ => by positivity)
  have hS := hS1.trans hS2
  have hB : 0 ≤ β ^ 3 * r / 112000 := by positivity
  have h4 : (β₀ / 5) ^ 4 ≤ β ^ 4 := pow_le_pow_left₀ (by positivity) hb1 4
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_31270 := mul_le_mul_of_nonneg_right h4 hr0
  calc 1 / 10 ^ 10 * β₀ ^ 4 * r ≤ (3 * β / 200) * (β ^ 3 * r / 112000) := by nlinarith
    _ ≤ ((m : ℝ) * η) * (β ^ 3 * r / 112000) := mul_le_mul_of_nonneg_right (by linarith) hB
    _ = η * ((m : ℝ) * (β ^ 3 * r / 112000)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hη.le

theorem aux_le_lem_9756 {β₀ : ℝ} (h0 : 0 < β₀) (h1 : β₀ ≤ 1 / 100) :
    β₀ / 5 ≤ auxDef_8163 β₀ ∧ 3 * auxDef_8163 β₀ ≤ β₀ ∧ auxDef_8163 β₀ ≤ 1 / 500 := by
  unfold auxDef_8163
  refine ⟨le_min (by linarith) (by linarith), ?_, min_le_right _ _⟩
  have := min_le_left (β₀ / 3) (1 / 500)
  linarith

end aux_sym_10207.AuxNs200.AuxStruct21
