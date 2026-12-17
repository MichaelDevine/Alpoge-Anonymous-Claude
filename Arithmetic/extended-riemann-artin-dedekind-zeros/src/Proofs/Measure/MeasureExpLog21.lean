module
public import Proofs.Finset.ExpLogNnreal7
public import Proofs.General.LogNnreal3
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Metric.ZmodDistLogEq7
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasurableMeasureIntegrable100
public import Proofs.Finset.ExpLogNnrealEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5028

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs200.AuxNs386 aux_sym_10207.AuxNs200.AuxNs5531

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}

def auxDef_2774 (β : ℝ) (r h₀ N₂ : ℕ) (Φ : Type) :
    (Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1) ≃ (aux_sym_4585 Φ β r × Fin N₂) × Fin (2 ^ h₀) where
  toFun a := ((((a.1.2.1, Fin.rev a.2), (AuxStruct21.auxDef_6018 β r h₀ a.1.1).1), a.1.2.2), (AuxStruct21.auxDef_6018 β r h₀ a.1.1).2)
  invFun x := (((AuxStruct21.auxDef_6018 β r h₀).symm (x.1.1.2, x.2), (x.1.1.1.1, x.1.2)), Fin.rev x.1.1.1.2)
  left_inv a := by
    obtain ⟨⟨t, φ, n⟩, s⟩ := a
    simp
  right_inv x := by
    obtain ⟨⟨⟨⟨φ, i⟩, l⟩, n⟩, lv⟩ := x
    simp

theorem aux_lem_15340 (hN : aux_sym_25 h η β r k₀) {h₀ N₂ : ℕ}
    (a : (Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) :
    nnrealDef_14 h₀ (fun p : aux_sym_4585 Φ β r × Fin N₂ => auxDef_13411 (β := β) h η p.1) (auxDef_2774 β r h₀ N₂ Φ a) =
      AuxNs5455.auxDef_4878 r (fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂) => AuxStruct21.auxDef_2240 η β r h₀ t.1) a := by
  obtain ⟨⟨t, φ, n⟩, s⟩ := a
  show nnrealDef_14 h₀ (auxDef_13411 (Φ := Φ) (β := β) (r := r) h η)
      (((φ, Fin.rev s), (AuxStruct21.auxDef_6018 β r h₀ t).1), (AuxStruct21.auxDef_6018 β r h₀ t).2) = _
  rw [aux_lem_25134 hN φ (Fin.rev s) (AuxStruct21.auxDef_6018 β r h₀ t).1 (AuxStruct21.auxDef_6018 β r h₀ t).2]
  unfold AuxNs5455.auxDef_4878 AuxNs5455.auxDef_13315 AuxStruct21.auxDef_2240
  congr 1
  funext k
  have hs := s.isLt
  simp only [Prod.mk.eta, Fin.val_rev]
  omega

theorem exp_le_lem_22 {η : ℝ} (hη : 0 < η) (h_step_21851 : η ≤ 1 / 20) :
    Real.exp ((AuxNs5455.logDef_54 η : ℝ) * η) ≤ 2 := by
  have h1 : ((AuxNs5455.logDef_54 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    unfold AuxNs5455.logDef_54
    exact Int.ceil_lt_add_one _
  have h2 : (AuxNs5455.logDef_54 η : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η < 1 / (1 - η) := Real.exp_bound_div_one_sub_of_interval' hη (by linarith)
  have h4 : 1 / (1 - η) ≤ 20 / 19 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - η)]
    linarith
  have h5 : Real.exp ((AuxNs5455.logDef_54 η : ℝ) * η) ≤ 1.8 * Real.exp η := by
    calc Real.exp ((AuxNs5455.logDef_54 η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 h2.le
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have h_step_36220 : (1.8 : ℝ) = 9 / 5 := by norm_num
  rw [h_step_36220] at h5
  linarith

theorem exp_le_lem_214 {η : ℝ} (hη : 0 < η) (k : ℤ) : 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) :=
  sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))

theorem aux_le_lem_1216 (P : aux_sym_2427) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₁ : ℤ) : 0 ≤ aux_sym_2427.wt P η m 0 k₁ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (P _ k).2 (exp_le_lem_214 hη k)

theorem aux_le_lem_8589 {P : aux_sym_2427} (hP : ∀ j k, P j k ≤ 1) {η : ℝ} (hη : 0 < η) (h_step_21851 : η ≤ 1 / 20) (m : ℕ) :
    aux_sym_2427.wt P η m 0 (AuxNs5455.logDef_54 η) ≤ m := by
  have hK : (0 : ℤ) ≤ AuxNs5455.logDef_54 η := by
    unfold AuxNs5455.logDef_54
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have h1 : aux_sym_2427.wt P η m 0 (AuxNs5455.logDef_54 η) ≤ ∑ _j ∈ Finset.range m, ∑ k ∈ Finset.Ico (0 : ℤ) (AuxNs5455.logDef_54 η),
      (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    unfold aux_sym_2427.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have h' : (P j k : ℝ) ≤ 1 := by exact_mod_cast hP j k
    exact mul_le_of_le_one_left (exp_le_lem_214 hη k) h'
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, AuxNs214.AuxNs2327.AuxStruct177.exp_finset_eq_lem_2 η _ hK] at h1
  have h2 := exp_le_lem_22 hη h_step_21851
  nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    (by linarith : (0 : ℝ) ≤ 2 - Real.exp ((AuxNs5455.logDef_54 η : ℝ) * η))]

theorem aux_nonempty_lem_38 (hN : aux_sym_25 h η β r k₀) {h₀ N₂ e : ℕ} {D R o ε : ℝ}
    (s : AuxStruct23 w sc h η (nnrealDef_14 h₀ fun p : aux_sym_4585 Φ β r × Fin N₂ => auxDef_13411 (β := β) h η p.1) (fun _ => 2 ^ e) D R o ε) :
    Nonempty (AuxStruct23 w sc h η (AuxNs5455.auxDef_4878 r fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂) => AuxStruct21.auxDef_2240 η β r h₀ t.1)
      (fun _ => 2 ^ e) D R o ε) := by
  obtain ⟨s', -⟩ := aux_exists_lem_107 (auxDef_2774 β r h₀ N₂ Φ) s
  obtain ⟨s'', -⟩ := AuxStruct23.aux_eq_lem_14791 (funext fun a => aux_lem_15340 hN a) s'
  exact ⟨s''⟩

theorem aux_le_lem_805 (hN : aux_sym_25 h η β r k₀) {h₀ N₂ : ℕ} (α : (Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) :
    (AuxNs5455.auxDef_4878 r (fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂) => AuxStruct21.auxDef_2240 η β r h₀ t.1) α).AuxNs149 r 0
        (AuxNs5455.logDef_54 η) ∧
      0 ≤ aux_sym_2427.wt (AuxNs5455.auxDef_4878 r (fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂) => AuxStruct21.auxDef_2240 η β r h₀ t.1) α) η r 0
        (AuxNs5455.logDef_54 η) ∧
      aux_sym_2427.wt (AuxNs5455.auxDef_4878 r (fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂) => AuxStruct21.auxDef_2240 η β r h₀ t.1) α) η r 0
        (AuxNs5455.logDef_54 η) ≤ r := by
  have hη := hN.fld_2681
  have h_step_21851 : η ≤ 1 / 20 := by
    have := hN.fld_1681
    have := hN.fld_1526
    linarith
  have h_step_6258 : (AuxNs5455.auxDef_4878 r (fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂) => AuxStruct21.auxDef_2240 η β r h₀ t.1) α).AuxNs149 r 0
      (AuxNs5455.logDef_54 η) := by
    have h := aux_lem_27489 h₀ (P := fun p : aux_sym_4585 Φ β r × Fin N₂ => auxDef_13411 (β := β) h η p.1)
      (fun p => aux_lem_15050 hN p.1) (auxDef_2774 β r h₀ N₂ Φ α)
    rwa [aux_lem_15340 hN α] at h
  exact ⟨h_step_6258, aux_le_lem_1216 _ hη r _, aux_le_lem_8589 h_step_6258.2.1 hη h_step_21851 r⟩

theorem card_sum_le_lem_6 (hN : aux_sym_25 h η β r k₀) {h₀ N₂ : ℕ} :
    (2 : ℝ) ^ h₀ * ∑ p : aux_sym_4585 Φ β r × Fin N₂, aux_sym_2427.wt (auxDef_13411 (β := β) h η p.1) η r 0 (AuxNs5455.logDef_54 η) ≤
      ∑ α : (Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
          aux_sym_2427.wt (AuxNs5455.auxDef_4878 r (fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂) => AuxStruct21.auxDef_2240 η β r h₀ t.1) α) η r 0
            (AuxNs5455.logDef_54 η) +
        r * Fintype.card (aux_sym_4585 Φ β r × Fin N₂) := by
  have hη := hN.fld_2681
  have h_step_21851 : η ≤ 1 / 20 := by
    have := hN.fld_1681
    have := hN.fld_1526
    linarith
  have hK : (0 : ℤ) ≤ AuxNs5455.logDef_54 η := by
    unfold AuxNs5455.logDef_54
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have hE := exp_le_lem_22 hη h_step_21851
  have h_step_19603 : ∀ p : aux_sym_4585 Φ β r × Fin N₂, (auxDef_13411 (β := β) h η p.1).AuxNs149 r 0 (AuxNs5455.logDef_54 η) :=
    fun p => aux_lem_15050 hN p.1
  have hP1 : ∀ p : aux_sym_4585 Φ β r × Fin N₂, ∀ j k, auxDef_13411 (β := β) h η p.1 j k ≤ 1 := fun p => (h_step_19603 p).2.1
  have aux_sym_5024 : ∀ p : aux_sym_4585 Φ β r × Fin N₂, (2 : ℝ) ^ h₀ * aux_sym_2427.wt (auxDef_13411 (β := β) h η p.1) η r 0 (AuxNs5455.logDef_54 η) ≤
      ∑ l : Fin (2 ^ h₀), aux_sym_2427.wt (nnrealDef_14 h₀ (fun p : aux_sym_4585 Φ β r × Fin N₂ => auxDef_13411 (β := β) h η p.1) (p, l)) η r 0
        (AuxNs5455.logDef_54 η) + r := by
    intro p
    have h1 := sum_eq_lem_375 h₀ (m := r) (k₀ := 0) (k₁ := AuxNs5455.logDef_54 η)
      (P := fun p : aux_sym_4585 Φ β r × Fin N₂ => auxDef_13411 (β := β) h η p.1) hP1 η p
    have h2 := exp_sum_le_lem_13 h₀ (P := fun p : aux_sym_4585 Φ β r × Fin N₂ => auxDef_13411 (β := β) h η p.1)
      h_step_19603 hη.le hK p
    simp only [Int.cast_zero, zero_mul, Real.exp_zero] at h2
    try dsimp only at h1 h2
    have h3 := mul_le_mul_of_nonneg_left (by linarith : Real.exp ((AuxNs5455.logDef_54 η : ℝ) * η) - 1 ≤ 1)
      (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    linarith
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => aux_sym_5024 p
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have e1 : ∑ x : (aux_sym_4585 Φ β r × Fin N₂) × Fin (2 ^ h₀),
        aux_sym_2427.wt (nnrealDef_14 h₀ (fun p : aux_sym_4585 Φ β r × Fin N₂ => auxDef_13411 (β := β) h η p.1) x) η r 0 (AuxNs5455.logDef_54 η) =
      ∑ p : aux_sym_4585 Φ β r × Fin N₂, ∑ l : Fin (2 ^ h₀),
        aux_sym_2427.wt (nnrealDef_14 h₀ (fun p : aux_sym_4585 Φ β r × Fin N₂ => auxDef_13411 (β := β) h η p.1) (p, l)) η r 0 (AuxNs5455.logDef_54 η) :=
    Fintype.sum_prod_type _
  have e2 : ∑ a : (Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        aux_sym_2427.wt (nnrealDef_14 h₀ (fun p : aux_sym_4585 Φ β r × Fin N₂ => auxDef_13411 (β := β) h η p.1) (auxDef_2774 β r h₀ N₂ Φ a)) η r 0
          (AuxNs5455.logDef_54 η) =
      ∑ x : (aux_sym_4585 Φ β r × Fin N₂) × Fin (2 ^ h₀),
        aux_sym_2427.wt (nnrealDef_14 h₀ (fun p : aux_sym_4585 Φ β r × Fin N₂ => auxDef_13411 (β := β) h η p.1) x) η r 0 (AuxNs5455.logDef_54 η) :=
    Equiv.sum_comp (auxDef_2774 β r h₀ N₂ Φ)
      (fun x => aux_sym_2427.wt (nnrealDef_14 h₀ (fun p : aux_sym_4585 Φ β r × Fin N₂ => auxDef_13411 (β := β) h η p.1) x) η r 0 (AuxNs5455.logDef_54 η))
  have aux_sym_7858 : ∑ a : (Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        aux_sym_2427.wt (nnrealDef_14 h₀ (fun p : aux_sym_4585 Φ β r × Fin N₂ => auxDef_13411 (β := β) h η p.1) (auxDef_2774 β r h₀ N₂ Φ a)) η r 0
          (AuxNs5455.logDef_54 η) =
      ∑ a : (Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        aux_sym_2427.wt (AuxNs5455.auxDef_4878 r (fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂) => AuxStruct21.auxDef_2240 η β r h₀ t.1) a) η r 0
          (AuxNs5455.logDef_54 η) :=
    Finset.sum_congr rfl fun a _ => by rw [aux_lem_15340 hN a]
  linarith

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5028
