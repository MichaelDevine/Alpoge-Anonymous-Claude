module

public import Proofs.Finset.ExpLogNnrealLe13
public import Proofs.Metric.ZmodDistLogMem
public import Proofs.General.ExpLogSqrt5
public import Proofs.General.LogNnrealDefs3
public import Proofs.Measure.MeasureExpLogLe20
public import Proofs.Measure.MeasureLogSqrt21
public import Proofs.General.LogNnrealLe12
public import Proofs.General.LogNnrealLe3
public import Proofs.General.Nnreal32
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.General.LogLe47
public import Proofs.General.ExpLogSqrtLe8
public import Proofs.General.SqrtLe14
public import Proofs.General.AuxLeLemmas164
public import Proofs.General.ExpLogLe27
public import Proofs.Topology.EventuallyFilterExpLe5
public import Proofs.Finset.ExpLogNnrealEq5
public import Proofs.Finset.NnrealFinsetCardEq4
public import Proofs.Measure.MeasureZmodEventuallyEq6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxStruct21

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_lem_13 (hH : expNnrealDef_4) : ∃ (h_step_15061 : ℕ) (C₃ : ℝ), 0 < C₃ ∧ ∀ ce : ℕ, h_step_15061 ≤ ce →
    ∀ β₀ cr h_step_2797 : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → 0 < cr → 0 < h_step_2797 → ∃ C : ℝ, 0 < C ∧
    ∀ (ϑ C' A'' : ℝ) (cg : ℕ), 0 < ϑ → ∃ A₁ h₁ : ℝ, 20 ≤ A₁ ∧ 0 < h₁ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ),
    ∀ B : ℝ, ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₁) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] (h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427) (eq eq₁ G' : ℕ),
      cr * n ≤ r → r ≤ n → (Fintype.card Φ : ℝ) ≤ x ^ a → (G' : ℝ) ≤ C' * Real.log x →
      (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq → (eq : ℝ) ≤ 2 * n * Real.log x ^ 3 → eq₁ ≤ eq →
      (eq : ℝ) - eq₁ ≤ h_step_2797 * n →
    ∃ (h₀ M' h_step_2939 : ℕ), 1 ≤ M' ∧ ((aux_decl_913 (auxDef_8163 β₀) r h₀ * M' : ℕ) : ℝ) ≤ x ^ a' ∧
      10 ^ 6 / β₀ ≤ (2 : ℝ) ^ h₀ ∧ ((h_step_2939 + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 ∧
    ∀ (w : AuxNs1686) (sc : AuxStruct286) (h : ℝ), AuxNs4777.LogStruct9 ce c B x sc h → sc.n = n →
      (r + 1) * Real.log 5 + cg * Real.log sc.T ≤ ((h_step_2939 : ℝ) - 1) * Real.log 2 ∧
      ∀ (E D R o ν U δ δ₁ h_step_37101 : ℝ)
        (S : AuxNs5245 w sc h η (auxDef_8163 β₀) r Φ (2 ^ eq) (2 ^ eq₁) h_step_51540 ⌊Real.log (x ^ (-A₁)) / η⌋
          D R o ν (3 * n * Real.log sc.Y) U δ δ₁
          (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))))
        (ζ : ∀ α : Φ × Fin (r + 1), ZmodDistLogStruct2 w sc (2 ^ eq) ((h_step_51540 α).aux_sym_3831 h η)),
        0 ≤ E → E ≤ (n : ℝ) ^ 3 →
        D ≤ h * (∑ α, aux_sym_2427.wt (h_step_51540 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
          h_step_2797 * h * Fintype.card (Φ × Fin (r + 1)) * (E + n ^ 2) →
        R ≤ x * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) → o ≤ sc.T ^ (-(13 / 20 : ℝ)) →
        ν ≤ Real.sqrt (h_step_2797 * r * Fintype.card (Φ × Fin (r + 1))) →
        sc.T ^ (1 / 1000 : ℝ) / 8 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 4 →
        δ ≤ x ^ (-(A₁ / 4)) → δ₁ ≤ x ^ (-(A₁ / 4)) →
        (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) → h_step_37101 ≤ (n : ℝ) ^ (-C₃) + x ^ (-(A₁ / 3)) →
        aux_sym_7087 S.y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (h_step_37101 * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
        Nonempty (sqrtCardDef_2 w sc h η r (Λ := Fin (aux_decl_913 (auxDef_8163 β₀) r h₀) × Fin M')
          (fun α => auxDef_2240 η (auxDef_8163 β₀) r h₀ α.1) (fun s => h_step_2939 + (G' + 1) * s)
          (C * (E + n ^ 2 * Real.log n)) n (sc.T ^ (-(3 / 5 : ℝ))) (x ^ (-A''))) := by
  obtain ⟨h_step_42982, h_step_20953, hP⟩ := AuxNs1625.exp_log_le_lem_128 hH
  obtain ⟨h_step_26111, h_step_1186, aux_sym_5538, aux_sym_7773, hL⟩ := AuxNs1625.log_sqrt_le_lem_19 hH
  obtain ⟨h_step_17228, hF⟩ := AuxNs1625.aux_le_lem_7664 (max h_step_20953 h_step_1186 + 10 ^ 8)
  refine ⟨max h_step_42982 (max h_step_26111 h_step_17228), 3, by norm_num, fun ce hce β₀ cr h_step_2797 hβ₀ h_step_10314 h_step_36781 h_step_34606 => ?_⟩
  have h_step_10160 : h_step_42982 ≤ ce := le_trans (le_max_left _ _) hce
  have h_step_20370 : h_step_26111 ≤ ce := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce
  have h_step_20669 : h_step_17228 ≤ ce := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce
  have hβ : 0 < auxDef_8163 β₀ := lt_min (by linarith) (by norm_num)
  obtain ⟨CP, aux_sym_6792, h_step_5293, hP'⟩ := hP ce h_step_10160 (auxDef_8163 β₀) h_step_2797 hβ h_step_34606
  obtain ⟨aux_sym_9065, hL'⟩ := hL ce h_step_20370
  obtain ⟨cF, hF'⟩ := hF ce h_step_20669
  refine ⟨aux_sym_5538 * (CP + 1), by positivity, fun ϑ C' A'' cg aux_sym_4395 => ?_⟩
  set K : ℕ := max h_step_20953 h_step_1186 + 10 ^ 8 with hK
  set A : ℝ := |A''| + 4 with hA
  have aux_sym_9466 : 4 ≤ A := by have := abs_nonneg A''; linarith
  set A₁ : ℝ := 30 * A + 40 with hA₁
  refine ⟨A₁, K * (A₁ + 2) + 20 * A + 20, by linarith, by positivity, fun a => ?_⟩
  set b : ℝ := |a| + A₁ + 2 * A + 10 with hb
  set cS : ℕ := max aux_sym_6792 (max (aux_sym_9065 * 2100) (max cF cg)) + 1 with h_step_13127
  refine ⟨|a| + 10 + b * 10 ^ 7, cS * ⌈b⌉₊, fun B => ?_⟩
  obtain ⟨h_step_18804, h_step_35795, hS⟩ := AuxNs1625.log_le_lem_201 K cS ϑ (100 * (6 * A + 8)) B aux_sym_4395
    (le_trans (by norm_num) (Nat.le_add_left (10 ^ 8) _)) (Nat.le_add_left 1 _)
  set β : ℝ := auxDef_8163 β₀ with h_step_28129
  have h_step_35549 : β ≤ 1 / 500 := min_le_right _ _
  have h_step_6824 : β ≤ β₀ / 3 := min_le_left _ _
  have h_step_48520 : aux_sym_6792 ≤ cS := Nat.le_succ_of_le (le_max_left _ _)
  have aux_sym_10160 : aux_sym_9065 * 2100 ≤ cS := Nat.le_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
  have hcF : cF ≤ cS :=
    Nat.le_succ_of_le (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hcg : cg < cS :=
    Nat.lt_succ_of_le (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h_step_18798 : h_step_20953 ≤ K := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have h_step_17181 : h_step_1186 ≤ K := (le_max_right _ _).trans (Nat.le_add_right _ _)
  set Λ : ℝ := 10 ^ 6 / β₀ + 10 ^ 4 / β + 10 ^ 4 * (|B| + |C'| + h_step_2797 + CP + |a| + A + 1) with h_step_35466
  obtain ⟨x₁, hx₁, hN⟩ := EventuallyFilterNs7.log_le_lem_380 Λ ϑ (10 ^ 4 * (CP + 1)) aux_sym_4395
  refine ⟨max (max h_step_18804 x₁) 1, le_max_right _ _, fun x hx η hη aux_sym_600 n hn hn' r Φ _ _ _ h_step_51540 eq eq₁ G'
    h_step_3177 hrn hΦ hG' heq heq' h_step_12373 h_step_21753 => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hxS : h_step_18804 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  obtain ⟨h_step_4090, h_step_18886, h_step_15197, h_step_15482, h_step_4029⟩ :=
    hN x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
  have h_step_248 : 0 < 1 / β := one_div_pos.mpr hβ
  have h_step_44035 := div_pos (by norm_num : (0 : ℝ) < 10 ^ 4) hβ
  have h_step_294 := div_pos (by norm_num : (0 : ℝ) < 10 ^ 6) hβ₀
  have hB0 := abs_nonneg B
  have h_step_54855 := abs_nonneg C'
  have ha0 := abs_nonneg a
  have h_step_25591 : 10 ^ 6 / β₀ ≤ Λ := by
    rw [h_step_35466]; linarith only [h_step_44035, hB0, h_step_54855, ha0, h_step_34606, h_step_5293, aux_sym_9466]
  have h_step_5508 : 10 ^ 4 / β ≤ Λ := by
    rw [h_step_35466]; linarith only [h_step_294, hB0, h_step_54855, ha0, h_step_34606, h_step_5293, aux_sym_9466]
  have h_step_31695 : 10 ^ 4 * (|B| + |C'| + h_step_2797 + CP + |a| + A + 1) ≤ Λ := by
    rw [h_step_35466]; linarith only [h_step_44035, h_step_294]
  have h_step_15292 : 10 ^ 4 / β + 10 ^ 4 * (|B| + |C'| + h_step_2797 + CP + |a| + A + 1) ≤ Λ := by
    rw [h_step_35466]; linarith only [h_step_294]
  have h_step_56102 : 0 < 300 / β := div_pos (by norm_num) hβ
  have h_step_14704 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have aux_sym_2854 : 10 ^ 4 ≤ Real.log x := by linarith only [h_step_18886, h_step_31695, hB0, h_step_54855, ha0, h_step_34606, h_step_5293, aux_sym_9466]
  have h_step_28230 : 10 ^ 4 ≤ x := by linarith only [h_step_4090, h_step_31695, hB0, h_step_54855, ha0, h_step_34606, h_step_5293, aux_sym_9466]
  have hPL : 3 * |B| + |C'| + h_step_2797 + 300 / β + 30 ≤ Real.log x := by
    have h_step_1006 : 300 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [h_step_18886, h_step_15292, h_step_1006, hB0, h_step_54855, ha0, h_step_34606, h_step_5293, aux_sym_9466]
  have h_step_18680 : 62 / β ≤ x := by
    have : 62 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [this, h_step_5508, h_step_4090]
  have hxr : ∀ p : ℝ, 0 ≤ x ^ p := fun p => Real.rpow_nonneg hx0.le p
  have hxn : ∀ m : ℕ, x ^ (m : ℝ) = x ^ m := fun m => Real.rpow_natCast x m
  have hmono : ∀ p q : ℝ, p ≤ q → x ^ p ≤ x ^ q := fun p q h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hpn : ∀ (m : ℕ) (q : ℝ), (m : ℝ) ≤ q → x ^ m ≤ x ^ q := fun m q h => by
    rw [← hxn m]; exact hmono _ _ h
  have h_step_17863 : ∀ (p : ℝ) (m : ℕ), x ^ p * x ^ m = x ^ (p + m) := fun p m => by
    rw [← hxn m, ← Real.rpow_add hx0]
  have h_step_6432 : ∀ q : ℝ, 1 ≤ q → x ≤ x ^ q := fun q h => by
    have := hpn 1 q (by exact_mod_cast h); simpa using this
  have aux_sym_4302 : Real.log x ^ 6 ≤ x := by
    have h1 := hmono (1 / 2) 1 (by norm_num)
    rw [Real.rpow_one] at h1
    have aux_sym_10106 := pow_nonneg h_step_14704 6
    nlinarith only [h1, h_step_4029, aux_sym_10106, h_step_5293]
  have hnx : (n : ℝ) ≤ x := hn'.trans (by simpa using hmono (0.95 : ℝ) 1 (by norm_num))
  have h_step_29335 : 10 ^ 4 ≤ (n : ℝ) := by linarith only [h_step_15197, hn, h_step_31695, hB0, h_step_54855, ha0, h_step_34606, h_step_5293, aux_sym_9466]
  have h_step_42534 : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have h_step_4301 : (aux_sym_637 β r : ℝ) ≤ 60 * n / β + 1 := (EventuallyFilterNs7.aux_lem_8460 hβ h_step_35549 h_step_28230 h_step_18680 hnx h_step_42534).1
  have h_step_20791 : (aux_sym_637 β r : ℝ) + 1 ≤ x ^ 2 := (EventuallyFilterNs7.aux_lem_8460 hβ h_step_35549 h_step_28230 h_step_18680 hnx h_step_42534).2
  have hr1 : (r : ℝ) + 1 ≤ 2 * x := by linarith only [h_step_42534, hnx, h_step_28230]
  have h_step_43071 : (Fintype.card Φ : ℝ) ≤ x ^ |a| := hΦ.trans (hmono _ _ (le_abs_self a))
  have hG'' : (G' : ℝ) ≤ |C'| * Real.log x := hG'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h_step_14704)
  obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := exists_nat_pow_near (Real.one_le_rpow hx1 (by linarith : (0 : ℝ) ≤ 2 * A + 2))
    (by norm_num : (1 : ℝ) < 2)
  set h₀ : ℕ := k + 1 with hh₀
  set Θ : ℝ := x ^ b with h_step_3570
  have h_step_12617 : 0 ≤ Θ := Real.rpow_nonneg hx0.le _
  set N₂ : ℕ := ⌈Θ ^ 450⌉₊ with hN₂
  set N₃ : ℕ := ⌈(Θ ^ 2100) ^ 300⌉₊ with hN₃
  set N₄ : ℕ := ⌈(Θ ^ 2100) ^ 700⌉₊ with h_step_31784
  have h_step_23699 : x ≤ Θ := h_step_6432 b (by linarith only [ha0, aux_sym_9466])
  have h_step_43084 : 10 ^ 4 ≤ Θ := le_trans h_step_28230 h_step_23699
  have h_step_28855 : 0 < Θ := Real.rpow_pos_of_pos hx0 _
  have h_step_36657 : 1 ≤ Θ := by linarith only [h_step_43084]
  have h2h : (2 : ℝ) ^ h₀ ≤ 2 * x ^ (2 * A + 2) := by rw [hh₀, pow_succ]; linarith only [aux_sym_6640]
  have h_step_55229 : (N₂ : ℝ) ≤ 2 * Θ ^ 450 := EventuallyFilterNs7.aux_le_lem_8698 (one_le_pow₀ h_step_36657)
  have h_step_9355 : (N₃ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 300 := EventuallyFilterNs7.aux_le_lem_8698 (one_le_pow₀ (one_le_pow₀ h_step_36657))
  have h_step_837 : (N₄ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 700 := EventuallyFilterNs7.aux_le_lem_8698 (one_le_pow₀ (one_le_pow₀ h_step_36657))
  have h_step_10287 : 1 ≤ Fintype.card Φ * N₂ * N₃ * N₄ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Fintype.card_pos (Nat.ceil_pos.mpr (pow_pos h_step_28855 _)))
      (Nat.ceil_pos.mpr (pow_pos (pow_pos h_step_28855 _) _))) (Nat.ceil_pos.mpr (pow_pos (pow_pos h_step_28855 _) _))
  have h_step_51752 : ((aux_decl_913 β r h₀ * (Fintype.card Φ * N₂ * N₃ * N₄) : ℕ) : ℝ) ≤ x ^ (|a| + 10 + b * 10 ^ 7) :=
    EventuallyFilterNs7.aux_le_lem_878 (w := aux_sym_637 β r) (c := Fintype.card Φ) h_step_28230 (by linarith only [aux_sym_9466]) h_step_3570
      (by linarith only [ha0, aux_sym_9466, hA₁]) h_step_20791 h2h h_step_43071 h_step_55229 h_step_9355 h_step_837
  have h_step_2285 : 10 ^ 6 / β₀ ≤ (2 : ℝ) ^ h₀ := by
    have := h_step_6432 (2 * A + 2) (by linarith only [aux_sym_9466]); linarith only [this, aux_sym_969, h_step_25591, h_step_4090]
  have h_step_31622 : ((6 * n + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 :=
    EventuallyFilterNs7.aux_sym_2272 (by linarith only [hPL, hB0, h_step_34606, h_step_56102]) (by linarith only [aux_sym_2854]) hrn hG''
  refine ⟨h₀, Fintype.card Φ * N₂ * N₃ * N₄, 6 * n, h_step_10287, h_step_51752, h_step_2285, h_step_31622, fun w sc h h_step_35753 aux_sym_1930 => ?_⟩
  subst aux_sym_1930
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith only [h_step_49552])).trans h_step_35753.fld_2143
  have aux_sym_8602 : (0 : ℝ) < h := by linarith only [h_step_23650]
  have hb₀ : (2 : ℝ) ≤ A₁ + 2 := by linarith only [aux_sym_9466, hA₁]
  have h_step_20340 : A₁ + 2 ≤ b := by linarith only [ha0, aux_sym_9466, hA₁]
  have hab : a ≤ b := by linarith only [le_abs_self a, aux_sym_9466, hA₁]
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_trans (by norm_num) (Nat.le_add_left (10 ^ 8) (max h_step_20953 h_step_1186))
  have hKA : A₁ + 2 ≤ (K : ℝ) * (A₁ + 2) := by nlinarith only [hK1, aux_sym_9466, hA₁]
  have h_step_39752 : η ≤ x ^ (-((K : ℝ) * (A₁ + 2))) :=
    aux_sym_600.trans (hmono _ _ (by linarith only [aux_sym_9466]))
  have hW : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) * ((aux_sym_637 β r : ℝ) + 1) := by
    simp only [aux_sym_4585, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_step_2003 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ x ^ b := by
    rw [hW]; exact EventuallyFilterNs7.aux_lem_451 h_step_28230 h_step_43071 hr1 h_step_20791 (by linarith only [aux_sym_9466, hA₁])
  obtain ⟨hSt, h_step_53006⟩ := hS (ce := ce) (b₀ := A₁ + 2) (b := b) (a := a) (M := Fintype.card (aux_sym_4585 Φ β r))
    hxS h_step_35753 hn hn' hb₀ h_step_20340 hab hη h_step_39752 h_step_2003
  obtain ⟨h_step_50137, heF, h_step_6216, h_step_33684, h_step_40926, h_step_31412, h_step_10213, h_step_39226, h_step_43633, h_step_39837⟩ :=
    hF' hx1 (AuxNs1625.AuxNs3481.mono hx1 hcF le_rfl le_rfl hSt)
  have hn1 : 1 ≤ sc.n := by exact_mod_cast (show (1 : ℝ) ≤ sc.n by linarith only [h_step_29335])
  set k₀ : ℤ := ⌊Real.log (x ^ (-A₁)) / η⌋ with h_step_4464
  set M₀ : ℕ := Fintype.card (Φ × Fin (r + 1)) with h_step_7816
  set δ' : ℝ := x ^ (-(A₁ / 4)) with aux_sym_5513
  refine ⟨?_, fun E D R o ν U δ δ₁ h_step_37101 S ζ h_step_4308 hE hD hR ho hν hU hU' hδ hδ₁ hζ h_step_5541 h_step_55853 => ?_⟩
  · exact EventuallyFilterNs7.log_le_lem_480 hrn h_step_29335 h_step_49552 (Real.log_le_log (by linarith only [h_step_49552]) h_step_6216) hcg.le hSt.log_fld_44
  set h_step_49147 : ℝ := max h_step_37101 0 with h_step_7685
  obtain ⟨S', hS'⟩ := aux_sym_10207.Base.AuxNs5245.mono S hD hR ho hν le_rfl le_rfl hδ hδ₁ le_rfl le_rfl
  have h_step_9753 : aux_sym_7087 S'.y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (h_step_49147 * Real.sqrt M₀) := by
    rw [hS']
    intro X hX
    exact (h_step_55853 X hX).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have h_step_25833 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη
  have h_step_49168 : η ≤ x⁻¹ := by
    refine aux_sym_600.trans ?_
    rw [← Real.rpow_neg_one]
    exact hmono _ _ (by linarith only [hKA, aux_sym_9466, hA₁])
  have h_step_48036 : x⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith only [h_step_28230])
  have h_step_21851 : η ≤ 1 := by linarith only [h_step_49168, h_step_48036]
  have h_step_18742 : η ≤ β / 100 := by
    have h1 : 100 / β ≤ x := le_trans (div_le_div_of_nonneg_right (by norm_num) hβ.le) (h_step_5508.trans h_step_4090)
    have h2 : x⁻¹ ≤ (100 / β)⁻¹ := inv_anti₀ (div_pos (by norm_num) hβ) h1
    rw [inv_div] at h2; exact h_step_49168.trans h2
  have h_step_39528 : 1 ≤ r := by
    have h1 : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos h_step_36781 (by linarith only [h_step_29335])) h_step_3177
    have : 0 < r := by exact_mod_cast h1
    omega
  have h_step_18447 : k₀ ≤ 0 := by
    apply Int.floor_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ h_step_25833.le
    rw [Real.log_rpow hx0]; nlinarith only [h_step_14704, aux_sym_9466, hA₁]
  have h_step_55418 : AuxNs200.aux_sym_25 h η β r k₀ := ⟨aux_sym_8602, hβ, by linarith only [h_step_35549], h_step_25833, h_step_18742, h_step_39528, h_step_18447⟩
  have hxA : x ≤ x ^ (A₁ + 2) := h_step_6432 _ (by linarith only [aux_sym_9466, hA₁])
  have h_step_40390 : x ^ 2 ≤ x ^ (A₁ + 2) := hpn 2 _ (by push_cast; linarith only [aux_sym_9466, hA₁])
  have h_step_3009 : (aux_sym_637 β r : ℝ) ≤ x ^ (A₁ + 2) := by linarith only [h_step_20791, h_step_40390]
  have h_step_38227 : 1 / β ≤ x ^ (A₁ + 2) := by
    have : 1 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [this, h_step_5508, h_step_4090, hxA]
  have h_step_47944 : Real.exp (-(k₀ * η)) ≤ x ^ (A₁ + 2) :=
    ExpLogNs32.exp_log_le_lem_53 (by linarith only [h_step_28230]) (by linarith only [aux_sym_9466, hA₁]) h_step_25833 h_step_21851
  have h_step_10689 : (M₀ : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) := by
    rw [h_step_7816]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_step_1273 : (1 : ℝ) ≤ M₀ := by
    have h1 : (1 : ℝ) ≤ Fintype.card Φ := by exact_mod_cast Fintype.card_pos (α := Φ)
    rw [h_step_10689]; nlinarith only [h1, Nat.cast_nonneg (α := ℝ) r]
  have h_step_5774 : (M₀ : ℝ) ≤ x ^ |a| * (2 * x) := by
    rw [h_step_10689]; exact mul_le_mul h_step_43071 hr1 (by positivity) (hxr _)
  have h_step_48777 : x * Real.sqrt M₀ ≤ Θ := EventuallyFilterNs7.aux_le_lem_46 h_step_28230 h_step_1273 h_step_5774 (by linarith only [aux_sym_9466, hA₁])
  have h_step_49371 : (eq : ℝ) ≤ x ^ 2 := EventuallyFilterNs7.le_of_log_lem_36 (by linarith only [aux_sym_2854]) aux_sym_4302 (Nat.cast_nonneg _) hnx heq'
  have h_step_11388 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have h_step_18431 : (eq : ℝ) * Real.log 2 ≤ x ^ 2 :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) h_step_11388).trans h_step_49371
  have h_step_47068 : (eq : ℝ) * Real.log 2 ≤ x ^ (A₁ + 2) := h_step_18431.trans h_step_40390
  have h_step_11408 : δ' ≤ 1 / 100 := EventuallyFilterNs7.aux_le_lem_2092 (by linarith only [h_step_28230]) (by linarith only [aux_sym_9466, hA₁])
  have h_step_11669 : h_step_49147 ≤ 1 := by
    have hnr : (sc.n : ℝ) ^ (-3 : ℝ) ≤ 1 / 100 := EventuallyFilterNs7.aux_le_lem_2092 (by linarith only [h_step_29335]) (by norm_num)
    have hx3 : x ^ (-(A₁ / 3)) ≤ 1 / 100 := EventuallyFilterNs7.aux_le_lem_2092 (by linarith only [h_step_28230]) (by linarith only [aux_sym_9466, hA₁])
    exact max_le (by linarith only [h_step_5541, hnr, hx3]) zero_le_one
  have h_step_9448 : ∀ α, 0 ≤ aux_sym_2427.wt (h_step_51540 α) η r 0 ⌈Real.log 1.9 / η⌉ := fun α => AuxNs1498.aux_le_lem_7761 _ h_step_25833.le _ _ _
  have h_step_47169 := EventuallyFilterNs7.card_sum_le_lem_3 h_step_51540 (fun α j k => (S.fld_497 α j k).trans (MeasureZmodNs44.aux_le_lem_8143 _ _ _ _ _ _))
    (c := 1.9) h_step_25833 h_step_21851 (by norm_num) (by norm_num) (h_step_42534.trans hnx)
  have hS0 : 0 ≤ ∑ α, aux_sym_2427.wt (h_step_51540 α) η r 0 ⌈Real.log 1.9 / η⌉ := Finset.sum_nonneg fun α _ => h_step_9448 α
  have h_step_37224 : 5 + 2 * h_step_2797 ≤ x := by linarith only [h_step_31695, h_step_4090, hB0, h_step_54855, ha0, h_step_5293, aux_sym_9466, h_step_34606]
  have h_step_45137 : 5 + 2 * CP ≤ x := by linarith only [h_step_31695, h_step_4090, hB0, h_step_54855, ha0, h_step_5293, aux_sym_9466, h_step_34606]
  have h_step_24560 : 0 ≤ h * (∑ α, aux_sym_2427.wt (h_step_51540 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      h_step_2797 * h * M₀ * (E + sc.n ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg aux_sym_8602.le hS0) (by positivity))
      (mul_nonneg (mul_nonneg (mul_nonneg h_step_34606.le aux_sym_8602.le) (Nat.cast_nonneg _)) (by positivity))
  have h_step_53815 : h * (∑ α, aux_sym_2427.wt (h_step_51540 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      h_step_2797 * h * M₀ * (E + sc.n ^ 2) ≤ h * Θ := by
    exact AuxNs6047.aux_sym_33 hx1 aux_sym_8602.le h_step_34606.le hS0 h_step_47169 h_step_5774 (by positivity) h_step_18431 h_step_4308 hE hnx h_step_37224
      (EventuallyFilterNs7.aux_le_lem_5461 h_step_28230 (by linarith only [aux_sym_9466, hA₁]))
  obtain ⟨h_step_11037, h_step_14110, h_step_22104⟩ := LogNs2.aux_sym_3255 (Y := sc.Y) (w := aux_sym_637 β r) hβ h_step_34606 hPL aux_sym_2854 hn1 hrn h_step_4301
    hG'' heq h_step_12373 h_step_21753 h_step_35753.log_fld_51
  have h_step_22758 : eq₁ - 3 * aux_sym_637 β r - 9 * sc.n ≤ eq := (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans h_step_12373)
  obtain ⟨h_step_36489, h_step_29865, h_step_32270, h_step_56036⟩ := ExpLogNs6.aux_sym_5805 (A₁ := A₁) (h₁ := (K : ℝ) * (A₁ + 2) + 20 * A + 20)
    (CP := CP) (h_step_37101 := h_step_49147) (eq := eq) (eA := eq₁ - 3 * aux_sym_637 β r - 9 * sc.n) aux_sym_9466 hA₁
    (by nlinarith only [hKA, aux_sym_9466, hA₁]) (by nlinarith only [hKA, aux_sym_9466, hA₁]) h_step_5293 h_step_28230 h_step_25833 aux_sym_600 hn1 hnx h_step_14704 aux_sym_4302
    (h_step_15482.trans hn) heq' h_step_22758 aux_sym_969 h2h (le_max_right _ _)
    (max_le h_step_5541 (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hxr _)))
  obtain ⟨h_step_37225⟩ := hP' (h_step_41925 := x ^ (A₁ + 2)) (Θ := Θ) (k₀ := k₀) hx1
    (AuxNs1625.AuxNs3481.mono hx1 h_step_48520 h_step_18798 le_rfl hSt) h_step_55418 h_step_3009 h_step_38227 h_step_47944 S' ζ hζ h_step_9753 hU hU'
    (by positivity) h_step_48777 (Real.rpow_nonneg (by linarith only [h_step_49552]) _) le_rfl hrn h_step_47068
    (Real.rpow_nonneg hx0.le _) h_step_11408 (Real.rpow_nonneg hx0.le _) h_step_11408 (le_max_right _ _) h_step_11669 h_step_4308 hE
    h_step_24560 h_step_53815 le_rfl (Real.sqrt_nonneg _) le_rfl h_step_12373 h_step_21753 h_step_11037 h_step_36489
  set eA : ℕ := eq₁ - 3 * aux_sym_637 β r - 9 * sc.n with h_step_39651
  have h_step_41274 : (Fintype.card (aux_sym_4585 Φ β r × Fin N₂) : ℝ) = Fintype.card (aux_sym_4585 Φ β r) * N₂ := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_step_34792 : (Fintype.card (aux_sym_4585 Φ β r × Fin N₂) : ℝ) ≤ 2 * Θ ^ 451 := by
    rw [h_step_41274]
    calc (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * N₂ ≤ Θ * (2 * Θ ^ 450) :=
          mul_le_mul h_step_2003 h_step_55229 (Nat.cast_nonneg _) h_step_12617
      _ = 2 * Θ ^ 451 := by ring
  have h_step_43595 : 1 ≤ N₂ := Nat.ceil_pos.mpr (pow_pos h_step_28855 _)
  have h_step_7139 : (Θ ^ 2100) ^ 300 ≤ N₃ := Nat.le_ceil _
  have h_step_34944 : (Θ ^ 2100) ^ 700 ≤ N₄ := Nat.le_ceil _
  have h_step_4593 : 2 * Θ ^ 451 ≤ Θ ^ 452 := by
    rw [pow_succ]; nlinarith only [h_step_43084, pow_nonneg h_step_12617 451]
  have h_step_20979 : (Fintype.card (aux_sym_4585 Φ β r × Fin N₂) : ℝ) ≤ Θ ^ 2100 :=
    h_step_34792.trans (h_step_4593.trans (pow_le_pow_right₀ h_step_36657 (by norm_num)))
  have h_step_41163 : AuxNs1625.AuxNs3481 ce aux_sym_9065 h_step_1186 B x (x ^ (A₁ + 2)) (Θ ^ 2100) sc h η
      (Fintype.card (aux_sym_4585 Φ β r × Fin N₂)) :=
    AuxNs1625.AuxNs3481.pow hx1 (by norm_num) h_step_20979 (AuxNs1625.AuxNs3481.mono hx1 aux_sym_10160 h_step_17181 le_rfl hSt)
  have h_step_45169 : (eA : ℝ) ≤ x ^ 2 := (by exact_mod_cast h_step_22758 : (eA : ℝ) ≤ eq).trans h_step_49371
  obtain ⟨h_step_6732, h_step_51604⟩ := EventuallyFilterNs7.aux_sym_4809 (b := b) h_step_28230 (by linarith only [aux_sym_9466]) (by linarith only [ha0, aux_sym_9466, hA₁])
    h2h aux_sym_969 (h_step_42534.trans hnx) h_step_45169
  have h_step_47870 : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (mul_pos aux_sym_8602 (by linarith only [h_step_49552]))]
    nlinarith only [Real.exp_one_lt_d9, h_step_23650, h_step_49552]
  have h_step_49602 : 100 * ((h₀ : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n :=
    ExpLogNs32.aux_le_lem_6393 aux_sym_6640 aux_sym_9466 (by linarith only [aux_sym_2854]) h_step_47870 h_step_53006
  have h_step_24067 : (N₃ : ℝ) ≤ (Θ ^ 2100) ^ 301 := by
    have hY : 2 ≤ Θ ^ 2100 := le_trans (by linarith only [h_step_43084]) (le_self_pow₀ h_step_36657 (by norm_num))
    rw [pow_succ]; nlinarith only [h_step_9355, hY, pow_nonneg (pow_nonneg h_step_12617 2100) 300]
  obtain ⟨h_step_12855, h_step_34566, h_step_23992⟩ := SqrtNs.sqrt_le_lem_66 h_step_43084 h_step_49552 (Nat.le_add_left _ _) h_step_43633 h_step_9355 h_step_837
  have h_step_2157 : (100 * Real.log sc.T) ^ 2 ≤ sc.n :=
    ExpLogNs32.aux_sym_10458 h_step_49552 h_step_6216 (by linarith only [aux_sym_2854]) aux_sym_9466 h_step_53006
  have h_step_11933 : (eA : ℝ) * Real.log 2 ≤ x ^ (A₁ + 2) :=
    (mul_le_mul_of_nonneg_right h_step_45169 (Real.log_nonneg (by norm_num))).trans
      ((mul_le_of_le_one_right (by positivity) h_step_11388).trans h_step_40390)
  have h_step_19082 : ∀ p : aux_sym_4585 Φ β r × Fin N₂, 0 ≤ aux_sym_2427.wt (auxDef_13411 (β := β) h η p.1) η r 0 (AuxNs5455.logDef_54 η) :=
    fun p => AuxNs1498.aux_le_lem_7761 _ h_step_25833.le _ _ _
  have h_step_53017 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => h_step_19082 p
  have h_step_14864 := EventuallyFilterNs7.card_sum_le_lem_3 (fun p : aux_sym_4585 Φ β r × Fin N₂ => auxDef_13411 (β := β) h η p.1)
    (fun p j k => (AuxNs5531.aux_lem_3597 aux_sym_8602 h_step_25833 hβ (by linarith only [h_step_35549]) h_step_39528 h_step_18447 p.1).2.1 j k)
    (c := 1.8) h_step_25833 h_step_21851 (by norm_num) (by norm_num) (h_step_42534.trans hnx)
  have h_step_45410 : (0 : ℝ) ≤ (eA : ℝ) * Real.log 2 := by positivity
  have h_step_290 : (eA : ℝ) * Real.log 2 ≤ x ^ 2 := (mul_le_of_le_one_right (Nat.cast_nonneg _) h_step_11388).trans h_step_45169
  have h_step_35276 : h * (∑ p : aux_sym_4585 Φ β r × Fin N₂, aux_sym_2427.wt (auxDef_13411 (β := β) h η p.1) η r 0 (AuxNs5455.logDef_54 η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (aux_sym_4585 Φ β r × Fin N₂) * (E + sc.n ^ 2) ≤
      h * Θ ^ 2100 := by
    refine AuxNs6047.aux_sym_33 hx1 aux_sym_8602.le (by linarith only [h_step_5293]) h_step_53017 h_step_14864 h_step_34792 h_step_45410 h_step_290 h_step_4308 hE hnx h_step_45137 ?_
    have h4 : x ^ 4 ≤ Θ := hpn 4 _ (by push_cast; linarith only [ha0, aux_sym_9466, hA₁])
    calc 2 * Θ ^ 451 * x ^ 4 ≤ 2 * Θ ^ 451 * Θ := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * Θ ^ 452 := by ring
      _ ≤ Θ ^ 453 := by rw [pow_succ Θ 452]; nlinarith only [h_step_43084, pow_nonneg h_step_12617 452]
      _ ≤ Θ ^ 2100 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have h_step_20718 : 0 ≤ h * (∑ p : aux_sym_4585 Φ β r × Fin N₂, aux_sym_2427.wt (auxDef_13411 (β := β) h η p.1) η r 0 (AuxNs5455.logDef_54 η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (aux_sym_4585 Φ β r × Fin N₂) * (E + sc.n ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg aux_sym_8602.le h_step_53017) h_step_45410)
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [h_step_5293]) aux_sym_8602.le) (Nat.cast_nonneg _)) (by positivity))
  have h_step_16361 : 0 ≤ Θ ^ 300 * (sc.T ^ (-(13 / 20 : ℝ)) + sc.T ^ (-(9 / 10 : ℝ))) :=
    mul_nonneg (pow_nonneg h_step_12617 _) (add_nonneg (Real.rpow_nonneg (by linarith only [h_step_49552]) _)
      (Real.rpow_nonneg (by linarith only [h_step_49552]) _))
  have h_step_47177 : 0 ≤ CP * (E + sc.n ^ 2) := mul_nonneg (by linarith only [h_step_5293]) (by positivity)
  have h_step_53190 : h * (∑ p : aux_sym_4585 Φ β r × Fin N₂, aux_sym_2427.wt (auxDef_13411 (β := β) h η p.1) η r 0 (AuxNs5455.logDef_54 η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (aux_sym_4585 Φ β r × Fin N₂) * (E + sc.n ^ 2) ≤
      h * (∑ p : aux_sym_4585 Φ β r × Fin N₂, aux_sym_2427.wt (auxDef_13411 (β := β) h η p.1) η r 0 (AuxNs5455.logDef_54 η)) *
      (eA * Real.log 2) + h * Fintype.card (aux_sym_4585 Φ β r × Fin N₂) * (CP * (E + sc.n ^ 2)) :=
    le_of_eq (by ring)
  obtain ⟨h_step_23742⟩ := hL' (h_step_41925 := x ^ (A₁ + 2)) (Θ := Θ ^ 2100) (k₀ := k₀) (h₀ := h₀) (N₃ := N₃) (N₄ := N₄)
    (h_step_2939 := 6 * sc.n) (G' := G') (E₁ := CP * (E + sc.n ^ 2)) hx1 h_step_41163 h_step_55418 hrn h_step_43595 h_step_6732 h_step_51604 h_step_49602
    h_step_7139 h_step_24067 h_step_34944 h_step_12855 h_step_2157 h_step_14110 h_step_22104 h_step_11933 (by omega) (pow_nonneg h_step_12617 _) le_rfl h_step_20718 h_step_35276
    h_step_16361 h_step_34566 h_step_47177 h_step_53190 (Real.sqrt_nonneg _) h_step_29865 h_step_32270 h_step_37225
  have h_step_47871 := EventuallyFilterNs7.aux_lem_3925 (by linarith only [aux_sym_7773]) (by linarith only [h_step_5293]) h_step_4308
    (by linarith only [h_step_29335] : (3 : ℝ) ≤ sc.n)
  have h_step_44014 : 2 ^ h₀ * (Real.sqrt (CP * sc.n * (δ' + δ' + Real.sqrt η)) + η) + Real.sqrt (sc.n / 2 ^ h₀) +
      3 * η ≤ x ^ (-A'') := h_step_56036.trans (hmono _ _ (by linarith only [le_abs_self A'', hA]))
  have h_step_42935 : AuxNs5455.logCardSumDef_2 h η r
      (fun α : Fin (aux_decl_913 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => auxDef_2240 η β r h₀ α.1)
      (fun s => 6 * sc.n + (G' + 1) * s) (aux_sym_5538 * (CP * (E + sc.n ^ 2) + sc.n ^ 2)) ≤
      AuxNs5455.logCardSumDef_2 h η r
      (fun α : Fin (aux_decl_913 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => auxDef_2240 η β r h₀ α.1)
      (fun s => 6 * sc.n + (G' + 1) * s) (aux_sym_5538 * (CP + 1) * (E + sc.n ^ 2 * Real.log sc.n)) := by
    unfold AuxNs5455.logCardSumDef_2
    have := mul_le_mul_of_nonneg_left h_step_47871 (mul_nonneg aux_sym_8602.le (Nat.cast_nonneg (Fintype.card
      ((Fin (aux_decl_913 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1)))))
    linarith only [this]
  obtain ⟨s', -⟩ := AuxStruct23.mono h_step_42935 le_rfl h_step_23992 h_step_44014 h_step_23742
  exact ⟨s'⟩

end aux_sym_10207.AuxNs200.AuxStruct21
