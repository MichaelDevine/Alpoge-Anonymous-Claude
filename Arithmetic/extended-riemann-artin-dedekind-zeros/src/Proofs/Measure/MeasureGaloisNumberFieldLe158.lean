module
public import Proofs.Measure.MeasureGaloisNumberField20

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs5379

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : FinsetStruct w.toExt} {p : aux_sym_360 L}
  {S : AuxNs2966 w.toAuxStruct6 cp p}


set_option maxHeartbeats 800000 in
theorem le_of_exp_lem_30 (Q : AuxNs4385 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S)
    (hb : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)) :
    aux_sym_6129 Q.auxDef_1458 Q.auxDef_2964 ≤ aux_sym_6129 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 Q.u') +
      1000 * Q.aux_sym_924 ^ (1000 : ℝ) * (Q.aux_sym_10320 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_10087 : 0 < sc.T⁻¹ := inv_pos.mpr aux_sym_4786
  have h_step_46969 : sc.T⁻¹ ≤ 1 := by nlinarith [mul_inv_cancel₀ aux_sym_4786.ne']
  have h_step_44833 : sc.T ^ (-8 : ℤ) ≤ sc.T⁻¹ := aux_le_lem_4647 aux_sym_9572 (by norm_num)
  have h_step_11315 : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg aux_sym_4786.le _
  have aux_sym_1266 := Q.fld_1782
  have h_step_1054 : (0 : ℝ) < Q.aux_sym_924 := by linarith
  have h_step_10953 : 1 ≤ g.β := aux_le_lem_4933 Q.D
  have h_step_45916 : (0 : ℝ) < g.β := by linarith
  have h_step_10079 : ∀ k : ℕ, k ≤ 1000 → Q.aux_sym_924 ^ k ≤ Q.aux_sym_924 ^ (1000 : ℝ) := fun k hk => by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le aux_sym_1266 (by exact_mod_cast hk)
  have h_step_33718 : (0 : ℝ) ≤ Q.aux_sym_924 ^ (1000 : ℝ) := Real.rpow_nonneg h_step_1054.le _
  have hZ2 : Q.aux_sym_924 ≤ Q.aux_sym_924 ^ 2 := by nlinarith
  have h_step_19331 : Q.aux_sym_924 ^ 2 ≤ Q.aux_sym_924 ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hZ2 h_step_1054.le]
  have h_step_24502 : Q.aux_sym_924 ^ 3 ≤ Q.aux_sym_924 ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left h_step_19331 h_step_1054.le]
  obtain ⟨hy2, -, hu2⟩ := Q.aux_sym_9458
  have aux_sym_4641 := Q.aux_sym_2657.1
  have hy0 := aux_sym_6881 (S.aux_sym_27 (Q.xs Q.D.c₀))
  have hu0 := aux_sym_6881 (S.aux_sym_27 Q.u')
  have hF0 := aux_sym_6881 (S.aux_sym_7528 Q.D.aux_sym_7877.X)
  have h_step_38787 : aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) ≤ Q.aux_sym_924 := aux_le_lem_6174 hy0 h_step_1054.le (by linarith)
  have h_step_48654 : aux_sym_2804 (S.aux_sym_27 Q.u') ≤ Q.aux_sym_924 := aux_le_lem_6174 hu0 h_step_1054.le (by linarith)
  have h_step_39879 : aux_sym_2804 (S.aux_sym_7528 Q.D.aux_sym_7877.X) ≤ Q.aux_sym_924 := aux_le_lem_6174 hF0 h_step_1054.le (by linarith)
  have hh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [Q.D.fld_1501, h0, add_zero, Real.log_one]; positivity
  obtain ⟨V₀, h_step_47763, hpr, hx⟩ := Q.fld_833 Q.D.c₀
  have h_step_49982 := Q.D.le_of_number_field_log_lem_2 (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh V₀ h_step_47763 hpr _ hx
  have h_step_29774 := Q.E.aux_le_lem_236 Q.u' Q.fld_2762
  have hyT : (aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) ≤ 2 * Q.aux_sym_924 * sc.T⁻¹ :=
    mul_le_mul (by linarith) h_step_44833 h_step_11315 (by linarith)
  have h_step_3958 : (aux_sym_2804 (S.aux_sym_27 Q.u') + 1) * sc.T ^ (-8 : ℤ) ≤ 2 * Q.aux_sym_924 * sc.T⁻¹ :=
    mul_le_mul (by linarith) h_step_44833 h_step_11315 (by linarith)
  have h_step_37116 := mul_le_mul_of_nonneg_left h_step_46969 (by linarith : (0 : ℝ) ≤ 2 * Q.aux_sym_924)
  have h_step_728 : aux_sym_2804 Q.auxDef_1458 ≤ 2 * Q.aux_sym_924 := by
    rw [(Q.aux_eq_lem_13319 (S.aux_sym_27 Q.u')).1]
    exact aux_le_lem_6174 (aux_sym_6881 _) (by linarith) (by nlinarith)
  have h_step_37948 : aux_sym_2804 Q.auxDef_2964 ≤ 2 * Q.aux_sym_924 := by
    rw [(Q.aux_eq_lem_13319 (S.aux_sym_27 Q.u')).2.1]
    exact aux_le_lem_6174 (aux_sym_6881 _) (by linarith) (by nlinarith)
  rcases le_or_gt 1 (Q.aux_sym_10320 + sc.T⁻¹) with hδ | hδ
  · have hc1 := aux_sym_10033.AuxNs4528.aux_le_lem_412 Q.auxDef_1458 Q.auxDef_2964 OnePoint.infty
    have aux_sym_514 := (abs_le.mp (aux_le_lem_2748 (Q.auxDef_1458.aux_sym_347 OnePoint.infty) (Q.auxDef_2964.aux_sym_347 OnePoint.infty))).2
    rw [aux_sym_10033.AuxNs4528.aux_eq_lem_8989, aux_sym_10033.AuxNs4528.aux_eq_lem_8989] at aux_sym_514
    have hc3 := mul_le_mul h_step_728 h_step_37948 (aux_sym_6881 _) (by linarith)
    have h_step_8279 := (abs_le.mp (aux_le_lem_2748 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 Q.u'))).1
    have h_step_21260 := mul_le_mul h_step_38787 h_step_48654 hu0 h_step_1054.le
    have h_step_46974 : (1 : ℝ) ≤ (Q.aux_sym_10320 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hδ (by norm_num)
    have h_step_39693 := mul_le_mul_of_nonneg_left h_step_46974 (mul_nonneg (by norm_num) h_step_33718 : (0 : ℝ) ≤ 1000 * Q.aux_sym_924 ^ (1000 : ℝ))
    have h_step_7795 := h_step_10079 2 (by norm_num)
    linarith
  obtain ⟨δ, h_step_16014⟩ : ∃ d : ℝ, d = Q.aux_sym_10320 + sc.T⁻¹ := ⟨_, rfl⟩
  rw [← h_step_16014] at hδ ⊢
  have h_step_54337 := Q.fld_2892
  have aux_sym_6035 : 0 < δ := by rw [h_step_16014]; linarith
  have h_step_45155 : Q.aux_sym_10320 ≤ δ := by rw [h_step_16014]; linarith
  have h_step_37660 : sc.T⁻¹ ≤ δ := by rw [h_step_16014]; linarith
  obtain ⟨r, hrd⟩ : ∃ x : ℝ, x = √δ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact Real.sqrt_nonneg _
  have aux_sym_4352 : r ^ 2 = δ := by rw [hrd]; exact Real.sq_sqrt aux_sym_6035.le
  have hr1 : r ≤ 1 := by nlinarith only [aux_sym_4352, hδ, hr0]
  have hδr : δ ≤ r := by nlinarith only [aux_sym_4352, hr1, hr0]
  have h_step_7191 : r ≤ δ ^ ((1 : ℝ) / 8) := by
    rw [hrd, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge aux_sym_6035 hδ.le (by norm_num)
  have h_step_25833 : 0 < g.η := g.fld_2681
  obtain ⟨e, hed⟩ : ∃ x : ℝ, x = Real.exp (-g.η) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [hed]; exact Real.exp_pos _
  have he1 : e ≤ 1 := by
    rw [hed]; have h := Real.exp_le_exp.mpr (show -g.η ≤ 0 by linarith); rwa [Real.exp_zero] at h
  have h_step_15935 : e * (1 + g.η) ≤ 1 := by
    rw [hed]
    calc Real.exp (-g.η) * (1 + g.η) ≤ Real.exp (-g.η) * Real.exp g.η :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp g.η]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have h_step_569 : 1 ≤ g.η * Q.aux_sym_924 := by
    have h := mul_le_mul_of_nonneg_left Q.fld_1677 h_step_25833.le
    rwa [mul_inv_cancel₀ h_step_25833.ne'] at h
  have h_step_7046 : g.η ≤ 2 * (1 - e) := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - e) (by linarith [Q.aux_sym_6187] : (0 : ℝ) ≤ 1 - g.η)]
  have aux_sym_6910 : 1 ≤ 2 * Q.aux_sym_924 * (1 - e) := by linarith [mul_le_mul_of_nonneg_left h_step_7046 h_step_1054.le]
  have h_step_41741 : 0 < 1 - e := by nlinarith only [aux_sym_6910, h_step_1054]
  obtain ⟨aux_sym_5800, h_step_45852⟩ : ∃ x : ℝ, x = ((p.1.P : ℕ) : ℝ) ^ Q.b := ⟨_, rfl⟩
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have h_step_34644 : 1 ≤ aux_sym_5800 := by rw [h_step_45852]; exact one_le_pow₀ hP1
  have h_step_23801 := Q.pow_le.2
  have h_step_16441 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := by positivity
  obtain ⟨M, h_step_33150⟩ : ∃ x : ℝ, x = aux_sym_5800 * g.β := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [h_step_33150]; exact one_le_mul_of_one_le_of_one_le h_step_34644 h_step_10953
  have aux_sym_7333 : 0 ≤ M := by linarith
  have h_step_21134 : g.β ≤ M := by rw [h_step_33150]; exact le_mul_of_one_le_left h_step_45916.le h_step_34644
  have h_step_21398 : expDef_53 Q = (1 - e) * M := by unfold expDef_53; rw [← hed, ← h_step_45852, h_step_33150]
  have aux_sym_4750 : aux_sym_8367 Q = e * (aux_sym_5800 * Q.D.lo) := by unfold aux_sym_8367; rw [← hed, ← h_step_45852]
  have h_step_49640 : 0 < expDef_53 Q := by rw [h_step_21398]; exact mul_pos h_step_41741 (by linarith)
  have h_step_35997 : expDef_53 Q ≤ M := by rw [h_step_21398]; exact mul_le_of_le_one_left aux_sym_7333 (by linarith)
  have h_step_51897 : M ≤ 2 * Q.aux_sym_924 * expDef_53 Q := by rw [h_step_21398]; linarith [mul_le_mul_of_nonneg_right aux_sym_6910 aux_sym_7333]
  have h_step_26770 : Q.D.lo ≤ g.β * Q.aux_sym_924 := Q.D.lo_le.trans Q.aux_sym_6003.1
  have h_step_54627 : 0 < Q.D.lo := by linarith [Q.D.aux_sym_4805]
  have h_step_35794 : 0 ≤ aux_sym_8367 Q := by rw [aux_sym_4750]; exact mul_nonneg he0.le (mul_nonneg (by linarith) h_step_54627.le)
  have h_step_20784 : aux_sym_8367 Q ≤ M * Q.aux_sym_924 := by
    rw [aux_sym_4750]
    have a := mul_le_mul_of_nonneg_left h_step_26770 (by linarith : (0 : ℝ) ≤ aux_sym_5800)
    have b : 0 ≤ aux_sym_5800 * Q.D.lo := mul_nonneg (by linarith) h_step_54627.le
    have c := mul_le_of_le_one_left b he1
    rw [h_step_33150]; linarith
  have h_step_13828 : aux_sym_8367 Q ≤ M * Q.aux_sym_924 ^ 3 :=
    h_step_20784.trans (mul_le_mul_of_nonneg_left (hZ2.trans h_step_19331) aux_sym_7333)
  have h_step_44386 : sc.T ^ (-20 : ℤ) ≤ δ := (aux_le_lem_4647 aux_sym_9572 (by norm_num)).trans h_step_37660
  have h_step_5649 : sc.T ^ (-9 : ℤ) ≤ δ := (aux_le_lem_4647 aux_sym_9572 (by norm_num)).trans h_step_37660
  have h_step_45209 : (0 : ℝ) ≤ sc.T ^ (-20 : ℤ) := zpow_nonneg aux_sym_4786.le _
  have h_step_12451 : (0 : ℝ) ≤ sc.T ^ (-9 : ℤ) := zpow_nonneg aux_sym_4786.le _
  have h_step_43265 : Q.D.o ≤ 20 * g.β * δ := by
    unfold aux_sym_2505.o; exact mul_le_mul_of_nonneg_left h_step_44386 (by linarith)
  have h_step_50586 : Q.E.o ≤ 20 * g.β * δ := by
    unfold aux_sym_2505.o; exact mul_le_mul_of_nonneg_left h_step_44386 (by linarith)
  have h_step_45615 : 0 ≤ Q.D.o := by unfold aux_sym_2505.o; exact mul_nonneg (by linarith) h_step_45209
  have h_step_16611 : 0 ≤ Q.E.o := by unfold aux_sym_2505.o; exact mul_nonneg (by linarith) h_step_45209
  have h_step_49991 : Q.D.aux_sym_2174 ≤ 4 * δ := by
    unfold aux_sym_2505.aux_sym_2174; exact mul_le_mul_of_nonneg_left h_step_5649 (by norm_num)
  have h_step_46148 : Q.E.aux_sym_2174 ≤ 4 * δ := by
    unfold aux_sym_2505.aux_sym_2174; exact mul_le_mul_of_nonneg_left h_step_5649 (by norm_num)
  have h_step_30318 : 0 ≤ Q.D.aux_sym_2174 := by unfold aux_sym_2505.aux_sym_2174; exact mul_nonneg (by norm_num) h_step_12451
  have h_step_6791 : auxDef_11823 Q ≤ 2 * Q.aux_sym_924 * δ := by
    unfold auxDef_11823; exact hyT.trans (mul_le_mul_of_nonneg_left h_step_37660 (by linarith))
  have h_step_8764 : auxDef_1499 Q ≤ 23 * M * Q.aux_sym_924 * δ := by
    unfold auxDef_1499
    rw [← h_step_45852]
    have hX : Q.D.o + Q.D.lo * Q.aux_sym_10320 + g.β * (aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) ≤
        23 * g.β * Q.aux_sym_924 * δ := by
      have a := mul_le_mul h_step_26770 h_step_45155 h_step_54337 (mul_nonneg h_step_45916.le h_step_1054.le)
      have b : g.β * ((aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) ≤ g.β * (2 * Q.aux_sym_924 * δ) :=
        mul_le_mul_of_nonneg_left (hyT.trans (mul_le_mul_of_nonneg_left h_step_37660 (by linarith))) h_step_45916.le
      have c := mul_le_mul_of_nonneg_left aux_sym_1266 (by positivity : (0 : ℝ) ≤ 20 * g.β * δ)
      linarith
    have := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ aux_sym_5800)
    rw [h_step_33150]; linarith
  have h_step_41157 : auxDef_14157 Q ≤ 27 * M * Q.aux_sym_924 ^ 2 * δ := by
    unfold auxDef_14157
    have a := mul_le_mul h_step_20784 h_step_39879 hF0 (mul_nonneg aux_sym_7333 h_step_1054.le)
    have b := mul_le_mul a h_step_49991 h_step_30318 (mul_nonneg (mul_nonneg aux_sym_7333 h_step_1054.le) h_step_1054.le)
    have c := mul_le_mul_of_nonneg_left hZ2 (by positivity : (0 : ℝ) ≤ 23 * M * δ)
    linarith
  have h_step_38745 : auxDef_10542 Q ≤ 6 * Q.aux_sym_924 * r := by
    unfold auxDef_10542
    have h_step_5902 := Q.E.aux_sym_7877.fld_529
    have h_step_47831 : 0 < Q.E.aux_sym_7877.aux_sym_998 := by linarith
    have h_step_11148 : 0 ≤ Q.E.hi := by linarith [Q.E.aux_sym_4805, Q.E.lo_le]
    have h_step_54353 : 0 ≤ Q.E.hi * Q.aux_sym_10320 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ) :=
      add_nonneg (mul_nonneg h_step_11148 h_step_54337) (mul_nonneg (mul_nonneg h_step_45916.le (sq_nonneg _)) h_step_11315)
    have h_step_42629 : Q.E.hi * Q.aux_sym_10320 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ) ≤ 2 * g.β * Q.aux_sym_924 ^ 2 * δ := by
      have a := mul_le_mul Q.aux_sym_6003.2 h_step_45155 h_step_54337 (mul_nonneg h_step_45916.le h_step_1054.le)
      have b := mul_le_mul_of_nonneg_left (aux_le_lem_9533 aux_sym_9572) h_step_45916.le
      have aux_sym_6691 := mul_le_mul_of_nonneg_left h_step_37660 h_step_45916.le
      have c := mul_le_mul_of_nonneg_left hZ2 (by positivity : (0 : ℝ) ≤ g.β * δ)
      have d := mul_le_mul_of_nonneg_left (aux_sym_1266.trans hZ2) (by positivity : (0 : ℝ) ≤ g.β * δ)
      linarith
    have h_step_53445 : 2 * Q.E.aux_sym_7097 Q.aux_sym_10320 / (Q.E.cur.k : ℝ) ≤
        2 * Q.E.aux_sym_7877.aux_sym_998 * (Q.E.hi * Q.aux_sym_10320 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ)) := by
      unfold aux_sym_2505.aux_sym_7097
      rcases eq_or_ne (Q.E.cur.k : ℝ) 0 with hk | hk
      · rw [hk, div_zero]; exact mul_nonneg (by linarith) h_step_54353
      · exact le_of_eq (by rw [div_eq_iff hk]; ring)
    have aux_sym_7472 : 2 * Q.E.aux_sym_7877.aux_sym_998 * (Q.E.hi * Q.aux_sym_10320 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ)) ≤
        (2 * Q.aux_sym_924 * r * Q.E.aux_sym_7877.aux_sym_998) ^ 2 := by
      have a := mul_le_mul_of_nonneg_left h_step_42629 (by linarith : (0 : ℝ) ≤ 2 * Q.E.aux_sym_7877.aux_sym_998)
      have b := mul_le_mul_of_nonneg_left h_step_5902 (by positivity : (0 : ℝ) ≤ 4 * Q.E.aux_sym_7877.aux_sym_998 * Q.aux_sym_924 ^ 2 * δ)
      have e : (2 * Q.aux_sym_924 * r * Q.E.aux_sym_7877.aux_sym_998) ^ 2 = 4 * Q.E.aux_sym_7877.aux_sym_998 * Q.aux_sym_924 ^ 2 * δ * Q.E.aux_sym_7877.aux_sym_998 := by
        rw [← aux_sym_4352]; ring
      linarith
    have hsq : √(2 * Q.E.aux_sym_7097 Q.aux_sym_10320 / (Q.E.cur.k : ℝ)) ≤ 2 * Q.aux_sym_924 * r * Q.E.aux_sym_7877.aux_sym_998 :=
      (Real.sqrt_le_sqrt (h_step_53445.trans aux_sym_7472)).trans_eq
        (Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_step_1054.le) hr0) h_step_47831.le))
    have aux_sym_2075 : √(2 * Q.E.aux_sym_7097 Q.aux_sym_10320 / (Q.E.cur.k : ℝ)) / Q.E.aux_sym_7877.aux_sym_998 ≤ 2 * Q.aux_sym_924 * r := by
      rw [div_le_iff₀ h_step_47831]; exact hsq
    have h3 := mul_le_mul_of_nonneg_right aux_sym_1266 hr0
    linarith
  have h_step_11017 : expDef_53 Q ^ 2 * auxDef_11823 Q + 2 * expDef_53 Q * auxDef_14157 Q ≤ (11 * Q.aux_sym_924 ^ 2 * r * expDef_53 Q) ^ 2 := by
    have hε0 := h_step_49640.le
    have a := mul_le_mul_of_nonneg_left h_step_6791 (sq_nonneg (expDef_53 Q))
    have b := mul_le_mul_of_nonneg_left h_step_41157 (by linarith : 0 ≤ 2 * expDef_53 Q)
    have c := mul_le_mul_of_nonneg_left h_step_51897 (by positivity : (0 : ℝ) ≤ 2 * expDef_53 Q * 27 * Q.aux_sym_924 ^ 2 * δ)
    have hq : (0 : ℝ) ≤ δ * expDef_53 Q ^ 2 := by positivity
    have d1 := mul_le_mul_of_nonneg_right ((hZ2.trans h_step_19331).trans h_step_24502) hq
    have d2 := mul_le_mul_of_nonneg_right h_step_24502 hq
    have d3 : (0 : ℝ) ≤ Q.aux_sym_924 ^ 4 * (δ * expDef_53 Q ^ 2) := by positivity
    have e : (11 * Q.aux_sym_924 ^ 2 * r * expDef_53 Q) ^ 2 = 121 * (Q.aux_sym_924 ^ 4 * (δ * expDef_53 Q ^ 2)) := by rw [← aux_sym_4352]; ring
    linarith
  have h_step_54948 : √(expDef_53 Q ^ 2 * auxDef_11823 Q + 2 * expDef_53 Q * auxDef_14157 Q) ≤ 11 * Q.aux_sym_924 ^ 2 * r * expDef_53 Q :=
    (Real.sqrt_le_sqrt h_step_11017).trans_eq (Real.sqrt_sq (by positivity))
  have aux_sym_5024 := aux_le_lem_3948 Q hb
  have t1 : aux_sym_8367 Q * Q.aux_sym_10320 ≤ M * Q.aux_sym_924 ^ 3 * r :=
    mul_le_mul h_step_13828 (h_step_45155.trans hδr) h_step_54337 (by positivity)
  have t2 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.o ≤ 20 * (M * Q.aux_sym_924 ^ 3 * r) := by
    have a := mul_le_mul h_step_23801 h_step_50586 h_step_16611 (by positivity)
    have b := mul_le_mul h_step_21134 hδr aux_sym_6035.le aux_sym_7333
    have c := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 20 * Q.aux_sym_924 ^ 3)
    linarith
  have hA : aux_sym_8367 Q * aux_sym_2804 (S.aux_sym_7528 Q.D.aux_sym_7877.X) + expDef_53 Q * aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) ≤ 2 * M * Q.aux_sym_924 ^ 2 := by
    have a := mul_le_mul h_step_20784 h_step_39879 hF0 (mul_nonneg aux_sym_7333 h_step_1054.le)
    have b := mul_le_mul h_step_35997 h_step_38787 hy0 aux_sym_7333
    have c := mul_le_mul_of_nonneg_left hZ2 aux_sym_7333
    linarith
  have h_step_37854 : 0 ≤ aux_sym_8367 Q * aux_sym_2804 (S.aux_sym_7528 Q.D.aux_sym_7877.X) + expDef_53 Q * aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) :=
    add_nonneg (mul_nonneg h_step_35794 hF0) (mul_nonneg h_step_49640.le hy0)
  have aux_sym_9222 := mul_le_mul h_step_38745 hA h_step_37854 (by positivity : (0 : ℝ) ≤ 6 * Q.aux_sym_924 * r)
  have aux_sym_8421 := mul_le_mul h_step_37948 h_step_54948 (Real.sqrt_nonneg _) (by linarith : (0 : ℝ) ≤ 2 * Q.aux_sym_924)
  have u1 := mul_le_mul_of_nonneg_right h_step_51897 (by positivity : (0 : ℝ) ≤ Q.aux_sym_924 ^ 3 * r)
  have aux_sym_8753 := mul_le_mul_of_nonneg_right h_step_24502 (mul_nonneg hr0 h_step_49640.le)
  have key : expDef_53 Q * aux_sym_6129 Q.auxDef_1458 Q.auxDef_2964 ≤ expDef_53 Q * (aux_sym_6129 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 Q.u') + 88 * (Q.aux_sym_924 ^ 4 * r)) := by
    linarith only [aux_sym_5024, t1, t2, aux_sym_9222, aux_sym_8421, u1, aux_sym_8753]
  have hfin := le_of_mul_le_mul_left key h_step_49640
  have f1 := mul_le_mul (h_step_10079 4 (by norm_num)) h_step_7191 hr0 h_step_33718
  have f2 : (0 : ℝ) ≤ Q.aux_sym_924 ^ (1000 : ℝ) * δ ^ ((1 : ℝ) / 8) := mul_nonneg h_step_33718 (Real.rpow_nonneg aux_sym_6035.le _)
  linarith only [hfin, f1, f2]

end AuxNs5379

theorem exp_le_lem_129 : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] (N : ℕ) [NeZero N]
    (aux_sym_4014 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : FinsetStruct w.toExt)
    (p : aux_sym_360 L) (S : AuxNs2966 w.toAuxStruct6 cp p) (Q : AuxNs4385 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S),
    ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo) →
    aux_sym_6129 Q.auxDef_1458 Q.auxDef_2964 ≤ aux_sym_6129 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 Q.u') + K * Q.aux_sym_924 ^ K * (Q.aux_sym_10320 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨1000, by norm_num, ?_⟩
  intro w sc g c σ₀ _ _ h_step_41925 h_step_39495 _ _ _ _ N _ aux_sym_4014 _ C _ _ cp p S Q hb
  exact AuxNs5379.le_of_exp_lem_30 Q hb

end aux_sym_10207.AuxNs316
