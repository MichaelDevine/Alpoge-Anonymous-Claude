module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasurableMeasureIntegrableEq28
public import Proofs.Measure.MeasureFilterDistLe15

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 MeasurableMeasureNs100

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

set_option maxHeartbeats 800000 in
theorem le_of_zmod_log_lem_10 (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : auxDef_12108 sc) (h_step_463 : w.AuxNs3805 sc Q a)
    (h_step_53617 : w.AuxNs3805 sc Q b)
    (h_step_1093 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • (a + b))) {h_step_49150 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • (a + b))} (h_step_6966 : ZmodNnrealStruct h_step_49150)
    {ζ : ZmodDistLogStruct2 w sc q a} {ζ' : ZmodDistLogStruct2 w sc q b} (hζ : ZmodNnrealStruct ζ) (hζ' : ZmodNnrealStruct ζ')
    {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) : |aux_sym_6129 (ζ.Y X) (ζ'.Y X) - integralNnrealFinsetDef sc.n a b| ≤ aux_decl_302 sc 2 ^ 2 / 100 := by
  classical
  obtain ⟨aux_sym_4786, h_step_55190, he⟩ := hT
  have h_step_17854 := sc.aux_sym_5686
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_step_17854
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (by norm_num) h_step_17854
  obtain ⟨S, h_step_38171⟩ : ∃ S : ℝ, S = sc.T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  obtain ⟨t, h_step_40009⟩ : ∃ t : ℝ, t = sc.T ^ (-(1 / 4) : ℝ) := ⟨_, rfl⟩
  have aux_sym_4548 : (10 : ℝ) ^ 5 ≤ S := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) aux_sym_4786 (by norm_num)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = (10 : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast (10 : ℝ) 5000, ← Real.rpow_mul (by norm_num),
        show ((5000 : ℕ) : ℝ) * (1 / 1000) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h_step_38171]; linarith
  have hS1 : 1 ≤ S := le_trans (by norm_num) aux_sym_4548
  have h_step_17900 : (1600 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (1600 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) aux_sym_4786
  clear aux_sym_4786
  have h_step_39907 : S ≤ S ^ 2 := by nlinarith
  have hsq : ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ S + 1 → r ≤ 2 * S := fun r hr h => by
    rcases le_or_gt r (2 * S) with h' | hc
    · exact h'
    · exfalso
      linarith only [mul_lt_mul' hc.le hc (by linarith : (0 : ℝ) ≤ 2 * S) (by linarith : (0 : ℝ) < r), h, hS1, h_step_39907]
  have aux_sym_10652 : S ^ 2 ≤ sc.T := by
    rw [h_step_38171, ← Real.rpow_two, ← Real.rpow_mul h_step_41466.le]
    calc sc.T ^ (1 / 1000 * 2 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have aux_sym_9449 : 0 < t := by rw [h_step_40009]; exact Real.rpow_pos_of_pos h_step_41466 _
  have aux_sym_799 : t ≤ 1 := by rw [h_step_40009]; exact Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have aux_sym_4785 : sc.T⁻¹ = t ^ 4 := by
    rw [h_step_40009, ← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le,
      show (-(1 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have h_step_7495 : 1 / sc.T = t ^ 4 := by rw [one_div, aux_sym_4785]
  have h_step_36891 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one aux_sym_9449.le aux_sym_799 (by norm_num)
  have aux_sym_4050 : t ^ 2 ≤ t := by nlinarith
  have h_step_31518 : t ^ 4 ≤ 1 := by linarith
  have h_step_20625 : Real.log Q ≤ S := by rw [h_step_38171]; exact h_step_49029
  have h_step_6083 : 2 * S ≤ S ^ 2 := by nlinarith
  have h_step_6634 : Real.log Q ≤ sc.T / 2 := by linarith
  have h_step_32529 : sc.n * Real.log sc.Y ≤ S := by rw [h_step_38171]; exact h_step_55190
  have h_step_14050 : 100 * sc.e * sc.T ≤ t ^ 4 ∧ 1600 * (sc.e * sc.T) ≤ (sc.T ^ 2)⁻¹ := by
    have aux_sym_5406 : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
      rw [Real.rpow_neg h_step_41466.le]; norm_cast
    have h1 : sc.e * sc.T ≤ (sc.T ^ 20)⁻¹ * sc.T :=
      mul_le_mul_of_nonneg_right (he.trans aux_sym_5406.le) h_step_41466.le
    have h_step_9170 : (sc.T ^ 20)⁻¹ * sc.T = (sc.T ^ 19)⁻¹ := by field_simp
    have hp : 1600 * sc.T ^ 2 ≤ sc.T ^ 19 := by
      have : sc.T ≤ sc.T ^ 17 := le_self_pow₀ aux_sym_9572 (by norm_num)
      calc 1600 * sc.T ^ 2 ≤ sc.T ^ 17 * sc.T ^ 2 := by gcongr; linarith
        _ = sc.T ^ 19 := by ring
    have h2 : 1600 * (sc.T ^ 19)⁻¹ ≤ (sc.T ^ 2)⁻¹ := by
      rw [show (1600 : ℝ) * (sc.T ^ 19)⁻¹ = 1600 / sc.T ^ 19 by ring, show (sc.T ^ 2)⁻¹ = 1 / sc.T ^ 2 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h3 : (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ h_step_41466 (by nlinarith)
    rw [h_step_9170] at h1
    have h_step_52904 : 0 ≤ sc.e * sc.T := mul_nonneg sc.aux_sym_1729.le h_step_41466.le
    constructor <;> linarith
  obtain ⟨h_step_40367, h_step_11843⟩ := h_step_14050
  obtain ⟨B, h_step_53770, hBX⟩ := aux_sym_1256.aux_lem_9289 (ZMod Q) hX.1
  have h_step_16059 : AuxNs2909 (fun o => (B o, X o)) := aux_sym_3104.2 ⟨h_step_53770, hX, hBX⟩
  have hB' : AuxNs2909 (aux_sym_76 B (aux_sym_1850 X)) := by
    have h := Indep.aux_sym_4519 h_step_53770 hBX fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
    exact h.1
  have h_step_12468 : Loc B := h_step_53770.1
  have h_step_45346 : AuxNs3846 (aux_sym_9505 w.A.toAuxStruct53 B) := aux_lem_13361 h_step_12468
  have hFf : aux_sym_34 B (aux_sym_9505 w.A.toAuxStruct53 B) := aux_sym_9660 h_step_12468
  have hH : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B) ^ 2 = Real.log Q := by
    rw [aux_eq_lem_12804 h_step_12468, AuxNs2909.H h_step_53770, ZMod.card]
  have h_step_32509 : ∀ p : w.A.M.F, aux_sym_34 X p → aux_sym_6129 p (aux_sym_9505 w.A.toAuxStruct53 B) = 0 := fun p hp => by
    have h := AuxNs2796.aux_eq_lem_7479 hBX h_step_45346 hFf (aux_lem_18798 (w := w) X) hp
    rw [aux_sym_4274, aux_eq_zero_lem_1076] at h
    rw [aux_sym_876]; exact h
  have aux_sym_10311 := ζ.cell Q hQ h_step_6634 h_step_463 B X h_step_16059
  have aux_sym_519 := ζ'.cell Q hQ h_step_6634 h_step_53617 B X h_step_16059
  have aux_sym_3979 := h_step_49150.cell Q hQ h_step_6634 h_step_1093 B X h_step_16059
  have fx : aux_sym_34 X (ζ.Y X) := ζ.fix X hX
  have aux_sym_10730 : aux_sym_34 X (ζ'.Y X) := ζ'.fix X hX
  have aux_sym_4243 : aux_sym_34 X (h_step_49150.Y X) := h_step_49150.fix X hX
  have aux_sym_4 := h_step_463.le_of_nnreal_lem_24 w hB'
  have aux_sym_6050 := h_step_53617.le_of_nnreal_lem_24 w hB'
  have aux_sym_9297 := h_step_1093.le_of_nnreal_lem_24 w hB'
  have h_step_43612 := h_step_463.aux_le_lem_3977 w h_step_53617 hB'
  have h_step_3289 := h_step_463.aux_le_lem_3977 w h_step_1093 hB'
  have iBM := h_step_53617.aux_le_lem_3977 w h_step_1093 hB'
  have xA := hζ.aux_sym_9005 X hX
  have aux_sym_2552 := hζ'.aux_sym_9005 X hX
  have mM := h_step_6966.aux_sym_9005 X hX
  have aux_sym_1756 := (log_le_of_zmod_nnreal_lem_2 h_step_463 hB').trans h_step_32529
  have aux_sym_9892 := (log_le_of_zmod_nnreal_lem_2 h_step_53617 hB').trans h_step_32529
  have aux_sym_3479 := (log_le_of_zmod_nnreal_lem_2 h_step_1093 hB').trans h_step_32529
  have I : ∀ {c d : ℕ → ℝ → ℝ≥0} (_ : w.AuxNs3805 sc Q c) (_ : w.AuxNs3805 sc Q d) (k : ℕ),
      Integrable (fun μ => (c k μ : ℝ) * d k μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun aux_sym_1681 aux_sym_5860 k => measure_integrable_of_measurable_lem_2 aux_sym_1681.aux_sym_3831.1 aux_sym_5860.aux_sym_3831.1 aux_sym_1681.le_one aux_sym_5860.le_one aux_sym_1681.supp k
  have h_step_52026 := nnreal_eq_of_measure_integrable_lem (n := sc.n) (I h_step_463 h_step_463) (I h_step_463 h_step_53617)
  have h_step_29837 := nnreal_eq_of_measure_integrable_lem (n := sc.n) (I h_step_53617 h_step_463) (I h_step_53617 h_step_53617)
  have h_step_7624 := nnreal_eq_of_measure_integrable_lem (n := sc.n) (I h_step_1093 h_step_463) (I h_step_1093 h_step_53617)
  have h_step_13263 := eq_of_nnreal_lem_241 sc.n b a
  have h_step_37844 := eq_of_nnreal_lem_241 sc.n ((1 / 2 : ℝ≥0) • (a + b)) a
  have h_step_52718 := eq_of_nnreal_lem_241 sc.n ((1 / 2 : ℝ≥0) • (a + b)) b
  set F := aux_sym_9505 w.A.toAuxStruct53 B with hF
  set u := h_step_463.Y (aux_sym_76 B (aux_sym_1850 X)) with hu
  set v := h_step_53617.Y (aux_sym_76 B (aux_sym_1850 X)) with aux_sym_6589
  set z := h_step_1093.Y (aux_sym_76 B (aux_sym_1850 X)) with hz
  set x := ζ.Y X with hx
  set y := ζ'.Y X with hy
  set aux_sym_9701 := h_step_49150.Y X with aux_sym_2239
  rw [h_step_7495] at xA aux_sym_2552 mM
  have nu : aux_sym_2804 u ≤ 2 * S := hsq _ (aux_sym_6881 _) (by rw [abs_le] at aux_sym_4; linarith only [aux_sym_4.2, aux_sym_1756, h_step_40367, h_step_31518])
  have aux_sym_8261 : aux_sym_2804 v ≤ 2 * S := hsq _ (aux_sym_6881 _) (by rw [abs_le] at aux_sym_6050; linarith only [aux_sym_6050.2, aux_sym_9892, h_step_40367, h_step_31518])
  have nz : aux_sym_2804 z ≤ 2 * S := hsq _ (aux_sym_6881 _) (by rw [abs_le] at aux_sym_9297; linarith only [aux_sym_9297.2, aux_sym_3479, h_step_40367, h_step_31518])
  have aux_sym_8270 : aux_sym_2804 x ≤ 2 * S := hsq _ (aux_sym_6881 _) (by rw [abs_le] at xA; linarith only [xA.2, aux_sym_1756, h_step_31518])
  have ny : aux_sym_2804 y ≤ 2 * S := hsq _ (aux_sym_6881 _) (by rw [abs_le] at aux_sym_2552; linarith only [aux_sym_2552.2, aux_sym_9892, h_step_31518])
  have nm : aux_sym_2804 aux_sym_9701 ≤ 2 * S := hsq _ (aux_sym_6881 _) (by rw [abs_le] at mM; linarith only [mM.2, aux_sym_3479, h_step_31518])
  have h_step_46425 : aux_sym_2804 F ≤ 2 * S := hsq _ (aux_sym_6881 _) (by rw [hH]; linarith only [h_step_20625])
  have hSt : t ^ 4 ≤ S * t ^ 4 := le_mul_of_one_le_left (by positivity) hS1
  have aux_sym_8746 : ∀ j c : w.A.M.F, aux_sym_34 X c → dist (j ⊞₂ F) (c ⊞₂ F) ≤ 1 / sc.T → aux_sym_2804 j ≤ 2 * S →
      aux_sym_2804 c ≤ 2 * S → |aux_sym_2804 j ^ 2 - aux_sym_2804 c ^ 2| ≤ 2 * t ^ 4 → |aux_sym_6129 j F| ≤ 5 * S * t ^ 4 := by
    intro j c aux_sym_3081 d1 hj hc hq
    rw [h_step_7495] at d1
    have h := dist_le_lem_193 j c F (h_step_32509 c aux_sym_3081)
    have s1 : aux_sym_2804 (j ⊞₂ F) + aux_sym_2804 (c ⊞₂ F) ≤ 8 * S := by
      have := aux_le_lem_3176 j F; have := aux_le_lem_3176 c F; linarith
    have p1 : dist (j ⊞₂ F) (c ⊞₂ F) * (aux_sym_2804 (j ⊞₂ F) + aux_sym_2804 (c ⊞₂ F)) ≤ t ^ 4 * (8 * S) :=
      mul_le_mul d1 s1 (add_nonneg (aux_sym_6881 _) (aux_sym_6881 _)) (by positivity)
    calc |aux_sym_6129 j F| ≤ _ := h
      _ ≤ (t ^ 4 * (8 * S) + 2 * t ^ 4) / 2 := by gcongr
      _ ≤ 5 * S * t ^ 4 := by linarith only [hSt]
  have hα := aux_sym_8746 u x fx aux_sym_10311 nu aux_sym_8270 (by
    rw [abs_le] at aux_sym_4 xA ⊢; constructor <;> linarith only [aux_sym_4.1, aux_sym_4.2, xA.1, xA.2, h_step_40367])
  have hβ := aux_sym_8746 v y aux_sym_10730 aux_sym_519 aux_sym_8261 ny (by
    rw [abs_le] at aux_sym_6050 aux_sym_2552 ⊢; constructor <;> linarith only [aux_sym_6050.1, aux_sym_6050.2, aux_sym_2552.1, aux_sym_2552.2, h_step_40367])
  have hμ := aux_sym_8746 z aux_sym_9701 aux_sym_4243 aux_sym_3979 nz nm (by
    rw [abs_le] at aux_sym_9297 mM ⊢; constructor <;> linarith only [aux_sym_9297.1, aux_sym_9297.2, mM.1, mM.2, h_step_40367])
  have hmid : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ^ 2 ≤ 1600 * (sc.e * sc.T) := by
    have e1 : aux_sym_2804 ((2 : ℝ≥0) • z) ^ 2 = 4 * aux_sym_2804 z ^ 2 := by rw [aux_eq_lem_14871]; push_cast; ring
    have e2 : aux_sym_6129 (u ⊞₂ v) ((2 : ℝ≥0) • z) = 2 * aux_sym_6129 z (u ⊞₂ v) := by
      rw [eq_of_nnreal_lem_359, aux_sym_876 (u ⊞₂ v) z]; push_cast; ring
    have ib := aux_lem_27896 z u v
    have c1 := aux_sym_876 z u
    have c2 := aux_sym_876 z v
    have n1 := aux_eq_lem_15214 u v
    rw [dist_lem, e1, e2, n1]
    rw [abs_le] at aux_sym_4 aux_sym_6050 aux_sym_9297 h_step_43612 h_step_3289 iBM
    linarith only [aux_sym_4.1, aux_sym_4.2, aux_sym_6050.1, aux_sym_6050.2, aux_sym_9297.1, aux_sym_9297.2, h_step_43612.1, h_step_43612.2, h_step_3289.1, h_step_3289.2, iBM.1, iBM.2, ib, c1, c2,
      h_step_52026, h_step_29837, h_step_7624, h_step_13263, h_step_37844, h_step_52718]
  have h_step_34970 : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ≤ sc.T⁻¹ := by
    have h : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ^ 2 ≤ sc.T⁻¹ ^ 2 := by rw [inv_pow]; linarith only [hmid, h_step_11843]
    exact (pow_le_pow_iff_left₀ dist_nonneg (inv_nonneg.2 h_step_41466.le) two_ne_zero).1 h
  have hγ : |aux_sym_6129 (u ⊞₂ v) F - 2 * aux_sym_6129 z F| ≤ 2 * S * t ^ 4 := by
    have h := aux_le_lem_3977 F (u ⊞₂ v) ((2 : ℝ≥0) • z)
    rw [aux_sym_876 F (u ⊞₂ v), aux_sym_876 F ((2 : ℝ≥0) • z), aux_sym_1725] at h
    push_cast at h
    calc _ ≤ aux_sym_2804 F * dist (u ⊞₂ v) ((2 : ℝ≥0) • z) := h
      _ ≤ 2 * S * t ^ 4 := by rw [← aux_sym_4785]; exact mul_le_mul h_step_46425 h_step_34970 dist_nonneg (by linarith)
  have aux_sym_6035 : aux_sym_6129 (u ⊞₂ v) F - aux_sym_6129 u F - aux_sym_6129 v F ≤ 25 * S * t ^ 4 := by
    rw [abs_le] at hγ hα hβ hμ
    linarith only [hγ.1, hγ.2, hα.1, hβ.1, hμ.1, hμ.2]
  have h_step_37921 := aux_le_lem_5586 u v F nu aux_sym_8261 h_step_46425 aux_sym_6035
  have h_step_7549 := aux_le_lem_5586 x y F aux_sym_8270 ny h_step_46425 (δ := 0) (by
    rw [h_step_32509 x fx, h_step_32509 y aux_sym_10730, h_step_32509 (x ⊞₂ y) (AuxNs5947.aux_sym_459 fx aux_sym_10730)]; norm_num)
  simp only [mul_zero, Real.sqrt_zero, add_zero] at h_step_7549
  have aux_sym_5730 : dist (y ⊞₂ F) (v ⊞₂ F) ≤ t ^ 4 := by rw [dist_comm, ← h_step_7495]; exact aux_sym_519
  have dX : dist (x ⊞₂ F) (u ⊞₂ F) ≤ t ^ 4 := by rw [dist_comm, ← h_step_7495]; exact aux_sym_10311
  have t1 := aux_le_lem_3977 (x ⊞₂ F) (y ⊞₂ F) (v ⊞₂ F)
  have t2 := aux_le_lem_3977 (v ⊞₂ F) (x ⊞₂ F) (u ⊞₂ F)
  have aux_sym_10766 : aux_sym_2804 (x ⊞₂ F) ≤ 4 * S := by have := aux_le_lem_3176 x F; linarith
  have h_step_50721 : aux_sym_2804 (v ⊞₂ F) ≤ 4 * S := by have := aux_le_lem_3176 v F; linarith
  have p1 : aux_sym_2804 (x ⊞₂ F) * dist (y ⊞₂ F) (v ⊞₂ F) ≤ 4 * S * t ^ 4 :=
    mul_le_mul aux_sym_10766 aux_sym_5730 dist_nonneg (by linarith)
  have p2 : aux_sym_2804 (v ⊞₂ F) * dist (x ⊞₂ F) (u ⊞₂ F) ≤ 4 * S * t ^ 4 :=
    mul_le_mul h_step_50721 dX dist_nonneg (by linarith)
  have c1 := aux_sym_876 (x ⊞₂ F) (v ⊞₂ F)
  have c2 := aux_sym_876 (v ⊞₂ F) (u ⊞₂ F)
  have r1 : √(2 * (25 * S * t ^ 4)) ≤ 8 * S * t ^ 2 := by
    rw [show 8 * S * t ^ 2 = √((8 * S * t ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_right h_step_39907 (by positivity : (0 : ℝ) ≤ t ^ 4), (by positivity : (0 : ℝ) ≤ S ^ 2 * t ^ 4)])
  have hA1 : S * t ^ 4 ≤ S ^ 2 * t ^ 2 := mul_le_mul h_step_39907 h_step_36891 (by positivity) (by positivity)
  have hA2 : S ^ 2 * t ^ 2 ≤ S ^ 2 * t := mul_le_mul_of_nonneg_left aux_sym_4050 (by positivity)
  have aux_sym_1323 : 2 * S * √(2 * (25 * S * t ^ 4)) ≤ 16 * S ^ 2 * t ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 2 * S)]
  have r2 : 25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)) ≤ 41 * S ^ 2 * t ^ 2 := by linarith only [aux_sym_1323, hA1]
  have aux_sym_1252 : √(2 * (25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)))) ≤ 10 * S * t := by
    rw [show 10 * S * t = √((10 * S * t) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith only [r2, sq_nonneg (S * t)])
  have aux_sym_1492 : 3 * (2 * S) * √(2 * (25 * S * t ^ 4)) ≤ 48 * S ^ 2 * t ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 6 * S)]
  have aux_sym_4257 : 4 * (2 * S) * √(2 * (25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)))) ≤ 80 * S ^ 2 * t := by
    linarith only [mul_le_mul_of_nonneg_left aux_sym_1252 (by positivity : (0 : ℝ) ≤ 8 * S)]
  have fin : 25000 * (S ^ 2 * t) ≤ aux_decl_302 sc 2 ^ 2 := by
    have h_step_45460 : S ^ 2 * t = sc.T ^ ((1 / 1000 : ℝ) * 2 + -(1 / 4)) := by
      rw [Real.rpow_add h_step_41466, Real.rpow_mul h_step_41466.le, Real.rpow_two, h_step_38171, h_step_40009]
    have aux_sym_801 : aux_decl_302 sc 2 ^ 2 = sc.T ^ ((1 / 1000 : ℝ) * 2 + -(1 / 4)) * sc.T ^ (29 / 1125 : ℝ) := by
      unfold aux_decl_302
      rw [← Real.rpow_add h_step_41466, ← Real.rpow_two, ← Real.rpow_mul h_step_41466.le]
      congr 1
      norm_num
    have h_step_47760 : S ≤ sc.T ^ (29 / 1125 : ℝ) := by
      rw [h_step_38171]; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    rw [aux_sym_801, ← h_step_45460]
    have h0 : 0 ≤ S ^ 2 * t := by positivity
    have h_step_24191 : (25000 : ℝ) ≤ S := le_trans (by norm_num) aux_sym_4548
    linarith only [mul_le_mul_of_nonneg_left h_step_47760 h0, mul_le_mul_of_nonneg_left h_step_24191 h0]
  have hx0 := h_step_32509 x fx
  have hy0 := h_step_32509 y aux_sym_10730
  rw [abs_le] at h_step_37921 h_step_7549 h_step_43612 hα hβ t1 t2 ⊢
  constructor <;> linarith only [h_step_37921.1, h_step_37921.2, h_step_7549.1, h_step_7549.2, h_step_43612.1, h_step_43612.2, hα.1, hα.2, hβ.1, hβ.2, t1.1, t1.2,
    t2.1, t2.2, c1, c2, p1, p2, hx0, hy0, h_step_40367, aux_sym_1323, aux_sym_1492, aux_sym_4257, hA1, hA2, hSt, fin]

end aux_sym_10207.aux_sym_7357
