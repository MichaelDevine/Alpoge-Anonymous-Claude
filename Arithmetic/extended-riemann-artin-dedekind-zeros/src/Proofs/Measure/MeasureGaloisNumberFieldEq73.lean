module

public import Proofs.Measure.MeasureGaloisNumberFieldExists15
public import Proofs.Measure.MeasureGaloisNumberFieldEq17
public import Proofs.Measure.MeasureGaloisNumberField101
public import Proofs.Measure.MeasureGaloisNumberFieldLe71
public import Proofs.Measure.MeasureGaloisNumberFieldLe286
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero8
public import Proofs.Measure.MeasureGaloisNumberField252
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero9
public import Proofs.Galois.GaloisNumberFieldDistLe21
public import Proofs.NumberField.NumberFieldIdealRingHomLe2
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Galois.GaloisNumberFieldDistLe13
public import Proofs.Measure.MeasurableMeasureGalois2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs4779.aux_eq_lem_6325 (E : AuxNs3964 L) : (E.A : ℝ) = E.g.β * E.Z := by
  unfold AuxNs3964.A
  exact Real.coe_toNNReal _ (mul_nonneg E.g.fld_2271.le (le_trans (by norm_num) E.aux_sym_5516))

theorem AuxNs4779.aux_sym_6813 (E : AuxNs3964 L) (k : ℕ) :
    (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.fld_2271
  have he : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos h_step_1054 k)
  set aux_sym_2279 : ℝ := E.Z⁻¹ with hzi
  have h_step_9372 : 0 < aux_sym_2279 := inv_pos.mpr h_step_1054
  have h_step_25763 : aux_sym_2279 ≤ 1 / 100 := by
    rw [hzi]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have h_step_43396 : E.Z * aux_sym_2279 = 1 := mul_inv_cancel₀ h_step_1054.ne'
  have hw : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * aux_sym_2279 * aux_sym_2279 := by
    rw [hzi, pow_add, mul_inv, pow_two, mul_inv]; ring
  rw [AuxNs4779.aux_eq_lem_6325, hw]
  have aux_sym_4595 : aux_sym_2279 + 2 * (aux_sym_2279 * aux_sym_2279) ≤ 1 := by nlinarith
  have hbe : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  have h1 : E.g.β * E.Z * ((E.Z ^ k)⁻¹ * aux_sym_2279 * aux_sym_2279) = E.g.β * (E.Z ^ k)⁻¹ * aux_sym_2279 := by
    linear_combination (E.g.β * (E.Z ^ k)⁻¹ * aux_sym_2279) * h_step_43396
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_4595 hbe]

theorem AuxNs4779.le_of_dist_nnreal_lem_5 {K : Type} [Field K] {N : aux_sym_3844.{0} K} {ξ α k ζ : N.F} {t : ℝ≥0} (ht : 1 ≤ t)
    {e R : ℝ} (he : 0 ≤ e) (hR : 0 ≤ R) (hd : dist ξ α ≤ aux_sym_2804 k) (hk : aux_sym_2804 k ^ 2 - e ≤ aux_sym_6129 ξ k)
    (hα : aux_sym_6129 α (ζ ⊞₂ t • k) ≤ (1 + t) * e + R * e) :
    aux_sym_6129 ξ ζ ≤ aux_sym_6129 k ζ + aux_sym_2804 ζ ^ 2 / (2 * t) + 2 * t * ((2 + R) * e) := by
  have aux_sym_9449 : (0 : ℝ≥0) < t := lt_of_lt_of_le one_pos ht
  have aux_sym_799 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine aux_sym_10207.AuxNs2966.of_nnreal_lem_367 aux_sym_9449 hd ?_ ?_
  · nlinarith [mul_nonneg hR he]
  · have h := mul_nonneg (sub_nonneg.2 aux_sym_799) (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + R) he)
    nlinarith

theorem AuxNs4779.aux_le_lem_4332 {D W : ℝ} (hD : 1 ≤ D) (hW : 1 ≤ W) :
    (D ^ 3 * W ^ 2)⁻¹ + D ^ 2 / (2 * (D ^ 2 * W)) + 2 * (D ^ 2 * W) * ((2 + D) * (D ^ 3 * W ^ 2)⁻¹) ≤
      8 * W⁻¹ := by
  have hD0 : 0 < D := by linarith
  have h_step_30850 : 0 < W := by linarith
  have aux_sym_5308 : (1 : ℝ) ≤ D ^ 3 := one_le_pow₀ hD
  have h1 : (D ^ 3 * W ^ 2)⁻¹ ≤ W⁻¹ := by
    apply inv_anti₀ h_step_30850
    nlinarith
  have h2 : D ^ 2 / (2 * (D ^ 2 * W)) = W⁻¹ / 2 := by
    field_simp
  have h3 : 2 * (D ^ 2 * W) * ((2 + D) * (D ^ 3 * W ^ 2)⁻¹) = (4 / D + 2) * W⁻¹ := by
    field_simp
    ring
  have h4 : 4 / D ≤ 4 := div_le_self (by norm_num) hD
  have h_step_34015 : 0 ≤ W⁻¹ := by positivity
  rw [h2, h3]
  nlinarith

theorem AuxNs4779.aux_lem_17590 {Z : ℝ} (aux_sym_5944 : 100 ≤ Z) (N k : ℕ) :
    Z ^ (2 * N + k + 6) = (Z ^ N) ^ 2 * Z ^ (k + 6) ∧ Z ^ (3 * N + 2 * k + 12) = (Z ^ N) ^ 3 * (Z ^ (k + 6)) ^ 2 ∧
      8 * (Z ^ (k + 6))⁻¹ ≤ (Z ^ (k + 2))⁻¹ ∧ Z * (Z ^ (k + 6))⁻¹ ≤ (Z ^ (k + 2))⁻¹ := by
  have h_step_1054 : 0 < Z := by linarith
  have hW : Z ^ (k + 6) = Z ^ (k + 2) * Z ^ 4 := by rw [← pow_add]
  have hP : 0 < Z ^ (k + 2) := pow_pos h_step_1054 _
  have h_step_1067 : 8 ≤ Z ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) aux_sym_5944 4]
  have h_step_25298 : Z ≤ Z ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) aux_sym_5944 3]
  refine ⟨by rw [← pow_mul, ← pow_add]; congr 1; ring, by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring, ?_, ?_⟩
  · have hi : 0 < (Z ^ (k + 2))⁻¹ := inv_pos.mpr hP
    have h_step_21241 : 8 * (Z ^ 4)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h_step_1067
    rw [hW, mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left h_step_21241 hi.le]
  · have hi : 0 < (Z ^ (k + 2))⁻¹ := inv_pos.mpr hP
    have h4 : Z * (Z ^ 4)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h_step_25298
    rw [hW, mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left h4 hi.le]

set_option maxHeartbeats 800000 in
theorem aux_le_lem_9208 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, (E.A : ℝ) * F.auxDef_2214 - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (F.aux_sym_3549 j) (F.aux_sym_9900 j) - E.S.b F.aux_sym_1951 (F.aux_sym_9900 j) := by
  intro κ k
  obtain ⟨κ', cN, h_step_2645⟩ := AuxNs4779.aux_eq_zero_lem_1201 (L := L) κ
  obtain ⟨h_step_49463, h_step_29593⟩ := nnreal_eq_zero_lem_7 (L := L) κ
  obtain ⟨h_step_50402, h_step_35146⟩ := aux_eq_lem_11342 (L := L)
  obtain ⟨h_step_54611, h_step_20527⟩ := aux_le_lem_6974 (L := L)
  obtain ⟨aux_sym_6792, hP⟩ := AuxNs4779.aux_le_lem_8348 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_step_10785, h_step_55255⟩ := dist_nnreal_le_lem_29 hH (2 * (κ' + κ + 1) + k + 6) (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_step_40371, h_step_50880⟩ := aux_le_lem_888 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_step_31108, hSt⟩ := nnreal_finset_le_lem_7 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_step_24890, hU⟩ := aux_eq_zero_lem_1296 (L := L) (κ + 1) (k + 2)
  refine ⟨cN + h_step_49463 + h_step_50402 + h_step_54611 + aux_sym_6792 + h_step_10785 + h_step_40371 + h_step_31108 + h_step_24890, fun E hE F hM j => ?_⟩
  have h_step_1921 : ∀ c', c' ≤ cN + h_step_49463 + h_step_50402 + h_step_54611 + aux_sym_6792 + h_step_10785 + h_step_40371 + h_step_31108 + h_step_24890 → E.AuxNs149 c' := fun _ h => hE.mono h
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  set N := κ' + κ + 1 with hN
  obtain ⟨h_step_10907, hpow2, h_step_23597, aux_sym_1113⟩ := AuxNs4779.aux_lem_17590 aux_sym_5944 N k
  set a := 2 * N + k + 6 with ha
  obtain ⟨hp0, -, hnp, -⟩ := h_step_2645 E (h_step_1921 cN (by omega)) F hM
  obtain ⟨h_step_19518, -, -, -⟩ := h_step_20527 E (h_step_1921 h_step_54611 (by omega)) F
  have h_step_10274 : E.AuxNs2627 F.m F.aux_sym_5344 F.q := h_step_19518 F.aux_sym_5344 (by simp) F.q (by simp)
  have aux_sym_3593 : E.AuxNs2627 F.m F.s F.q := h_step_19518 F.s (by simp) F.q (by simp)
  obtain ⟨-, -, -, h_step_33845, -⟩ := h_step_10274
  obtain ⟨-, -, -, h_step_39018, -⟩ := aux_sym_3593
  have hC := h_step_29593 E (h_step_1921 h_step_49463 (by omega)) F hM 1 le_rfl
  rw [F.aux_eq_lem_15903] at hC
  obtain ⟨-, aux_sym_9176, aux_sym_10309⟩ := hC
  have hs1 : (Pi.single j (1 : ℝ≥0) : Fin F.M → ℝ≥0) ≤ 1 := by
    intro i; simp only [Pi.one_apply, Pi.single_apply]; split_ifs <;> simp
  have h_step_54076 := h_step_29593 E (h_step_1921 h_step_49463 (by omega)) F hM (Pi.single j 1) hs1
  rw [F.aux_eq_lem_11723 j] at h_step_54076
  obtain ⟨-, h_step_3989, -⟩ := h_step_54076
  have h_step_2640 : aux_sym_2804 (F.aux_sym_3549 j) = F.aux_decl_458 := h_step_35146 E (h_step_1921 h_step_50402 (by omega)) F j
  obtain ⟨h_step_15747, -⟩ := hP E (h_step_1921 aux_sym_6792 (by omega)) F hM
  have h_step_46197 := h_step_15747 j
  have hu0 : (F.p ⊞₂ F.aux_sym_3549 j).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, hp0, h_step_3989, add_zero]
  have hpi := h_step_50880 E (h_step_1921 h_step_40371 (by omega)) F hM j
  obtain ⟨tt, h_step_36891⟩ : ∃ tt : ℝ≥0, (tt : ℝ) = E.Z ^ a := ⟨⟨E.Z ^ a, by positivity⟩, rfl⟩
  have h_step_48643 : 1 ≤ tt := by rw [← NNReal.coe_le_coe, NNReal.coe_one, h_step_36891]; exact one_le_pow₀ aux_sym_1266
  have h_step_29088 : (F.M : ℝ) ≤ E.Z ^ a := hM.trans (pow_le_pow_right₀ aux_sym_1266 (by omega))
  have hpb := h_step_55255 E (h_step_1921 h_step_10785 (by omega)) F h_step_29088 j tt h_step_48643 h_step_36891.le
  have hwt : (fun i : Fin F.M => if i = j then (1 : ℝ≥0) else (1 + tt)⁻¹) ≤ 1 := by
    intro i
    simp only [Pi.one_apply]
    split_ifs
    · exact le_rfl
    · exact inv_le_one_of_one_le₀ le_self_add
  have hst := hSt E (h_step_1921 h_step_31108 (by omega)) F hM F.aux_sym_5344 F.s _ h_step_33845 h_step_39018 (aux_le_lem_3797 F).2.1 (fun _ _ _ => le_rfl) hwt
  have hst' : aux_sym_6129 (E.S.aux_sym_27 F.p) (E.S.aux_sym_27 (F.aux_sym_4159 fun i => if i = j then 1 else (1 + tt)⁻¹)) ≤
      (E.Z ^ (3 * N + 2 * k + 12))⁻¹ := hst
  have hx : F.aux_sym_9900 j = E.S.aux_sym_344 (E.A • (F.p ⊞₂ F.aux_sym_3549 j)) := rfl
  have h2 := hU E (h_step_1921 h_step_24890 (by omega)) F.C (F.p ⊞₂ F.aux_sym_3549 j) aux_sym_9176 hu0 aux_sym_10309
  rw [← hx] at h2
  have hb : aux_sym_6129 (F.aux_sym_3549 j).aux_sym_2728 (E.A • (F.p ⊞₂ F.aux_sym_3549 j)).aux_sym_2728 ≤ E.S.b (F.aux_sym_3549 j) (F.aux_sym_9900 j) :=
    (E.S.aux_sym_195.dist_eq_zero_lem_4 _ _).1
  rw [aux_sym_9833.aux_eq_lem_12444 h_step_3989, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_9833.aux_eq_lem_12444 hu0, eq_of_nnreal_lem_359] at hb
  have aux_sym_903 := aux_lem_27896 (F.aux_sym_3549 j) F.p (F.aux_sym_3549 j)
  rw [aux_sym_2604, h_step_2640] at aux_sym_903
  have h_step_41649 : E.S.b F.aux_sym_1951 (F.aux_sym_9900 j) = (F.M : ℝ)⁻¹ * E.S.b F.C (F.aux_sym_9900 j) := by
    have h := E.S.aux_sym_195.aux_sym_1544 ((F.M : ℝ≥0)⁻¹) 0 F.C (F.aux_sym_9900 j)
    rw [aux_sym_6440.aux_eq_lem_6083] at h
    simpa [AuxNs6642.aux_sym_1951] using h
  have hd : dist (E.S.aux_sym_27 (F.p ⊞₂ F.aux_sym_3549 j)) (E.S.aux_sym_27 F.p) ≤ aux_sym_2804 (E.S.aux_sym_27 (F.aux_sym_3549 j)) := by
    calc _ ≤ dist (F.p ⊞₂ F.aux_sym_3549 j) F.p := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_64 E.S _ _
      _ = aux_sym_2804 (F.aux_sym_3549 j) := by rw [dist_comm, dist_eq_lem_127]
      _ = _ := (aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S _).symm
  have h_step_3248 := AuxNs6675.aux_le_lem_660 E.S (F.aux_sym_3549 j) F.p
  rw [aux_sym_7494 (F.aux_sym_3549 j) F.p] at h_step_3248
  have h_step_38002 : aux_sym_2804 F.C ≤ E.Z ^ N := aux_sym_10309.trans (pow_le_pow_right₀ aux_sym_1266 (by omega))
  have h_step_45556 : aux_sym_2804 F.p ≤ E.Z ^ N := hnp.trans (pow_le_pow_right₀ aux_sym_1266 (by omega))
  set e := (E.Z ^ (3 * N + 2 * k + 12))⁻¹ with he
  set D := E.Z ^ N with hD
  set W := E.Z ^ (k + 6) with hW
  have he0 : 0 ≤ e := by positivity
  have hD1 : (1 : ℝ) ≤ D := one_le_pow₀ aux_sym_1266
  have aux_sym_6200 : (1 : ℝ) ≤ W := one_le_pow₀ aux_sym_1266
  have aux_sym_5308 : (1 : ℝ) ≤ D ^ 3 := one_le_pow₀ hD1
  have heq : e = (D ^ 3 * W ^ 2)⁻¹ := by rw [he, hpow2]
  have h_step_39866 : e ≤ W⁻¹ := by
    rw [heq]
    exact inv_anti₀ (by positivity)
      ((le_self_pow₀ aux_sym_6200 (by norm_num : (2 : ℕ) ≠ 0)).trans (le_mul_of_one_le_left (by positivity) aux_sym_5308))
  have ha0 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have h_step_45916 : 0 ≤ E.g.β := E.g.fld_2271.le
  have hk : aux_sym_2804 (E.S.aux_sym_27 (F.aux_sym_3549 j)) ^ 2 - e ≤ aux_sym_6129 (E.S.aux_sym_27 (F.p ⊞₂ F.aux_sym_3549 j)) (E.S.aux_sym_27 (F.aux_sym_3549 j)) := by
    rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S]
    linarith
  have hα : aux_sym_6129 (E.S.aux_sym_27 F.p) (E.S.aux_sym_27 F.C ⊞₂ tt • E.S.aux_sym_27 (F.aux_sym_3549 j)) ≤ (1 + tt) * e + D * e := by
    have h1 := aux_sym_4249.aux_sym_10020.dist_le_lem_5 (E.S.aux_sym_27 F.p) (E.S.aux_sym_27 F.C ⊞₂ tt • E.S.aux_sym_27 (F.aux_sym_3549 j))
      ((1 + tt) • E.S.aux_sym_27 (F.aux_sym_4159 fun i => if i = j then 1 else (1 + tt)⁻¹))
    rw [eq_of_nnreal_lem_359] at h1
    have h_step_25308 : aux_sym_2804 (E.S.aux_sym_27 F.p) ≤ D := by rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S]; exact h_step_45556
    have h3 := mul_le_mul h_step_25308 hpb dist_nonneg (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hst' (show (0 : ℝ) ≤ ((1 + tt : ℝ≥0) : ℝ) by positivity)
    push_cast at h1 h4 ⊢
    linarith
  have hcone := AuxNs4779.le_of_dist_nnreal_lem_5 (ξ := E.S.aux_sym_27 (F.p ⊞₂ F.aux_sym_3549 j)) (α := E.S.aux_sym_27 F.p)
    (k := E.S.aux_sym_27 (F.aux_sym_3549 j)) (ζ := E.S.aux_sym_27 F.C) h_step_48643 he0 (by positivity : (0 : ℝ) ≤ D) hd hk hα
  rw [h_step_36891, h_step_10907] at hcone
  have h_step_38164 : aux_sym_2804 (E.S.aux_sym_27 F.C) ^ 2 ≤ D ^ 2 := by
    rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S]
    exact pow_le_pow_left₀ (aux_sym_6881 _) h_step_38002 2
  have hq : aux_sym_2804 (E.S.aux_sym_27 F.C) ^ 2 / (2 * (D ^ 2 * W)) ≤ D ^ 2 / (2 * (D ^ 2 * W)) :=
    div_le_div_of_nonneg_right h_step_38164 (by positivity)
  have h_step_5811 := AuxNs4779.aux_le_lem_4332 hD1 aux_sym_6200
  rw [← heq] at h_step_5811
  have h_step_44270 : aux_sym_6129 (E.S.aux_sym_27 (F.aux_sym_3549 j)) (E.S.aux_sym_27 F.C) ≤ F.aux_decl_458 ^ 2 + e := by rw [aux_sym_876]; exact hpi
  have hI : aux_sym_6129 (E.S.aux_sym_27 F.C) (E.S.aux_sym_27 (F.p ⊞₂ F.aux_sym_3549 j)) ≤ F.aux_decl_458 ^ 2 + (E.Z ^ (k + 2))⁻¹ := by
    rw [aux_sym_876]
    linarith
  have h_step_10671 : (E.A : ℝ) * e ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    rw [AuxNs4779.aux_eq_lem_6325]
    have h1 : E.Z * e ≤ E.Z * W⁻¹ := mul_le_mul_of_nonneg_left h_step_39866 h_step_1054.le
    have := mul_le_mul_of_nonneg_left (h1.trans aux_sym_1113) h_step_45916
    linarith
  have aux_sym_8976 : (E.A : ℝ) * F.aux_decl_458 ^ 2 - E.g.β * (E.Z ^ (k + 2))⁻¹ ≤ E.S.b (F.aux_sym_3549 j) (F.aux_sym_9900 j) := by
    have := mul_le_mul_of_nonneg_left (show F.aux_decl_458 ^ 2 - e ≤ aux_sym_6129 (F.aux_sym_3549 j) (F.p ⊞₂ F.aux_sym_3549 j) by linarith) ha0
    linarith
  have h_step_1806 := AuxNs4779.aux_sym_6813 E k
  rw [h_step_41649]
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.aux_sym_4649
  have h_step_32748 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
  have h_step_24833 : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hw0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have h_step_21486 : E.S.b F.C (F.aux_sym_9900 j) ≤ (E.A : ℝ) * F.aux_decl_458 ^ 2 + ((E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + E.g.β * (E.Z ^ (k + 2))⁻¹) := by
    have := mul_le_mul_of_nonneg_left hI ha0
    linarith
  have hMb := mul_le_mul_of_nonneg_left h_step_21486 h_step_32748
  have hM2 := mul_le_mul_of_nonneg_right h_step_24833
    (show 0 ≤ (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + E.g.β * (E.Z ^ (k + 2))⁻¹ by positivity)
  have hρ : (E.A : ℝ) * F.auxDef_2214 = (E.A : ℝ) * F.aux_decl_458 ^ 2 - (F.M : ℝ)⁻¹ * ((E.A : ℝ) * F.aux_decl_458 ^ 2) := by
    simp only [AuxNs6642.auxDef_2214]; ring
  rw [hρ]
  linarith

set_option maxHeartbeats 800000 in
theorem aux_le_lem_692 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.aux_sym_7479 F.x' ≤ (E.A : ℝ) * aux_sym_2804 F.aux_sym_7479 ^ 2 + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨κ', cN, h_step_2645⟩ := AuxNs4779.aux_eq_zero_lem_1201 (L := L) κ
  obtain ⟨h_step_49463, h_step_29593⟩ := nnreal_eq_zero_lem_7 (L := L) κ
  obtain ⟨h_step_54611, h_step_20527⟩ := aux_le_lem_6974 (L := L)
  obtain ⟨aux_sym_6792, hP⟩ := AuxNs4779.aux_le_lem_8348 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_step_42034, h_step_388⟩ := dist_nnreal_le_lem_19 hH (2 * (κ' + κ + 1) + k + 6) (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_step_31108, hSt⟩ := nnreal_finset_le_lem_7 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_step_847, h_step_43370⟩ := aux_le_lem_9843 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_step_24890, hU⟩ := aux_eq_zero_lem_1296 (L := L) κ' (k + 2)
  refine ⟨cN + h_step_49463 + h_step_54611 + aux_sym_6792 + h_step_42034 + h_step_31108 + h_step_847 + h_step_24890, fun E hE F hM => ?_⟩
  have h_step_1921 : ∀ c', c' ≤ cN + h_step_49463 + h_step_54611 + aux_sym_6792 + h_step_42034 + h_step_31108 + h_step_847 + h_step_24890 → E.AuxNs149 c' := fun _ h => hE.mono h
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  set N := κ' + κ + 1 with hN
  obtain ⟨h_step_10907, hpow2, h_step_23597, aux_sym_1113⟩ := AuxNs4779.aux_lem_17590 aux_sym_5944 N k
  set a := 2 * N + k + 6 with ha
  obtain ⟨hp0, h_step_15510, hnp, h_step_46393⟩ := h_step_2645 E (h_step_1921 cN (by omega)) F hM
  obtain ⟨h_step_19518, -, -, -⟩ := h_step_20527 E (h_step_1921 h_step_54611 (by omega)) F
  have h_step_10274 : E.AuxNs2627 F.m F.aux_sym_5344 F.q := h_step_19518 F.aux_sym_5344 (by simp) F.q (by simp)
  obtain ⟨-, -, -, h_step_33845, -⟩ := h_step_10274
  have h_step_31256 : (fun _ : Fin F.M => (F.M : ℝ≥0)⁻¹) ≤ 1 := fun _ =>
    inv_le_one_of_one_le₀ (by exact_mod_cast F.aux_sym_4649)
  have aux_sym_10051 := h_step_29593 E (h_step_1921 h_step_49463 (by omega)) F hM _ h_step_31256
  rw [F.nnreal_eq_lem_30] at aux_sym_10051
  obtain ⟨-, h_step_31440, h_step_37391⟩ := aux_sym_10051
  obtain ⟨-, h_step_19275⟩ := hP E (h_step_1921 aux_sym_6792 (by omega)) F hM
  have hu0 : (F.p ⊞₂ F.aux_sym_1951).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, hp0, h_step_31440, add_zero]
  have hpy := (h_step_43370 E (h_step_1921 h_step_847 (by omega)) F hM).1
  obtain ⟨tt, h_step_36891⟩ : ∃ tt : ℝ≥0, (tt : ℝ) = E.Z ^ a := ⟨⟨E.Z ^ a, by positivity⟩, rfl⟩
  have h_step_48643 : 1 ≤ tt := by rw [← NNReal.coe_le_coe, NNReal.coe_one, h_step_36891]; exact one_le_pow₀ aux_sym_1266
  have h_step_29088 : (F.M : ℝ) ≤ E.Z ^ a := hM.trans (pow_le_pow_right₀ aux_sym_1266 (by omega))
  obtain ⟨h_step_54988, h_step_3343, h_step_29954⟩ := h_step_388 E (h_step_1921 h_step_42034 (by omega)) F h_step_29088 tt h_step_48643 h_step_36891.le
  have hu1 : tt / (1 + tt) ≤ 1 := by rw [div_le_one (by positivity)]; exact le_add_self
  have h_step_38273 : aux_sym_4209.aux_sym_7508 E.g F.m ((tt / (1 + tt)) • F.aux_sym_5344) := aux_lem_4613 h_step_33845 hu1
  have hUS : ∀ τ j μ, ((tt / (1 + tt)) • F.aux_sym_5344) τ j μ ≤ F.s τ j μ := by
    intro τ j μ
    have h1 := (aux_le_lem_3797 F).2.1 τ j μ
    calc ((tt / (1 + tt)) • F.aux_sym_5344) τ j μ = (tt / (1 + tt)) * F.aux_sym_5344 τ j μ := rfl
      _ ≤ 1 * F.aux_sym_5344 τ j μ := mul_le_mul_of_nonneg_right hu1 zero_le
      _ = F.aux_sym_5344 τ j μ := one_mul _
      _ ≤ F.s τ j μ := h1
  have hst := hSt E (h_step_1921 h_step_31108 (by omega)) F hM _ _ _ h_step_38273 h_step_3343 hUS h_step_29954 h_step_31256
  rw [F.nnreal_eq_lem_30] at hst
  have hx : F.x' = E.S.aux_sym_344 (E.A • (F.p ⊞₂ F.aux_sym_1951)) := rfl
  have h2 := hU E (h_step_1921 h_step_24890 (by omega)) F.aux_sym_7479 (F.p ⊞₂ F.aux_sym_1951) h_step_15510 hu0 h_step_46393
  rw [← hx] at h2
  have hd : dist (E.S.aux_sym_27 (F.p ⊞₂ F.aux_sym_1951)) (E.S.aux_sym_27 F.aux_sym_1951) ≤ aux_sym_2804 (E.S.aux_sym_27 F.p) := by
    calc _ ≤ dist (F.p ⊞₂ F.aux_sym_1951) F.aux_sym_1951 := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_64 E.S _ _
      _ = aux_sym_2804 F.p := by rw [aux_sym_7494, dist_comm, dist_eq_lem_127]
      _ = _ := (aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S _).symm
  have h_step_3248 := AuxNs6675.aux_le_lem_660 E.S F.p F.aux_sym_1951
  have h_step_36532 : aux_sym_2804 F.aux_sym_1951 ≤ E.Z ^ N := h_step_37391.trans (pow_le_pow_right₀ aux_sym_1266 (by omega))
  have h_step_41742 : aux_sym_2804 F.aux_sym_7479 ≤ E.Z ^ N := h_step_46393.trans (pow_le_pow_right₀ aux_sym_1266 (by omega))
  set MX := E.ℛ.aux_sym_3555 ((tt / (1 + tt)) • F.aux_sym_5344) F.q F.X ⊞₂
    aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 (F.aux_sym_4646 (tt / (1 + tt))) F.q₁ (F.aux_sym_2741 k) with aux_sym_8470
  set e := (E.Z ^ (3 * N + 2 * k + 12))⁻¹ with he
  set D := E.Z ^ N with hD
  set W := E.Z ^ (k + 6) with hW
  have he0 : 0 ≤ e := by positivity
  have hD1 : (1 : ℝ) ≤ D := one_le_pow₀ aux_sym_1266
  have aux_sym_6200 : (1 : ℝ) ≤ W := one_le_pow₀ aux_sym_1266
  have heq : e = (D ^ 3 * W ^ 2)⁻¹ := by rw [he, hpow2]
  have ha0 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have h_step_45916 : 0 ≤ E.g.β := E.g.fld_2271.le
  have hk : aux_sym_2804 (E.S.aux_sym_27 F.p) ^ 2 - e ≤ aux_sym_6129 (E.S.aux_sym_27 (F.p ⊞₂ F.aux_sym_1951)) (E.S.aux_sym_27 F.p) := by
    rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S]
    linarith
  have hα : aux_sym_6129 (E.S.aux_sym_27 F.aux_sym_1951) (E.S.aux_sym_27 F.aux_sym_7479 ⊞₂ tt • E.S.aux_sym_27 F.p) ≤ (1 + tt) * e + D * e := by
    have h1 := aux_sym_4249.aux_sym_10020.dist_le_lem_5 (E.S.aux_sym_27 F.aux_sym_1951) (E.S.aux_sym_27 F.aux_sym_7479 ⊞₂ tt • E.S.aux_sym_27 F.p) ((1 + tt) • E.S.aux_sym_27 MX)
    rw [eq_of_nnreal_lem_359] at h1
    have h_step_13192 : aux_sym_2804 (E.S.aux_sym_27 F.aux_sym_1951) ≤ D := by rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S]; exact h_step_36532
    have h3 := mul_le_mul h_step_13192 h_step_54988 dist_nonneg (by positivity)
    have hst' : aux_sym_6129 (E.S.aux_sym_27 F.aux_sym_1951) (E.S.aux_sym_27 MX) ≤ e := by rw [aux_sym_876]; exact hst
    have h4 := mul_le_mul_of_nonneg_left hst' (show (0 : ℝ) ≤ ((1 + tt : ℝ≥0) : ℝ) by positivity)
    push_cast at h1 h4 ⊢
    linarith
  have hcone := AuxNs4779.le_of_dist_nnreal_lem_5 (ξ := E.S.aux_sym_27 (F.p ⊞₂ F.aux_sym_1951)) (α := E.S.aux_sym_27 F.aux_sym_1951)
    (k := E.S.aux_sym_27 F.p) (ζ := E.S.aux_sym_27 F.aux_sym_7479) h_step_48643 he0 (by positivity : (0 : ℝ) ≤ D) hd hk hα
  rw [h_step_36891, h_step_10907] at hcone
  have h_step_55645 : aux_sym_2804 (E.S.aux_sym_27 F.aux_sym_7479) ^ 2 ≤ D ^ 2 := by
    rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S]
    exact pow_le_pow_left₀ (aux_sym_6881 _) h_step_41742 2
  have hq : aux_sym_2804 (E.S.aux_sym_27 F.aux_sym_7479) ^ 2 / (2 * (D ^ 2 * W)) ≤ D ^ 2 / (2 * (D ^ 2 * W)) :=
    div_le_div_of_nonneg_right h_step_55645 (by positivity)
  have h_step_5811 := AuxNs4779.aux_le_lem_4332 hD1 aux_sym_6200
  rw [← heq] at h_step_5811
  have hI : aux_sym_6129 (E.S.aux_sym_27 F.aux_sym_7479) (E.S.aux_sym_27 (F.p ⊞₂ F.aux_sym_1951)) ≤ aux_sym_2804 F.aux_sym_7479 ^ 2 + (E.Z ^ (k + 2))⁻¹ := by
    rw [aux_sym_876]
    linarith
  have h_step_1806 := AuxNs4779.aux_sym_6813 E k
  have hw0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have hAI := mul_le_mul_of_nonneg_left hI ha0
  have h_step_4910 : 0 ≤ (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ := by positivity
  have h_step_31464 : 0 ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by positivity
  linarith

end aux_sym_10207.AuxNs3964

end
