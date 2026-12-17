module
public import Proofs.Measure.MeasurableMeasurePrime9
public import Proofs.Polynomial.PolyZmodPrimeEq4
public import Proofs.Measure.MeasureZmodPrime69
public import Proofs.Measure.MeasurablePrimeNnreal2
public import Proofs.Measure.MeasurableMeasurePrimeEq6
public import Proofs.Measure.MeasurableMeasureIntegrable66
public import Proofs.Measure.MeasurableMeasureIntegralLt5
public import Proofs.Measure.MeasurableMeasureIntegrable85

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689.AuxNs5280

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs4689

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem sum_eq_zero_lem_8 (r : ℕ) : ∑ i : Fin (r + 1), aux_sym_7793 r i = 0 := by
  have h1 : ∑ i : Fin (r + 1), ((i : ℕ) : ℝ) = ∑ i ∈ Finset.range (r + 1), (i : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)
  have h2 : (∑ i ∈ Finset.range (r + 1), (i : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' : ((∑ i ∈ Finset.range (r + 1), i : ℕ) : ℝ) * 2 = (((r + 1) * r : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  simp only [AuxNs829.aux_sym_7793, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1]
  push_cast
  linarith

theorem sum_le_lem_148 (r : ℕ) : ∑ i : Fin (r + 1), aux_sym_7793 r i ^ 2 ≤ (r + 1) * (r : ℝ) ^ 2 := by
  have h : ∀ i : Fin (r + 1), aux_sym_7793 r i ^ 2 ≤ (r : ℝ) ^ 2 := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have aux_sym_8999 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    unfold AuxNs829.aux_sym_7793
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (r : ℝ) / 2 + (i : ℕ))
      (by linarith : (0 : ℝ) ≤ 3 * (r : ℝ) / 2 - (i : ℕ))]
  calc ∑ i : Fin (r + 1), aux_sym_7793 r i ^ 2 ≤ ∑ _i : Fin (r + 1), (r : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (r + 1) * (r : ℝ) ^ 2 := by simp

theorem sum_lem_52 (r : ℕ) (x A : ℝ) :
    ∑ i : Fin (r + 1), (x * aux_sym_7793 r i + A) ^ 2 =
      x ^ 2 * ∑ i : Fin (r + 1), aux_sym_7793 r i ^ 2 + (r + 1) * A ^ 2 := by
  have h : ∀ i : Fin (r + 1), (x * aux_sym_7793 r i + A) ^ 2 = x ^ 2 * aux_sym_7793 r i ^ 2 + 2 * x * A * aux_sym_7793 r i + A ^ 2 :=
    fun i => by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_eq_zero_lem_8, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem nnreal_sum_lem (r : ℕ) {A G : ℝ} (hG : 0 ≤ G) (h_step_5078 : G * r ≤ 2 * A) :
    ∑ i : Fin (r + 1), (((A + G * aux_sym_7793 r i).toNNReal : ℝ≥0) : ℝ) ^ 2 =
      G ^ 2 * ∑ i : Fin (r + 1), aux_sym_7793 r i ^ 2 + (r + 1) * A ^ 2 := by
  have h : ∀ i : Fin (r + 1), (((A + G * aux_sym_7793 r i).toNNReal : ℝ≥0) : ℝ) = G * aux_sym_7793 r i + A := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have h0 : 0 ≤ A + G * aux_sym_7793 r i := by
      unfold AuxNs829.aux_sym_7793
      nlinarith [mul_nonneg hG (sub_nonneg.2 hi)]
    rw [Real.coe_toNNReal _ h0]
    ring
  simp only [h]
  exact sum_lem_52 r G A

theorem aux_le_lem_5150 {g G R A T E : ℝ} (hg0 : 0 ≤ g) (hG : 0 ≤ G) (h_step_47354 : g ≤ max 1 G) (hR : 0 ≤ R)
    (hRE : R ≤ E) (hT : G ^ 2 * R + A ≤ T) : g ^ 2 * R + A ≤ T + E := by
  have hm : g ^ 2 ≤ 1 + G ^ 2 := by
    rcases le_total 1 G with h | h
    · rw [max_eq_right h] at h_step_47354
      nlinarith
    · rw [max_eq_left h] at h_step_47354
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hm hR]

omit [Fact p.Prime] in
theorem aux_eq_lem_5692 (L : NnrealStruct2 p n) :
    L.a • nnrealDef_146 r L.b L.c = nnrealDef_190 r (L.a • L.b) (L.a • L.c) := by
  funext i j μ
  show L.a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * L.b j μ + L.c j μ) =
    (r - (i : ℕ)) • (L.a * L.b j μ) + L.a * L.c j μ
  rw [nsmul_eq_mul]
  ring

theorem le_of_zmod_finset_lem_4 (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (L : NnrealStruct2 p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) (j : ℕ) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) :
    ∃ e : ℕ, Odd e ∧ (aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N (fun _ => L.a • L.b) j μ : ℝ) ≤
      max 1 (μ - 3 * |(L.a : ℝ) * L.b j μ - e * μ|) := by
  obtain ⟨h1, h2⟩ := aux_sym_9833.Cone.aux_lt_lem_227 hW hμ
  have hμ0 : 0 < μ := by linarith
  have h_step_21124 : μ ≠ 0 := hμ0.ne'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha0 : (0 : ℝ) ≤ L.a := L.a.2
  have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.fld_1478 j μ
  set ω : ℝ≥0 := L.a * L.b j μ / μ.toNNReal with hω
  have h_step_30796 : (ω : ℝ) = L.a * L.b j μ / μ := by
    rw [hω, NNReal.coe_div, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have h3 : 3 * (ω : ℝ) ≤ 2 * p := by
    rw [h_step_30796, ← mul_div_assoc, div_le_iff₀ hμ0]
    by_cases hb : L.b j μ = 0
    · rw [hb, NNReal.coe_zero]
      nlinarith [mul_pos hp0 hμ0]
    · have hlo := (L.fld_188 j μ hb).1
      have h3a := L.fld_1534
      nlinarith [mul_le_mul_of_nonneg_left hb1 ha0, mul_le_mul_of_nonneg_left hlo.le hp0.le, mul_pos hp0 hμ0]
  obtain ⟨e, he, hd⟩ := aux_sym_10207.AuxNs4689.le_of_zmod_nnreal_lem_5 hp hN h3
  refine ⟨e, he, ?_⟩
  have hg : (aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N (fun _ => L.a • L.b) j μ : ℝ) = μ * (aux_sym_10664 N ω : ℝ) := by
    show ((μ.toNNReal * aux_sym_10664 N ω : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  rw [hg]
  refine (mul_le_mul_of_nonneg_left hd hμ0.le).trans ?_
  rw [mul_max_of_nonneg _ _ hμ0.le]
  refine max_le_max ?_ (le_of_eq ?_)
  · rw [mul_one_div, div_le_one hp0]
    exact h2.le
  · rw [h_step_30796]
    have hq : (L.a : ℝ) * L.b j μ / μ - e = ((L.a : ℝ) * L.b j μ - e * μ) / μ := by
      field_simp
    rw [hq, abs_div, abs_of_pos hμ0]
    field_simp
    try ring

theorem aux_le_lem_3570 (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (L : NnrealStruct2 p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) {B : Set ℝ} (hB : measurableDef L B) (j : ℕ) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) :
    ∑ i : Fin (r + 1), ((aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N (fun _ => L.a • L.b) j μ : ℝ) * aux_sym_7793 r i +
        ∑ _v ∈ N, ((((L.a • L.c) j μ : ℝ≥0) : ℝ) + (r : ℝ) * (((L.a • L.b) j μ : ℝ≥0) : ℝ) / 2)) ^ 2 ≤
      ∑ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ finsetDef_406 L.a L.lo, ∑ i : Fin (r + 1), (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2 := by
  classical
  obtain ⟨h1, h2⟩ := aux_sym_9833.Cone.aux_lt_lem_227 hW hμ
  have hμ0 : 0 < μ := by linarith
  have ha0 : (0 : ℝ) < L.a := L.a_pos
  have aux_sym_989 : (0 : ℝ) ≤ L.b j μ := (L.b j μ).2
  have hc0 : (0 : ℝ) ≤ L.c j μ := (L.c j μ).2
  have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.fld_1478 j μ
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_32045 : (0.76 : ℝ) = 19 / 25 := by norm_num
  have h_step_22641 : ∑ _v ∈ N, ((((L.a • L.c) j μ : ℝ≥0) : ℝ) + (r : ℝ) * (((L.a • L.b) j μ : ℝ≥0) : ℝ) / 2) =
      3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
    rw [Finset.sum_const, hN, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    push_cast
    ring
  rw [h_step_22641, sum_lem_52]
  have hg0 : (0 : ℝ) ≤ aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N (fun _ => L.a • L.b) j μ := NNReal.coe_nonneg _
  have h_step_12408 : 0 ≤ ∑ i : Fin (r + 1), aux_sym_7793 r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hRE := sum_le_lem_148 r
  have h_step_6216 : 0 ≤ ∑ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h_step_16490 : 0 ≤ ∑ e ∈ finsetDef_406 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have h_step_13241 : 0 ≤ ∑ i : Fin (r + 1), (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨e', aux_sym_7719, aux_sym_1561⟩ := le_of_zmod_finset_lem_4 hW hp L hN j hμ
  by_cases hhi : μ ∈ auxDef_1974 (L.a : ℝ)
  ·
    have h_step_9441 : 19 / 25 * (L.a : ℝ) ≤ μ := by
      have h := (show 0.76 * (L.a : ℝ) ≤ μ from hhi)
      rwa [h_step_32045] at h
    have h_step_41509 : 0 ≤ aux_sym_8122 L.a L.b j μ := by
      unfold aux_sym_8122
      exact le_max_left _ _
    have h_step_51441 : aux_sym_8122 L.a L.b j μ ≤ 3 * L.a * L.b j μ := by
      unfold aux_sym_8122
      refine max_le (by positivity) ?_
      have := min_le_left ((L.a : ℝ) * L.b j μ) μ
      nlinarith
    have h_step_22961 : ∑ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2 =
        aux_sym_8122 L.a L.b j μ ^ 2 * ∑ i : Fin (r + 1), aux_sym_7793 r i ^ 2 +
          (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2)) ^ 2 := by
      simp only [nnrealIndicatorDef_4, Set.indicator_of_mem hhi]
      exact nnreal_sum_lem r h_step_41509 (by nlinarith [mul_le_mul_of_nonneg_right h_step_51441 hr0, mul_nonneg ha0.le hc0])
    refine aux_le_lem_5150 hg0 h_step_41509 (aux_sym_1561.trans (max_le_max le_rfl ?_)) h_step_12408 hRE (by linarith)
    unfold aux_sym_8122
    rcases aux_sym_7719 with ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine le_max_of_le_right ?_
      have h_step_48525 : (((2 * 0 + 1 : ℕ) : ℝ)) = 1 := by norm_num
      rw [h_step_48525, one_mul]
      rcases le_total ((L.a : ℝ) * L.b j μ) μ with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        linarith
    · refine le_trans ?_ (le_max_left _ _)
      have aux_sym_6640 : (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast
        linarith
      have hab : (L.a : ℝ) * L.b j μ ≤ L.a := by nlinarith
      nlinarith [neg_le_abs ((L.a : ℝ) * L.b j μ - ((2 * k + 1 : ℕ) : ℝ) * μ),
        mul_le_mul_of_nonneg_right aux_sym_6640 hμ0.le]
  · have hlt : μ < 19 / 25 * (L.a : ℝ) := by
      have h := not_le.1 (show ¬ (0.76 * (L.a : ℝ) ≤ μ) from hhi)
      rwa [h_step_32045] at h
    have h_step_8123 := hB.2 j μ hhi
    have aux_sym_6647 : (L.b j μ : ℝ) = 0 → ∀ e : ℕ, Odd e → μ - 3 * |(L.a : ℝ) * L.b j μ - e * μ| ≤ 0 := by
      intro hb e he
      rw [hb, mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have : (1 : ℝ) ≤ e := Nat.one_le_cast.2 he.pos
      nlinarith [mul_le_mul_of_nonneg_right this hμ0.le]
    by_cases aux_sym_8976 : ∃ e ∈ finsetDef_406 (L.a : ℝ) L.lo, μ ∈ auxDef_12375 (L.a : ℝ) B e
    · obtain ⟨e, aux_sym_10470, h_step_47537⟩ := aux_sym_8976
      have h_step_50404 : μ ∈ B := h_step_47537.1.1
      have h_step_18966 : |(L.a : ℝ) - e * μ| < μ / 3 := h_step_47537.2
      have h_step_13455 : ∑ i : Fin (r + 1), (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2 ≤
          ∑ e ∈ finsetDef_406 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun e => ∑ i : Fin (r + 1), (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2)
          (fun e _ => Finset.sum_nonneg fun i _ => sq_nonneg _) aux_sym_10470
      by_cases hj : j < L.aux_sym_7644
      · have hb : L.b j μ = 1 := by rw [h_step_8123]; exact if_pos ⟨hj, h_step_50404⟩
        have h_step_42392 : (L.b j μ : ℝ) = 1 := by rw [hb, NNReal.coe_one]
        have h_step_41509 : 0 ≤ aux_sym_8722 L.a e μ := by
          unfold aux_sym_8722
          exact le_max_left _ _
        have h_step_51441 : aux_sym_8722 L.a e μ ≤ μ := by
          unfold aux_sym_8722
          exact max_le hμ0.le (by linarith [abs_nonneg ((L.a : ℝ) - e * μ)])
        have aux_sym_8910 : ∑ i : Fin (r + 1), (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2 =
            aux_sym_8722 L.a e μ ^ 2 * ∑ i : Fin (r + 1), aux_sym_7793 r i ^ 2 +
              (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2)) ^ 2 := by
          simp only [nnrealIndicatorDef_2, Set.indicator_of_mem h_step_47537, if_pos hj]
          exact nnreal_sum_lem r h_step_41509 (by nlinarith [mul_le_mul_of_nonneg_right h_step_51441 hr0,
            mul_le_mul_of_nonneg_right (by linarith : μ ≤ 3 * (L.a : ℝ)) hr0, mul_nonneg ha0.le hc0])
        have hA : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) =
            3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) := by
          rw [h_step_42392, mul_one]
        rw [hA]
        refine aux_le_lem_5150 hg0 h_step_41509 (aux_sym_1561.trans (max_le_max le_rfl ?_)) h_step_12408 hRE (by linarith)
        rw [h_step_42392, mul_one]
        by_cases hee : e' = e
        · subst hee
          unfold aux_sym_8722
          exact le_max_right _ _
        · refine le_trans ?_ h_step_41509
          rcases abs_lt.1 h_step_18966 with ⟨hc1, aux_sym_514⟩
          rcases Nat.lt_or_gt_of_ne hee with h | h
          · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h
            have := mul_le_mul_of_nonneg_right hc hμ0.le
            linarith [le_abs_self ((L.a : ℝ) - e' * μ)]
          · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h
            have := mul_le_mul_of_nonneg_right hc hμ0.le
            linarith [neg_le_abs ((L.a : ℝ) - e' * μ)]
      · have hbz : (L.b j μ : ℝ) = 0 := by
          rw [congrFun (L.fld_371.2.2.2 j (not_lt.1 hj)) μ, Pi.zero_apply, NNReal.coe_zero]
        have hcz : (L.c j μ : ℝ) = 0 := by
          rw [congrFun (L.fld_1563.2.2.2 j (not_lt.1 hj)) μ, Pi.zero_apply, NNReal.coe_zero]
        have h_step_37854 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) = 0 := by
          rw [hbz, hcz]
          ring
        refine aux_le_lem_5150 hg0 le_rfl (aux_sym_1561.trans (max_le_max le_rfl (aux_sym_6647 hbz e' aux_sym_7719))) h_step_12408 hRE ?_
        rw [h_step_37854]
        linarith
    ·
      have h_step_12352 : μ ∈ iUnionDef_2 (L.a : ℝ) L.lo B := by
        intro hmem
        rcases hmem with h | h
        · exact hhi h
        · obtain ⟨e, he, hm⟩ := Set.mem_iUnion₂.1 h
          exact aux_sym_8976 ⟨e, he, hm⟩
      have h_step_37854 : 0 ≤ 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by positivity
      have h_step_48542 : ∑ i : Fin (r + 1), (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 =
          (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2)) ^ 2 := by
        simp only [nnrealIndicatorDef_8, Set.indicator_of_mem h_step_12352, Real.coe_toNNReal _ h_step_37854, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      have aux_sym_3898 : μ - 3 * |(L.a : ℝ) * L.b j μ - e' * μ| ≤ 0 := by
        by_contra hpos
        push_neg at hpos
        by_cases hbz : (L.b j μ : ℝ) = 0
        · exact absurd (aux_sym_6647 hbz e' aux_sym_7719) (not_le.2 hpos)
        · have h_step_8747 : L.b j μ ≠ 0 := fun h => hbz (by rw [h, NNReal.coe_zero])
          have h_step_28198 : j < L.aux_sym_7644 ∧ μ ∈ B := by
            by_contra hc
            rw [if_neg hc] at h_step_8123
            exact h_step_8747 h_step_8123
          have h_step_27555 : (L.b j μ : ℝ) = 1 := by rw [h_step_8123, if_pos h_step_28198, NNReal.coe_one]
          have hlo := (L.fld_188 j μ h_step_8747).1
          rw [h_step_27555, mul_one] at hpos
          have aux_sym_446 : |(L.a : ℝ) - e' * μ| < μ / 3 := by linarith
          have hmem : μ ∈ auxDef_12375 (L.a : ℝ) B e' := ⟨⟨h_step_28198.2, hhi⟩, aux_sym_446⟩
          have h_step_19886 : e' ∈ finsetDef_406 (L.a : ℝ) L.lo := by
            refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)), aux_sym_7719⟩
            have h_step_21650 : (2 : ℝ) ≤ L.lo := L.fld_1020
            have he1 : (1 : ℝ) ≤ e' := Nat.one_le_cast.2 aux_sym_7719.pos
            rcases abs_lt.1 aux_sym_446 with ⟨hc1, aux_sym_514⟩
            rw [le_div_iff₀ (by linarith)]
            linarith [mul_le_mul_of_nonneg_left hlo.le (by linarith : (0 : ℝ) ≤ e'),
              mul_le_mul_of_nonneg_right he1 hμ0.le]
          exact aux_sym_8976 ⟨e', h_step_19886, hmem⟩
      exact aux_le_lem_5150 hg0 le_rfl (aux_sym_1561.trans (max_le_max le_rfl aux_sym_3898)) h_step_12408 hRE (by linarith)

theorem integrable_lem_2 {t : aux_decl_584 r} (ht : auxDef_3059 n t) (i : Fin (r + 1)) (j : ℕ) :
    Integrable (fun μ => (t i j μ : ℝ) ^ 2) ((measureEnnrealDef p).restrict (aux_decl_165 p)) := by
  haveI : IsFiniteMeasure (measureEnnrealDef p) := aux_sym_9833.AuxNs257.aux_lem_18775
  obtain ⟨hm, ⟨C, hC⟩, -, -⟩ := ht i
  refine Integrable.of_bound (((hm j).coe_nnreal_real.pow_const 2).aestronglyMeasurable) ((C : ℝ) ^ 2)
    (Filter.Eventually.of_forall fun μ => ?_)
  have h0 : (0 : ℝ) ≤ t i j μ := NNReal.coe_nonneg _
  have h1 : (t i j μ : ℝ) ≤ C := by exact_mod_cast hC j μ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith

end aux_sym_10207.AuxNs4689.AuxNs5280
