module
public import Proofs.Measure.MeasurableMeasureZmodMem
public import Proofs.Polynomial.PolyZmodPrimeEq4
public import Proofs.Measure.MeasurablePrimeNnreal2
public import Proofs.Measure.MeasurableMeasureIntegrable66
public import Proofs.Measure.MeasurableMeasurePrimeEq6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689.AuxNs3473

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs4689

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem sum_eq_zero_lem_22 (r : ℕ) : ∑ i : Fin (r + 1), AuxNs829.aux_sym_7793 r i = 0 := by
  have key : ∀ m : ℕ, (∑ i ∈ Finset.range m, (i : ℝ)) * 2 = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
  have h2 : ∑ i : Fin (r + 1), ((i : ℕ) : ℝ) = ∑ i ∈ Finset.range (r + 1), (i : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ)) (r + 1)
  unfold AuxNs829.aux_sym_7793
  rw [Finset.sum_sub_distrib, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 := key (r + 1)
  push_cast at h3 ⊢
  linear_combination (-1 / 2 : ℝ) * h3

theorem aux_le_lem_1961 (i : Fin (r + 1)) : |AuxNs829.aux_sym_7793 r i| ≤ r / 2 := by
  unfold AuxNs829.aux_sym_7793
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

theorem sum_le_lem_453 (r : ℕ) : ∑ i : Fin (r + 1), AuxNs829.aux_sym_7793 r i ^ 2 ≤ (r + 1) * r ^ 2 := by
  have h : ∀ i : Fin (r + 1), AuxNs829.aux_sym_7793 r i ^ 2 ≤ (r : ℝ) ^ 2 := by
    intro i
    have hi := aux_le_lem_1961 i
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    rw [abs_le] at hi
    nlinarith [mul_nonneg (sub_nonneg.2 hi.2) (by linarith [hi.1] : (0 : ℝ) ≤ r / 2 + AuxNs829.aux_sym_7793 r i)]
  calc ∑ i : Fin (r + 1), AuxNs829.aux_sym_7793 r i ^ 2 ≤ ∑ _i : Fin (r + 1), (r : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (r + 1) * r ^ 2 := by simp

theorem sum_lem_58 (x A : ℝ) :
    ∑ i : Fin (r + 1), (x * AuxNs829.aux_sym_7793 r i + A) ^ 2 =
      (r + 1) * A ^ 2 + x ^ 2 * ∑ i : Fin (r + 1), AuxNs829.aux_sym_7793 r i ^ 2 := by
  have e : ∀ i : Fin (r + 1), (x * AuxNs829.aux_sym_7793 r i + A) ^ 2 =
      x ^ 2 * AuxNs829.aux_sym_7793 r i ^ 2 + 2 * x * A * AuxNs829.aux_sym_7793 r i + A ^ 2 := fun i => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_eq_zero_lem_22, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem le_of_nnreal_lem_153 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ aux_sym_8122 a b j μ := le_max_left _ _

theorem le_of_nnreal_lem_149 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : aux_sym_8122 a b j μ ≤ 3 * a * b j μ := by
  unfold aux_sym_8122
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

theorem le_of_zmod_nnreal_lem_39 (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (a : ℝ≥0)
    (b : ℕ → ℝ → ℝ≥0) (j : ℕ) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) (hab : 0.76 * ((a : ℝ) * b j μ) ≤ μ) :
    (aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N (fun _ => a • b) j μ : ℝ) ≤ max 1 (aux_sym_8122 a b j μ) := by
  have hμ' : 1 < μ ∧ μ < (p : ℝ) := by simpa [aux_decl_165, Set.mem_Ioo] using hμ
  have hμ0 : 0 < μ := by linarith [hμ'.1]
  have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
  have aux_sym_9449 : 0 ≤ (a : ℝ) * b j μ := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have ht : (a : ℝ) * b j μ ≤ 2 * μ := by norm_num at hab; linarith
  have hx : (((a • b) j μ / μ.toNNReal : ℝ≥0) : ℝ) = (a : ℝ) * b j μ / μ := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  have h3 : 3 * ((((a • b) j μ / μ.toNNReal : ℝ≥0)) : ℝ) ≤ 2 * p := by
    rw [hx]
    have : (a : ℝ) * b j μ / μ ≤ 2 := by rw [div_le_iff₀ hμ0]; linarith
    linarith
  obtain ⟨e, he, hd⟩ := le_of_zmod_nnreal_lem_5 hp hN h3
  have hg : (aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N (fun _ => a • b) j μ : ℝ) =
      μ * (aux_sym_10664 N ((a • b) j μ / μ.toNNReal) : ℝ) := by
    show ((μ.toNNReal * aux_sym_10664 N ((a • b) j μ / μ.toNNReal) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  rw [hg]
  rw [hx] at hd
  have hmul : μ * |(a : ℝ) * b j μ / μ - e| = |(a : ℝ) * b j μ - e * μ| := by
    have h := abs_mul μ ((a : ℝ) * b j μ / μ - e)
    rw [abs_of_pos hμ0] at h
    rw [← h]
    congr 1
    field_simp
  have hle := mul_le_mul_of_nonneg_left hd hμ0.le
  rw [mul_max_of_nonneg _ _ hμ0.le] at hle
  refine hle.trans (max_le ?_ ?_)
  · refine le_max_of_le_left ?_
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith [hμ'.2]
  · have aux_sym_4200 : μ * (1 - 3 * |(a : ℝ) * b j μ / μ - e|) = μ - 3 * |(a : ℝ) * b j μ - e * μ| := by
      rw [← hmul]; ring
    rw [aux_sym_4200]
    obtain ⟨k, rfl⟩ := he
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine le_max_of_le_right ?_
      unfold aux_sym_8122
      refine le_max_of_le_right ?_
      push_cast
      rcases le_total ((a : ℝ) * b j μ) μ with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        linarith
    · refine le_max_of_le_left ?_
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have habs : ((2 * k + 1 : ℕ) : ℝ) * μ - (a : ℝ) * b j μ ≤ |(a : ℝ) * b j μ - ((2 * k + 1 : ℕ) : ℝ) * μ| := by
        rw [abs_sub_comm]; exact le_abs_self _
      push_cast at habs ⊢
      nlinarith [mul_le_mul_of_nonneg_right hk' hμ0.le]

theorem sum_le_of_zmod_finset_lem_2 (hp : 7 ≤ p) (L : NnrealStruct2 p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (hhi : ∀ j μ, μ ∉ auxDef_1974 L.a → L.b j μ = 0 ∧ L.c j μ = 0) (j : ℕ) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) :
    ∑ i : Fin (r + 1), ((aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N (fun _ => L.a • L.b) j μ : ℝ) * AuxNs829.aux_sym_7793 r i +
        ∑ v ∈ N, (((L.a • L.c) j μ : ℝ) + r * ((L.a • L.b) j μ : ℝ) / 2)) ^ 2 ≤
      ∑ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2 + ∑ i : Fin (r + 1), AuxNs829.aux_sym_7793 r i ^ 2 := by
  have hμ' : 1 < μ ∧ μ < (p : ℝ) := by simpa [aux_decl_165, Set.mem_Ioo] using hμ
  have hμ0 : 0 < μ := by linarith [hμ'.1]
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hc0 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
  have h_step_1158 : (0 : ℝ) ≤ L.b j μ := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hS0 : 0 ≤ ∑ i : Fin (r + 1), AuxNs829.aux_sym_7793 r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA : ∑ v ∈ N, (((L.a • L.c) j μ : ℝ) + r * ((L.a • L.b) j μ : ℝ) / 2) =
      3 * L.a * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
    rw [Finset.sum_const, hN, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    push_cast
    ring
  rw [hA, sum_lem_58]
  have hg0 : (0 : ℝ) ≤ aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N (fun _ => L.a • L.b) j μ := NNReal.coe_nonneg _
  have aux_sym_8602 := le_of_nnreal_lem_153 (L.a : ℝ) L.b j μ
  have h_step_212 := le_of_nnreal_lem_149 ha L.b j μ
  by_cases hh : μ ∈ auxDef_1974 (L.a : ℝ)
  · have h_step_7629 : 0.76 * (L.a : ℝ) ≤ μ := hh
    have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.fld_1478 j μ
    have aux_sym_3898 := le_of_zmod_nnreal_lem_39 hp hN L.a L.b j hμ (by nlinarith [mul_le_mul_of_nonneg_left hb1 ha])
    have hk : ∀ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) =
        aux_sym_8122 L.a L.b j μ * AuxNs829.aux_sym_7793 r i + 3 * L.a * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
      intro i
      simp only [nnrealIndicatorDef_4, Set.indicator_of_mem hh]
      have hi := aux_le_lem_1961 (r := r) i
      rw [abs_le] at hi
      rw [Real.coe_toNNReal]
      · ring
      · nlinarith [mul_nonneg aux_sym_8602 (by linarith [hi.1] : (0 : ℝ) ≤ AuxNs829.aux_sym_7793 r i + r / 2),
          mul_nonneg (sub_nonneg.2 h_step_212) (by linarith : (0 : ℝ) ≤ r / 2), mul_nonneg ha hc0]
    simp only [hk]
    rw [sum_lem_58]
    have hg2 : (aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N (fun _ => L.a • L.b) j μ : ℝ) ^ 2 ≤ aux_sym_8122 L.a L.b j μ ^ 2 + 1 := by
      rcases le_max_iff.1 aux_sym_3898 with h1 | h1
      · nlinarith
      · nlinarith [mul_le_mul h1 h1 hg0 (hg0.trans h1)]
    nlinarith [mul_le_mul_of_nonneg_right hg2 hS0]
  · obtain ⟨hb, hc⟩ := hhi j μ hh
    have aux_sym_3898 := le_of_zmod_nnreal_lem_39 hp hN L.a L.b j hμ (by rw [hb]; simp; linarith)
    have h_step_24178 : aux_sym_8122 L.a L.b j μ = 0 := le_antisymm (by rw [hb] at h_step_212; simpa using h_step_212) aux_sym_8602
    rw [h_step_24178] at aux_sym_3898
    have hg1 : (aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N (fun _ => L.a • L.b) j μ : ℝ) ≤ 1 := by
      simpa using aux_sym_3898
    have hG : 0 ≤ ∑ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hb, hc]
    simp only [NNReal.coe_zero, mul_zero, zero_div, add_zero, ne_eq]
    nlinarith [mul_le_mul_of_nonneg_right (show (aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N (fun _ => L.a • L.b) j μ : ℝ) ^ 2 ≤ 1 by nlinarith) hS0]

theorem finset_sum_le_of_zmod_lem (hp : 7 ≤ p) (L : NnrealStruct2 p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (hhi : ∀ j μ, μ ∉ auxDef_1974 L.a → L.b j μ = 0 ∧ L.c j μ = 0) :
    ∑ j ∈ Finset.range n, integralZmodPrimeDef_2 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      primeSumDef p n (nnrealIndicatorDef_4 r L.a L.b L.c) (nnrealIndicatorDef_4 r L.a L.b L.c) + aux_decl_862 p r n := by
  haveI : IsFiniteMeasure (measureEnnrealDef p) := aux_sym_9833.AuxNs257.aux_lem_18775
  have h_step_41930 : MeasurableSet (aux_decl_165 p) := by unfold aux_decl_165; exact measurableSet_Ioo
  have hS0 : 0 ≤ ∑ i : Fin (r + 1), AuxNs829.aux_sym_7793 r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h_step_49971 := sum_le_lem_453 r
  have aux_sym_5417 : (measureEnnrealDef p).real (aux_decl_165 p) ≤ Real.log p := by
    rw [← aux_sym_9833.AuxNs257.log_eq_lem_102]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
  have h_step_46413 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have h_step_33439 := aux_lem_18757 (r := r) L
  have hint : ∀ (i : Fin (r + 1)) (j : ℕ),
      Integrable (fun μ => (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2) ((measureEnnrealDef p).restrict (aux_decl_165 p)) := by
    intro i j
    obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := h_step_33439 i
    refine Integrable.mono' (integrable_const ((B : ℝ) ^ 2))
      (((hm j).coe_nnreal_real.pow_const 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hB j μ)) 2
  have h_step_48946 : ∀ j : ℕ, Integrable (fun μ => ∑ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2)
      ((measureEnnrealDef p).restrict (aux_decl_165 p)) := fun j => integrable_finset_sum _ fun i _ => hint i j
  have h_step_8739 : primeSumDef p n (nnrealIndicatorDef_4 r L.a L.b L.c) (nnrealIndicatorDef_4 r L.a L.b L.c) = ∑ j ∈ Finset.range n,
      ∫ μ in aux_decl_165 p, ∑ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂measureEnnrealDef p := by
    unfold primeSumDef aux_sym_9833.Cone.aux_decl_156
    simp only [aux_sym_9833.Cone.MeasurableMeasureNs26.integral_eq_of_nnreal_lem_3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ fun i _ => hint i j]
  have h_step_1806 : aux_decl_862 p r n = ∑ j ∈ Finset.range n, ((r : ℝ) + 1) * r ^ 2 * Real.log p := by
    simp only [aux_decl_862, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [h_step_8739, h_step_1806, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold integralZmodPrimeDef_2
  have h_step_42243 : (measureEnnrealDef p).real (aux_decl_165 p) * ∑ i : Fin (r + 1), AuxNs829.aux_sym_7793 r i ^ 2 ≤
      ((r : ℝ) + 1) * r ^ 2 * Real.log p := by
    have := mul_le_mul aux_sym_5417 h_step_49971 hS0 h_step_46413
    linarith
  calc _ ≤ ∫ μ in aux_decl_165 p, (∑ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), AuxNs829.aux_sym_7793 r i ^ 2) ∂measureEnnrealDef p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => ?_)
          ((h_step_48946 j).add (integrable_const _)) ?_
        · exact Finset.sum_nonneg fun i _ => sq_nonneg _
        · exact ae_restrict_of_forall_mem h_step_41930 fun μ hμ => sum_le_of_zmod_finset_lem_2 hp L hN hhi j hμ
    _ = ∫ μ in aux_decl_165 p, ∑ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂measureEnnrealDef p +
          (measureEnnrealDef p).real (aux_decl_165 p) * ∑ i : Fin (r + 1), AuxNs829.aux_sym_7793 r i ^ 2 := by
        rw [integral_add (h_step_48946 j) (integrable_const _), setIntegral_const, smul_eq_mul]
    _ ≤ _ := by linarith

end aux_sym_10207.AuxNs4689.AuxNs3473
