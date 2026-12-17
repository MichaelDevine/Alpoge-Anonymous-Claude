import Proofs.NumberField.NumberFieldPlaceMvpoly141
import Proofs.NumberField.NumberFieldIdealLogEq2
import Proofs.NumberField.NumberFieldFinrankRingHomLe3

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)
open scoped nonZeroDivisors

namespace AuxNs2699
variable {F : Type} [Field F] [NumberField F]

theorem log_le_of_place_lem_23 (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    aux_sym_2211 x ≤ Real.log B := by
  have hh : house (x : F) ≤ B := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  exact Real.log_le_log (by positivity) (max_le hB hh)

theorem exp_le_of_place_lem_5 (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (aux_sym_2211 x) := by
  rw [aux_sym_2211, Real.exp_log (by positivity), ← InfinitePlace.norm_embedding_eq]
  exact (aux_sym_5167.F.NumberFieldFinrankNs4.aux_sym_10707 _ _).trans (le_max_right _ _)

theorem finrank_ideal_le_of_place_lem (x : 𝓞 F) {B : ℝ} (h : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ B ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have h1 : (((Algebra.norm ℤ x : ℤ) : ℚ)) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← h1, Rat.cast_abs, Rat.cast_intCast]
  rw [h3, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ =>
      pow_le_pow_left₀ (by positivity) (h w) _

theorem aux_lem_28653 (hB : numberFieldPlaceProdDef_3) (hC : numberFieldFinrankLogDef_63) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = I * m ∧
        (∀ w : InfinitePlace F, 1 ≤ w (u : F)) ∧
      aux_sym_2211 u ≤ numberFieldLogDef_15 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F ∧ 0 < Ideal.absNorm m ∧
      Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * numberFieldLogDef_15 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ finrankExpDef F := (hC F).2.1
  have h_step_15713 : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm I := Nat.cast_pos.2 h_step_15713
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm I := Nat.one_le_cast.2 h_step_15713
  set t : ℝ := (Ideal.absNorm I : ℝ) ^ ((1 : ℝ) / finrank ℚ F) with h_step_26333
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have aux_sym_799 : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨v, h_step_23704, hw⟩ := hB F (I : FractionalIdeal (𝓞 F)⁰ F) (fun _ => t)
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) (fun _ => ht) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
          htd]; simp)
  obtain ⟨u, h_step_31596, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 h_step_23704
  have hw1 : ∀ w : InfinitePlace F, 1 ≤ w (u : F) := fun w =>
    le_trans (by nlinarith) (hw w).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hw1 (Classical.arbitrary _)
    norm_num at this
  have aux_sym_10764 : ∀ w : InfinitePlace F, w (u : F) ≤ 3 * finrankExpDef F * t := fun w => (hw w).2
  have hB1 : 1 ≤ 3 * finrankExpDef F * t := by nlinarith
  have h_step_17757 : Real.log (3 * finrankExpDef F * t) =
      numberFieldLogDef_15 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F := by
    rw [Real.log_mul (by positivity) ht.ne', h_step_26333, Real.log_rpow hN, numberFieldLogDef_15]
    ring
  have aux_sym_2720 : Ideal.span {u} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 h_step_31596
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 aux_sym_2720
  have aux_sym_1520 : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact aux_sym_1520 (by rw [hm, Ideal.mul_bot])
  have h_step_10881 : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  refine ⟨u, m, hu0, hm, hw1, h_step_17757 ▸ log_le_of_place_lem_23 u hB1 aux_sym_10764, h_step_10881, ?_⟩
  have hnorm := finrank_ideal_le_of_place_lem u aux_sym_10764
  rw [hm, map_mul, Nat.cast_mul, mul_pow, htd] at hnorm
  have hm' : (Ideal.absNorm m : ℝ) ≤ (3 * finrankExpDef F) ^ finrank ℚ F := by
    rw [mul_comm] at hnorm
    exact le_of_mul_le_mul_right (by linarith) hN
  calc Real.log (Ideal.absNorm m : ℝ) ≤ Real.log ((3 * finrankExpDef F) ^ finrank ℚ F) :=
        Real.log_le_log (Nat.cast_pos.2 h_step_10881) hm'
    _ = finrank ℚ F * numberFieldLogDef_15 F := by rw [Real.log_pow, numberFieldLogDef_15]

omit [NumberField F] in
theorem prod_le_of_place_lem {ι : Type} [Fintype ι] (w : InfinitePlace F) (u : ι → 𝓞 F) (k : ι → ℕ)
    (h : ∀ j, 1 ≤ w (u j : F)) : 1 ≤ w ((∏ j, u j ^ k j : 𝓞 F) : F) := by
  push_cast
  rw [map_prod]
  exact Finset.one_le_prod₀ fun j _ => by rw [map_pow]; exact one_le_pow₀ (h j)

end AuxNs2699

open AuxNs2699 in
theorem aux_lem_28739 : numberFieldPlaceProdDef_3 → aux_sym_5167.F.logSumProdDef → numberFieldFinrankLogDef_63 → AuxNs1995 →
    AuxNs2699 := by
  intro hB hS hC hL F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hℓ : 0 ≤ numberFieldLogDef_15 F := Real.log_nonneg (by linarith [(hC F).2.1])
  have hyb : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨U, hdvd, hineq⟩ := hS F r hr _ hyb
  have hex : ∀ j, 1 ≤ ex r j := fun j => (aux_sym_4249.AuxNs4096.CoprimeLogNs.aux_lem_6415 (by omega) j).1
  have hU : ∀ j, U j ≠ ⊥ := by
    intro j hj
    apply hyb
    have h : U j ^ ex r j ∣ Ideal.span {y} :=
      (Finset.dvd_prod_of_mem (fun i => U i ^ ex r i) (Finset.mem_univ j)).trans hdvd
    rw [hj, ← Ideal.zero_eq_bot, zero_pow (by have := hex j; omega), zero_dvd_iff] at h
    rw [h, Ideal.zero_eq_bot]
  have h_step_17515 : ∀ j, 0 < Ideal.absNorm (U j) := fun j =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hU j)
  have h_step_40779 : ∀ j, 0 ≤ Real.log (Ideal.absNorm (U j) : ℝ) := fun j =>
    Real.log_nonneg (Nat.one_le_cast.2 (h_step_17515 j))
  choose u m hu0 hum hw1 hlh hm0 h_step_23904 using fun j => aux_lem_28653 hB hC (U j) (hU j)
  have h_step_25476 : Real.log (Ideal.absNorm (Ideal.span {y}) : ℝ) = finrank ℚ F * aux_sym_4393 y := by
    rw [← aux_sym_5167.F.ideal_log_eq_lem_4]
    exact (hL F y y hy hy).2.2.2.2
  have h_step_43492 : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ finrank ℚ F * aux_sym_4393 y := by
    have hpos : 0 < Ideal.absNorm (Ideal.span {y}) :=
      Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) :=
      Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) = ∏ j,
        (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      rw [map_prod]; simp only [map_pow]; push_cast; rfl
    have hp : (0 : ℝ) < ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j :=
      Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (h_step_17515 j)) _
    rw [← h_step_25476]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod (fun j _ => (pow_pos (Nat.cast_pos.2 (h_step_17515 j)) _).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log hp (by rw [← hc]; exact_mod_cast hle)
  have hsum : ((∑ j, ex r j : ℕ) : ℝ) ≤ (r : ℝ) ^ 4 := by exact_mod_cast aux_sym_5167.F.sum_le_lem_153 hr
  set m' : Ideal (𝓞 F) := ∏ j, m j ^ ex r j with h_step_15530
  have h_step_25238 : 0 < Ideal.absNorm m' := by
    rw [h_step_15530, map_prod]
    exact Finset.prod_pos fun j _ => by rw [map_pow]; exact pow_pos (hm0 j) _
  have h_step_47903 : m' ≠ ⊥ := by rw [ne_eq, ← Ideal.absNorm_eq_zero_iff]; omega
  have h_step_9975 : Real.log (Ideal.absNorm m' : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F * numberFieldLogDef_15 F) := by
    have aux_sym_5417 : Real.log (Ideal.absNorm m' : ℝ) = ∑ j,
        (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [h_step_15530, map_prod]
      push_cast
      rw [Real.log_prod (fun j _ => by rw [map_pow]; exact_mod_cast (pow_pos (hm0 j) _).ne')]
      simp only [map_pow, Nat.cast_pow, Real.log_pow]
    rw [aux_sym_5417]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * numberFieldLogDef_15 F) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h_step_23904 j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * numberFieldLogDef_15 F) := by push_cast; rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (mul_nonneg hd.le hℓ)
  obtain ⟨n₀, mm, aux_sym_1930, h_step_30502, -, h_step_1319, -, -⟩ := aux_lem_28653 hB hC m' h_step_47903
  have h_step_43239 : aux_sym_2211 n₀ ≤ ((r : ℝ) ^ 4 + 1) * numberFieldLogDef_15 F := by
    have : Real.log (Ideal.absNorm m' : ℝ) / finrank ℚ F ≤ (r : ℝ) ^ 4 * numberFieldLogDef_15 F := by
      rw [div_le_iff₀ hd]; linarith
    linarith
  have h_step_26873 : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * m' := by
    rw [← Ideal.prod_span_singleton, h_step_15530, ← Finset.prod_mul_distrib]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow]
  have h_step_53786 : (∏ j, u j ^ ex r j) ∣ n₀ * y := by
    rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd, h_step_26873,
        ← Ideal.span_singleton_mul_span_singleton,
      mul_comm (Ideal.span {n₀})]
    exact mul_dvd_mul hdvd (by rw [h_step_30502]; exact dvd_mul_right _ _)
  obtain ⟨y', hy'⟩ := h_step_53786
  have hwy' : ∀ w : InfinitePlace F, w (y' : F) ≤ Real.exp (aux_sym_2211 n₀) * Real.exp (aux_sym_2211 y) := by
    intro w
    have hP := prod_le_of_place_lem w u (fun j => ex r j) fun j => hw1 j w
    have he : w (n₀ : F) * w (y : F) = w ((∏ j, u j ^ ex r j : 𝓞 F) : F) * w (y' : F) := by
      calc w (n₀ : F) * w (y : F) = w ((n₀ * y : 𝓞 F) : F) := by rw [← map_mul w]; rfl
        _ = w (((∏ j, u j ^ ex r j) * y' : 𝓞 F) : F) := by rw [hy']
        _ = _ := by rw [← map_mul w]; rfl
    have hy0 : 0 ≤ w (y' : F) := apply_nonneg w _
    calc w (y' : F) ≤ w ((∏ j, u j ^ ex r j : 𝓞 F) : F) * w (y' : F) := le_mul_of_one_le_left hy0 hP
      _ = w (n₀ : F) * w (y : F) := he.symm
      _ ≤ _ := mul_le_mul (exp_le_of_place_lem_5 w n₀) (exp_le_of_place_lem_5 w y) (apply_nonneg w _)
          (Real.exp_pos _).le
  have h_step_35821 : aux_sym_2211 y' ≤ aux_sym_2211 n₀ + aux_sym_2211 y := by
    have h := log_le_of_place_lem_23 y' (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (aux_sym_5167.F.aux_lem_7820 F n₀ 0).2.2.2.1)
          (Real.one_le_exp (aux_sym_5167.F.aux_lem_7820 F y 0).2.2.2.1)) hwy'
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h
  have hUy : ∀ j, Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F ≤ aux_sym_4393 y := by
    intro j
    rw [div_le_iff₀ hd, mul_comm]
    refine le_trans ?_ h_step_43492
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (h_step_40779 i))
        (Finset.mem_univ j))
    exact le_mul_of_one_le_left (h_step_40779 j) (Nat.one_le_cast.2 (hex j))
  have h_step_43690 : (∏ j, u j ^ (ex r j - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hu0 j)
  refine ⟨u, n₀, y', aux_sym_1930, hu0, hy', h_step_43239, ?_, fun j => (hlh j).trans (by linarith [hUy j]), ?_, ?_,
      fun w j => hw1 j w⟩
  · linarith [(aux_sym_5167.F.aux_lem_7820 F y 0).2.2.2.1]
  · refine (aux_sym_5167.F.sum_prod_le_of_finset_lem_12 aux_sym_5167.F.aux_lem_7820 Finset.univ u (fun j => ex r j - 1)).trans ?_
    have hj : ∀ j, ((ex r j - 1 : ℕ) : ℝ) * aux_sym_2211 (u j) ≤
        (ex r j : ℝ) * numberFieldLogDef_15 F + (ex r j : ℝ) * Real.log
            (Ideal.absNorm (U j) : ℝ) / finrank ℚ F := by
      intro j
      have hb : 0 ≤ numberFieldLogDef_15 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F :=
        add_nonneg hℓ (div_nonneg (h_step_40779 j) hd.le)
      have hk : ((ex r j - 1 : ℕ) : ℝ) ≤ ex r j := by exact_mod_cast Nat.sub_le _ _
      calc ((ex r j - 1 : ℕ) : ℝ) * aux_sym_2211 (u j)
          ≤ ((ex r j - 1 : ℕ) : ℝ) * (numberFieldLogDef_15 F + Real.log
              (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left (hlh j) (Nat.cast_nonneg _)
        _ ≤ (ex r j : ℝ) * (numberFieldLogDef_15 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_right hk hb
        _ = _ := by ring
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    have h1 : (∑ j, (ex r j : ℝ)) * numberFieldLogDef_15 F ≤ (r : ℝ) ^ 4 * numberFieldLogDef_15 F :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) hℓ
    have h2 : (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F ≤
        aux_sym_4393 y := by
      rw [div_le_iff₀ hd, mul_comm]; exact h_step_43492
    linarith
  · have hF : aux_sym_5167.F.aux_sym_4393 (∏ j, u j ^ (ex r j - 1)) =
        finrank ℚ F * aux_sym_4393 (∏ j, u j ^ (ex r j - 1)) :=
      (hL F _ _ h_step_43690 h_step_43690).2.2.2.2
    have hG : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ) ≤
        aux_sym_5167.F.aux_sym_4393 (∏ j, u j ^ (ex r j - 1)) := by
      rw [aux_sym_5167.F.sum_prod_eq_lem_6 u (fun j => ex r j - 1) hu0]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Nat.cast_sub (hex j), Nat.cast_one]
      have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) :=
          Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
      have he1 : (1 : ℝ) ≤ ex r j := Nat.one_le_cast.2 (hex j)
      have hlu : Real.log (Ideal.absNorm (U j) : ℝ) ≤ aux_sym_5167.F.aux_sym_4393 (u j) := by
        rw [aux_sym_5167.F.ideal_log_eq_lem_4, hum j, map_mul, Nat.cast_mul,
          Real.log_mul (Nat.cast_pos.2 (h_step_17515 j)).ne' (Nat.cast_pos.2 (hm0 j)).ne']
        linarith
      exact mul_le_mul_of_nonneg_left hlu (by linarith)
    have key := hineq.trans (hG.trans hF.le)
    rw [h_step_25476] at key
    have e : (1 - 2 / (r : ℝ)) * aux_sym_4393 y - aux_sym_5167.F.numberFieldIdealLogDef_5 (Ideal.span {y}) / finrank ℚ F =
        ((1 - 2 / (r : ℝ)) * (finrank ℚ F * aux_sym_4393 y) - aux_sym_5167.F.numberFieldIdealLogDef_5 (Ideal.span {y})) / finrank
            ℚ F := by
      field_simp
    rw [e, div_le_iff₀ hd]
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
