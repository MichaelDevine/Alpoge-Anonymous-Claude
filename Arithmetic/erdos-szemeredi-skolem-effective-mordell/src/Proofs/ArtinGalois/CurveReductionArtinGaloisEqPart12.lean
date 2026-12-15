module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisPrime
public import Proofs.ArtinGalois.CurveReductionCoreArithmeticCard
import Proofs.AbelianHeights.CurveReductionIdealNormIdeal

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

private theorem artin_galois_eq_lem_396 {F : Type} [Field F] [NumberField F] (x : F) (e : ℤ) :
    ht (x ^ e) = (e.natAbs : ℝ) * ht x := by
  rcases e with n | n
  · simp [finrank_ne_zero_lem_20]
  · rw [zpow_negSucc, log_height_eq_lem_14, finrank_ne_zero_lem_20]
    simp [Int.natAbs_negSucc]

private theorem log_abs_le_lem_62 {x : ℝ} (hx : 0 < x) :
    ∃ e : ℤ, x ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e ≤ 2 * x ∧ (e.natAbs : ℝ) * Real.log 2 ≤ |Real.log x| + 1 := by
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hx (one_lt_two : (1 : ℝ) < 2)
  refine ⟨n + 1, hn2, ?_, ?_⟩
  · rw [zpow_add_one₀ two_ne_zero]
    linarith
  · have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : (n : ℝ) * Real.log 2 < Real.log x := by
      rw [← Real.log_zpow]
      exact Real.log_lt_log (zpow_pos two_pos _) hn1
    have h2 : Real.log x ≤ ((n + 1 : ℤ) : ℝ) * Real.log 2 := by
      rw [← Real.log_zpow]
      exact Real.log_le_log hx hn2
    have h3 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_pos polynomial_rings_mem_of_mvpoly_poly_lem_170, ← abs_mul]
    push_cast at h2 ⊢
    rw [abs_le]
    constructor <;> cases abs_cases (Real.log x) <;> nlinarith

theorem inf_place_le_of_log_abs_lem {F : Type} [Field F] [NumberField F] {x : ℝ} (hx : 0 < x) :
    ∃ t : F, t ≠ 0 ∧ ht t ≤ |Real.log x| + 1 ∧ ∀ v : InfinitePlace F, x ≤ v t ∧ v t ≤ 2 * x := by
  obtain ⟨e, he1, matrix_linear_eq_lem_6442, h_eq_hyp_1590⟩ := log_abs_le_lem_62 hx
  have core_arithmetic_eq_lem_15176 : ∀ v : InfinitePlace F, v ((2 : F) ^ e) = (2 : ℝ) ^ e := fun v => by
    rw [map_zpow₀]
    congr 1
    exact_mod_cast v.map_natCast 2
  refine ⟨(2 : F) ^ e, zpow_ne_zero _ two_ne_zero, ?_, fun v => ⟨(core_arithmetic_eq_lem_15176 v).symm ▸ he1, (core_arithmetic_eq_lem_15176 v).symm ▸ matrix_linear_eq_lem_6442⟩⟩
  rw [artin_galois_eq_lem_396]
  refine le_trans ?_ h_eq_hyp_1590
  have : ht (2 : F) ≤ Real.log 2 := by exact_mod_cast log_le_lem_392 (F := F) 2
  exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)

variable {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d : ℕ} {Ω : Type}

theorem ArtinGaloisNs388.discr_exp_le_lem (V : ArtinGaloisNs388 hT s d Ω) (o : Ω) :
    V.IsLogPrimeEqPred * ((discr (V.X o).F).natAbs : ℝ) ^ V.IsLogPrimeEqPred ≤ Real.exp (2 * V.IsLogPrimeEqPred * (V.X o).size) := by
  have hs : 1 ≤ (V.X o).size := (V.X o).polynomial_rings_le_lem_1932
  have hD : 1 + Real.log |(discr (V.X o).F : ℝ)| ≤ (V.X o).size := discr_log_le_of_prime_spectrum_lem _
  have hpos : (0 : ℝ) < ((discr (V.X o).F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (V.X o).F)
  have h_prod_le_hyp_10 : ((discr (V.X o).F).natAbs : ℝ) ≤ Real.exp (V.X o).size := by
    rw [← Real.log_le_iff_le_exp hpos, Nat.cast_natAbs, Int.cast_abs]
    linarith
  have hL : (V.IsLogPrimeEqPred : ℝ) ≤ Real.exp (V.IsLogPrimeEqPred * (V.X o).size) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [(Nat.cast_nonneg V.IsLogPrimeEqPred : (0 : ℝ) ≤ V.IsLogPrimeEqPred)]
  calc (V.IsLogPrimeEqPred : ℝ) * ((discr (V.X o).F).natAbs : ℝ) ^ V.IsLogPrimeEqPred
      ≤ Real.exp (V.IsLogPrimeEqPred * (V.X o).size) * Real.exp (V.X o).size ^ V.IsLogPrimeEqPred :=
        mul_le_mul hL (pow_le_pow_left₀ hpos.le h_prod_le_hyp_10 _) (pow_nonneg hpos.le _) (Real.exp_pos _).le
    _ = Real.exp (2 * V.IsLogPrimeEqPred * (V.X o).size) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf

private theorem log_exp_abs_le_lem_18 {Q a : ℝ} (h_ne_zero_hyp_604 : 0 ≤ Q) (ha : 0 ≤ a) (h : Q ≤ Real.exp a) : Real.log Q ≤ a := by
  rcases h_ne_zero_hyp_604.eq_or_lt with rfl | hQ
  · simpa using ha
  · exact (Real.log_le_iff_le_exp hQ).2 h

private theorem log_exp_le_lem_182 : (256 : ℝ) ≤ Real.exp 6 := by
  rw [← Real.log_le_iff_le_exp (by norm_num), show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
  have := Real.log_two_lt_d9
  push_cast
  linarith

theorem ArtinGaloisNs388.exp_exists_lem_10 (V : ArtinGaloisNs388 hT s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ o pivot,
      (∀ a, V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩) →
      Real.exp (δ * V.J o) ≤ V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩ →
      Nonempty (ArtinGaloisNs2524 V pivot A c δ o) := by
  obtain ⟨C₀, h_le_hyp_4284, hC₀⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ V.MatrixLinearNs2798 ≤ C₀ := ⟨max V.MatrixLinearNs2798 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨c', h_poly_hyp_90, h_sum_hyp_218⟩ := s.exp_le_lem_88 (2 * V.IsLogPrimeEqPred)
  obtain ⟨c₁, h_ne_zero_hyp_634, hc₁⟩ : ∃ c₁ : ℝ, 0 ≤ c₁ ∧
      Real.log (s.σ.coreArithmeticDef_362 * s.β.d).factorial + (s.σ.coreArithmeticDef_362 * s.β.d : ℕ) * (2 * V.IsLogPrimeEqPred + d) ≤ c₁ :=
    ⟨_, by positivity, le_rfl⟩
  refine ⟨⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊, C₀ + c₁ + c' + 7, by positivity, fun o pivot hmax h_eq_hyp_6426 => ?_⟩
  have matrix_eq_zero_lem_168 : 1 ≤ V.J o := V.matrix_linear_le_lem_14 o
  have h_le_hyp_5314 : (V.X o).size ≤ V.J o := V.size_le o
  have hs : 1 ≤ (V.X o).size := (V.X o).polynomial_rings_le_lem_1932
  have val_fld_4140 : ∀ i, V.lam o i ≤ Real.exp (C₀ * V.J o) := fun i => by
    rw [← Real.log_le_iff_le_exp (V.tendsto_eventually_lem_46 o i)]
    have h1 := V.log_le_lem_366 o i
    have h2 := le_abs_self (Real.log (V.lam o i))
    have h3 : V.MatrixLinearNs2798 * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    linarith
  obtain ⟨q, polynomial_rings_eq_lem_774, h_step_hyp_52320, h_step_hyp_50322, h_step_hyp_9852, h_step_hyp_28570⟩ :=
    hT.val_fld_6266.1 4 (V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩) δ (V.J o) (by norm_num) hδ (by linarith) h_eq_hyp_6426
  have h_mem_hyp_18 := h_step_hyp_28570 C₀ h_le_hyp_4284
  set A := ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ with hA
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast polynomial_rings_eq_lem_774
  norm_num at h_step_hyp_52320 h_step_hyp_50322 h_step_hyp_9852
  choose t matrix_linear_exists_lem_1318 h_step_hyp_24476 htv using fun i => inf_place_le_of_log_abs_lem (F := (V.X o).F) (V.tendsto_eventually_lem_46 o i)
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ V.IsLogPrimeEqPred * ((discr (V.X o).F).natAbs : ℝ) ^ V.IsLogPrimeEqPred := by positivity
  have h_log_hyp_64 := log_exp_abs_le_lem_18 h_ne_zero_hyp_604 (by positivity) (V.discr_exp_le_lem o)
  obtain ⟨U, h_le_hyp_6554, h_log_hyp_66, h_step_hyp_16694⟩ := (V.C o).artin_galois_prop_of_log_lem_4 (V.admissible o) hT (V.reduced o)
  choose h_step_hyp_6482 h_step_hyp_60902 using h_step_hyp_16694
  have hUc : Real.log U ≤ c₁ * (V.X o).size := by
    have hf : 0 ≤ Real.log (s.σ.coreArithmeticDef_362 * s.β.d).factorial := Real.log_natCast_nonneg _
    have hm : (0 : ℝ) ≤ (s.σ.coreArithmeticDef_362 * s.β.d : ℕ) := Nat.cast_nonneg _
    refine h_log_hyp_66.trans ?_
    calc Real.log (s.σ.coreArithmeticDef_362 * s.β.d).factorial + (s.σ.coreArithmeticDef_362 * s.β.d : ℕ) *
          (Real.log (V.IsLogPrimeEqPred * ((discr (V.X o).F).natAbs : ℝ) ^ V.IsLogPrimeEqPred) + d * (V.X o).size)
        ≤ Real.log (s.σ.coreArithmeticDef_362 * s.β.d).factorial * (V.X o).size + (s.σ.coreArithmeticDef_362 * s.β.d : ℕ) *
          ((2 * V.IsLogPrimeEqPred + d) * (V.X o).size) := by
          gcongr
          · nlinarith
          · linarith
      _ ≤ c₁ * (V.X o).size := by nlinarith
  have h_exp_le_hyp_152 : (U : ℝ) ≤ Real.exp (c₁ * (V.X o).size) := by
    rw [← Real.log_le_iff_le_exp (by exact_mod_cast h_le_hyp_6554)]
    exact hUc
  have h_step_hyp_62038 : ∀ v : InfinitePlace (V.X o).F, ∃ T : ArtinGaloisNs1850 s, (V.C o).InfPlaceStruct (V.f o) T
      (T.tensorLiouvilleDef_6 A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
      (Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size)) := fun v => by
    have h_le_hyp_120 : ∀ n : ℕ, v ((q : (V.X o).F) ^ n) = (q : ℝ) ^ n := fun n => by
      rw [map_pow, v.map_natCast]
    refine (V.C o).artin_galois_prop_of_inf_place_lem_14 hT (V.reduced o) matrix_linear_exists_lem_1318 (fun i => (htv i v).1) (fun i => (htv i v).2)
      (fun i => ?_) (V.tendsto_eventually_lem_46 o _) ?_
    · rw [inv_pow, map_inv₀, h_le_hyp_120, inv_mul_le_iff₀ (pow_pos polynomial_rings_eq_lem_1442 _), mul_one]
      exact (val_fld_4140 i).trans h_mem_hyp_18
    · rw [map_mul, h_le_hyp_120, v.map_natCast]
      have hd := h_sum_hyp_218 _ _ h_ne_zero_hyp_604 hs (V.discr_exp_le_lem o)
      have hp := V.tendsto_eventually_lem_46 o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩
      have hE : Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) ≤
          Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := by
        calc Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size)
            ≤ Real.exp (c₁ * (V.X o).size) * Real.exp (6 * (V.X o).size) * Real.exp (c' * (V.X o).size) := by
              gcongr
              exact log_exp_le_lem_182.trans (Real.exp_le_exp.2 (by linarith))
          _ = Real.exp ((c₁ + 6 + c') * (V.X o).size) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := Real.exp_le_exp.2 (by nlinarith)
      calc (U : ℝ) * (q : ℝ) ^ 8 * s.core_arithmetic_prop_of_card_lem_40 (V.IsLogPrimeEqPred * ((discr (V.X o).F).natAbs : ℝ) ^ V.IsLogPrimeEqPred)
          ≤ (U : ℝ) * (q : ℝ) ^ 8 * Real.exp (c' * (V.X o).size) := by gcongr
        _ ≤ Real.exp (c₁ * (V.X o).size) * (256 * V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩) *
            Real.exp (c' * (V.X o).size) := by gcongr
        _ = Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) *
            V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩ := by ring
        _ ≤ _ := by gcongr
  choose core_arithmetic_eq_lem_20162 h_step_hyp_26562 using h_step_hyp_62038
  refine ⟨{
      q := q
      U := U
      t := t
      prime_spectrum_fld_2 := h_step_hyp_6482
      inf_place_fld_4 := core_arithmetic_eq_lem_20162
      q_pos := polynomial_rings_eq_lem_774
      val_fld_1548 := h_le_hyp_6554
      convex_measure_ne_zero_lem_172 := matrix_linear_exists_lem_1318
      log_eventually_lem_2 := ?_
      log_le_lem_702 := ?_
      prop_fld_1630 := fun i => ?_
      log_le_fld_80 := ?_
      matrix_linear_le_lem_1096 := fun v a => ?_
      prop_fld_998 := fun l => h_step_hyp_60902 l _ _ _ _
      prop_fld_1232 := h_step_hyp_26562 }⟩
  · have h_dvd_hyp_98 : (q : ℝ) ^ 8 ≤ Real.exp (6 + C₀ * V.J o) := by
      rw [Real.exp_add]
      calc (q : ℝ) ^ 8 ≤ 256 * V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩ := h_step_hyp_50322
        _ ≤ Real.exp 6 * Real.exp (C₀ * V.J o) := mul_le_mul log_exp_le_lem_182 (val_fld_4140 _)
            (V.tendsto_eventually_lem_46 o _).le (Real.exp_pos _).le
    have := Real.log_le_log (pow_pos polynomial_rings_eq_lem_1442 8) h_dvd_hyp_98
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    nlinarith
  · nlinarith
  · have h1 := V.log_le_lem_366 o i
    have h3 : V.MatrixLinearNs2798 * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    have := h_step_hyp_24476 i
    nlinarith
  · linarith
  · have core_arithmetic_eq_lem_15176 := (htv ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩ v).2
    rw [map_mul, inv_pow, map_inv₀, map_pow, v.map_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos polynomial_rings_eq_lem_1442 _)]
    linarith [hmax a]

end Arithmetic2.CurveReduction
