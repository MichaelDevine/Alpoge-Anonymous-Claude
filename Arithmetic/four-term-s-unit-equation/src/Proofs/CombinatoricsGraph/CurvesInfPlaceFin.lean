module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258Part2
public import Proofs.ArtinGalois.PolynomialRingsNs518LogHeightFinrank
public import Proofs.ArtinGalois.PolynomialRingsNs518CardLeFinrank
public import Proofs.ArtinGalois.PolynomialRingsNs518ArtinGaloisEq
public import Proofs.CombinatoricsGraph.PolynomialRingsNs518CardEqZero
public import Proofs.CoreArithmetic.PolynomialRingsNs518CoreArithmeticEqPart2
public import Proofs.ArtinGalois.PolynomialRingsNs518FinrankLinIndep
public import Proofs.WittSubspace.PolynomialRingsNs518SumMem2146
public import Proofs.WittSubspace.Bounded2CardSumLe

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Height Real Arithmetic2.V.EffectiveForm

namespace CombinatoricsGraphNs374

private theorem inf_place_fin_place_log_height_le_lem {F : Type} [Field F] [NumberField F] (x : F) :
    logHeight₁ x = finrank ℚ F * AbcStatement.ht x := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold AbcStatement.ht
  field_simp

private theorem witt_subspace_le_lem_236 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) {m n : ℕ} (h : m ≤ n) :
    G^[m] b ≤ G^[n] b := by
  have core_arithmetic_exists_lem_630 : ∀ k, G^[k] b ≤ G^[k + 1] b := by
    intro k
    induction k with
    | zero => exact (Nat.le_add_right b 2).trans (witt_subspace_le_lem_236 hG b)
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' G (k + 1)]
      exact hG.1 ih
  exact monotone_nat_of_le_succ core_arithmetic_exists_lem_630 h

private theorem combinatorics_graph_le_lem_3078 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {d : ℕ} (hd : 1 ≤ d) :
    7 * d ^ 7 ≤ G (G d) := by
  set y := G d with hy
  have hdy : d + 2 ≤ y := witt_subspace_le_lem_236 hG d
  have h_eq_hyp_3496 : 3 ^ 3 ≤ y :=
    (Nat.pow_le_pow_left (by omega) 3).trans
      ((Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ d + 2)).trans (hG.2 d))
  have h_dvd_hyp_98 : (y + 2) ^ 8 ≤ G y :=
    (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ y + 2)).trans (hG.2 y)
  have h7 : 7 * d ^ 7 ≤ (y + 2) * (y + 2) ^ 7 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 7)
  calc 7 * d ^ 7 ≤ (y + 2) * (y + 2) ^ 7 := h7
    _ = (y + 2) ^ 8 := by ring
    _ ≤ G y := h_dvd_hyp_98

private theorem combinatorics_graph_le_lem_2052 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b : ℕ} (hb : 1 ≤ b) :
    3 ^ (10 * b ^ 4) ≤ G^[3] b := by
  have core_arithmetic_le_of_exp_norm_lem : G^[3] b = G (G (G b)) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [core_arithmetic_le_of_exp_norm_lem]
  set y := G b with hy
  set w := G y with hw
  have hby : b + 2 ≤ y := witt_subspace_le_lem_236 hG b
  have h_eq_hyp_3496 : 3 ^ 3 ≤ y :=
    (Nat.pow_le_pow_left (by omega) 3).trans
      ((Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ b + 2)).trans (hG.2 b))
  have h_le_hyp_5152 : (y + 2) ^ 5 ≤ w :=
    (Nat.pow_le_pow_right (by omega) (by omega : 5 ≤ y + 2)).trans (hG.2 y)
  have h_le_hyp_1728 : 10 * b ^ 4 ≤ w := by
    have h4 : 10 * b ^ 4 ≤ (y + 2) * (y + 2) ^ 4 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 4)
    calc 10 * b ^ 4 ≤ (y + 2) * (y + 2) ^ 4 := h4
      _ = (y + 2) ^ 5 := by ring
      _ ≤ w := h_le_hyp_5152
  have h_step_hyp_38566 : 1 ≤ b ^ 4 := Nat.one_le_pow _ _ hb
  have h_le_hyp_7358 : 3 ≤ w + 2 := by omega
  calc 3 ^ (10 * b ^ 4) ≤ 3 ^ (w + 2) :=
        Nat.pow_le_pow_right (by norm_num) (h_le_hyp_1728.trans (Nat.le_add_right w 2))
    _ ≤ (w + 2) ^ (w + 2) := Nat.pow_le_pow_left h_le_hyp_7358 _
    _ ≤ G w := hG.2 w

private theorem discr_finrank_le_of_log_height_lem (F : Type) [Field F] [NumberField F] (S : Set F) (J : ℝ)
    (matrix_eq_zero_lem_168 : 1 ≤ J) (hS : ∀ t ∈ S, logHeight₁ t ≤ J) (hgen : IntermediateField.adjoin ℚ S = ⊤) :
    Real.log |(discr F : ℝ)| ≤
      (2 * ((finrank ℚ F : ℝ) - 1) * ((finrank ℚ F : ℝ) + 1) *
        ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) +
          (finrank ℚ F : ℝ) ^ 2 * Real.log 2) * J := by
  obtain ⟨T, hTS, hTcard, h_step_hyp_39166⟩ := Arithmetic2.PolynomialRingsNs518.finrank_eq_lem_316 F S hgen
  obtain ⟨c, hc, h_step_hyp_26250⟩ := Arithmetic2.PolynomialRingsNs518.artin_galois_eq_lem_8412
    Arithmetic2.PolynomialRingsNs518.abs_eq_lem_106 Arithmetic2.PolynomialRingsNs518.core_arithmetic_eq_lem_13090 F T h_step_hyp_39166
  obtain ⟨n, hn, hnle, h_step_hyp_38534⟩ := exists_nat_le_mulHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hθ := Arithmetic2.PolynomialRingsNs518.ArtinGaloisNs440.log_height_finrank_sum_le_lem_4 F T c J matrix_eq_zero_lem_168
    (fun t ht => hS t (hTS ht)) hc hTcard
  have hα := Arithmetic2.PolynomialRingsNs518.ArtinGaloisNs440.log_height_finrank_le_lem_50 F _ n hn hnle
  have h1 := Arithmetic2.PolynomialRingsNs518.artin_galois_eq_lem_8028 F _ h_step_hyp_38534
    (Arithmetic2.PolynomialRingsNs518.ArtinGaloisNs440.artin_galois_eq_lem_6410 F _ n hn h_step_hyp_26250)
  have h2 := Arithmetic2.PolynomialRingsNs518.witt_subspace_eq_lem_518 F ((n : F) * ∑ t ∈ T, (c t : F) * t)
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have diff_on_diff_exists_lem_8 := (Real.log_le_log hdisc h1).trans h2
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := zero_le_one.trans matrix_eq_zero_lem_168
  have hpos := zero_le_logHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hA : 2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ ((n : F) * ∑ t ∈ T, (c t : F) * t) ≤
      2 * ((finrank ℚ F : ℝ) - 1) * ((finrank ℚ F : ℝ) + 1) *
        ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J := by
    have h3 : 0 ≤ 2 * ((finrank ℚ F : ℝ) - 1) := by linarith
    calc _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          logHeight₁ (∑ t ∈ T, (c t : F) * t)) := mul_le_mul_of_nonneg_left hα h3
      _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          (((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J)) := by gcongr
      _ = _ := by ring
  have hB : (finrank ℚ F : ℝ) ^ 2 * Real.log 2 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.log 2 * J :=
    le_mul_of_one_le_right (by positivity) matrix_eq_zero_lem_168
  nlinarith

private theorem log_le_lem_542 (d : ℝ) (hd : 1 ≤ d) :
    (2 * (d - 1) * (d + 1) * (d ^ 2 + d ^ 4 + d) + d ^ 2 * Real.log 2) * d ≤ 7 * d ^ 7 := by
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_le_hyp_12202 : d ^ 2 ≤ d ^ 4 := pow_le_pow_right₀ hd (by norm_num)
  have h_step_hyp_27294 : d ≤ d ^ 4 := by simpa using pow_le_pow_right₀ hd (by norm_num : 1 ≤ 4)
  have ha : (d - 1) * (d + 1) ≤ d ^ 2 := by nlinarith
  have ha0 : 0 ≤ (d - 1) * (d + 1) := by nlinarith
  have hb : d ^ 2 + d ^ 4 + d ≤ 3 * d ^ 4 := by linarith
  have polynomial_rings_eq_lem_496 : 0 ≤ d ^ 2 + d ^ 4 + d := by positivity
  have hab := mul_le_mul ha hb polynomial_rings_eq_lem_496 (by positivity)
  have h_dvd_hyp_30 : d ^ 3 ≤ d ^ 7 := pow_le_pow_right₀ hd (by norm_num)
  have core_arithmetic_exists_lem_828 : 0 ≤ d := by linarith
  have hl : d ^ 2 * Real.log 2 * d ≤ d ^ 3 := by
    have : d ^ 2 * Real.log 2 * d = d ^ 3 * Real.log 2 := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) diff_on_diff_exists_lem_8
  calc (2 * (d - 1) * (d + 1) * (d ^ 2 + d ^ 4 + d) + d ^ 2 * Real.log 2) * d
      = 2 * d * ((d - 1) * (d + 1) * (d ^ 2 + d ^ 4 + d)) + d ^ 2 * Real.log 2 * d := by ring
    _ ≤ 2 * d * (d ^ 2 * (3 * d ^ 4)) + d ^ 3 := by gcongr
    _ ≤ 2 * d * (d ^ 2 * (3 * d ^ 4)) + d ^ 7 := by linarith
    _ = 7 * d ^ 7 := by ring

private theorem discr_finrank_log_le_lem_2 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (F : Type) [Field F] [NumberField F]
    (T : Set F) (H : ℝ) (hT : IntermediateField.adjoin ℚ T = ⊤) (hH : 0 ≤ H)
    (hx : ∀ x ∈ T, AbcStatement.ht x ≤ H) :
    Real.log |(discr F : ℝ)| ≤ (G (G (finrank ℚ F)) : ℝ) * (1 + H) := by
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have matrix_eq_zero_lem_168 : 1 ≤ (finrank ℚ F : ℝ) * (1 + H) := by nlinarith
  have hS : ∀ t ∈ T, logHeight₁ t ≤ (finrank ℚ F : ℝ) * (1 + H) := fun t ht => by
    rw [inf_place_fin_place_log_height_le_lem]
    have := hx t ht
    nlinarith
  have h1 := discr_finrank_le_of_log_height_lem F T _ matrix_eq_zero_lem_168 hS hT
  have h2 := log_le_lem_542 (finrank ℚ F : ℝ) core_arithmetic_eq_lem_3242
  have h3 : (7 : ℝ) * (finrank ℚ F : ℝ) ^ 7 ≤ (G (G (finrank ℚ F)) : ℝ) := by
    exact_mod_cast combinatorics_graph_le_lem_3078 hG Module.finrank_pos
  have h_le_hyp_1782 : 0 ≤ 1 + H := by linarith
  calc Real.log |(discr F : ℝ)| ≤ _ := h1
    _ = ((2 * ((finrank ℚ F : ℝ) - 1) * ((finrank ℚ F : ℝ) + 1) *
        ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) +
          (finrank ℚ F : ℝ) ^ 2 * Real.log 2) * finrank ℚ F) * (1 + H) := by ring
    _ ≤ (G (G (finrank ℚ F)) : ℝ) * (1 + H) :=
      mul_le_mul_of_nonneg_right (h2.trans h3) h_le_hyp_1782


private theorem finrank_exp_ncard_le_lem (F : Type) [Field F] [NumberField F] (H : ℕ) :
    {x : F | AbcStatement.ht x ≤ H}.encard ≤
      (⌊Real.exp ((finrank ℚ F : ℝ) * H)⌋₊ *
        (2 * (⌈max (Real.exp ((finrank ℚ F : ℝ) * H) * Real.exp ((finrank ℚ F : ℝ) * H)) 1 ^
          finrank ℚ F * ((finrank ℚ F).choose (finrank ℚ F / 2) : ℝ)⌉).toNat + 1) ^
            (finrank ℚ F + 1) * finrank ℚ F : ℕ) := by
  classical
  set B : ℝ := (finrank ℚ F : ℝ) * H with hB
  set M : ℤ := ⌈max (Real.exp B * Real.exp B) 1 ^ finrank ℚ F *
    ((finrank ℚ F).choose (finrank ℚ F / 2) : ℝ)⌉ with hM
  set S : Finset F := (Finset.Icc 1 ⌊Real.exp B⌋₊ ×ˢ
    Arithmetic2.V.Bounded2.IsCardSumLePred8 (finrank ℚ F) M).biUnion
      fun q => (q.2.map (algebraMap ℤ F)).roots.toFinset.image fun w => w / (q.1 : F)
  have hsub : {x : F | AbcStatement.ht x ≤ H} ⊆ S := fun z hz => by
    have hz' : logHeight₁ z ≤ B := by
      rw [inf_place_fin_place_log_height_le_lem, hB]
      have h_step_hyp_31188 : AbcStatement.ht z ≤ H := hz
      exact mul_le_mul_of_nonneg_left h_step_hyp_31188 (Nat.cast_nonneg _)
    obtain ⟨n, hn, p, hp, h_norm_lt_hyp_2⟩ := Arithmetic2.V.Bounded2.finrank_exp_exists_of_log_height_lem hz'
    exact Finset.mem_biUnion.2 ⟨(n, p), Finset.mem_product.2 ⟨hn, hp⟩, h_norm_lt_hyp_2⟩
  have hcard : S.card ≤ ⌊Real.exp B⌋₊ * (2 * M.toNat + 1) ^ (finrank ℚ F + 1) * finrank ℚ F := by
    refine Finset.card_biUnion_le.trans ?_
    have hq : ∀ q ∈ Finset.Icc 1 ⌊Real.exp B⌋₊ ×ˢ Arithmetic2.V.Bounded2.IsCardSumLePred8 (finrank ℚ F) M,
        ((q.2.map (algebraMap ℤ F)).roots.toFinset.image fun w => w / (q.1 : F)).card ≤
          finrank ℚ F := fun q hq => by
      refine Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ?_)
      exact (Polynomial.card_roots' _).trans ((Polynomial.natDegree_map_le).trans
        (Arithmetic2.V.Bounded2.nat_deg_le_lem_262 (Finset.mem_product.1 hq).2))
    refine (Finset.sum_le_sum hq).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Arithmetic2.V.Bounded2.card_nat_deg_le_lem _ _))
  calc {x : F | AbcStatement.ht x ≤ H}.encard ≤ (S : Set F).encard := Set.encard_le_encard hsub
    _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
    _ ≤ _ := by exact_mod_cast hcard

private theorem exp_le_lem_496 (n : ℕ) : Real.exp n ≤ (3 : ℝ) ^ n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le n

private theorem matrix_linear_prop_of_poly_inj_lem (d H : ℕ) (hd : 1 ≤ d) :
    ⌊Real.exp ((d : ℝ) * H)⌋₊ *
        (2 * (⌈max (Real.exp ((d : ℝ) * H) * Real.exp ((d : ℝ) * H)) 1 ^ d *
          (d.choose (d / 2) : ℝ)⌉).toNat + 1) ^ (d + 1) * d ≤ 3 ^ (10 * (d + H) ^ 4) := by
  have he : Real.exp ((d : ℝ) * H) ≤ ((3 ^ (d * H) : ℕ) : ℝ) := by
    have := exp_le_lem_496 (d * H)
    push_cast at this ⊢
    exact this
  have h_card_eq_hyp_2 : ⌊Real.exp ((d : ℝ) * H)⌋₊ ≤ 3 ^ (d * H) := by
    have := Nat.floor_le_floor (R := ℝ) he
    rwa [Nat.floor_natCast] at this
  have matrix_linear_le_lem_796 : 1 ≤ Real.exp ((d : ℝ) * H) * Real.exp ((d : ℝ) * H) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (Real.one_le_exp (by positivity))
  have h_eq_hyp_6764 : max (Real.exp ((d : ℝ) * H) * Real.exp ((d : ℝ) * H)) 1 ^ d *
      (d.choose (d / 2) : ℝ) ≤ (((3 ^ (d * H) * 3 ^ (d * H)) ^ d * 2 ^ d : ℕ) : ℝ) := by
    rw [max_eq_left matrix_linear_le_lem_796]
    have hc : (d.choose (d / 2) : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_le_two_pow d (d / 2)
    have hp : (Real.exp ((d : ℝ) * H) * Real.exp ((d : ℝ) * H)) ^ d ≤
        (((3 ^ (d * H) * 3 ^ (d * H)) ^ d : ℕ) : ℝ) := by
      push_cast
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (by exact_mod_cast he) (by exact_mod_cast he) (by positivity) (by positivity)) d
    push_cast at hc hp ⊢
    exact mul_le_mul hp hc (by positivity) (by positivity)
  have hM : (⌈max (Real.exp ((d : ℝ) * H) * Real.exp ((d : ℝ) * H)) 1 ^ d *
      (d.choose (d / 2) : ℝ)⌉).toNat ≤ 3 ^ (2 * d * H * d + d) := by
    have h1 : (⌈max (Real.exp ((d : ℝ) * H) * Real.exp ((d : ℝ) * H)) 1 ^ d *
        (d.choose (d / 2) : ℝ)⌉).toNat ≤ (3 ^ (d * H) * 3 ^ (d * H)) ^ d * 2 ^ d := by
      rw [Int.toNat_le]
      exact Int.ceil_le.2 (by exact_mod_cast h_eq_hyp_6764)
    have h2 : (3 ^ (d * H) * 3 ^ (d * H)) ^ d * 2 ^ d ≤ 3 ^ (2 * d * H * d + d) := by
      rw [← pow_add, ← pow_mul, pow_add]
      refine Nat.mul_le_mul (le_of_eq ?_) (Nat.pow_le_pow_left (by norm_num) d)
      ring_nf
    exact h1.trans h2
  set m := (⌈max (Real.exp ((d : ℝ) * H) * Real.exp ((d : ℝ) * H)) 1 ^ d *
      (d.choose (d / 2) : ℝ)⌉).toNat
  have hm : 2 * m + 1 ≤ 3 ^ (2 * d * H * d + d + 1) := by
    have : 1 ≤ 3 ^ (2 * d * H * d + d) := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega
  have h_poly_hyp_102 : d ≤ 3 ^ d := (Nat.lt_pow_self (by norm_num)).le
  have matrix_linear_eq_lem_5150 : d * H + (2 * d * H * d + d + 1) * (d + 1) + d ≤ 10 * (d + H) ^ 4 := by
    have hb : 1 ≤ d + H := by omega
    have hdb : d ≤ d + H := Nat.le_add_right d H
    have h_step_hyp_60686 : H ≤ d + H := Nat.le_add_left H d
    have linear_recurrence_eq_lem_486 : d * H ≤ (d + H) ^ 4 := by
      calc d * H ≤ (d + H) * (d + H) := Nat.mul_le_mul hdb h_step_hyp_60686
        _ = (d + H) ^ 2 := by ring
        _ ≤ (d + H) ^ 4 := Nat.pow_le_pow_right hb (by norm_num)
    have linear_recurrence_eq_lem_500 : d * H * d * d ≤ (d + H) ^ 4 := by
      calc d * H * d * d ≤ (d + H) * (d + H) * (d + H) * (d + H) := by gcongr
        _ = (d + H) ^ 4 := by ring
    have linear_recurrence_eq_lem_320 : d * H * d ≤ (d + H) ^ 4 := by
      calc d * H * d ≤ (d + H) * (d + H) * (d + H) := by gcongr
        _ = (d + H) ^ 3 := by ring
        _ ≤ (d + H) ^ 4 := Nat.pow_le_pow_right hb (by norm_num)
    have linear_recurrence_eq_lem_844 : d * d ≤ (d + H) ^ 4 := by
      calc d * d ≤ (d + H) * (d + H) := by gcongr
        _ = (d + H) ^ 2 := by ring
        _ ≤ (d + H) ^ 4 := Nat.pow_le_pow_right hb (by norm_num)
    have linear_recurrence_eq_lem_372 : d ≤ (d + H) ^ 4 := hdb.trans (Nat.le_self_pow (by norm_num) _)
    have core_arithmetic_le_of_matrix_zmod_lem : 1 ≤ (d + H) ^ 4 := Nat.one_le_pow _ _ hb
    nlinarith
  calc _ ≤ 3 ^ (d * H) * (3 ^ (2 * d * H * d + d + 1)) ^ (d + 1) * 3 ^ d := by
        gcongr
    _ = 3 ^ (d * H + (2 * d * H * d + d + 1) * (d + 1) + d) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 3 ^ (10 * (d + H) ^ 4) := Nat.pow_le_pow_right (by norm_num) matrix_linear_eq_lem_5150

end CombinatoricsGraphNs374

open CombinatoricsGraphNs374 in
theorem combinatorics_graph_eq_lem_3114 : CombinatoricsGraphNs374 := by
  intro G G' hL F _ _
  obtain ⟨hG, hG'⟩ := hL
  refine ⟨fun T H hT hH hx => ?_, fun H => ?_⟩
  · have h1 := discr_finrank_log_le_lem_2 hG F T H hT hH hx
    have h2 : (G (G (finrank ℚ F)) : ℝ) ≤ G' (finrank ℚ F) := by
      exact_mod_cast (combinatorics_graph_le_lem_1586 hG (finrank ℚ F) (by norm_num : 2 ≤ 99)).trans (hG' _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith))
  · have hb : 1 ≤ finrank ℚ F + H := le_add_right Module.finrank_pos
    refine (finrank_exp_ncard_le_lem F H).trans ?_
    have h1 := matrix_linear_prop_of_poly_inj_lem (finrank ℚ F) H Module.finrank_pos
    have h2 := (combinatorics_graph_le_lem_2052 hG hb).trans
      ((combinatorics_graph_le_lem_1586 hG (finrank ℚ F + H) (by norm_num : 3 ≤ 99)).trans (hG' _))
    exact_mod_cast h1.trans h2

end Corollaries.Curves
