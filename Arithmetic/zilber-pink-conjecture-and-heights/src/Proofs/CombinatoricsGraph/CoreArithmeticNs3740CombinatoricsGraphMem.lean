import Mathlib
import Proofs.ConvexMeasure.CoreArithmeticNs3740Deriv10
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open MeasureTheory Metric

theorem combinatorics_graph_mem_lem_376 (D : PolynomialRingsNs280) {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) : (D.exp_norm_exists_lem_6 x).PosDef := by
  have h1 : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset (matrix_linear_nonempty_lem_12 D.L) D.y₀ hx
  simp only [matrix_linear_nonempty_lem_12, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem combinatorics_graph_le_lem_820 (D : PolynomialRingsNs280) {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ euclid_norm_eq_lem_8 D x v := by
  have h := (combinatorics_graph_mem_lem_376 D hx).posSemidef.dotProduct_mulVec_nonneg v
  simpa [euclid_norm_eq_lem_8] using h

theorem matrix_eq_lem_1404 (D : PolynomialRingsNs280) (y v : IsPolynomialRingsEqPred490 D.n ℝ) : euclid_norm_eq_lem_8 D y (-v) = euclid_norm_eq_lem_8 D y v := by
  simp [euclid_norm_eq_lem_8, Matrix.mulVec_neg]

theorem combinatorics_graph_eq_lem_2370 (D : PolynomialRingsNs280) (y v : IsPolynomialRingsEqPred490 D.n ℝ) (l : ℝ) : v ⬝ᵥ (l • D.exp_norm_exists_lem_6 y) *ᵥ v = l * euclid_norm_eq_lem_8 D y v := by
  have e : (l • D.exp_norm_exists_lem_6 y) *ᵥ v = l • (D.exp_norm_exists_lem_6 y *ᵥ v) := by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [e, dotProduct_smul, smul_eq_mul, euclid_norm_eq_lem_8]

theorem card_le_lem_552 (h_step_hyp_44724 : IsCardNePred2) (D : PolynomialRingsNs280) {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) (c₀ : ℕ)
    (hcomp : ∀ y ∈ D.X, ∀ v, euclid_norm_eq_lem_8 D y v ≤ (1 + √(derivDef_10 D x y)) ^ c₀ * euclid_norm_eq_lem_8 D x v)
    {δ r A : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (hA : 1 ≤ A) (h_le_hyp_3174 : (1 + √r) ^ c₀ * r / δ ≤ A)
    (s : Finset (IsPolynomialRingsEqPred490 D.n ℝ)) (hs : ∀ y ∈ s, y ∈ D.X ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ derivDef_10 D y y') :
    ((s.filter (fun y => derivDef_10 D x y ≤ r)).card : ℝ) ≤ (3 * A) ^ D.n := by
  set l : ℝ := (1 + √r) ^ c₀ / δ with hl
  have h_ne_zero_hyp_608 : 0 < l := by rw [hl]; positivity
  set s' := (s.filter (fun y => derivDef_10 D x y ≤ r)).image (fun y => y - x) with hs'
  have hcard : s'.card = (s.filter (fun y => derivDef_10 D x y ≤ r)).card :=
    Finset.card_image_of_injective _ sub_left_injective
  have hP : (s'.card : ℝ) ≤ (2 * √(l * r) + 1) ^ D.n := by
    apply h_step_hyp_44724 D.n (l • D.exp_norm_exists_lem_6 x) (√(l * r)) s' ((combinatorics_graph_mem_lem_376 D hx).smul h_ne_zero_hyp_608) (Real.sqrt_nonneg _)
    intro v core_arithmetic_eq_lem_15176
    simp only [hs', Finset.mem_image, Finset.mem_filter] at core_arithmetic_eq_lem_15176
    obtain ⟨y, ⟨hy, hyr⟩, rfl⟩ := core_arithmetic_eq_lem_15176
    constructor
    · rw [combinatorics_graph_eq_lem_2370, Real.sq_sqrt (mul_nonneg h_ne_zero_hyp_608.le hr)]
      exact mul_le_mul_of_nonneg_left hyr h_ne_zero_hyp_608.le
    · intro w hw hvw
      simp only [hs', Finset.mem_image, Finset.mem_filter] at hw
      obtain ⟨y', ⟨hy', h_eq_hyp_2894⟩, rfl⟩ := hw
      have coeff_ne_zero_of_val_lem : y ≠ y' := fun h => hvw (by rw [h])
      have hsep : δ ≤ derivDef_10 D y y' := (hs y hy).2 y' hy' coeff_ne_zero_of_val_lem
      have h_step_hyp_50516 := (hs y hy).1
      have hc := hcomp y h_step_hyp_50516 (y' - y)
      have hsub : y - x - (y' - x) = -(y' - y) := by abel
      rw [hsub, combinatorics_graph_eq_lem_2370, matrix_eq_lem_1404]
      have hmono : (1 + √(derivDef_10 D x y)) ^ c₀ ≤ (1 + √r) ^ c₀ := by
        apply pow_le_pow_left₀ (by positivity)
        have := Real.sqrt_le_sqrt hyr
        linarith
      have core_arithmetic_le_lem_1142 := combinatorics_graph_le_lem_820 D hx (y' - y)
      rw [hl, div_mul_eq_mul_div, le_div_iff₀ hδ, one_mul]
      calc δ ≤ euclid_norm_eq_lem_8 D y (y' - y) := hsep
        _ ≤ (1 + √(derivDef_10 D x y)) ^ c₀ * euclid_norm_eq_lem_8 D x (y' - y) := hc
        _ ≤ (1 + √r) ^ c₀ * euclid_norm_eq_lem_8 D x (y' - y) := mul_le_mul_of_nonneg_right hmono core_arithmetic_le_lem_1142
  rw [← hcard]
  refine hP.trans ?_
  apply pow_le_pow_left₀ (by positivity)
  have h1 : l * r ≤ A := by
    rw [hl]
    calc (1 + √r) ^ c₀ / δ * r = (1 + √r) ^ c₀ * r / δ := by ring
      _ ≤ A := h_le_hyp_3174
  have h2 : √(l * r) ≤ A := by
    calc √(l * r) ≤ √(A ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = A := Real.sqrt_sq (by linarith)
  linarith

theorem combinatorics_graph_le_lem_1740 (m q : ℕ) {u : ℝ} (hu : 0 ≤ u) : (m.choose q : ℝ) * u ^ q ≤ (1 + u) ^ m := by
  by_cases hq : q ≤ m
  · rw [add_comm, add_pow]
    have hmem : q ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    have h := Finset.single_le_sum (f := fun i => u ^ i * 1 ^ (m - i) * (m.choose i : ℝ))
      (fun i _ => by positivity) hmem
    calc (m.choose q : ℝ) * u ^ q = u ^ q * 1 ^ (m - q) * (m.choose q : ℝ) := by rw [one_pow, mul_one, mul_comm]
      _ ≤ _ := h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    positivity

theorem combinatorics_graph_le_lem_92 (q c₀ k j : ℕ) (hc₀ : 0 < c₀) (hk : 8 * q ≤ k) (h_le_hyp_2760 : 8 ≤ k) :
    ((j : ℝ) + 1) ^ q ≤ 2 ^ (q + 1) * (8 * (c₀ : ℝ)) ^ q * (q.factorial : ℝ) *
      (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ (k / 4) := by
  set m := k / 4 with hm
  set u : ℝ := (j : ℝ) / ((k : ℝ) * c₀) with hu
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_le_hyp_5660 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have h_dvd_hyp_98 : k ≤ 8 * (m + 1 - q) := by omega
  have h_le_hyp_10558 : (k : ℝ) ≤ 8 * ((m + 1 - q : ℕ) : ℝ) := by exact_mod_cast h_dvd_hyp_98
  have hch := Nat.pow_le_choose (α := ℝ) q m
  have hfac : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  rw [div_le_iff₀ hfac] at hch
  have h_le_hyp_10258 : (k : ℝ) ^ q ≤ 8 ^ q * ((m.choose q : ℝ) * q.factorial) := by
    have h1 : (k : ℝ) ^ q ≤ (8 * ((m + 1 - q : ℕ) : ℝ)) ^ q := pow_le_pow_left₀ h_lt_hyp_660.le h_le_hyp_10558 q
    calc (k : ℝ) ^ q ≤ (8 * ((m + 1 - q : ℕ) : ℝ)) ^ q := h1
      _ = 8 ^ q * ((m + 1 - q : ℕ) : ℝ) ^ q := by rw [mul_pow]
      _ ≤ 8 ^ q * ((m.choose q : ℝ) * q.factorial) := by gcongr
  have h_step_hyp_27254 := combinatorics_graph_le_lem_1740 m q hu0
  have matrix_linear_le_lem_796 : 1 ≤ (1 + u) ^ m := one_le_pow₀ (by linarith)
  have h_mem_hyp_2638 : (j : ℝ) ^ q = ((k : ℝ) * c₀) ^ q * u ^ q := by
    rw [hu, ← mul_pow]
    congr 1
    field_simp
  have hK0 : (j : ℝ) ^ q ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m := by
    rw [h_mem_hyp_2638]
    calc ((k : ℝ) * c₀) ^ q * u ^ q = (k : ℝ) ^ q * ((c₀ : ℝ) ^ q * u ^ q) := by ring
      _ ≤ (8 ^ q * ((m.choose q : ℝ) * q.factorial)) * ((c₀ : ℝ) ^ q * u ^ q) :=
          mul_le_mul_of_nonneg_right h_le_hyp_10258 (by positivity)
      _ = (8 * (c₀ : ℝ)) ^ q * q.factorial * ((m.choose q : ℝ) * u ^ q) := by ring
      _ ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m :=
          mul_le_mul_of_nonneg_left h_step_hyp_27254 (by positivity)
  have hj2 : ((j : ℝ) + 1) ^ q ≤ 2 ^ q * (1 + (j : ℝ) ^ q) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ q := by positivity
      have h2 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
      simp only [Nat.cast_zero, zero_add, one_pow]
      nlinarith
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h
      calc ((j : ℝ) + 1) ^ q ≤ (2 * (j : ℝ)) ^ q := pow_le_pow_left₀ (by positivity) (by linarith) q
        _ = 2 ^ q * (j : ℝ) ^ q := by ring
        _ ≤ 2 ^ q * (1 + (j : ℝ) ^ q) := by
          have : (0:ℝ) ≤ 2 ^ q := by positivity
          nlinarith
  have hK1 : (1 : ℝ) ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial := by
    have hc1 : (1 : ℝ) ≤ c₀ := by exact_mod_cast hc₀
    have a : (1 : ℝ) ≤ (8 * (c₀ : ℝ)) ^ q := one_le_pow₀ (by linarith)
    have b : (1 : ℝ) ≤ q.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero q)
    nlinarith
  have hX : 0 ≤ (1 + u) ^ m := by positivity
  have h_exp_le_hyp_150 : (0 : ℝ) ≤ 2 ^ q := by positivity
  have h3 : (1 + u) ^ m ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m := by nlinarith
  have h4 : ((j : ℝ) + 1) ^ q ≤ 2 ^ q * ((1 + u) ^ m + (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m) :=
    hj2.trans (mul_le_mul_of_nonneg_left (by linarith) h_exp_le_hyp_150)
  have h5 := mul_le_mul_of_nonneg_left h3 h_exp_le_hyp_150
  rw [pow_succ]
  nlinarith

theorem sum_exists_lem_314 (S : Finset ℕ) : ∑ j ∈ S, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, S ⊆ Finset.range N :=
    ⟨S.sup id + 1, fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  have hS : S.image (fun j : ℕ => j + 1) ⊆ Finset.Ioo 0 (N + 1) := by
    intro i hi
    simp only [Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    have := Finset.mem_range.1 (hN hj)
    simp only [Finset.mem_Ioo]
    omega
  have hsum := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have e2 : (2 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 2 := by norm_num
  calc ∑ j ∈ S, 1 / ((j : ℝ) + 1) ^ 2 = ∑ i ∈ S.image (fun j : ℕ => j + 1), ((i : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [one_div]
        push_cast
        ring
    _ ≤ ∑ i ∈ Finset.Ioo 0 (N + 1), ((i : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
    _ ≤ 2 := by linarith

def IsCombinatoricsGraphLePred58 (k c₀ m j : ℕ) : ℝ := 1 / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m

theorem combinatorics_graph_prop_lem_1386 (h_le_hyp_3118 : ArtinGaloisStruct496) (h_step_hyp_44724 : IsCardNePred2) (n c₀ c : ℕ) (hc₀ : 0 < c₀)
    (hN : ∀ D : PolynomialRingsNs280, D.n ≤ n → ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < rho D x y ∧ rho D x y * (1 + derivDef_10 D y x / c₀) ≤ 1 ∧
      (∀ v, euclid_norm_eq_lem_8 D x v ≤ (1 + √(derivDef_10 D y x)) ^ c₀ * euclid_norm_eq_lem_8 D y v))
    (hc1 : c₀ ≤ c) (norm_le_lem_26 : 8 * ((c₀ + 1) * n + 2) ≤ c) (hc3 : n ≤ c) (h_eq_hyp_1426 : 8 ≤ c)
    (h_eq_hyp_3754 : 2 * (2 ^ ((c₀ + 1) * n + 2 + 1) * (8 * (c₀ : ℝ)) ^ ((c₀ + 1) * n + 2) *
      ((((c₀ + 1) * n + 2).factorial : ℕ) : ℝ)) * ((3 : ℝ) * 3 ^ c₀) ^ n ≤ c) :
    ∀ D : PolynomialRingsNs280, D.n ≤ n → ∀ (δ R : ℝ) (k : ℕ) (s : Finset (IsPolynomialRingsEqPred490 D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
      (∀ y ∈ s, y ∈ D.X ∧ R ≤ derivDef_10 D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ derivDef_10 D y y') →
        ∑ y ∈ s, √(rho D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4) := by
  intro D h_exists_hyp_264 δ R k s x hx hδ hδ1 hR h_eq_hyp_9468 hs
  set q := (c₀ + 1) * n + 2 with hq
  set m := k / 4 with hm
  set K : ℝ := 2 ^ (q + 1) * (8 * (c₀ : ℝ)) ^ q * ((q.factorial : ℕ) : ℝ) with hK
  set PolynomialRingsNs1206 : ℝ := (3 : ℝ) * 3 ^ c₀ with h_step_hyp_4904
  have h_le_hyp_2302 : 2 * K * PolynomialRingsNs1206 ^ n ≤ (c : ℝ) := h_eq_hyp_3754
  have h_le_hyp_2760 : 8 ≤ k := by omega
  have h_le_hyp_10258 : 8 * q ≤ k := by omega
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_lt_hyp_368 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have hcc : (c₀ : ℝ) ≤ c := by exact_mod_cast hc1
  have h_step_hyp_41694 : (0 : ℝ) < c := by linarith
  set T : ℝ := 1 + 1 / (k * δ) with hT
  have val_fld_5822 : 1 ≤ T := by
    have : 0 ≤ 1 / ((k : ℝ) * δ) := by positivity
    rw [hT]; linarith
  set b : ℝ := 1 + R / c with hb
  have hb1 : 1 ≤ b := by
    have : 0 ≤ R / (c : ℝ) := by positivity
    rw [hb]; linarith
  have polynomial_rings_eq_lem_496 : 0 < b := by linarith
  have h_eq_hyp_5526 : ∀ y ∈ s, √(rho D x y ^ k) ≤ 1 / b ^ m * (1 / (1 + derivDef_10 D x y / c₀) ^ m) := by
    intro y hy
    obtain ⟨h_step_hyp_50516, h_le_hyp_2508, -⟩ := hs y hy
    obtain ⟨h_lt_hyp_894, h_le_hyp_10326, -⟩ := hN D h_exists_hyp_264 x hx y h_step_hyp_50516
    have hsym : derivDef_10 D y x = derivDef_10 D x y := ((h_le_hyp_3118 D y h_step_hyp_50516).2.2.1 x hx).2.2.1
    rw [hsym] at h_le_hyp_10326
    have h_step_hyp_16540 : 0 ≤ derivDef_10 D x y := combinatorics_graph_le_lem_820 D hx _
    set a : ℝ := 1 + derivDef_10 D x y / c₀ with ha
    have hba : b ≤ a := by
      rw [hb, ha]
      have : R / (c : ℝ) ≤ derivDef_10 D x y / c₀ := by
        calc R / (c : ℝ) ≤ R / c₀ := by gcongr
          _ ≤ derivDef_10 D x y / c₀ := by gcongr
      linarith
    have polynomial_rings_lt_lem_106 : 1 ≤ a := le_trans hb1 hba
    have ha0 : 0 < a := by linarith
    have deriv_coeff_nat_deg_le_lem_6 : (b ^ m * a ^ m) ^ 2 ≤ a ^ k := by
      calc (b ^ m * a ^ m) ^ 2 ≤ (a ^ m * a ^ m) ^ 2 := by gcongr
        _ = a ^ (4 * m) := by ring
        _ ≤ a ^ k := pow_le_pow_right₀ polynomial_rings_lt_lem_106 (by omega)
    have hP : 0 < (b ^ m * a ^ m) ^ 2 := by positivity
    have hrk : rho D x y ^ k ≤ 1 / (b ^ m * a ^ m) ^ 2 := by
      rw [le_div_iff₀ hP]
      calc rho D x y ^ k * (b ^ m * a ^ m) ^ 2 ≤ rho D x y ^ k * a ^ k := by gcongr
        _ = (rho D x y * a) ^ k := (mul_pow _ _ _).symm
        _ ≤ 1 := pow_le_one₀ (by positivity) h_le_hyp_10326
    calc √(rho D x y ^ k) ≤ √((1 / (b ^ m * a ^ m)) ^ 2) := by
          rw [_root_.one_div_pow]; exact Real.sqrt_le_sqrt hrk
      _ = 1 / (b ^ m * a ^ m) := Real.sqrt_sq (by positivity)
      _ = 1 / b ^ m * (1 / a ^ m) := by rw [one_div_mul_one_div]
  have h_lt_hyp_2028 : ∀ y ∈ s, 1 / (1 + derivDef_10 D x y / c₀) ^ m ≤ IsCombinatoricsGraphLePred58 k c₀ m (⌊(k : ℝ) * derivDef_10 D x y⌋₊) := by
    intro y hy
    have h_step_hyp_16540 : 0 ≤ derivDef_10 D x y := combinatorics_graph_le_lem_820 D hx _
    have hfl := Nat.floor_le (mul_nonneg h_lt_hyp_660.le h_step_hyp_16540)
    unfold IsCombinatoricsGraphLePred58
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have : (⌊(k : ℝ) * derivDef_10 D x y⌋₊ : ℝ) / (k * c₀) ≤ derivDef_10 D x y / c₀ := by
      rw [div_le_div_iff₀ (by positivity) h_lt_hyp_368]
      nlinarith
    linarith
  have hcomp : ∀ y ∈ D.X, ∀ v, euclid_norm_eq_lem_8 D y v ≤ (1 + √(derivDef_10 D x y)) ^ c₀ * euclid_norm_eq_lem_8 D x v :=
    fun y hy v => (hN D h_exists_hyp_264 y hy x hx).2.2 v
  have hs' : ∀ y ∈ s, y ∈ D.X ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ derivDef_10 D y y' :=
    fun y hy => ⟨(hs y hy).1, (hs y hy).2.2⟩
  have hper : ∀ j : ℕ, ((s.filter (fun y => ⌊(k : ℝ) * derivDef_10 D x y⌋₊ = j)).card : ℝ) * IsCombinatoricsGraphLePred58 k c₀ m j ≤
      PolynomialRingsNs1206 ^ n * T ^ n * K * (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j
    have hw1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hw0 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
    have hr0 : (0 : ℝ) ≤ ((j : ℝ) + 1) / k := by positivity
    have hA1 : (1 : ℝ) ≤ 3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T := by
      have h1 : (1 : ℝ) ≤ 3 ^ c₀ := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ (c₀ + 1) := one_le_pow₀ hw1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) val_fld_5822
    have h_le_hyp_3174 : (1 + √(((j : ℝ) + 1) / k)) ^ c₀ * (((j : ℝ) + 1) / k) / δ ≤
        3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T := by
      have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hrw : ((j : ℝ) + 1) / k ≤ (j : ℝ) + 1 := by
        rw [div_le_iff₀ h_lt_hyp_660]; nlinarith
      set r : ℝ := ((j : ℝ) + 1) / k with hr
      have hsq : √r ≤ 1 + r := by nlinarith [Real.sq_sqrt hr0, Real.sqrt_nonneg r]
      have h1 : 1 + √r ≤ 3 * ((j : ℝ) + 1) := by linarith
      have h2 : (1 + √r) ^ c₀ ≤ 3 ^ c₀ * ((j : ℝ) + 1) ^ c₀ := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 c₀
      have h3 : r / δ ≤ ((j : ℝ) + 1) * T := by
        have e : r / δ = ((j : ℝ) + 1) * (1 / (k * δ)) := by rw [hr, div_div, mul_one_div]
        rw [e]
        apply mul_le_mul_of_nonneg_left _ hw0.le
        rw [hT]; linarith
      rw [mul_div_assoc]
      calc (1 + √r) ^ c₀ * (r / δ) ≤ (3 ^ c₀ * ((j : ℝ) + 1) ^ c₀) * (((j : ℝ) + 1) * T) :=
            mul_le_mul h2 h3 (by positivity) (by positivity)
        _ = 3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T := by ring
    have h_step_hyp_51620 := card_le_lem_552 h_step_hyp_44724 D hx c₀ hcomp hδ hr0 hA1 h_le_hyp_3174 s hs'
    have hsub : s.filter (fun y => ⌊(k : ℝ) * derivDef_10 D x y⌋₊ = j) ⊆
        s.filter (fun y => derivDef_10 D x y ≤ ((j : ℝ) + 1) / k) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have hlt := Nat.lt_floor_add_one ((k : ℝ) * derivDef_10 D x y)
      rw [hy.2] at hlt
      rw [le_div_iff₀ h_lt_hyp_660, mul_comm]
      exact hlt.le
    have h_ne_zero_hyp_1604 : ((s.filter (fun y => ⌊(k : ℝ) * derivDef_10 D x y⌋₊ = j)).card : ℝ) ≤
        (PolynomialRingsNs1206 * ((j : ℝ) + 1) ^ (c₀ + 1) * T) ^ n := by
      calc ((s.filter (fun y => ⌊(k : ℝ) * derivDef_10 D x y⌋₊ = j)).card : ℝ)
          ≤ ((s.filter (fun y => derivDef_10 D x y ≤ ((j : ℝ) + 1) / k)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ (3 * (3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T)) ^ D.n := h_step_hyp_51620
        _ ≤ (3 * (3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T)) ^ n := pow_le_pow_right₀ (by linarith) h_exists_hyp_264
        _ = (PolynomialRingsNs1206 * ((j : ℝ) + 1) ^ (c₀ + 1) * T) ^ n := by rw [h_step_hyp_4904]; ring
    have matrix_linear_eq_of_mvpoly_poly_lem_444 := combinatorics_graph_le_lem_92 q c₀ k j hc₀ h_le_hyp_10258 h_le_hyp_2760
    rw [← hm] at matrix_linear_eq_of_mvpoly_poly_lem_444
    have hX : 0 < (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m := by positivity
    have h_eq_hyp_322 : ((j : ℝ) + 1) ^ ((c₀ + 1) * n) / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m ≤
        K / ((j : ℝ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ hX (by positivity), ← pow_add]
      exact matrix_linear_eq_of_mvpoly_poly_lem_444
    unfold IsCombinatoricsGraphLePred58
    calc ((s.filter (fun y => ⌊(k : ℝ) * derivDef_10 D x y⌋₊ = j)).card : ℝ) *
          (1 / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m)
        ≤ (PolynomialRingsNs1206 * ((j : ℝ) + 1) ^ (c₀ + 1) * T) ^ n * (1 / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m) :=
          mul_le_mul_of_nonneg_right h_ne_zero_hyp_1604 (by positivity)
      _ = PolynomialRingsNs1206 ^ n * T ^ n * (((j : ℝ) + 1) ^ ((c₀ + 1) * n) / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m) := by
          rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ PolynomialRingsNs1206 ^ n * T ^ n * (K / ((j : ℝ) + 1) ^ 2) := by gcongr
      _ = PolynomialRingsNs1206 ^ n * T ^ n * K * (1 / ((j : ℝ) + 1) ^ 2) := by ring
  have hsum : ∑ y ∈ s, √(rho D x y ^ k) ≤ 1 / b ^ m * (PolynomialRingsNs1206 ^ n * T ^ n * K * 2) := by
    have h_ne_zero_hyp_1506 : ∀ j, 0 ≤ IsCombinatoricsGraphLePred58 k c₀ m j := fun j => by unfold IsCombinatoricsGraphLePred58; positivity
    calc ∑ y ∈ s, √(rho D x y ^ k)
        ≤ ∑ y ∈ s, 1 / b ^ m * IsCombinatoricsGraphLePred58 k c₀ m (⌊(k : ℝ) * derivDef_10 D x y⌋₊) :=
          Finset.sum_le_sum (fun y hy => (h_eq_hyp_5526 y hy).trans
            (mul_le_mul_of_nonneg_left (h_lt_hyp_2028 y hy) (by positivity)))
      _ = 1 / b ^ m * ∑ y ∈ s, IsCombinatoricsGraphLePred58 k c₀ m (⌊(k : ℝ) * derivDef_10 D x y⌋₊) := by rw [Finset.mul_sum]
      _ = 1 / b ^ m * ∑ j ∈ s.image (fun y => ⌊(k : ℝ) * derivDef_10 D x y⌋₊),
            ((s.filter (fun y => ⌊(k : ℝ) * derivDef_10 D x y⌋₊ = j)).card : ℝ) * IsCombinatoricsGraphLePred58 k c₀ m j := by
          rw [Finset.sum_comp (IsCombinatoricsGraphLePred58 k c₀ m) (fun y => ⌊(k : ℝ) * derivDef_10 D x y⌋₊)]
          simp only [nsmul_eq_mul]
      _ ≤ 1 / b ^ m * ∑ j ∈ s.image (fun y => ⌊(k : ℝ) * derivDef_10 D x y⌋₊),
            PolynomialRingsNs1206 ^ n * T ^ n * K * (1 / ((j : ℝ) + 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum (fun j _ => hper j)
      _ = 1 / b ^ m * (PolynomialRingsNs1206 ^ n * T ^ n * K *
            ∑ j ∈ s.image (fun y => ⌊(k : ℝ) * derivDef_10 D x y⌋₊), 1 / ((j : ℝ) + 1) ^ 2) := by
          simp only [Finset.mul_sum]
      _ ≤ 1 / b ^ m * (PolynomialRingsNs1206 ^ n * T ^ n * K * 2) := by
          have h0 : 0 ≤ PolynomialRingsNs1206 ^ n * T ^ n * K := by positivity
          have h1 := sum_exists_lem_314 (s.image (fun y => ⌊(k : ℝ) * derivDef_10 D x y⌋₊))
          gcongr
  calc ∑ y ∈ s, √(rho D x y ^ k) ≤ 1 / b ^ m * (PolynomialRingsNs1206 ^ n * T ^ n * K * 2) := hsum
    _ = (2 * K * PolynomialRingsNs1206 ^ n) * T ^ n / b ^ m := by ring
    _ ≤ c * T ^ c / b ^ m := by
        have h2 : T ^ n ≤ T ^ c := pow_le_pow_right₀ val_fld_5822 hc3
        gcongr

theorem combinatorics_graph_eq_lem_4708 : IsConvexMeasureEqPred104 := by
  intro h_le_hyp_3118 val_fld_2508 h_step_hyp_44724 n
  obtain ⟨c₀, hc₀, hN⟩ := val_fld_2508 n
  set MatrixLinearNs730 : ℝ := 2 * (2 ^ ((c₀ + 1) * n + 2 + 1) * (8 * (c₀ : ℝ)) ^ ((c₀ + 1) * n + 2) *
      ((((c₀ + 1) * n + 2).factorial : ℕ) : ℝ)) * ((3 : ℝ) * 3 ^ c₀) ^ n with hCf
  refine ⟨c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈MatrixLinearNs730⌉₊, by omega, ?_⟩
  apply combinatorics_graph_prop_lem_1386 h_le_hyp_3118 h_step_hyp_44724 n c₀ _ hc₀
    (fun D hD x hx y hy => ⟨(hN D hD x hx y hy).1, (hN D hD x hx y hy).2.1, (hN D hD x hx y hy).2.2.2.1⟩)
    (by omega) (by omega) (by omega) (by omega)
  have h1 := Nat.le_ceil MatrixLinearNs730
  have h2 : ((⌈MatrixLinearNs730⌉₊ : ℕ) : ℝ) ≤ ((c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈MatrixLinearNs730⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  linarith

end PureShimura.CoreArithmeticNs3740
