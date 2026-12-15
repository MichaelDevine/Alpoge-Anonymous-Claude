import Proofs.WittSubspace.PolynomialRingsNs52DegStruct8
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.WittSubspace.WittSubspaceNs60WittSubspaceLePart2

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs60.PolynomialRingsSubstitutionNs
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

namespace PolynomialRingsNs316

variable {G : ℕ → ℕ} {b : ℕ}

theorem polynomial_rings_prop_lem_502 (h : CoreArithmeticNs3170 G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x + y ≤ G^[l] b :=
  h.up (h.log_le_lem_14 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem polynomial_rings_prop_lem_1998 (h : CoreArithmeticNs3170 G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x * y ≤ G^[l] b :=
  h.up (h.tensor_liouville_le_lem_8 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem polynomial_rings_prop_lem_912 (h : CoreArithmeticNs3170 G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x ^ y ≤ G^[l] b :=
  h.up (h.artin_galois_le_of_nat_deg_lem (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem polynomial_rings_le_lem_18 (h : CoreArithmeticNs3170 G) {i l x : ℕ} (hx : x ≤ G^[i] b) (hl : i + 1 ≤ l := by omega) : G x ≤ G^[l] b :=
  h.up (h.abelian_heights_le_lem_2 hx) hl

theorem polynomial_rings_le_lem_950 (h : CoreArithmeticNs3170 G) {i l x : ℕ} (hx : x ≤ G^[i] b) (hl : i + 1 ≤ l := by omega) :
    x.factorial ≤ G^[l] b :=
  h.up (h.core_arithmetic_le_lem_62 hx) hl

theorem polynomial_rings_le_lem_782 (h : CoreArithmeticNs3170 G) (c : ℕ) : c ≤ G^[c] b := (Nat.le_add_left c b).trans (h.artin_galois_le_lem_3310 c b)

theorem polynomial_rings_le_lem_842 {G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {i x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99 := by omega) :
    x ≤ G' b :=
  (CoreArithmeticNs78.lift (i := 0) matrix_eq_zero_lem_168).le hx hi

theorem polynomial_rings_prop_lem_1182 {d : ℕ} {μ : Type} [Fintype μ] [DecidableEq μ] {C C' : ℝ} (hC : C ≤ C')
    (h : FinrankMatrixDetStruct2 d μ C) : FinrankMatrixDetStruct2 d μ C' := by
  intro F _ _ hd y w L Y hL hy diff_on_diff_exists_lem_8 hind
  have h_le_hyp_15032 : 1 ≤ discrLogAbsDef_6 F := (finrank_lt_lem_84 F).1
  have h_step_hyp_9172 : C * discrLogAbsDef_6 F ≤ C' * discrLogAbsDef_6 F := mul_le_mul_of_nonneg_right hC (by linarith)
  obtain ⟨t, v, diff_det_eq_of_matrix_lem_6, hb⟩ := h F hd y w L Y hL hy (by linarith) hind
  exact ⟨t, v, diff_det_eq_of_matrix_lem_6, fun b i => ⟨(hb b i).1.trans (by linarith), (hb b i).2⟩⟩

theorem abs_le_lem_1320 {x y z : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ x * y) (hz : 1 ≤ x * z) : 1 ≤ x * min y z := by
  rw [mul_min_of_nonneg _ _ hx]; exact le_min hy hz

end PolynomialRingsNs316


set_option maxHeartbeats 800000 in
open PolynomialRingsNs316 in
theorem polynomial_rings_eq_lem_3902 : PolynomialRingsNs316 := by
  intro h_step_hyp_44602 h_step_hyp_58680 h_step_hyp_46922 h_computable_hyp_72 hP G G' matrix_eq_zero_lem_168 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d a a' κ E g r
    hn hsize hden hnum hgr
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hg : 1 ≤ g := Nat.one_le_iff_ne_zero.2 (by rintro rfl; norm_num at hgr)
  have h_eq_hyp_9244 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨r₀, hr₀⟩ : ∃ x : ℝ, x = 1 / g := ⟨_, rfl⟩
  have h_lt_hyp_2164 : 0 < r₀ := by rw [hr₀]; positivity
  have h_eq_hyp_4478 : (g : ℝ) * r₀ = 1 := by rw [hr₀]; field_simp
  have h_le_hyp_2440 : r₀ ≤ 1 := by nlinarith
  have hr₀r : r₀ ≤ r := by nlinarith
  have hN₀ : CoeffTotDegMvpolyStruct γ α den (G g) := by
    obtain ⟨h1, h2⟩ := bound γ α den g hden
    exact ⟨fun R _ c => (h1 R c).trans (hG.core_arithmetic_le_lem_36 g).le, h2⟩
  have h_dvd_hyp_224 : ∀ q, CoeffTotDegMvpolyStruct γ (MvpolyPolyAbsStruct α β (DegStruct8 σ κ))
      (mvpolyPolyAbsDef_70 den num e u a E (Subtype.val : DegStruct8 σ κ → σ →₀ ℕ) q) (G (g + 2)) := by
    intro q
    obtain ⟨h1, h2⟩ := bound _ _ _ (g + 2) (h_step_hyp_58680 γ α β σ den num e u a E κ g hden hnum (by omega) q)
    exact ⟨fun R _ c => (h1 R c).trans (hG.core_arithmetic_le_lem_36 _).le, h2⟩
  obtain ⟨C, h_le_hyp_9172, hC⟩ := short d (DegStruct8 σ κ)
  obtain ⟨C₀, hC₀⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  have h_le_hyp_4284 : 0 ≤ C₀ := hC₀ ▸ le_max_right C 0
  have h_abs_hyp_102 : |C₀| = C₀ := abs_of_nonneg h_le_hyp_4284
  have h_step_hyp_18310 : FinrankMatrixDetStruct2 d (DegStruct8 σ κ) C₀ := polynomial_rings_prop_lem_1182 (hC₀ ▸ le_max_left C 0) hC
  have h_le_hyp_12882 : C₀ ≤ (G (d + card (DegStruct8 σ κ)) : ℝ) := hC₀ ▸ max_le h_le_hyp_9172 (Nat.cast_nonneg _)
  obtain ⟨c₀, h_le_hyp_8882, hc₀⟩ := algebra d (G g) n k a a' κ E hn
  obtain ⟨W₀, h_step_hyp_49882⟩ : ∃ x : ℝ, x = r₀ + κ * k + |C₀| + 1 := ⟨_, rfl⟩
  obtain ⟨MatrixLinearNs1132, h_mem_hyp_3346⟩ : ∃ x : ℝ, x = G g * (k + 1) + 2 * d := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = k + a * k + (d + 1 + E) * MatrixLinearNs1132 + 2 * W₀ := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ x : ℝ, x = k + d * (2 * MatrixLinearNs1132 + W₀ + card (DegStruct8 σ κ) * W₀ +
      (card (DegStruct8 σ κ)).factorial) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ x : ℕ, x = 2 + κ * k + G (d + card (DegStruct8 σ κ)) := ⟨_, rfl⟩
  obtain ⟨suppCoeffSumDef_2, hpn⟩ : ∃ x : ℕ, x = G g * (k + 1) + 2 * d := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ x : ℕ, x = k + a * k + (d + 1 + E) * suppCoeffSumDef_2 + 2 * w := ⟨_, rfl⟩
  obtain ⟨coreArithmeticDef_1432, haN⟩ : ∃ x : ℕ, x = c₀ * t + 1 + a' * w + d * a' * w := ⟨_, rfl⟩
  obtain ⟨matrix_det_ne_zero_of_lin_indep_lem_4, h_ne_zero_hyp_1932⟩ : ∃ x : ℕ, x = coreArithmeticDef_1432 + w + g := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x : ℕ, x = k + d * (2 * suppCoeffSumDef_2 + w + card (DegStruct8 σ κ) * w +
      (card (DegStruct8 σ κ)).factorial) := ⟨_, rfl⟩
  have h_eq_hyp_8836 : (0 : ℝ) ≤ κ * k := by positivity
  have h_le_hyp_15050 : 0 ≤ W₀ := by rw [h_step_hyp_49882]; linarith [abs_nonneg C₀]
  have h_le_hyp_15064 : W₀ ≤ w := by rw [h_step_hyp_49882, h_abs_hyp_102, hw]; push_cast; linarith
  have h_step_hyp_39346 : MatrixLinearNs1132 = suppCoeffSumDef_2 := by rw [h_mem_hyp_3346, hpn]; push_cast; ring
  have h_tendsto_hyp_58 : T ≤ t := by rw [hT, ht, h_step_hyp_39346]; push_cast; linarith
  have val_fld_2864 : 0 ≤ T := by
    rw [hT, h_step_hyp_39346]
    have : (0 : ℝ) ≤ (d + 1 + E) * suppCoeffSumDef_2 := by positivity
    have : (0 : ℝ) ≤ a * k := by positivity
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h_le_hyp_8390 : K₁ ≤ K := by
    rw [hK₁, hK, h_step_hyp_39346]
    have := mul_le_mul_of_nonneg_left h_le_hyp_15064 (by positivity : (0 : ℝ) ≤ d * (1 + card (DegStruct8 σ κ)))
    push_cast; linarith
  have hAa : c₀ * T + 1 + a' * W₀ + d * a' * W₀ ≤ coreArithmeticDef_1432 := by
    have := mul_le_mul_of_nonneg_left h_tendsto_hyp_58 (by positivity : (0 : ℝ) ≤ c₀)
    have := mul_le_mul_of_nonneg_left h_le_hyp_15064 (by positivity : (0 : ℝ) ≤ a' + d * a')
    rw [haN]; push_cast; linarith
  have h_ne_zero_hyp_1368 : 0 ≤ c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ c₀) val_fld_2864
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ a' + d * a') h_le_hyp_15050
    linarith
  have h_le_hyp_11842 : g ≤ matrix_det_ne_zero_of_lin_indep_lem_4 := by rw [h_ne_zero_hyp_1932]; omega
  have h_le_hyp_4272 : w ≤ matrix_det_ne_zero_of_lin_indep_lem_4 := by rw [h_ne_zero_hyp_1932]; omega
  have h_le_hyp_6452 : coreArithmeticDef_1432 ≤ matrix_det_ne_zero_of_lin_indep_lem_4 := by rw [h_ne_zero_hyp_1932]; omega
  have h_log_hyp_526 : c₀ * T + 1 + a' * W₀ + d * a' * W₀ ≤ matrix_det_ne_zero_of_lin_indep_lem_4 := hAa.trans (by exact_mod_cast h_le_hyp_6452)
  have h_step_hyp_44912 : W₀ ≤ matrix_det_ne_zero_of_lin_indep_lem_4 := h_le_hyp_15064.trans (by exact_mod_cast h_le_hyp_4272)
  have hdb : d ≤ matrix_det_ne_zero_of_lin_indep_lem_4 := by omega
  have h_step_hyp_47926 : 1 ≤ (matrix_det_ne_zero_of_lin_indep_lem_4 : ℝ) * r₀ := by
    have := mul_le_mul_of_nonneg_right (show (g : ℝ) ≤ matrix_det_ne_zero_of_lin_indep_lem_4 by exact_mod_cast h_le_hyp_11842) h_lt_hyp_2164.le
    linarith
  obtain ⟨Γ, hΓ, h_step_hyp_60140⟩ := h_computable_hyp_72 _ W₀ r₀ d matrix_det_ne_zero_of_lin_indep_lem_4 h_ne_zero_hyp_1368 h_le_hyp_15050 h_lt_hyp_2164 h_log_hyp_526 h_step_hyp_44912 hdb h_step_hyp_47926
  have h_le_hyp_496 : ∑ j ∈ Finset.range d, Γ j ≤ d * (6 * matrix_det_ne_zero_of_lin_indep_lem_4 ^ 3 + 2) ^ (d + 1) := by
    calc ∑ j ∈ Finset.range d, Γ j ≤ ∑ _j ∈ Finset.range d, (6 * matrix_det_ne_zero_of_lin_indep_lem_4 ^ 3 + 2) ^ (d + 1) :=
          Finset.sum_le_sum fun j hj => (h_step_hyp_60140 j).trans
            (Nat.pow_le_pow_right (by omega) (by rw [Finset.mem_range] at hj; omega))
      _ = d * (6 * matrix_det_ne_zero_of_lin_indep_lem_4 ^ 3 + 2) ^ (d + 1) := by simp
  obtain ⟨k₀, hk₀⟩ : ∃ x : ℕ, x = G (d + G g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) := ⟨_, rfl⟩
  have h_step_hyp_9246 : IsWittMvpolyPolyLePred40 d (G g) n k a a' κ E c₀ Γ k₀ := by rw [hk₀]; exact hc₀ Γ
  obtain ⟨k', hk'⟩ : ∃ x : ℕ, x = k₀ + k + 2 + ⌈T⌉₊ + ∑ j ∈ Finset.range d, Γ j +
      ∑ _q : β ⊕ Bool ⊕ DegStruct8 σ κ × DegStruct8 σ κ, G (g + 2) + ⌈K₁⌉₊ := ⟨_, rfl⟩
  obtain ⟨ρ', h_step_hyp_42170, h_le_hyp_10960⟩ := wide d (MvpolyPolyAbsStruct α β (DegStruct8 σ κ))
    (β ⊕ Bool ⊕ DegStruct8 σ κ × DegStruct8 σ κ) n (d + 1) k' hn (by omega)
  have h_lt_hyp_1358 : 0 < ρ' := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg _)
  have matrixLinearDef_900 : g ≤ G^[0] g := le_rfl
  have ln : n ≤ G^[0] g := by show n ≤ g; omega
  have abs_exists_lem_148 : k ≤ G^[0] g := by show k ≤ g; omega
  have ld : d ≤ G^[0] g := by show d ≤ g; omega
  have la : a ≤ G^[0] g := by show a ≤ g; omega
  have la' : a' ≤ G^[0] g := by show a' ≤ g; omega
  have h_le_hyp_1234 : κ ≤ G^[0] g := by show κ ≤ g; omega
  have lE : E ≤ G^[0] g := by show E ≤ g; omega
  have lα : card α ≤ G^[0] g := by show card α ≤ g; omega
  have h_eq_hyp_9620 : card β ≤ G^[0] g := by show card β ≤ g; omega
  have h_le_hyp_12734 : card σ ≤ G^[0] g := by show card σ ≤ g; omega
  have l1 : 1 ≤ G^[0] g := hg
  have sqrtNormIntegralDef : 2 ≤ G^[2] g := polynomial_rings_le_lem_782 hG 2
  have core_arithmetic_le_lem_1308 : 3 ≤ G^[3] g := polynomial_rings_le_lem_782 hG 3
  have core_arithmetic_le_lem_2090 : 4 ≤ G^[4] g := polynomial_rings_le_lem_782 hG 4
  have core_arithmetic_le_lem_4034 : 6 ≤ G^[6] g := polynomial_rings_le_lem_782 hG 6
  have h_dvd_hyp_108 : 8 ≤ G^[8] g := polynomial_rings_le_lem_782 hG 8
  have h_le_hyp_11222 : κ + 1 ≤ G^[1] g := polynomial_rings_prop_lem_502 hG h_le_hyp_1234 l1
  have lm : card (DegStruct8 σ κ) ≤ G^[2] g := (h_step_hyp_46922 σ κ).trans (polynomial_rings_prop_lem_912 hG h_le_hyp_11222 h_le_hyp_12734)
  have h_le_hyp_2438 : G g ≤ G^[1] g := polynomial_rings_le_lem_18 hG matrixLinearDef_900
  have h_le_hyp_10052 : G (d + card (DegStruct8 σ κ)) ≤ G^[4] g := polynomial_rings_le_lem_18 hG (polynomial_rings_prop_lem_502 (l := 3) hG ld lm)
  have lw : w ≤ G^[5] g := by
    rw [hw]; exact polynomial_rings_prop_lem_502 hG (polynomial_rings_prop_lem_502 (l := 3) hG sqrtNormIntegralDef (polynomial_rings_prop_lem_1998 (l := 1) hG h_le_hyp_1234 abs_exists_lem_148)) h_le_hyp_10052
  have h_le_hyp_1390 : suppCoeffSumDef_2 ≤ G^[4] g := by
    rw [hpn]; exact polynomial_rings_prop_lem_502 hG (polynomial_rings_prop_lem_1998 (l := 2) hG h_le_hyp_2438 (polynomial_rings_prop_lem_502 (l := 1) hG abs_exists_lem_148 l1)) (polynomial_rings_prop_lem_1998 (l := 3) hG sqrtNormIntegralDef ld)
  have matrix_linear_eq_lem_7214 : d + 1 ≤ G^[1] g := polynomial_rings_prop_lem_502 hG ld l1
  have lt : t ≤ G^[7] g := by
    rw [ht]
    exact polynomial_rings_prop_lem_502 hG (polynomial_rings_prop_lem_502 (l := 6) hG (polynomial_rings_prop_lem_502 (l := 2) hG abs_exists_lem_148 (polynomial_rings_prop_lem_1998 (l := 1) hG la abs_exists_lem_148))
      (polynomial_rings_prop_lem_1998 (l := 5) hG (polynomial_rings_prop_lem_502 (l := 2) hG matrix_linear_eq_lem_7214 lE) h_le_hyp_1390)) (polynomial_rings_prop_lem_1998 (l := 6) hG sqrtNormIntegralDef lw)
  have h_le_hyp_10256 : d + G g + n + k + a + a' + κ + E ≤ G^[8] g :=
    polynomial_rings_prop_lem_502 hG (polynomial_rings_prop_lem_502 (l := 7) hG (polynomial_rings_prop_lem_502 (l := 6) hG (polynomial_rings_prop_lem_502 (l := 5) hG (polynomial_rings_prop_lem_502 (l := 4) hG
      (polynomial_rings_prop_lem_502 (l := 3) hG (polynomial_rings_prop_lem_502 (l := 2) hG ld h_le_hyp_2438) ln) abs_exists_lem_148) la) la') h_le_hyp_1234) lE
  have h_le_hyp_9622 : c₀ ≤ G^[9] g := h_le_hyp_8882.trans (polynomial_rings_le_lem_18 hG h_le_hyp_10256)
  have h_le_hyp_6296 : coreArithmeticDef_1432 ≤ G^[13] g := by
    rw [haN]
    exact polynomial_rings_prop_lem_502 hG (polynomial_rings_prop_lem_502 (l := 12) hG (polynomial_rings_prop_lem_502 (l := 11) hG (polynomial_rings_prop_lem_1998 (l := 10) hG h_le_hyp_9622 lt) l1)
      (polynomial_rings_prop_lem_1998 (l := 6) hG la' lw)) (polynomial_rings_prop_lem_1998 (l := 6) hG (polynomial_rings_prop_lem_1998 (l := 1) hG ld la') lw)
  have h_eq_hyp_4762 : matrix_det_ne_zero_of_lin_indep_lem_4 ≤ G^[15] g := by rw [h_ne_zero_hyp_1932]; exact polynomial_rings_prop_lem_502 hG (polynomial_rings_prop_lem_502 (l := 14) hG h_le_hyp_6296 lw) matrixLinearDef_900
  have h_sum_le_hyp_38 : ∑ j ∈ Finset.range d, Γ j ≤ G^[20] g := h_le_hyp_496.trans (polynomial_rings_prop_lem_1998 hG ld (polynomial_rings_prop_lem_912 (l := 19) hG
    (polynomial_rings_prop_lem_502 (l := 18) hG (polynomial_rings_prop_lem_1998 (l := 17) hG core_arithmetic_le_lem_4034 (polynomial_rings_prop_lem_912 (l := 16) hG h_eq_hyp_4762 core_arithmetic_le_lem_1308)) sqrtNormIntegralDef) matrix_linear_eq_lem_7214))
  have h_le_hyp_9926 : k₀ ≤ G^[22] g := by rw [hk₀]; exact polynomial_rings_le_lem_18 hG (polynomial_rings_prop_lem_502 (l := 21) hG h_le_hyp_10256 h_sum_le_hyp_38)
  have h_le_hyp_13528 : ⌈T⌉₊ ≤ G^[7] g := (Nat.ceil_le.2 h_tendsto_hyp_58).trans lt
  have h_step_hyp_19538 : card (DegStruct8 σ κ) * card (DegStruct8 σ κ) ≤ G^[3] g := polynomial_rings_prop_lem_1998 hG lm lm
  have h_mem_hyp_1262 : card (β ⊕ Bool ⊕ DegStruct8 σ κ × DegStruct8 σ κ) =
      card β + (2 + card (DegStruct8 σ κ) * card (DegStruct8 σ κ)) := by
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod]
  have h_step_hyp_28998 : card (β ⊕ Bool ⊕ DegStruct8 σ κ × DegStruct8 σ κ) ≤ G^[5] g := by
    rw [h_mem_hyp_1262]; exact polynomial_rings_prop_lem_502 hG h_eq_hyp_9620 (polynomial_rings_prop_lem_502 (l := 4) hG sqrtNormIntegralDef h_step_hyp_19538)
  have h_step_hyp_8094 : ∑ _q : β ⊕ Bool ⊕ DegStruct8 σ κ × DegStruct8 σ κ, G (g + 2) =
      card (β ⊕ Bool ⊕ DegStruct8 σ κ × DegStruct8 σ κ) * G (g + 2) := by
    simp [Finset.sum_const, Finset.card_univ]
  have h_sum_hyp_204 : ∑ _q : β ⊕ Bool ⊕ DegStruct8 σ κ × DegStruct8 σ κ, G (g + 2) ≤ G^[6] g := by
    rw [h_step_hyp_8094]; exact polynomial_rings_prop_lem_1998 hG h_step_hyp_28998 (polynomial_rings_le_lem_18 (l := 4) hG (polynomial_rings_prop_lem_502 (l := 3) hG matrixLinearDef_900 sqrtNormIntegralDef))
  have h_step_hyp_62784 : ⌈K₁⌉₊ ≤ G^[10] g := by
    refine (Nat.ceil_le.2 h_le_hyp_8390).trans ?_
    rw [hK]
    exact polynomial_rings_prop_lem_502 hG abs_exists_lem_148 (polynomial_rings_prop_lem_1998 (l := 9) hG ld (polynomial_rings_prop_lem_502 (l := 8) hG (polynomial_rings_prop_lem_502 (l := 7) hG
      (polynomial_rings_prop_lem_502 (l := 6) hG (polynomial_rings_prop_lem_1998 (l := 5) hG sqrtNormIntegralDef h_le_hyp_1390) lw) (polynomial_rings_prop_lem_1998 (l := 6) hG lm lw)) (polynomial_rings_le_lem_950 (l := 3) hG lm)))
  have h_step_hyp_27198 : k' ≤ G^[28] g := by
    rw [hk']
    exact polynomial_rings_prop_lem_502 hG (polynomial_rings_prop_lem_502 (l := 27) hG (polynomial_rings_prop_lem_502 (l := 26) hG (polynomial_rings_prop_lem_502 (l := 25) hG (polynomial_rings_prop_lem_502 (l := 24) hG
      (polynomial_rings_prop_lem_502 (l := 23) hG h_le_hyp_9926 abs_exists_lem_148) sqrtNormIntegralDef) h_le_hyp_13528) h_sum_le_hyp_38) h_sum_hyp_204) h_step_hyp_62784
  have h_le_hyp_12378 : card (MvpolyPolyAbsStruct α β (DegStruct8 σ κ)) = card α + card β +
      (4 + (card (DegStruct8 σ κ) + card (DegStruct8 σ κ) * (card (DegStruct8 σ κ) * 2))) := by
    simp only [MvpolyPolyAbsStruct, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have h_step_hyp_59296 : card (MvpolyPolyAbsStruct α β (DegStruct8 σ κ)) ≤ G^[7] g := by
    rw [h_le_hyp_12378]
    exact polynomial_rings_prop_lem_502 hG (polynomial_rings_prop_lem_502 (l := 1) hG lα h_eq_hyp_9620) (polynomial_rings_prop_lem_502 (l := 6) hG core_arithmetic_le_lem_2090 (polynomial_rings_prop_lem_502 (l := 5) hG lm
      (polynomial_rings_prop_lem_1998 (l := 4) hG lm (polynomial_rings_prop_lem_1998 (l := 3) hG lm sqrtNormIntegralDef))))
  have h_step_hyp_10168 : G (d + card (MvpolyPolyAbsStruct α β (DegStruct8 σ κ)) +
      card (β ⊕ Bool ⊕ DegStruct8 σ κ × DegStruct8 σ κ) + n + (d + 1) + k') ≤ G^[30] g :=
    polynomial_rings_le_lem_18 hG (polynomial_rings_prop_lem_502 (l := 29) hG (polynomial_rings_prop_lem_502 (l := 11) hG (polynomial_rings_prop_lem_502 (l := 10) hG (polynomial_rings_prop_lem_502 (l := 9) hG
      (polynomial_rings_prop_lem_502 (l := 8) hG ld h_step_hyp_59296) h_step_hyp_28998) ln) matrix_linear_eq_lem_7214) h_step_hyp_27198)
  have h_le_hyp_11490 : (1 : ℝ) ≤ G' g := by exact_mod_cast hg.trans (polynomial_rings_le_lem_842 matrix_eq_zero_lem_168 matrixLinearDef_900)
  have h_le_hyp_8072 : ((4 * g * (G (d + card (DegStruct8 σ κ)) + 1) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast polynomial_rings_le_lem_842 matrix_eq_zero_lem_168 (polynomial_rings_prop_lem_1998 (l := 6) hG (polynomial_rings_prop_lem_1998 (l := 5) hG core_arithmetic_le_lem_2090 matrixLinearDef_900) (polynomial_rings_prop_lem_502 (l := 5) hG h_le_hyp_10052 l1))
  have h_le_hyp_13254 : ((8 * E * d ^ 2 + 1 : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast polynomial_rings_le_lem_842 matrix_eq_zero_lem_168 (polynomial_rings_prop_lem_502 (l := 11) hG (polynomial_rings_prop_lem_1998 (l := 10) hG (polynomial_rings_prop_lem_1998 (l := 9) hG h_dvd_hyp_108 lE)
      (polynomial_rings_prop_lem_912 (l := 3) hG ld sqrtNormIntegralDef)) l1)
  have h_eq_hyp_1630 := polynomial_rings_le_lem_842 matrix_eq_zero_lem_168 (polynomial_rings_prop_lem_1998 (l := 31) hG
    (polynomial_rings_prop_lem_502 (l := 7) hG h_sum_hyp_204 l1) h_step_hyp_10168)
  have h_le_hyp_8536 : (0 : ℝ) ≤ G' g := by linarith
  have h₁ : (1 : ℝ) ≤ G' g * 1 := by linarith
  have h₂ : (1 : ℝ) ≤ G' g * (r₀ / (4 * (|C₀| + 1))) := by
    rw [h_abs_hyp_102, hr₀, div_div, mul_one_div, le_div_iff₀ (by positivity), one_mul]
    push_cast at h_le_hyp_8072
    have := mul_le_mul_of_nonneg_left h_le_hyp_12882 (by positivity : (0 : ℝ) ≤ 4 * g)
    linarith
  have h₃ : (1 : ℝ) ≤ G' g * (1 / (8 * E * d ^ 2 + 1)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast h_le_hyp_13254
  have h₄ : (1 : ℝ) ≤ G' g *
      (ρ' / (((∑ _q : β ⊕ Bool ⊕ DegStruct8 σ κ × DegStruct8 σ κ, G (g + 2) : ℕ) : ℝ) + 1)) := by
    generalize ∑ _q : β ⊕ Bool ⊕ DegStruct8 σ κ × DegStruct8 σ κ, G (g + 2) = S at h_eq_hyp_1630 ⊢
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    have h4 : ((S + 1 : ℝ)) * G (d + card (MvpolyPolyAbsStruct α β (DegStruct8 σ κ)) +
        card (β ⊕ Bool ⊕ DegStruct8 σ κ × DegStruct8 σ κ) + n + (d + 1) + k') ≤ G' g := by
      exact_mod_cast h_eq_hyp_1630
    have := mul_le_mul_of_nonneg_right h4 h_lt_hyp_1358.le
    have := mul_le_mul_of_nonneg_left h_step_hyp_42170 (by positivity : (0 : ℝ) ≤ S + 1)
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = min (min 1 (r₀ / (4 * (|C₀| + 1))))
      (min (1 / (8 * E * d ^ 2 + 1))
        (ρ' / (((∑ _q : β ⊕ Bool ⊕ DegStruct8 σ κ × DegStruct8 σ κ, G (g + 2) : ℕ) : ℝ) + 1))) := ⟨_, rfl⟩
  have h_lt_hyp_184 : 0 < ρ := by
    rw [hρ]
    refine lt_min (lt_min one_pos (div_pos h_lt_hyp_2164 (by positivity))) (lt_min (by positivity) (div_pos h_lt_hyp_1358
      (by positivity)))
  refine ⟨ρ, ?_, ?_⟩
  · rw [hρ]
    exact abs_le_lem_1320 h_le_hyp_8536 (abs_le_lem_1320 h_le_hyp_8536 h₁ h₂) (abs_le_lem_1320 h_le_hyp_8536 h₃ h₄)
  have h_eq_hyp_8450 := h_step_hyp_44602 finrank_lt_lem_84 hP γ α β σ den num e u n k d a a' κ E r₀ hn h_lt_hyp_2164 (G g) c₀ k₀ k' C₀ ρ' ρ
    (fun _ => G (g + 2)) Γ hN₀ h_dvd_hyp_224 h_step_hyp_18310 h_step_hyp_9246 (by subst h_step_hyp_49882 h_mem_hyp_3346 hT hK₁; exact ⟨hΓ, hk'.ge⟩) h_lt_hyp_1358 h_le_hyp_10960 h_lt_hyp_184
    (hρ ▸ (min_le_left _ _).trans (min_le_left _ _)) (hρ ▸ (min_le_left _ _).trans (min_le_right _ _))
    (hρ ▸ (min_le_right _ _).trans (min_le_left _ _)) (hρ ▸ (min_le_right _ _).trans (min_le_right _ _))
  intro F _ _ hd J γ' c z τ M hIP hγ' h_eq_hyp_6070 h_step_hyp_14332
  obtain ⟨H, hH, hhom, matrix_linear_eq_lem_10524, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h_eq_hyp_8450 F hd J γ' c z τ M hIP hγ' h_eq_hyp_6070 h_step_hyp_14332
  have h_lt_hyp_1466 : 0 ≤ J := by
    have h1 := hIP.discr
    have h2 := (finrank_lt_lem_84 F).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h2.trans h1)) h_lt_hyp_184.le).le
  exact ⟨H, hH, hhom, fun i => (matrix_linear_eq_lem_10524 i).trans (mul_le_mul_of_nonneg_right hr₀r h_lt_hyp_1466), matrix_linear_eq_of_mvpoly_poly_lem_12⟩

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs52
