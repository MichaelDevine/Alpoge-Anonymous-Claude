import Proofs.SchemesCurves.CoreArithmeticNs1558ArtinGalois40
import Proofs.CoreArithmetic.CoreArithmeticNs288LogAbsLe

noncomputable section
namespace Arithmetic2.CoreArithmeticNs1558
open AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm Arithmetic2.PolynomialRingsNs1842.CoreArithmeticNs288

namespace CoreArithmeticNs2816

variable {P a b u v k g x : ℕ}

theorem core_arithmetic_le_lem_2658 (hP : 2 ≤ P) (ha : a ≤ P ^ u) (hb : b ≤ P ^ v) (hu : 1 ≤ u) (core_arithmetic_eq_lem_15176 : 1 ≤ v) :
    a + b ≤ P ^ (u + v) := by
  have h1 : 2 ≤ P ^ u := hP.trans (Nat.le_self_pow (by omega) P)
  have h2 : 2 ≤ P ^ v := hP.trans (Nat.le_self_pow (by omega) P)
  rw [pow_add]
  nlinarith

theorem core_arithmetic_le_lem_5840 (ha : a ≤ P ^ u) (hb : b ≤ P ^ v) : a * b ≤ P ^ (u + v) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem core_arithmetic_le_lem_158 (ha : a ≤ P ^ u) (k : ℕ) : a ^ k ≤ P ^ (u * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left ha k

theorem core_arithmetic_le_lem_5222 (hP : 2 ≤ P) {h y : ℕ} (ha : a ≤ tower h y) : a ≤ P ^ tower h y :=
  ha.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hP _))

theorem core_arithmetic_le_lem_278 (hP : 2 ≤ P) {h y : ℕ} (ha : a ≤ tower h y) : 2 ^ a ≤ P ^ tower h y :=
  (Nat.pow_le_pow_right (by norm_num) ha).trans (Nat.pow_le_pow_left hP _)

theorem core_arithmetic_le_lem_3732 (h y : ℕ) : 1 ≤ tower (h + 1) y := by
  change 1 ≤ 2 ^ tower h y
  exact Nat.one_le_two_pow

theorem core_arithmetic_le_lem_4270 (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ tower (h + 1) y)
    (hb : b ≤ P ^ tower (h + 1) y') (hyz : y + 1 ≤ z) (h_ne_hyp_168 : y' + 1 ≤ z) : a + b ≤ P ^ tower (h + 1) z :=
  (core_arithmetic_le_lem_2658 hP ha hb (core_arithmetic_le_lem_3732 h y) (core_arithmetic_le_lem_3732 h y')).trans
    (Nat.pow_le_pow_right (by omega) (core_arithmetic_le_lem_3702 le_rfl le_rfl hyz h_ne_hyp_168))

theorem core_arithmetic_le_lem_4374 (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ tower (h + 1) y)
    (hb : b ≤ P ^ tower (h + 1) y') (hyz : y + 1 ≤ z) (h_ne_hyp_168 : y' + 1 ≤ z) : a * b ≤ P ^ tower (h + 1) z :=
  (core_arithmetic_le_lem_5840 ha hb).trans (Nat.pow_le_pow_right (by omega) (core_arithmetic_le_lem_3702 le_rfl le_rfl hyz h_ne_hyp_168))

theorem core_arithmetic_le_lem_4578 (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ tower (h + 2) y) (hk : k ≤ tower (h + 2) y')
    (hyz : y + 1 ≤ z) (h_ne_hyp_168 : y' + 1 ≤ z) : a ^ k ≤ P ^ tower (h + 2) z :=
  (core_arithmetic_le_lem_158 ha k).trans (Nat.pow_le_pow_right (by omega)
    ((Nat.mul_le_mul_left _ hk).trans (core_arithmetic_le_lem_2742 le_rfl le_rfl hyz h_ne_hyp_168)))

theorem core_arithmetic_le_lem_598 (h a b : ℕ) : tower (h + 1) a + tower (h + 1) b ≤ tower (h + 1) (a + b + 1) :=
  core_arithmetic_le_lem_3702 le_rfl le_rfl (by omega) (by omega)

theorem core_arithmetic_le_lem_6060 {p e : ℕ} (h : p ≤ 2 ^ e) : Nat.log 2 p ≤ e :=
  (Nat.log_mono_right h).trans_eq (Nat.log_pow (by norm_num) e)

theorem core_arithmetic_le_lem_3272 (N : ℕ+) (S : ℕ) : ((IsLogPrimeEqPred N S : ℕ+) : ℕ) = ((N : ℕ) * (2 ^ S).factorial) ^ S := by
  simp only [IsLogPrimeEqPred, PNat.pow_coe, PNat.mul_coe]
  try rfl

theorem matrix_linear_le_lem_1738 {N : ℕ+} {e : ℕ} (hN : (N : ℕ) ≤ 2 ^ e) (S : ℕ) :
    ((IsLogPrimeEqPred N S : ℕ+) : ℕ) ≤ 2 ^ ((e + S * 2 ^ S) * S) := by
  rw [core_arithmetic_le_lem_3272, pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul hN (Nat.factorial_le_pow _)) S

theorem core_arithmetic_le_lem_4490 {A B C D : ℕ+} {a b c d : ℕ} (n : ℕ) (hA : (A : ℕ) ≤ 2 ^ a) (hB : (B : ℕ) ≤ 2 ^ b)
    (hC : (C : ℕ) ≤ 2 ^ c) (hD : (D : ℕ) ≤ 2 ^ d) : ((A * (B ^ n * C) * D : ℕ+) : ℕ) ≤ 2 ^ (a + (b * n + c) + d) := by
  simp only [PNat.mul_coe, PNat.pow_coe]
  rw [pow_add, pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.mul_le_mul (Nat.pow_le_pow_left hB n) hC)) hD

theorem core_arithmetic_le_lem_1190 (hX : artinGaloisDef_40 g + sumDef_256 (g + 1) 2 = x) : x = (10 ^ 10 + 10 ^ 6) * (g + 2) ^ 2 := by
  rw [← hX, artinGaloisDef_40, sumDef_256]
  ring

theorem tensor_liouville_le_lem_172 (hX : artinGaloisDef_40 g + sumDef_256 (g + 1) 2 = x) :
    10 ^ 6 ≤ x ∧ g + 1 ≤ x ∧ ∀ a, g ≤ a → x + 3 * a + 100 ≤ 10 ^ 11 * (a + 1) ^ 2 := by
  have e := core_arithmetic_le_lem_1190 hX
  have hp : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  refine ⟨by rw [e]; nlinarith, by rw [e]; nlinarith, fun a ha => ?_⟩
  have h1 : (g + 2) ^ 2 ≤ 4 * (a + 1) ^ 2 := by nlinarith
  have h2 : 3 * a + 100 ≤ 100 * (a + 1) ^ 2 := by nlinarith
  rw [e]
  generalize (g + 2) ^ 2 = p at h1 ⊢
  generalize (a + 1) ^ 2 = s at h1 h2 ⊢
  linarith

theorem core_arithmetic_le_lem_1114 (hX : artinGaloisDef_40 g + sumDef_256 (g + 1) 2 = x) :
    10 ^ 15 ≤ tower 2 x ∧ (0 + 11) ^ (2 * 9) ≤ tower 2 x := by
  have h := (tensor_liouville_le_lem_172 hX).1
  have h_le_hyp_118 : 2 ^ 64 ≤ tower 1 x := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 64 ≤ x by omega)
  exact ⟨core_arithmetic_le_lem_4664 (h := 1) ((by norm_num : 10 ^ 15 ≤ 2 ^ 64).trans h_le_hyp_118) (by norm_num) le_rfl,
    core_arithmetic_le_lem_4664 (h := 1) ((by norm_num : (0 + 11) ^ (2 * 9) ≤ 2 ^ 64).trans h_le_hyp_118) (by norm_num) le_rfl⟩

theorem core_arithmetic_le_lem_708 (hX : artinGaloisDef_40 g + sumDef_256 (g + 1) 2 = x) : g + 1 + sumDef_256 (g + 1) 5 ≤ tower 1 x := by
  have e := core_arithmetic_le_lem_1190 hX
  have hm : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h1 : 1000 * (g + 2) ≤ 2 ^ (10 + (g + 2)) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by norm_num) hm.le
  have h5 : (1000 * (g + 2)) ^ 5 ≤ 2 ^ ((10 + (g + 2)) * 5) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1 5
  have hg : g + 1 ≤ (1000 * (g + 2)) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have hsum : g + 1 + (1000 * (g + 2)) ^ 5 ≤ 2 ^ ((10 + (g + 2)) * 5 + 1) := by
    have e2 : 2 ^ ((10 + (g + 2)) * 5 + 1) = 2 ^ ((10 + (g + 2)) * 5) * 2 := pow_succ _ _
    omega
  have hx : (10 + (g + 2)) * 5 + 1 ≤ x := by rw [e]; nlinarith
  change g + 1 + (1000 * (g + 1 + 1)) ^ 5 ≤ 2 ^ x
  exact hsum.trans (Nat.pow_le_pow_right (by norm_num) hx)

theorem core_arithmetic_le_lem_3176 (hX : artinGaloisDef_40 g + sumDef_256 (g + 1) 2 = x) : size (g + 1 + sumDef_256 (g + 1) 5) ≤ tower 3 x :=
  (abs_eq_lem_236 2 (core_arithmetic_le_lem_708 hX)).trans_eq (core_arithmetic_le_of_abs_lem_36 1 x 2)

theorem core_arithmetic_le_lem_1590 (hX : artinGaloisDef_40 g + sumDef_256 (g + 1) 2 = x) : schemesCurvesDef_834 g = tower 2 x := by
  rw [schemesCurvesDef_834, hX]
  rfl

theorem mvpoly_poly_finrank_exists_lem (hX : artinGaloisDef_40 g + sumDef_256 (g + 1) 2 = x) : inj_exists_of_matrix_lem g ≤ tower 3 (x + 1) := by
  rw [inj_exists_of_matrix_lem, core_arithmetic_le_lem_1590 hX]
  exact core_arithmetic_le_lem_5130 (core_arithmetic_le_lem_4742 le_rfl le_rfl)

theorem core_arithmetic_le_lem_3874 (hX : artinGaloisDef_40 g + sumDef_256 (g + 1) 2 = x) (hk : k ≤ 5) :
    size (inj_exists_of_matrix_lem g + sumDef_256 (inj_exists_of_matrix_lem g) k) ≤ tower 5 (x + 7) := by
  have hR := mvpoly_poly_finrank_exists_lem hX
  have core_arithmetic_eq_lem_23628 := (tensor_liouville_le_lem_172 hX).1
  generalize inj_exists_of_matrix_lem g = R at hR ⊢
  rw [sumDef_256]
  have hR1 : R + 1 ≤ tower 3 (x + 2) := core_arithmetic_le_lem_4742 hR le_rfl
  have h_step_hyp_54196 : 1000 ≤ tower 3 x := core_arithmetic_le_lem_5356 (by omega)
  have hm : 1000 * (R + 1) ≤ tower 3 (x + 3) := core_arithmetic_le_lem_2742 h_step_hyp_54196 hR1 (by omega) (by omega)
  have matrix_linear_eq_zero_lem_508 := core_arithmetic_le_lem_2742 hm hm (by omega : x + 3 + 1 ≤ x + 4) (by omega)
  have h_le_hyp_3382 := core_arithmetic_le_lem_2742 matrix_linear_eq_zero_lem_508 matrix_linear_eq_zero_lem_508 (by omega : x + 4 + 1 ≤ x + 5) (by omega)
  have h_dvd_hyp_100 : (1000 * (R + 1)) ^ 5 ≤ tower 3 (x + 6) := by
    calc (1000 * (R + 1)) ^ 5 = 1000 * (R + 1) * (1000 * (R + 1)) * (1000 * (R + 1) * (1000 * (R + 1))) *
          (1000 * (R + 1)) := by ring
      _ ≤ tower 3 (x + 6) := core_arithmetic_le_lem_2742 h_le_hyp_3382 hm (by omega) (by omega)
  have artin_galois_eq_lem_782 : (1000 * (R + 1)) ^ k ≤ tower 3 (x + 6) := (Nat.pow_le_pow_right (by omega) hk).trans h_dvd_hyp_100
  have hs : R + (1000 * (R + 1)) ^ k ≤ tower 3 (x + 7) := core_arithmetic_le_lem_3702 hR artin_galois_eq_lem_782 (by omega) (by omega)
  exact (abs_eq_lem_236 2 hs).trans_eq (core_arithmetic_le_of_abs_lem_36 3 (x + 7) 2)

theorem core_arithmetic_le_lem_4310 (hX : artinGaloisDef_40 g + sumDef_256 (g + 1) 2 = x) : ((schemesCurvesDef_864 g : ℕ+) : ℕ) ≤ 2 ^ tower 4 (x + 2) := by
  rw [schemesCurvesDef_864]
  refine (matrix_linear_le_lem_1738 (e := 0) (by simp) _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have hS := core_arithmetic_le_lem_3176 hX
  generalize size (g + 1 + sumDef_256 (g + 1) 5) = S at hS ⊢
  have val_fld_1558 : S ≤ tower 4 x := core_arithmetic_le_lem_4664 hS (by norm_num) le_rfl
  have h2 : 2 ^ S ≤ tower 4 x := core_arithmetic_le_lem_5130 hS
  rw [Nat.zero_add]
  exact core_arithmetic_le_lem_2742 (core_arithmetic_le_lem_2742 (z := x + 1) val_fld_1558 h2 (by omega) (by omega)) val_fld_1558 (by omega) (by omega)

theorem core_arithmetic_le_lem_4652 {e S y : ℕ} (he : e ≤ tower 6 y) (hS : S ≤ tower 5 y) : (e + S * 2 ^ S) * S ≤ tower 6 (y + 3) := by
  have h_norm_le_hyp_38 : S ≤ tower 6 y := core_arithmetic_le_lem_4664 hS (by norm_num) le_rfl
  have h2 : 2 ^ S ≤ tower 6 y := core_arithmetic_le_lem_5130 hS
  have h3 : S * 2 ^ S ≤ tower 6 (y + 1) := core_arithmetic_le_lem_2742 h_norm_le_hyp_38 h2 (by omega) (by omega)
  have h4 : e + S * 2 ^ S ≤ tower 6 (y + 2) := core_arithmetic_le_lem_3702 he h3 (by omega) (by omega)
  exact core_arithmetic_le_lem_2742 h4 h_norm_le_hyp_38 (by omega) (by omega)

theorem core_arithmetic_le_lem_4390 (hX : artinGaloisDef_40 g + sumDef_256 (g + 1) 2 = x) : Nat.log 2 (schemesCurvesDef_738 g : ℕ) ≤ tower 6 (x + 13) := by
  have hC := core_arithmetic_le_lem_4310 hX
  have hg := (tensor_liouville_le_lem_172 hX).2.1
  have val_fld_1558 := core_arithmetic_le_lem_3874 hX (k := 4) (by norm_num)
  have val_fld_2704 := core_arithmetic_le_lem_3874 hX (k := 5) (by norm_num)
  have hS0 : size (g + 1 + sumDef_256 (g + 1) 5) ≤ tower 5 (x + 7) :=
    core_arithmetic_le_lem_4664 (core_arithmetic_le_lem_3176 hX) (by norm_num) (by omega)
  have h_le_hyp_4848 : tower 4 (x + 2) ≤ tower 6 (x + 7) := core_arithmetic_le_lem_4664 le_rfl (by norm_num) (by omega)
  apply core_arithmetic_le_lem_6060
  rw [schemesCurvesDef_738]
  refine (core_arithmetic_le_lem_4490 (g + 1) (matrix_linear_le_lem_1738 hC _) hC (matrix_linear_le_lem_1738 hC _) (matrix_linear_le_lem_1738 hC _)).trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  have matrix_linear_eq_lem_662 := core_arithmetic_le_lem_4652 h_le_hyp_4848 val_fld_1558
  have matrix_linear_eq_lem_8308 := core_arithmetic_le_lem_4652 h_le_hyp_4848 val_fld_2704
  have e0 := core_arithmetic_le_lem_4652 h_le_hyp_4848 hS0
  have h_mem_hyp_1704 : tower 4 (x + 2) * (g + 1) ≤ tower 6 (x + 8) :=
    core_arithmetic_le_lem_2742 h_le_hyp_4848 (core_arithmetic_le_lem_5356 (y := x) (by omega)) (by omega) (by omega)
  exact core_arithmetic_le_lem_3702 (core_arithmetic_le_lem_3702 (z := x + 12) matrix_linear_eq_lem_662 (core_arithmetic_le_lem_3702 (z := x + 11) h_mem_hyp_1704 matrix_linear_eq_lem_8308 (by omega) (by omega))
    (by omega) (by omega)) e0 (by omega) (by omega)

theorem abelian_heights_le_lem_6 (hX : artinGaloisDef_40 g + sumDef_256 (g + 1) 2 = x) :
    size (inj_exists_of_matrix_lem g + sumDef_256 (inj_exists_of_matrix_lem g) 3) + 2 * Nat.log 2 (schemesCurvesDef_738 g : ℕ) + 4 ≤ tower 6 (x + 16) := by
  have core_arithmetic_eq_lem_23628 := (tensor_liouville_le_lem_172 hX).1
  have h1 : size (inj_exists_of_matrix_lem g + sumDef_256 (inj_exists_of_matrix_lem g) 3) ≤ tower 6 (x + 7) :=
    core_arithmetic_le_lem_4664 (core_arithmetic_le_lem_3874 hX (k := 3) (by norm_num)) (by norm_num) le_rfl
  have h2 : 2 * Nat.log 2 (schemesCurvesDef_738 g : ℕ) ≤ tower 6 (x + 14) :=
    core_arithmetic_le_lem_2742 (core_arithmetic_le_lem_5356 (y := x) (by omega)) (core_arithmetic_le_lem_4390 hX) (by omega) (by omega)
  have h3 := core_arithmetic_le_lem_3702 h1 h2 (by omega : x + 7 + 1 ≤ x + 15) (by omega)
  exact core_arithmetic_le_lem_3702 h3 (core_arithmetic_le_lem_5356 (by omega) : 4 ≤ tower 6 x) (by omega) (by omega)

theorem core_arithmetic_le_lem_5892 (hX : artinGaloisDef_40 g + sumDef_256 (g + 1) 2 = x) (n : ℕ) :
    2 ^ (schemesCurvesDef_362 g n + 1) ≤ (n + 2) ^ tower 2 (x + 1) := by
  have h2 : 2 ≤ n + 2 := by omega
  have hl : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 2 ^ (Nat.log 2 (n + 1) + 1 + 1) ≤ (n + 2) ^ 2 := by
    rw [pow_succ, pow_succ]
    nlinarith
  have hx : 2 ≤ x := by have := (tensor_liouville_le_lem_172 hX).1; omega
  rw [schemesCurvesDef_362, core_arithmetic_le_lem_1590 hX, Nat.add_assoc, pow_add]
  refine (Nat.mul_le_mul (core_arithmetic_le_lem_278 h2 le_rfl) polynomial_rings_mem_of_mvpoly_poly_lem_170).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (core_arithmetic_le_lem_3702 (h := 1) le_rfl (core_arithmetic_le_lem_5356 hx) le_rfl le_rfl)

theorem core_arithmetic_le_lem_2762 (hF : WittSubspaceNs66.IsCoreArithmeticLePred296) (hX : artinGaloisDef_40 g + sumDef_256 (g + 1) 2 = x) (n : ℕ) :
    10 ^ 15 * (coreArithmeticDef_1056 (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] g (schemesCurvesDef_362 g n) + 1) ^ 5 ≤ (n + 2) ^ tower 2 (x + 10) := by
  obtain ⟨core_arithmetic_eq_lem_23628, hg, -⟩ := tensor_liouville_le_lem_172 hX
  obtain ⟨h_norm_lt_hyp_10, hE⟩ := core_arithmetic_le_lem_1114 hX
  have hP : 2 ≤ n + 2 := by omega
  have hβ : 2 ^ schemesCurvesDef_362 g n ≤ (n + 2) ^ tower 2 (x + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)).trans (core_arithmetic_le_lem_5892 hX n)
  have hG := (hF 0).2.1 9 (2 ^ schemesCurvesDef_362 g n)
  rw [coreArithmeticDef_1056]
  generalize 2 ^ schemesCurvesDef_362 g n = B at hβ hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  generalize (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] B = F at hG ⊢
  have hT : ∀ {c : ℕ}, c ≤ x → c ≤ (n + 2) ^ tower 2 x := fun h => core_arithmetic_le_lem_5222 hP (core_arithmetic_le_lem_5356 h)
  have h1 : 0 + B + 2 ≤ (n + 2) ^ tower 2 (x + 2) := by
    rw [Nat.zero_add]
    exact core_arithmetic_le_lem_4270 (h := 1) hP hβ (hT (by omega)) (by omega) (by omega)
  have h2 : F ≤ (n + 2) ^ tower 2 (x + 3) := hG.trans (core_arithmetic_le_lem_4578 (h := 0) hP h1 hE (by omega) (by omega))
  have h3 : B * F ≤ (n + 2) ^ tower 2 (x + 4) := core_arithmetic_le_lem_4374 (h := 1) hP hβ h2 (by omega) (by omega)
  have h4 : 1 + B * F ≤ (n + 2) ^ tower 2 (x + 5) :=
    core_arithmetic_le_lem_4270 (h := 1) hP (hT (by omega)) h3 (by omega) (by omega)
  have h5 : B * (1 + B * F) ≤ (n + 2) ^ tower 2 (x + 6) := core_arithmetic_le_lem_4374 (h := 1) hP hβ h4 (by omega) (by omega)
  have h_ne_zero_hyp_922 : g + B * (1 + B * F) ≤ (n + 2) ^ tower 2 (x + 7) :=
    core_arithmetic_le_lem_4270 (h := 1) hP (hT (by omega)) h5 (by omega) (by omega)
  have h7 : g + B * (1 + B * F) + 1 ≤ (n + 2) ^ tower 2 (x + 8) :=
    core_arithmetic_le_lem_4270 (h := 1) hP h_ne_zero_hyp_922 (hT (by omega)) (by omega) (by omega)
  have h_dvd_hyp_98 : (g + B * (1 + B * F) + 1) ^ 5 ≤ (n + 2) ^ tower 2 (x + 9) :=
    core_arithmetic_le_lem_4578 (h := 0) hP h7 (core_arithmetic_le_lem_5356 (by omega) : 5 ≤ tower 2 x) (by omega) (by omega)
  exact core_arithmetic_le_lem_4374 (h := 1) hP (core_arithmetic_le_lem_5222 hP h_norm_lt_hyp_10) h_dvd_hyp_98 (by omega) (by omega)

theorem polynomial_rings_le_lem_1534 {a y : ℕ} (h : 3 * a + 20 ≤ y) : 10 ^ 4 * (a + 1) ^ 3 ≤ tower 1 y := by
  have h1 : a + 1 ≤ 2 ^ (a + 1) := Nat.lt_two_pow_self.le
  change 10 ^ 4 * (a + 1) ^ 3 ≤ 2 ^ y
  calc 10 ^ 4 * (a + 1) ^ 3 ≤ 2 ^ 14 * (2 ^ (a + 1)) ^ 3 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1 3)
    _ = 2 ^ (14 + (a + 1) * 3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)

end CoreArithmeticNs2816

open CoreArithmeticNs2816 in
theorem core_arithmetic_exists_lem_694 : CoreArithmeticNs1558.CoreArithmeticNs2816 := by
  intro hF g n d c
  obtain ⟨x, hX⟩ : ∃ x, artinGaloisDef_40 g + sumDef_256 (g + 1) 2 = x := ⟨_, rfl⟩
  have hc : c ≤ tower 6 (x + 16) := abelian_heights_le_lem_6 hX
  have hP : 2 ≤ n + 2 := by omega
  obtain ⟨core_arithmetic_eq_lem_23628, -, h_card_lt_hyp⟩ := tensor_liouville_le_lem_172 hX
  have matrix_linear_le_lem_796 : 1 ≤ (n + 2) ^ tower 2 x := core_arithmetic_le_lem_5222 hP (core_arithmetic_le_lem_3732 1 x)
  refine ⟨?_, ?_, ?_⟩
  · have hA := core_arithmetic_le_lem_2762 hF hX n
    have hr := h_card_lt_hyp g le_rfl
    rw [schemesCurvesDef_520, schemesCurvesDef_308]
    generalize 10 ^ 15 * (coreArithmeticDef_1056 (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] g (schemesCurvesDef_362 g n) + 1) ^ 5 = A at hA ⊢
    have hB : tower 3 (x + 16) ≤ (n + 2) ^ tower 2 (x + 16) := core_arithmetic_le_lem_278 hP le_rfl
    have hc3 : c ≤ tower 3 (tower 3 (x + 16)) := hc.trans_eq (core_arithmetic_le_of_abs_lem_36 3 (x + 16) 3).symm
    have hs : A + tower 3 (x + 16) + 1 ≤ (n + 2) ^ tower 2 (x + 18) :=
      core_arithmetic_le_lem_4270 (h := 1) hP (core_arithmetic_le_lem_4270 (h := 1) (z := x + 17) hP hA hB (by omega) (by omega)) matrix_linear_le_lem_796
        (by omega) (by omega)
    have hx : x + 18 ≤ 10 ^ 11 * (g + 1) ^ 2 := by linarith
    calc tower 3 A + c ≤ tower 3 A + tower 3 (tower 3 (x + 16)) := Nat.add_le_add_left hc3 _
      _ ≤ tower 3 (A + tower 3 (x + 16) + 1) := core_arithmetic_le_lem_598 2 _ _
      _ ≤ _ := abs_eq_lem_236 3 (hs.trans (Nat.pow_le_pow_right (by omega) (abs_eq_lem_236 2 hx)))
  · have hr := h_card_lt_hyp (g + d) (by omega)
    obtain ⟨y, hY⟩ : ∃ y, x + 3 * (g + d) + 20 = y := ⟨_, rfl⟩
    have hu : 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) ≤ tower 2 y := core_arithmetic_le_lem_5130 (polynomial_rings_le_lem_1534 (by omega))
    have hβ : 2 ^ (schemesCurvesDef_362 g n + 1) ≤ (n + 2) ^ tower 2 (y + 1) :=
      (core_arithmetic_le_lem_5892 hX n).trans (Nat.pow_le_pow_right (by omega) (abs_eq_lem_236 2 (by omega)))
    have hdc : (d + 1) * c ≤ tower 6 (y + 17) :=
      core_arithmetic_le_lem_2742 (core_arithmetic_le_lem_5356 (y := y) (by omega)) (hc.trans (abs_eq_lem_236 6 (show x + 16 ≤ y + 16 by omega)))
        (by omega) (by omega)
    have hB : tower 3 (y + 17) ≤ (n + 2) ^ tower 2 (y + 17) := core_arithmetic_le_lem_278 hP le_rfl
    have h_submodule_mem_hyp_18 : 1 ≤ (n + 2) ^ tower 2 y := core_arithmetic_le_lem_5222 hP (core_arithmetic_le_lem_3732 1 y)
    have hy : y + 19 ≤ 10 ^ 11 * (g + d + 1) ^ 2 := by linarith
    rw [wittSubspaceDef_220, schemesCurvesDef_308]
    generalize 10 ^ 4 * (g + d + 1) ^ 3 = u at hu ⊢
    generalize schemesCurvesDef_362 g n = β at hβ ⊢
    have hq : 2 ^ (2 ^ u * (β + 1)) ≤ (n + 2) ^ tower 2 (y + 2) := by
      rw [Nat.mul_comm (2 ^ u), pow_mul]
      exact core_arithmetic_le_lem_4578 (h := 0) hP hβ hu (by omega) (by omega)
    have hs : 2 ^ (2 ^ u * (β + 1)) + tower 3 (y + 17) + 1 ≤ (n + 2) ^ tower 2 (y + 19) :=
      core_arithmetic_le_lem_4270 (h := 1) hP (core_arithmetic_le_lem_4270 (h := 1) (z := y + 18) hP hq hB (by omega) (by omega)) h_submodule_mem_hyp_18
        (by omega) (by omega)
    have e : tower 4 (2 ^ u * (β + 1)) = tower 3 (2 ^ (2 ^ u * (β + 1))) := (core_arithmetic_le_of_abs_lem_36 1 _ 3).symm
    calc tower 4 (2 ^ u * (β + 1)) + (d + 1) * c
        ≤ tower 3 (2 ^ (2 ^ u * (β + 1))) + tower 3 (tower 3 (y + 17)) :=
          Nat.add_le_add e.le (hdc.trans_eq (core_arithmetic_le_of_abs_lem_36 3 (y + 17) 3).symm)
      _ ≤ tower 3 (2 ^ (2 ^ u * (β + 1)) + tower 3 (y + 17) + 1) := core_arithmetic_le_lem_598 2 _ _
      _ ≤ _ := abs_eq_lem_236 3 (hs.trans (Nat.pow_le_pow_right (by omega) (abs_eq_lem_236 2 hy)))
  · rw [schemesCurvesDef_308, schemesCurvesDef_872]
    obtain ⟨s, hs⟩ : ∃ s, (g + d + 1) ^ 2 = s := ⟨_, rfl⟩
    have hs1 : g + 1 ≤ s := by
      rw [← hs]
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    rw [hs]
    have hY : g + 1 ≤ tower 2 (10 ^ 11 * s) := core_arithmetic_le_lem_5356 (by linarith)
    have hm : (g + 1) * tower 2 (10 ^ 11 * s) ≤ tower 2 (10 ^ 11 * s + 1) :=
      core_arithmetic_le_lem_2742 (h := 0) hY le_rfl le_rfl le_rfl
    have IsConvexMeasureExistsPred82 : 10 ^ 11 * s + 1 ≤ 10 ^ 12 * s := by linarith
    have hg2 : g + 2 ≤ 2 ^ (g + 1) := Nat.lt_two_pow_self
    have h3 : (g + 2) ^ tower 2 (10 ^ 11 * s) ≤ tower 3 (10 ^ 12 * s) := by
      change _ ≤ 2 ^ tower 2 (10 ^ 12 * s)
      calc (g + 2) ^ tower 2 (10 ^ 11 * s) ≤ (2 ^ (g + 1)) ^ tower 2 (10 ^ 11 * s) := Nat.pow_le_pow_left hg2 _
        _ = 2 ^ ((g + 1) * tower 2 (10 ^ 11 * s)) := (pow_mul 2 (g + 1) _).symm
        _ ≤ 2 ^ tower 2 (10 ^ 12 * s) := Nat.pow_le_pow_right (by norm_num) (hm.trans (abs_eq_lem_236 2 IsConvexMeasureExistsPred82))
    exact (abs_eq_lem_236 3 h3).trans_eq (core_arithmetic_le_of_abs_lem_36 3 _ 3)

end Arithmetic2.CoreArithmeticNs1558
