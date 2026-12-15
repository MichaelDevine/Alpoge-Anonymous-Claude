module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNe
public import Proofs.ArtinGalois.ArtinGaloisNs176ArtinGaloisEq
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart3
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLt
public import Proofs.ArtinGalois.ArtinGaloisNs2898ArtinGaloisLe
public import Proofs.ArtinGalois.ConvexMeasureNs1894SumLt90
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def ArtinGaloisNs3050.coreArithmeticDef_1216 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) (u : ℝ≥0) : ConvexMeasureNs884 L := (1 - u) • F.y + u • F.s

namespace ArtinGaloisNs1312

theorem artin_galois_eq_lem_7180 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) (u : ℝ≥0) :
    F.coreArithmeticDef_1216 u = E.convex_measure_ne_zero_lem_166 fun τ j k => (1 - u) * (if k < artinGaloisDef_1080 F.τ F.i F.f τ j then 1 else 0) +
      u * (if k < F.artinGaloisDef_1350 τ j then 1 else 0) := by
  funext τ k μ
  simp only [ArtinGaloisNs3050.coreArithmeticDef_1216, ArtinGaloisNs3050.y, ArtinGaloisNs3050.core_arithmetic_dvd_lem_176, SchemesCurvesNs564.IsSubmoduleIffPred, SchemesCurvesNs564.convex_measure_ne_zero_lem_166, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem artin_galois_le_lem_1972 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) {u : ℝ≥0} (hu : u ≤ 1) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m (F.coreArithmeticDef_1216 u) := by
  have hy : ∀ τ j, artinGaloisDef_1080 F.τ F.i F.f τ j ≤ F.m := fun τ j => by
    unfold artinGaloisDef_1080; split_ifs <;> [exact F.val_le_lem_24.trans F.r_le; exact Nat.zero_le _]
  have hs : ∀ τ j, F.artinGaloisDef_1350 τ j ≤ F.m := fun τ j => by
    have h := F.artin_galois_lt_lem_834
    simp only [ArtinGaloisNs3050.artinGaloisDef_1350, artinGaloisDef_1080, Pi.add_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.2.symm.trans h2.2) (by omega)
    · simpa using F.val_le_lem_24.trans F.r_le
    · simpa using F.r_le
    · simp
  have hle : ∀ k a : ℕ, (if k < a then (1 : ℝ≥0) else 0) ≤ 1 := fun k a => by split_ifs <;> simp
  have hmono : ∀ k a : ℕ, (if k + 1 < a then (1 : ℝ≥0) else 0) ≤ if k < a then 1 else 0 := fun k a => by
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  rw [artin_galois_eq_lem_7180]
  refine ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_prop_lem_1750 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · calc (1 - u) * (if k < artinGaloisDef_1080 F.τ F.i F.f τ j then 1 else 0) + u * (if k < F.artinGaloisDef_1350 τ j then 1 else 0)
        ≤ (1 - u) * 1 + u * 1 := add_le_add (mul_le_mul_of_nonneg_left (hle _ _) (by positivity)) (mul_le_mul_of_nonneg_left (hle _ _) (by positivity))
      _ = 1 := by rw [mul_one, mul_one, tsub_add_cancel_of_le hu]
  · exact add_le_add (mul_le_mul_of_nonneg_left (hmono _ _) (by positivity)) (mul_le_mul_of_nonneg_left (hmono _ _) (by positivity))
  · have h1 := hy τ j
    have h2 := hs τ j
    rw [if_neg (by omega), if_neg (by omega)]
    simp

theorem zmod_eq_lem_122 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) {u : ℝ≥0} (hu : u ≤ 1) :
    ∀ τ j μ, F.coreArithmeticDef_1216 u τ j μ ≤ F.s τ j μ := by
  intro τ j μ
  have h := (artin_galois_le_lem_1318 F).1 τ j μ
  simp only [ArtinGaloisNs3050.coreArithmeticDef_1216, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc (1 - u) * F.y τ j μ + u * F.s τ j μ ≤ (1 - u) * F.s τ j μ + u * F.s τ j μ := by gcongr
    _ = F.s τ j μ := by rw [← add_mul, tsub_add_cancel_of_le hu, one_mul]

variable {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050)

def AlgClosureLoc2 (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => 0
  | some k => (1 - u) • E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 k)

def IsAbsAbsLePred (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => u • E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X
  | some k => u • E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 k)

def matrixDef_390 (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => E.ℛ.matrix_linear_exists_lem_470 (u • F.mvpolyPolyDef_720) F.q F.X
  | some k => E.ℛ.matrix_linear_exists_lem_470 (F.coreArithmeticDef_1216 u) F.q₁ (F.CombinatoricsGraphNs270 k)

theorem abelian_heights_le_of_abs_lem {z t M e D₁ D₂ : ℝ} {κ k : ℕ} (hz : 100 ≤ z) (matrix_linear_exists_lem_1318 : 0 ≤ t) (ht : t ≤ z ^ κ) (prop_fld_1538 : 0 ≤ M)
    (hM : M ≤ z ^ κ) (he0 : 0 ≤ e) (he : e ≤ (z ^ (3 * κ + 2 * k + 6))⁻¹) (h_le_hyp_11480 : 0 ≤ D₁) (h_le_hyp_440 : 0 ≤ D₂)
    (h₁ : D₁ ^ 2 ≤ 4 * t * (z ^ (κ + 2 * k + 4))⁻¹) (h₂ : D₂ ^ 2 ≤ 8 * (M + 1) * z ^ 2 * (3 * e)) :
    D₁ + (1 + t) * D₂ ≤ (z ^ k)⁻¹ := by
  have h_step_hyp_21172 : 0 < z := by linarith
  simp only [← inv_pow] at h₁ he ⊢
  set y := z⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 h_step_hyp_21172
  have hzy : z * y = 1 := mul_inv_cancel₀ h_step_hyp_21172.ne'
  have hy1 : y ≤ 1 / 100 := by
    rw [hy, one_div]; exact inv_anti₀ (by norm_num) hz
  have matrix_linear_eq_lem_8390 : 1 ≤ z ^ κ := one_le_pow₀ (by linarith)
  have h_step_hyp_46168 : t * y ^ κ ≤ 1 := by
    calc t * y ^ κ ≤ z ^ κ * y ^ κ := by gcongr
      _ = 1 := by rw [← mul_pow, hzy, one_pow]
  have h_norm_le_hyp_32 : y ^ 4 ≤ 1 / 10 ^ 8 := by
    calc y ^ 4 ≤ (1 / 100) ^ 4 := by gcongr
      _ = 1 / 10 ^ 8 := by norm_num
  have hyk : 0 ≤ (y ^ k) ^ 2 := sq_nonneg _
  have hB₁ : D₁ ≤ y ^ k / 2 := by
    have h : D₁ ^ 2 ≤ (y ^ k / 2) ^ 2 := by
      calc D₁ ^ 2 ≤ 4 * t * y ^ (κ + 2 * k + 4) := h₁
        _ = 4 * (t * y ^ κ) * (y ^ k) ^ 2 * y ^ 4 := by ring
        _ ≤ 4 * 1 * (y ^ k) ^ 2 * (1 / 10 ^ 8) := by gcongr
        _ ≤ (y ^ k / 2) ^ 2 := by nlinarith
    exact (sq_le_sq₀ h_le_hyp_11480 (by positivity)).1 h
  have hB₂ : (1 + t) * D₂ ≤ y ^ k / 2 := by
    have h1t : 1 + t ≤ 2 * z ^ κ := by linarith
    have hM1 : M + 1 ≤ 2 * z ^ κ := by linarith
    have h2' : D₂ ^ 2 ≤ 8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6)) := by
      calc D₂ ^ 2 ≤ 8 * (M + 1) * z ^ 2 * (3 * e) := h₂
        _ ≤ 8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6)) :=
          mul_le_mul (by gcongr) (by linarith) (by linarith) (by positivity)
    have h : ((1 + t) * D₂) ^ 2 ≤ (y ^ k / 2) ^ 2 := by
      calc ((1 + t) * D₂) ^ 2 = (1 + t) ^ 2 * D₂ ^ 2 := by ring
        _ ≤ (2 * z ^ κ) ^ 2 * (8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6))) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) h1t 2) h2' (sq_nonneg _) (by positivity)
        _ = 192 * (z * y) ^ (3 * κ + 2) * (y ^ k) ^ 2 * y ^ 4 := by ring
        _ = 192 * (y ^ k) ^ 2 * y ^ 4 := by rw [hzy, one_pow, mul_one]
        _ ≤ 192 * (y ^ k) ^ 2 * (1 / 10 ^ 8) := by gcongr
        _ ≤ (y ^ k / 2) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 h
  linarith

end ArtinGaloisNs1312

open ArtinGaloisNs1312 in
theorem artin_galois_le_lem_2460 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ t : ℝ≥0, 1 ≤ t → (t : ℝ) ≤ E.Z ^ κ →
      dist (E.S.zmodZmodDef F.artinGaloisDef_1116 ⊞₂ t • E.S.zmodZmodDef F.p)
          ((1 + t) • E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 ((t / (1 + t)) • F.mvpolyPolyDef_720) F.q F.X ⊞₂
            core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 (F.coreArithmeticDef_1216 (t / (1 + t))) F.q₁ (F.CombinatoricsGraphNs270 k))) ≤ (E.Z ^ k)⁻¹ ∧
        ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m (F.coreArithmeticDef_1216 (t / (1 + t))) ∧ ∀ τ j μ, F.coreArithmeticDef_1216 (t / (1 + t)) τ j μ ≤ F.s τ j μ := by
  intro κ k
  obtain ⟨c1, h1⟩ := artin_galois_le_lem_3456 hH κ (κ + 2 * k + 4)
  obtain ⟨c2, h2⟩ := ArtinGaloisNs2074.artin_galois_le_lem_528 (L := L)
  obtain ⟨matrix_linear_eq_lem_12938, h3⟩ := ArtinGaloisNs764.ConvexMeasureNs1894.artin_galois_le_lem_3332 (L := L) (3 * κ + 2 * k + 6)
  obtain ⟨combinatoricsGraphDef_634, h4⟩ := ArtinGaloisNs720.ArtinGaloisNs2898.artin_galois_le_lem_1068 (L := L)
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + 1, fun E hE F hM t core_arithmetic_eq_lem_1284 h_le_hyp_6272 => ?_⟩
  have val_fld_2826 : E.ConvexMeasureSitesNs2 c1 := hE.mono (by omega)
  have val_fld_1674 : E.ConvexMeasureSitesNs2 c2 := hE.mono (by omega)
  have val_fld_2138 : E.ConvexMeasureSitesNs2 matrix_linear_eq_lem_12938 := hE.mono (by omega)
  have val_fld_2596 : E.ConvexMeasureSitesNs2 combinatoricsGraphDef_634 := hE.mono (by omega)
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have h1t : (1 + t) ≠ 0 := by positivity
  set u : ℝ≥0 := t / (1 + t) with h_step_hyp_27284
  have hu1 : u ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one)
  have artin_galois_eq_lem_9628 : (1 + t) * u = t := by rw [h_step_hyp_27284]; field_simp
  have hs1 : (1 + t) * (1 - u) = 1 := by rw [mul_tsub, mul_one, artin_galois_eq_lem_9628, add_tsub_cancel_right]
  refine ⟨?_, artin_galois_le_lem_1972 F hu1, zmod_eq_lem_122 F hu1⟩
  have core_arithmetic_prop_of_prime_lem_8 : ∀ {a : ConvexMeasureNs884 L} {q : ℕ}, E.ArtinGaloisNs1154 F.m a q → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h.2.2.2.1⟩
  have hy : E.ArtinGaloisNs1154 F.m F.y F.q := F.artin_galois_lt_lem_784
  have h_step_hyp_7972 : E.ArtinGaloisNs1154 F.m F.mvpolyPolyDef_720 F.q := F.artin_galois_lt_lem_186
  have hy₁ : E.ArtinGaloisNs1154 F.m F.y F.q₁ := h2 E val_fld_1674 F.m 0 F.q F.q₁ F.y F.artin_galois_lt_lem_784 F.artin_galois_eq_lem_5574 F.artin_galois_exists_lem_758
  have hs₁ : E.ArtinGaloisNs1154 F.m F.s F.q₁ := h2 E val_fld_1674 F.m 0 F.q F.q₁ F.s F.artin_galois_eq_lem_404 F.artin_galois_eq_lem_5574 F.artin_galois_exists_lem_758
  have h_step_hyp_1852 : E.ArtinGaloisNs1154 F.m (u • F.mvpolyPolyDef_720) F.q := ⟨h_step_hyp_7972.1, h_step_hyp_7972.2.1, h_step_hyp_7972.2.2.1, matrix_linear_eq_lem_1930 h_step_hyp_7972.2.2.2.1 hu1, h_step_hyp_7972.2.2.2.2⟩
  have huy : E.ArtinGaloisNs1154 F.m ((1 - u) • F.y) F.q₁ :=
    ⟨hy₁.1, hy₁.2.1, hy₁.2.2.1, matrix_linear_eq_lem_1930 hy₁.2.2.2.1 tsub_le_self, hy₁.2.2.2.2⟩
  have hus : E.ArtinGaloisNs1154 F.m (u • F.s) F.q₁ := ⟨hs₁.1, hs₁.2.1, hs₁.2.2.1, matrix_linear_eq_lem_1930 hs₁.2.2.2.1 hu1, hs₁.2.2.2.2⟩
  have h_step_hyp_62116 : E.ArtinGaloisNs1154 F.m (F.coreArithmeticDef_1216 u) F.q₁ := ⟨hy₁.1, hy₁.2.1, hy₁.2.2.1, artin_galois_le_lem_1972 F hu1, hy₁.2.2.2.2⟩
  obtain ⟨hX, hXs, -, h_le_hyp_14208⟩ := artin_galois_prop_lem_638 F
  obtain ⟨h_step_hyp_7792, -⟩ := (convex_measure_iff_lem_316 (E := F.CombinatoricsGraphNs270)).1 hXs
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (3 * κ + 2 * k + 6))⁻¹ := h3 E val_fld_2138
  have hZ2 : (0 : ℝ) ≤ E.Z ^ 2 := by positivity
  have h_eq_zero_hyp_18 : ConvexMeasureConeNs14 (0 : E.w.W.M.F) := fun p _ => by simp
  have h_step_hyp_30278 : ∀ {x : E.w.W.M.F} {a : ℝ≥0}, a ≤ 1 → norm_integral_eq_of_measurable_lem x ≤ E.Z ^ 2 → norm_integral_eq_of_measurable_lem (a • x) ≤ E.Z ^ 2 := fun ha hx => by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    exact le_trans (mul_le_of_le_one_left (convex_measure_eq_zero_lem_728 _) (by exact_mod_cast ha)) hx
  have h_step_hyp_40158 : ∀ i, ConvexMeasureConeNs14 (AlgClosureLoc2 F u i) := by
    rintro (_ | j)
    · exact h_eq_zero_hyp_18
    · exact (E.ℛ.coreArithmeticDef_824 (F.CombinatoricsGraphNs270 j) (core_arithmetic_prop_of_prime_lem_8 hy₁) hy₁.2.2.2.2 (h_step_hyp_7792 j)).smul _
  have h_step_hyp_19666 : ∀ i, ConvexMeasureConeNs14 (IsAbsAbsLePred F u i) := by
    rintro (_ | j)
    · exact (E.ℛ.coreArithmeticDef_824 F.X (core_arithmetic_prop_of_prime_lem_8 h_step_hyp_7972) F.adm hX).smul _
    · exact (E.ℛ.coreArithmeticDef_824 (F.CombinatoricsGraphNs270 j) (core_arithmetic_prop_of_prime_lem_8 hs₁) hs₁.2.2.2.2 (h_step_hyp_7792 j)).smul _
  have h_step_hyp_38928 : ∀ i, ConvexMeasureConeNs14 (matrixDef_390 F u i) := by
    rintro (_ | j)
    · exact E.ℛ.coreArithmeticDef_824 F.X (core_arithmetic_prop_of_prime_lem_8 h_step_hyp_1852) F.adm hX
    · exact E.ℛ.coreArithmeticDef_824 (F.CombinatoricsGraphNs270 j) (core_arithmetic_prop_of_prime_lem_8 h_step_hyp_62116) h_step_hyp_62116.2.2.2.2 (h_step_hyp_7792 j)
  have hfA : ∀ i, ConvexMeasureConeNs2 (F.IsAbsLePred26 i) (AlgClosureLoc2 F u i) := by
    rintro (_ | j)
    · exact (closed_abs_eq_lem_2 _).1.zero
    · exact (closed_abs_eq_lem_2 _).1.smul _ _ (E.ℛ.fix (F.CombinatoricsGraphNs270 j) (core_arithmetic_prop_of_prime_lem_8 hy₁) hy₁.2.2.2.2 (h_step_hyp_7792 j))
  have hfB : ∀ i, ConvexMeasureConeNs2 (F.IsAbsLePred26 i) (IsAbsAbsLePred F u i) := by
    rintro (_ | j)
    · exact (closed_abs_eq_lem_2 _).1.smul _ _ (E.ℛ.fix F.X (core_arithmetic_prop_of_prime_lem_8 h_step_hyp_7972) F.adm hX)
    · exact (closed_abs_eq_lem_2 _).1.smul _ _ (E.ℛ.fix (F.CombinatoricsGraphNs270 j) (core_arithmetic_prop_of_prime_lem_8 hs₁) hs₁.2.2.2.2 (h_step_hyp_7792 j))
  have hfC : ∀ i, ConvexMeasureConeNs2 (F.IsAbsLePred26 i) (matrixDef_390 F u i) := by
    rintro (_ | j)
    · exact E.ℛ.fix F.X (core_arithmetic_prop_of_prime_lem_8 h_step_hyp_1852) F.adm hX
    · exact E.ℛ.fix (F.CombinatoricsGraphNs270 j) (core_arithmetic_prop_of_prime_lem_8 h_step_hyp_62116) h_step_hyp_62116.2.2.2.2 (h_step_hyp_7792 j)
  have hnA : ∀ i, norm_integral_eq_of_measurable_lem (AlgClosureLoc2 F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · simpa [AlgClosureLoc2] using hZ2
    · exact h_step_hyp_30278 tsub_le_self (h4 E val_fld_2596 F.m F.q₁ F.y (F.CombinatoricsGraphNs270 j) hy₁ (h_step_hyp_7792 j))
  have hnB : ∀ i, norm_integral_eq_of_measurable_lem (IsAbsAbsLePred F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · exact h_step_hyp_30278 hu1 (h4 E val_fld_2596 F.m F.q F.mvpolyPolyDef_720 F.X h_step_hyp_7972 hX)
    · exact h_step_hyp_30278 hu1 (h4 E val_fld_2596 F.m F.q₁ F.s (F.CombinatoricsGraphNs270 j) hs₁ (h_step_hyp_7792 j))
  have prop_fld_2238 : ∀ i, norm_integral_eq_of_measurable_lem (matrixDef_390 F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · exact h4 E val_fld_2596 F.m F.q (u • F.mvpolyPolyDef_720) F.X h_step_hyp_1852 hX
    · exact h4 E val_fld_2596 F.m F.q₁ (F.coreArithmeticDef_1216 u) (F.CombinatoricsGraphNs270 j) h_step_hyp_62116 (h_step_hyp_7792 j)
  have hd : ∀ i, dist (AlgClosureLoc2 F u i ⊞₂ IsAbsAbsLePred F u i) (matrixDef_390 F u i) ≤ 3 * (E.sc.e * E.sc.T ^ 2) := by
    rintro (_ | j)
    · have d := ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_lem_38 E.ℛ hu1 hc1 (core_arithmetic_prop_of_prime_lem_8 h_step_hyp_7972) (core_arithmetic_prop_of_prime_lem_8 h_step_hyp_1852) F.adm hX
      have he0 := le_trans dist_nonneg d
      simp only [AlgClosureLoc2, IsAbsAbsLePred, matrixDef_390, CoreArithmeticNs3666.convex_measure_eq_lem_2438]
      rw [dist_comm]
      linarith
    · have d1 := ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_lem_38 E.ℛ tsub_le_self hc1 (core_arithmetic_prop_of_prime_lem_8 hy₁) (core_arithmetic_prop_of_prime_lem_8 huy) hy₁.2.2.2.2 (h_step_hyp_7792 j)
      have d2 := ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_lem_38 E.ℛ hu1 hc1 (core_arithmetic_prop_of_prime_lem_8 hs₁) (core_arithmetic_prop_of_prime_lem_8 hus) hs₁.2.2.2.2 (h_step_hyp_7792 j)
      have d3 : dist (E.ℛ.matrix_linear_exists_lem_470 (F.coreArithmeticDef_1216 u) F.q₁ (F.CombinatoricsGraphNs270 j)) (E.ℛ.matrix_linear_exists_lem_470 ((1 - u) • F.y) F.q₁ (F.CombinatoricsGraphNs270 j) ⊞₂
          E.ℛ.matrix_linear_exists_lem_470 (u • F.s) F.q₁ (F.CombinatoricsGraphNs270 j)) ≤ E.sc.e * E.sc.T ^ 2 :=
        ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_le_lem_3156 E.ℛ hc1 (core_arithmetic_prop_of_prime_lem_8 huy) (core_arithmetic_prop_of_prime_lem_8 hus) (core_arithmetic_prop_of_prime_lem_8 h_step_hyp_62116) hy₁.2.2.2.2 (h_step_hyp_7792 j)
      have core_arithmetic_le_lem_3474 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 ((1 - u) • E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j)) (u • E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 j))
        (E.ℛ.matrix_linear_exists_lem_470 ((1 - u) • F.y) F.q₁ (F.CombinatoricsGraphNs270 j)) (E.ℛ.matrix_linear_exists_lem_470 (u • F.s) F.q₁ (F.CombinatoricsGraphNs270 j))
      have combinatorics_graph_eq_lem_3330 := dist_triangle ((1 - u) • E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j) ⊞₂ u • E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 j))
        (E.ℛ.matrix_linear_exists_lem_470 ((1 - u) • F.y) F.q₁ (F.CombinatoricsGraphNs270 j) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 (u • F.s) F.q₁ (F.CombinatoricsGraphNs270 j)) (E.ℛ.matrix_linear_exists_lem_470 (F.coreArithmeticDef_1216 u) F.q₁ (F.CombinatoricsGraphNs270 j))
      rw [dist_comm] at d1 d2 d3
      simp only [AlgClosureLoc2, IsAbsAbsLePred, matrixDef_390]
      linarith
  have hN := ArtinGaloisNs176.artin_galois_prop_lem_1790 E.w F.IsAbsLePred26 h_le_hyp_14208 (AlgClosureLoc2 F u) (IsAbsAbsLePred F u) (matrixDef_390 F u) (E.Z ^ 2)
    (3 * (E.sc.e * E.sc.T ^ 2)) h_step_hyp_40158 h_step_hyp_19666 h_step_hyp_38928 hfA hfB hfC hnA hnB prop_fld_2238 hd
  set ConvexMeasureNs1494 := E.ℛ.matrix_linear_exists_lem_470 (u • F.mvpolyPolyDef_720) F.q F.X ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 (F.coreArithmeticDef_1216 u) F.q₁ (F.CombinatoricsGraphNs270 k) with h_prod_eq_hyp_8
  have hA : core_arithmetic_prop_lem_1546 Finset.univ (AlgClosureLoc2 F u) = (1 - u) • F.artinGaloisDef_1116 := by
    rw [ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_3760 h_le_hyp_14208 _ h_step_hyp_40158 hfA]
    simp only [AlgClosureLoc2, CoreArithmeticNs3666.convex_measure_eq_lem_2438, ArtinGaloisNs3050.artinGaloisDef_1116, MatrixLinearNs370.convex_measure_eq_lem_336]
  have hB : core_arithmetic_prop_lem_1546 Finset.univ (IsAbsAbsLePred F u) = u • F.p := by
    rw [ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_3760 h_le_hyp_14208 _ h_step_hyp_19666 hfB]
    simp only [IsAbsAbsLePred, ArtinGaloisNs3050.p, MatrixLinearNs370.convex_measure_eq_lem_336, CoreArithmeticNs3666.convex_measure_eq_lem_5054]
  have hC : core_arithmetic_prop_lem_1546 Finset.univ (matrixDef_390 F u) = ConvexMeasureNs1494 := by
    rw [ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_3760 h_le_hyp_14208 _ h_step_hyp_38928 hfC]
    simp only [matrixDef_390, h_prod_eq_hyp_8]
  rw [hA, hB, hC, Fintype.card_option, Fintype.card_fin] at hN
  push_cast at hN
  have nat_deg_eq_of_mvpoly_poly_lem_12 : (1 + t) • ((1 - u) • F.artinGaloisDef_1116 ⊞₂ u • F.p) = F.artinGaloisDef_1116 ⊞₂ t • F.p := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054, smul_smul, smul_smul, hs1, artin_galois_eq_lem_9628, one_smul]
  have h_step_hyp_7254 : dist (E.S.zmodZmodDef (F.artinGaloisDef_1116 ⊞₂ t • F.p)) ((1 + t) • E.S.zmodZmodDef ConvexMeasureNs1494) ≤
      ((1 + t : ℝ≥0) : ℝ) * dist ((1 - u) • F.artinGaloisDef_1116 ⊞₂ u • F.p) ConvexMeasureNs1494 := by
    rw [← ConvexMeasureIncNs.ArtinGaloisNs2302.matrix_linear_eq_lem_886, ← nat_deg_eq_of_mvpoly_poly_lem_12, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_606 E.S _ _
  push_cast at h_step_hyp_7254
  have hR := ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_826 E.S F.artinGaloisDef_1116 (t • F.p)
  rw [ConvexMeasureIncNs.ArtinGaloisNs2302.matrix_linear_eq_lem_886, CoreArithmeticNs3666.convex_measure_eq_lem_5064, CoreArithmeticNs3666.convex_measure_eq_lem_5064, dist_comm] at hR
  obtain ⟨h_step_hyp_20780, h_step_hyp_63194⟩ := h1 E val_fld_2826 F hM
  have val_fld_2332 : tensorLiouvilleDef_126 (E.S.zmodZmodDef F.artinGaloisDef_1116) (E.S.zmodZmodDef F.p) - tensorLiouvilleDef_126 F.artinGaloisDef_1116 F.p ≤ 2 * (E.Z ^ (κ + 2 * k + 4))⁻¹ := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (E.S.zmodZmodDef F.artinGaloisDef_1116), CoreArithmeticNs3666.convex_measure_eq_lem_500 F.artinGaloisDef_1116]
    linarith
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := t.2
  have hD1 : dist (E.S.zmodZmodDef F.artinGaloisDef_1116 ⊞₂ t • E.S.zmodZmodDef F.p) (E.S.zmodZmodDef (F.artinGaloisDef_1116 ⊞₂ t • F.p)) ^ 2 ≤
      4 * t * (E.Z ^ (κ + 2 * k + 4))⁻¹ := by
    nlinarith [mul_le_mul_of_nonneg_left val_fld_2332 matrix_linear_exists_lem_1318]
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 :=
    le_trans dist_nonneg (ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_lem_38 E.ℛ hu1 hc1 (core_arithmetic_prop_of_prime_lem_8 h_step_hyp_7972) (core_arithmetic_prop_of_prime_lem_8 h_step_hyp_1852) F.adm hX)
  have hfin := abelian_heights_le_of_abs_lem E.prop_fld_1142 matrix_linear_exists_lem_1318 h_le_hyp_6272 (Nat.cast_nonneg F.M) hM he0 h_ideal_eq_hyp_18 dist_nonneg dist_nonneg hD1 hN
  linarith [dist_triangle (E.S.zmodZmodDef F.artinGaloisDef_1116 ⊞₂ t • E.S.zmodZmodDef F.p) (E.S.zmodZmodDef (F.artinGaloisDef_1116 ⊞₂ t • F.p)) ((1 + t) • E.S.zmodZmodDef ConvexMeasureNs1494)]

end ArtinDedekindLSeries.SchemesCurvesNs564

end
