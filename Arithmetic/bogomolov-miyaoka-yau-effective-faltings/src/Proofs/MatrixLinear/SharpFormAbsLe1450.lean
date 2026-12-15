module
public import Proofs.MatrixLinear.SharpFormLinIndepSubmodule

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

private theorem abs_le_lem_1450 (n : ℕ) : 4 * n ^ 2 ≤ 2 ^ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h : 2 ^ 2 ^ (n + 1) = (2 ^ 2 ^ n) ^ 2 := by rw [pow_succ, pow_mul]
      have h1 : n + 1 ≤ 2 * n ^ 2 := by nlinarith
      rw [h]
      calc 4 * (n + 1) ^ 2 ≤ 4 * (2 * n ^ 2) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
        _ ≤ (4 * n ^ 2) ^ 2 := by nlinarith
        _ ≤ (2 ^ 2 ^ n) ^ 2 := Nat.pow_le_pow_left ih 2

private theorem matrix_linear_le_lem_1276 {a b k l : ℕ} (hab : a ≤ b) (artin_galois_exists_lem_838 : k ≤ l) : sumDef_256 a k ≤ sumDef_256 b l :=
  calc (1000 * (a + 1)) ^ k ≤ (1000 * (b + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
    _ ≤ (1000 * (b + 1)) ^ l := Nat.pow_le_pow_right (by omega) artin_galois_exists_lem_838

private theorem abelian_heights_le_lem_298 (a k : ℕ) : 0 < sumDef_256 a k := by
  unfold sumDef_256
  exact pow_pos (by omega) k

private theorem polynomial_rings_le_lem_1914 {a k : ℕ} (hk : 0 < k) : a ≤ sumDef_256 a k :=
  calc a ≤ 1000 * (a + 1) := by omega
    _ ≤ (1000 * (a + 1)) ^ k := Nat.le_self_pow hk.ne' _

private theorem core_arithmetic_le_lem_6780 {s t c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : c ≤ t) :
    (s + 2) ^ 2 * t + 2 * t ≤ (s + 4) ^ 2 * t - c := by
  nlinarith [mul_nonneg hs ht]

private theorem matrix_linear_prop_lem_556 {𝒢 : Germ ℚ} {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ}
    {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} {G G' : ℝ} (h : G' ≤ G)
    (hG : 𝒢.IsMatrixLinearEqPred1998 f v u G) : 𝒢.IsMatrixLinearEqPred1998 f v u G' := by
  unfold Germ.IsMatrixLinearEqPred1998 MatrixLinearAlgebraNs2 at *
  obtain ⟨o, ho, hle, hb⟩ := hG
  exact ⟨o, ho, h.trans hle, hb⟩

theorem matrix_linear_eq_lem_7088 : IsMatrixLinearEqPred1436 := by
  intro h_step_hyp_60552 h_step_hyp_48250 h_step_hyp_4060 h_step_hyp_62030 h_step_hyp_39730 h_step_hyp_17760 𝒢 s a k X L J ι _ f hs hk hka h_eq_hyp_3882 primeDef_116 h_step_hyp_26658
  obtain ⟨hM, -⟩ := h_step_hyp_62030
  have hsa : 𝒢.s ≤ a := h_eq_hyp_3882.1
  have h_lt_hyp_154 : a ≤ L := h_eq_hyp_3882.2.1
  have hL : 0 < L := h_eq_hyp_3882.2.2.1
  have hX : 2 ≤ X := h_eq_hyp_3882.2.2.2.1
  have h_le_hyp_7108 : a ≤ up s a := (hM s s a a le_rfl le_rfl).1
  have h_le_hyp_9058 : up s a ≤ up s (up s a) := (hM s s (up s a) (up s a) le_rfl le_rfl).1
  have h_step_hyp_14042 : up s (up s a) ≤ polynomialRingsDef_442 s (up s (up s a)) := (hM s s _ _ le_rfl le_rfl).2.2.1
  have h_step_hyp_24316 : polynomialRingsDef_442 s (up s (up s a)) ≤ polynomialRingsDef_442 s (up s (up s a)) ^ 4 :=
    Nat.le_self_pow (by norm_num) _
  have h_lt_hyp_2058 : 0 < sumDef_10 s (up s (up s a)) := (hM s s _ _ le_rfl le_rfl).2.2.2.2.1
  have h_step_hyp_43834 : sumDef_10 s (up s a) ≤ sumDef_10 s (up s (up s a)) := (hM s s _ _ le_rfl h_le_hyp_9058).2.2.2.2.2
  have h_le_hyp_8462 : up 𝒢.s a ≤ up s a := (hM 𝒢.s s a a hs le_rfl).2.1
  have h_tendsto_hyp_12 : sumDef_256 (up s a) 10 ≤ sumDef_256 (polynomialRingsDef_442 s (up s (up s a)) ^ 4) 13 :=
    matrix_linear_le_lem_1276 (h_le_hyp_9058.trans (h_step_hyp_14042.trans h_step_hyp_24316)) (by norm_num)
  have h_step_hyp_48544 : sumDef_10 (s + 1) a =
      (sumDef_256 (polynomialRingsDef_442 s (up s (up s a)) ^ 4) 13 * sumDef_10 s (up s (up s a))) ^ (2 * s + 6) := by
    rw [sumDef_10]
  have hcpos : 0 < sumDef_256 (polynomialRingsDef_442 s (up s (up s a)) ^ 4) 13 := abelian_heights_le_lem_298 _ _
  have h_step_hyp_35350 : sumDef_256 (up s a) 10 ≤ sumDef_256 (polynomialRingsDef_442 s (up s (up s a)) ^ 4) 13 * sumDef_10 s (up s (up s a)) :=
    calc sumDef_256 (up s a) 10 ≤ sumDef_256 (polynomialRingsDef_442 s (up s (up s a)) ^ 4) 13 := h_tendsto_hyp_12
      _ ≤ sumDef_256 (polynomialRingsDef_442 s (up s (up s a)) ^ 4) 13 * sumDef_10 s (up s (up s a)) := Nat.le_mul_of_pos_right _ h_lt_hyp_2058
  have h_step_hyp_42190 : sumDef_10 s (up s a) ≤ sumDef_256 (polynomialRingsDef_442 s (up s (up s a)) ^ 4) 13 * sumDef_10 s (up s (up s a)) :=
    calc sumDef_10 s (up s a) ≤ sumDef_10 s (up s (up s a)) := h_step_hyp_43834
      _ ≤ sumDef_256 (polynomialRingsDef_442 s (up s (up s a)) ^ 4) 13 * sumDef_10 s (up s (up s a)) := Nat.le_mul_of_pos_left _ hcpos
  have hA1 : 0 < sumDef_256 (polynomialRingsDef_442 s (up s (up s a)) ^ 4) 13 * sumDef_10 s (up s (up s a)) := Nat.mul_pos hcpos h_lt_hyp_2058
  generalize hA : sumDef_256 (polynomialRingsDef_442 s (up s (up s a)) ^ 4) 13 * sumDef_10 s (up s (up s a)) = A at h_step_hyp_48544 h_step_hyp_35350 h_step_hyp_42190 hA1
  have h_le_hyp_12114 : up s a ≤ A := (polynomial_rings_le_lem_1914 (by norm_num)).trans h_step_hyp_35350
  have hL₁ : L ≤ A ^ 3 * L := Nat.le_mul_of_pos_left _ (pow_pos hA1 3)
  have h_le_hyp_7394 : up s a ≤ A ^ 3 * L :=
    h_le_hyp_12114.trans ((Nat.le_self_pow (by norm_num) A).trans (Nat.le_mul_of_pos_right _ hL))
  have h_step_hyp_30876 : 𝒢.IsMatrixLinearPropPred40 a X L (sumDef_10 (s + 1) a * L) J := h_eq_hyp_3882
  have h_eq_hyp_6492 := (h_step_hyp_4060 ℚ 𝒢 a X L).2.2.2.2.2.2 _ J h_step_hyp_30876
  have h_step_hyp_14844 : 𝒢.IsMatrixLinearPropPred40 (up s a) X (A ^ 3 * L) (A ^ (2 * 𝒢.s + 3) * (A ^ 3 * L)) J := by
    refine (h_eq_hyp_6492.2 (up s a) (A ^ 3 * L) _ (hsa.trans h_le_hyp_7108) h_le_hyp_7394 (Nat.mul_pos (pow_pos hA1 3) hL)).1 ?_
    rw [h_step_hyp_48544, ← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega))
  have h_mem_hyp_2074 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ Submodule.span 𝒢.K (Set.range 𝒢.D) := by
    intro d
    rw [(h_step_hyp_4060 ℚ 𝒢 a X L).2.2.1 d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_step_hyp_46974 := (h_step_hyp_4060 ℚ 𝒢 a X (A ^ 3 * L)).2.1 hX
  have h_step_hyp_51808 : 𝒢.IsLinIndepSubmoduleEqPred a X (A ^ 3 * L) J f 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) := by
    refine ⟨⟨⟨primeDef_116.1.1, fun l => ⟨(h_step_hyp_4060 ℚ 𝒢 a X L).1 X _ (f l) (by omega) le_rfl hL₁ (primeDef_116.1.2 l).1,
      (primeDef_116.1.2 l).2⟩⟩, primeDef_116.2⟩, h_step_hyp_26658, ⟨⟨?_, ?_⟩, by simp⟩, fun v _ h _ => h_mem_hyp_2074 _⟩
    · have he : (Sum.elim 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K)) =
          𝒢.D ∘ Equiv.sumEmpty (Fin 𝒢.s) Empty := by
        funext x; rcases x with x | x
        · rfl
        · exact x.elim
      rw [he]
      exact h_step_hyp_46974.1.1.comp _ (Equiv.injective _)
    · rintro (x | x) i
      · exact h_step_hyp_46974.1.2 x i
      · exact x.elim
  have hQ : 𝒢.IsMatrixLinearEqPred1998 f 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 0 := by
    have hrows : 𝒢.polynomial_rings_eq_lem_4394 (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) f = matrixDef_270 ι := Matrix.ext fun e _ => e.elim
    unfold Germ.IsMatrixLinearEqPred1998
    rw [hrows]
    exact (h_step_hyp_60552.2 ι (Fin 𝒢.s) (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 𝒢.D f) 0).1.mpr le_rfl
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have h_eq_hyp_5164 := h_eq_hyp_6492.1
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX1)) h_eq_hyp_5164
  have deriv_coeff_nat_deg_le_lem_6 : 4 * a ^ 2 ≤ 2 ^ size (sumDef_10 (s + 1) a * L) := by
    have h_lt_hyp_1756 : 0 < sumDef_10 (s + 1) a := (hM (s + 1) (s + 1) a a le_rfl le_rfl).2.2.2.2.1
    have h_le_hyp_6424 : a ≤ sumDef_10 (s + 1) a * L := h_lt_hyp_154.trans (Nat.le_mul_of_pos_left _ h_lt_hyp_1756)
    have h2 : a ≤ 2 ^ (sumDef_10 (s + 1) a * L) := h_le_hyp_6424.trans (Nat.lt_two_pow_self).le
    unfold size
    exact (abs_le_lem_1450 a).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h2))
  have h_log_le_hyp_116 : Real.log 12 ≤ 4 * Real.log 2 := by
    calc Real.log 12 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
      _ = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h_log_le_hyp_386 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have diff_on_diff_exists_lem_8 : (𝒢.s : ℝ) * Real.log 12 ≤ J / k := by
    rw [le_div_iff₀ h_lt_hyp_660]
    calc (𝒢.s : ℝ) * Real.log 12 * k = ((𝒢.s * k : ℕ) : ℝ) * Real.log 12 := by push_cast; ring
      _ ≤ ((a * a : ℕ) : ℝ) * (4 * Real.log 2) :=
          mul_le_mul (by exact_mod_cast Nat.mul_le_mul hsa hka) h_log_le_hyp_116 (Real.log_nonneg (by norm_num))
            (Nat.cast_nonneg _)
      _ = ((4 * a ^ 2 : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
      _ ≤ ((2 ^ size (sumDef_10 (s + 1) a * L) : ℕ) : ℝ) * Real.log X :=
          mul_le_mul (by exact_mod_cast deriv_coeff_nat_deg_le_lem_6) h_log_le_hyp_386 (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
      _ ≤ J := h_eq_hyp_5164
  set Λ : ℝ := (s + 4) ^ 2 * J / k - 𝒢.s * Real.log 12 with h_step_hyp_40176
  have matrix_linear_exists_lem_1318 : 0 ≤ J / k := div_nonneg h_lt_hyp_1466 h_lt_hyp_660.le
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hΛ : ((s : ℝ) + 2) ^ 2 * J / k + 2 * J / k ≤ Λ := by
    rw [h_step_hyp_40176, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    exact core_arithmetic_le_lem_6780 hs0 matrix_linear_exists_lem_1318 diff_on_diff_exists_lem_8
  have h_le_hyp_6862 : 0 ≤ Λ := by
    have h1 : 0 ≤ ((s : ℝ) + 2) ^ 2 * J / k := by rw [mul_div_assoc]; exact mul_nonneg (sq_nonneg _) matrix_linear_exists_lem_1318
    have h2 : 0 ≤ 2 * J / k := by rw [mul_div_assoc]; exact mul_nonneg (by norm_num) matrix_linear_exists_lem_1318
    linarith only [h1, h2, hΛ]
  have h_le_hyp_14122 : -J ≤ Λ := by linarith only [h_le_hyp_6862, h_lt_hyp_1466]
  rcases h_step_hyp_48250 ι (Fin 𝒢.s) (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 𝒢.D f) (Real.exp (-Λ)) (fun l => (primeDef_116.1.2 l).2) h_step_hyp_26658
    (Real.exp_pos _) with h_mem_hyp_232 | hSB
  · exfalso
    obtain ⟨𝒢', X', L', n, r', b, f', v', u', hr', h_step_hyp_58140, h_step_hyp_63302, h_step_hyp_15898⟩ :=
      h_step_hyp_39730 𝒢 a (up s a) k A X (A ^ 3 * L) 𝒢.s J 0 Λ ι Empty f 𝒢.D _ hk hka h_le_hyp_8462 h_step_hyp_35350 h_step_hyp_14844 h_step_hyp_51808 le_rfl hQ
        h_le_hyp_14122 h_mem_hyp_232
    have hr1 : (1 : ℝ) ≤ 𝒢.s := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r') hr')
    have hs' : 𝒢'.s ≤ up s a := h_step_hyp_58140.1
    have h_le_hyp_26 : up s a ≤ L' := h_step_hyp_58140.2.1
    have hL' : 0 < L' := h_step_hyp_58140.2.2.1
    have h_step_hyp_44380 : 𝒢'.IsMatrixLinearPropPred40 (up s a) X' L' (sumDef_10 s (up s a) * L') J :=
      (((h_step_hyp_4060 ℚ 𝒢' (up s a) X' L').2.2.2.2.2.2 _ J h_step_hyp_58140).2 (up s a) L' _ hs' h_le_hyp_26 hL').1
        (Nat.mul_le_mul_right _ h_step_hyp_42190)
    refine h_step_hyp_17760 s 𝒢' (up s a) k X' L' r' J (Fin n) (Fin b) f' v' u' (hr'.trans_le hs) hk (hka.trans h_le_hyp_7108) h_step_hyp_44380
      h_step_hyp_63302 (matrix_linear_prop_lem_556 ?_ h_step_hyp_15898)
    rw [min_eq_left (le_mul_of_one_le_left h_le_hyp_6862 hr1)]
    linarith only [hΛ]
  · convert hSB using 1
    rw [Fintype.card_fin, Real.exp_neg, div_inv_eq_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 12),
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [h_step_hyp_40176]
    ring

end Arithmetic2.V.SharpForm
