module
public import Proofs.MatrixLinear.SharpFormLinIndepSubmodule

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664

namespace MatrixLinearNs690

lemma matrix_linear_prop_of_matrix_lem_232 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (h : G' ≤ G) (hg : MatrixLinearAlgebraNs2 x V U G) : MatrixLinearAlgebraNs2 x V U G' := by
  obtain ⟨o, hf, hG, ho⟩ := hg
  exact ⟨o, hf, h.trans hG, ho⟩

lemma matrix_linear_le_lem_2212 {a b : ℕ} (k : ℕ) (h : a ≤ b) : sumDef_256 a k ≤ sumDef_256 b k :=
  Nat.pow_le_pow_left (by omega) k

lemma matrix_linear_le_lem_1304 {𝒢 : Germ ℚ} {a X L L' : ℕ} {J : ℝ} (h : 𝒢.IsMatrixLinearPropPred40 a X L L' J) : 0 ≤ J := by
  obtain ⟨-, -, -, hX, m, hm, -⟩ := h
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  exact le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX1)) hm

lemma matrix_linear_prop_lem_650 (h_step_hyp_4060 : MvpolyPolySumStruct8) {𝒢 : Germ ℚ} {a X L L' a₁ L₁ L₁' : ℕ} {J : ℝ}
    (h : 𝒢.IsMatrixLinearPropPred40 a X L L' J) (hs : 𝒢.s ≤ a₁) (ha : a₁ ≤ L₁) (hL : 0 < L₁) (hL' : L₁' ≤ L') :
    𝒢.IsMatrixLinearPropPred40 a₁ X L₁ L₁' J :=
  (((h_step_hyp_4060 ℚ 𝒢 a X L).2.2.2.2.2.2 L' J h).2 a₁ L₁ L₁' hs ha hL).1 hL'

lemma matrix_linear_prop_lem_1518 (h_step_hyp_4060 : MvpolyPolySumStruct8) {𝒢 : Germ ℚ} {a a₂ X L L₂ : ℕ} {J : ℝ} {ι β : Type} [Fintype ι]
    [Fintype β] {r : ℕ} {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K}
    (ha : a ≤ a₂) (hL : L ≤ L₂) (hX : 1 ≤ X) (matrix_eq_zero_lem_168 : 0 ≤ J) (h : 𝒢.IsLinIndepSubmoduleEqPred a X L J f v u) :
    𝒢.IsLinIndepSubmoduleEqPred a₂ X L₂ J f v u := by
  obtain ⟨⟨⟨hc, hf⟩, hsum⟩, hli, ⟨⟨h_eq_hyp_7176, h_step_hyp_868⟩, hcard⟩, hinv⟩ := h
  have mono : ∀ g, 𝒢.MatrixLinearNs2330 X L g → 𝒢.MatrixLinearNs2330 X L₂ g := fun g hg => (h_step_hyp_4060 ℚ 𝒢 a X L).1 X L₂ g hX le_rfl hL hg
  refine ⟨⟨⟨hc.trans ha, fun l => ⟨mono _ (hf l).1, (hf l).2⟩⟩, hsum.trans ?_⟩, hli,
    ⟨⟨h_eq_hyp_7176, fun b i => mono _ (h_step_hyp_868 b i)⟩, hcard⟩, hinv⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) matrix_eq_zero_lem_168

lemma matrix_linear_prop_lem_1482 (h_step_hyp_60552 : IsMatrixDetNeZeroPred6) {𝒢 : Germ ℚ} {ι β : Type} [Fintype β] [DecidableEq β] {r m : ℕ}
    (f : ι → 𝒢.K) (f' : Fin m → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) {G : ℝ}
    (h : 𝒢.IsMatrixLinearEqPred1998 f v u G) : 𝒢.IsMatrixLinearEqPred1998 (Sum.elim f f') v u G :=
  h_step_hyp_60552.1 ι (ι ⊕ Fin m) (Fin r) (Fin r) β β (𝒢.z.val ∘ Sum.elim f f') Sum.inl (𝒢.polynomial_rings_eq_lem_4394 v f) (𝒢.polynomial_rings_eq_lem_4394 u f)
    (𝒢.polynomial_rings_eq_lem_4394 v (Sum.elim f f')) (𝒢.polynomial_rings_eq_lem_4394 u (Sum.elim f f')) 1 0 1 (Equiv.refl β) G G le_rfl
    (by rw [Matrix.one_mul]; rfl) (by rw [Matrix.zero_mul, zero_add, Matrix.one_mul]; rfl) (by simp) h

lemma lin_indep_prop_lem_32 {𝒢 : Germ ℚ} {ι : Type} {m : ℕ} (f : ι → 𝒢.K) (f' : Fin m → 𝒢.K)
    (h : LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 𝒢.D f).row) : LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 𝒢.D (Sum.elim f f')).row :=
  LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ Sum.inl) h

lemma matrix_linear_le_lem_118 {n r k : ℕ} {J : ℝ} (hr : r ≤ n) (matrix_eq_zero_lem_168 : 0 ≤ J) :
    ((n : ℝ) + 2) ^ 2 * J / k ≤
      (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * J / k + min (-(J / k)) (r * -(J / k)) - 2 * J / k := by
  have ht : 0 ≤ J / k := div_nonneg matrix_eq_zero_lem_168 (Nat.cast_nonneg k)
  have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr
  have artin_galois_exists_of_submodule_matrix_lem : -((r : ℝ) + 1) * (J / k) ≤ min (-(J / k)) (r * -(J / k)) :=
    le_min (by nlinarith [mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) ht]) (by nlinarith)
  rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hr') ht, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) ht]

lemma matrix_linear_le_lem_812 (n k : ℕ) {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) : 2 * J / k ≤ ((n : ℝ) + 2) ^ 2 * J / k := by
  have ht : 0 ≤ J / k := div_nonneg matrix_eq_zero_lem_168 (Nat.cast_nonneg k)
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) ht

end MatrixLinearNs690

open MatrixLinearNs690 in
theorem abs_le_lem_82 : MatrixLinearNs690 := by
  intro h_step_hyp_60552 h_step_hyp_4060 h_step_hyp_62030 h_step_hyp_26364 h_step_hyp_22348 h_step_hyp_39730 n
  induction n with
  | zero => intro 𝒢 a k X L r J ι β _ _ _ f v u hr; exact absurd hr (Nat.not_lt_zero r)
  | succ n ih =>
  intro 𝒢 a k X L r J ι β _ _ _ f v u hr hk hka h_eq_hyp_3882 h_step_hyp_51808 hQ
  have hrn : r ≤ n := Nat.lt_succ_iff.mp hr
  have matrix_eq_zero_lem_168 : 0 ≤ J := matrix_linear_le_lem_1304 h_eq_hyp_3882
  have hs : 𝒢.s ≤ a := h_eq_hyp_3882.1
  have h_le_hyp_4022 : 0 < L := h_eq_hyp_3882.2.2.1
  have hX : 1 ≤ X := by have := h_eq_hyp_3882.2.2.2.1; omega
  set a' := up n a
  set b := up n a'
  set S := polynomialRingsDef_442 n b ^ 4
  have h_le_hyp_15296 : a ≤ a' := (h_step_hyp_62030.1 n n a a le_rfl le_rfl).1
  have h_le_hyp_5304 : a' ≤ b := (h_step_hyp_62030.1 n n a' a' le_rfl le_rfl).1
  have h_le_hyp_7502 : up r a ≤ a' := (h_step_hyp_62030.1 r n a a hrn le_rfl).2.1
  have h_le_hyp_8142 : up r a' ≤ b := (h_step_hyp_62030.1 r n a' a' hrn le_rfl).2.1
  have h_le_hyp_6578 : b ≤ S := (h_step_hyp_62030.1 n n b b le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)
  have hsym : polynomialRingsDef_442 r a' ^ 4 ≤ S :=
    Nat.pow_le_pow_left (h_step_hyp_62030.1 r n a' b hrn h_le_hyp_5304).2.2.2.1 4
  have h_lt_hyp_344 : 0 < sumDef_10 n b := (h_step_hyp_62030.1 n n b b le_rfl le_rfl).2.2.2.2.1
  have h_le_hyp_8612 : a' ≤ S := h_le_hyp_5304.trans h_le_hyp_6578
  set L₁ := S * L with hL₁
  set L₂ := L₁ + sumDef_256 a' 7 with hL₂
  have h_le_hyp_5014 : S ≤ L₁ := Nat.le_mul_of_pos_right S h_le_hyp_4022
  have h_le_hyp_22 : S ≤ L₂ := h_le_hyp_5014.trans (Nat.le_add_right _ _)
  have h_lt_hyp_1406 : 0 < L₁ := by omega
  have h_lt_hyp_1276 : 0 < L₂ := by omega
  set c := 1000 * (S + 1) with hc
  set Y := sumDef_256 S 13 * sumDef_10 n b with hY
  set A := sumDef_256 b 10 * sumDef_10 n b with hA
  have h_step_hyp_6248 : sumDef_10 (n + 1) a = Y ^ (2 * n + 6) := rfl
  have h_tendsto_hyp_12 : ∀ j, sumDef_256 S j = c ^ j := fun j => rfl
  have hSc : S ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have h_le_hyp_12942 : sumDef_256 b 10 ≤ c ^ 10 := (matrix_linear_le_lem_2212 10 h_le_hyp_6578).trans (h_tendsto_hyp_12 10).le
  have h_le_hyp_4218 : sumDef_256 a' 7 ≤ c ^ 7 := (matrix_linear_le_lem_2212 7 h_le_hyp_8612).trans (h_tendsto_hyp_12 7).le
  have h_le_hyp_14552 : sumDef_10 n b ≤ A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hY' : Y = c ^ 13 * sumDef_10 n b := by rw [hY, h_tendsto_hyp_12]
  clear_value a' b S c Y A L₁ L₂
  subst hY' hA
  clear hY
  have h_le_hyp_11368 : 1 ≤ c ^ 13 * sumDef_10 n b := Nat.mul_pos (Nat.pow_pos hc1) h_lt_hyp_344
  have h_le_hyp_164 : c ^ 8 ≤ c ^ 13 * sumDef_10 n b :=
    (Nat.pow_le_pow_right hc1 (by norm_num)).trans (Nat.le_mul_of_pos_right _ h_lt_hyp_344)
  have h_le_hyp_12510 : sumDef_256 b 10 * sumDef_10 n b ≤ c ^ 13 * sumDef_10 n b :=
    Nat.mul_le_mul_right _ (h_le_hyp_12942.trans (Nat.pow_le_pow_right hc1 (by norm_num)))
  have h_le_hyp_14368 : L₂ ≤ c ^ 8 * L := by
    have h1 : S * L ≤ c ^ 7 * L := Nat.mul_le_mul_right _ (hSc.trans (Nat.le_self_pow (by norm_num) c))
    have h2 : sumDef_256 a' 7 ≤ c ^ 7 * L := h_le_hyp_4218.trans (Nat.le_mul_of_pos_right _ h_le_hyp_4022)
    have h3 : 2 * (c ^ 7 * L) ≤ c ^ 8 * L := by
      calc 2 * (c ^ 7 * L) ≤ c * (c ^ 7 * L) := Nat.mul_le_mul_right _ (by omega)
        _ = c ^ 8 * L := by rw [pow_succ' c 7, mul_assoc]
    omega
  have h_le_hyp_12244 : ∀ j, j ≤ 2 * n + 6 → (c ^ 13 * sumDef_10 n b) ^ j * L ≤ sumDef_10 (n + 1) a * L := fun j hj => by
    rw [h_step_hyp_6248]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h_le_hyp_11368 hj)
  have h_step_hyp_46882 : 𝒢.IsMatrixLinearPropPred40 a' X L₁ (L₁ + sumDef_256 a' 7) J := by
    refine matrix_linear_prop_lem_650 h_step_hyp_4060 h_eq_hyp_3882 (hs.trans h_le_hyp_15296) (h_le_hyp_8612.trans h_le_hyp_5014) h_lt_hyp_1406 ?_
    rw [← hL₂]
    calc L₂ ≤ c ^ 8 * L := h_le_hyp_14368
      _ ≤ (c ^ 13 * sumDef_10 n b) ^ 1 * L := Nat.mul_le_mul_right _ (by rw [pow_one]; exact h_le_hyp_164)
      _ ≤ _ := h_le_hyp_12244 1 (by omega)
  have h_step_hyp_46198 : 𝒢.IsLinIndepSubmoduleEqPred a X L₁ J f v u :=
    matrix_linear_prop_lem_1518 h_step_hyp_4060 le_rfl (hL₁ ▸ Nat.le_mul_of_pos_left L (by omega)) hX matrix_eq_zero_lem_168 h_step_hyp_51808
  rcases h_step_hyp_26364 𝒢 a a' k X L₁ r J ι β f v u hk hka h_le_hyp_7502 h_step_hyp_46882 h_step_hyp_46198 with hSA | hAlg
  ·
    rw [← hL₂] at hSA
    obtain ⟨m, f', primeDef_116, h_mem_hyp_232⟩ := hSA
    have h_step_hyp_18110 : 𝒢.IsLinIndepSubmoduleEqPred a' X L₂ J (Sum.elim f f') v u := by
      obtain ⟨-, hli, hbasis, hinv⟩ := matrix_linear_prop_lem_1518 (L₂ := L₂) h_step_hyp_4060 h_le_hyp_15296 (by omega) hX matrix_eq_zero_lem_168 h_step_hyp_46198
      exact ⟨primeDef_116, lin_indep_prop_lem_32 f f' hli, hbasis, hinv⟩
    have h_step_hyp_28252 : 𝒢.IsMatrixLinearPropPred40 b X L₂ ((sumDef_256 b 10 * sumDef_10 n b) ^ (2 * r + 3) * L₂) J := by
      refine matrix_linear_prop_lem_650 h_step_hyp_4060 h_eq_hyp_3882 (hs.trans (h_le_hyp_15296.trans h_le_hyp_5304)) (h_le_hyp_6578.trans h_le_hyp_22) h_lt_hyp_1276 ?_
      calc (sumDef_256 b 10 * sumDef_10 n b) ^ (2 * r + 3) * L₂ ≤
            (c ^ 13 * sumDef_10 n b) ^ (2 * r + 3) * ((c ^ 13 * sumDef_10 n b) * L) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h_le_hyp_12510 _) (h_le_hyp_14368.trans (Nat.mul_le_mul_right _ h_le_hyp_164))
        _ = (c ^ 13 * sumDef_10 n b) ^ (2 * r + 3 + 1) * L := by rw [← mul_assoc, ← pow_succ]
        _ ≤ _ := h_le_hyp_12244 _ (by omega)
    have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * J / k :=
      div_nonneg (mul_nonneg (sq_nonneg _) matrix_eq_zero_lem_168) (Nat.cast_nonneg k)
    have hΛ : -J ≤ -(J / k) := neg_le_neg (div_le_self matrix_eq_zero_lem_168 (by exact_mod_cast hk))
    obtain ⟨𝒢', X', L', m', r', b', f'', v', u', hr', h_step_hyp_58140, h_step_hyp_63302, hQ'⟩ :=
      h_step_hyp_39730 𝒢 a' b k (sumDef_256 b 10 * sumDef_10 n b) X L₂ r J _ (-(J / k)) (ι ⊕ Fin m) β (Sum.elim f f') v u hk
        (hka.trans h_le_hyp_15296) h_le_hyp_8142 (Nat.le_mul_of_pos_right _ h_lt_hyp_344) h_step_hyp_28252 h_step_hyp_18110 h_ne_zero_hyp_1506
        (matrix_linear_prop_lem_1482 h_step_hyp_60552 f f' v u hQ) hΛ (by rwa [neg_neg])
    have h_step_hyp_44380 : 𝒢'.IsMatrixLinearPropPred40 b X' L' (sumDef_10 n b * L') J :=
      matrix_linear_prop_lem_650 h_step_hyp_4060 h_step_hyp_58140 h_step_hyp_58140.1 h_step_hyp_58140.2.1 h_step_hyp_58140.2.2.1 (Nat.mul_le_mul_right _ h_le_hyp_14552)
    exact ih 𝒢' b k X' L' r' J (Fin m') (Fin b') f'' v' u' (by omega) hk (hka.trans (h_le_hyp_15296.trans h_le_hyp_5304))
      h_step_hyp_44380 h_step_hyp_63302 (matrix_linear_prop_of_matrix_lem_232 (matrix_linear_le_lem_118 hrn matrix_eq_zero_lem_168) hQ')
  ·
    rw [← hL₂] at hAlg
    have h_step_hyp_34884 : 𝒢.IsMatrixLinearPropPred40 S X L₂ (sumDef_256 S 11 * L₂) J := by
      refine matrix_linear_prop_lem_650 h_step_hyp_4060 h_eq_hyp_3882 (hs.trans (h_le_hyp_15296.trans h_le_hyp_8612)) h_le_hyp_22 h_lt_hyp_1276 ?_
      calc sumDef_256 S 11 * L₂ ≤ c ^ 11 * (c ^ 8 * L) := Nat.mul_le_mul (le_of_eq (h_tendsto_hyp_12 11)) h_le_hyp_14368
        _ = c ^ 19 * L := by rw [← mul_assoc, ← pow_add]
        _ ≤ (c ^ 13) ^ 2 * L := by
          rw [← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc1 (by norm_num))
        _ ≤ (c ^ 13 * sumDef_10 n b) ^ 2 * L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
            (Nat.le_mul_of_pos_right _ h_lt_hyp_344) 2)
        _ ≤ _ := h_le_hyp_12244 2 (by omega)
    exact h_step_hyp_22348 𝒢 a' S k X L₂ r J ι β f v u hk (hka.trans h_le_hyp_15296) hsym h_step_hyp_34884
      (matrix_linear_prop_lem_1518 (L₂ := L₂) h_step_hyp_4060 h_le_hyp_15296 (by omega) hX matrix_eq_zero_lem_168 h_step_hyp_46198) hAlg
      (matrix_linear_prop_of_matrix_lem_232 (matrix_linear_le_lem_812 (n + 1) k matrix_eq_zero_lem_168) hQ)

end Arithmetic2.V.SharpForm
