import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyPred164
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open PlacedTensorLiouville NumberField Module AbcStatement Height Arithmetic2.V
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Arithmetic2.V.CoreArithmeticNs174 (WittSubspaceNs76 IsMvpolyPolyPropPred184)
open Arithmetic2.V.EffectiveForm (CoreArithmeticNs3170 Bounded2 PolynomialRingsNs1628)

private def IsMvpolyPolyLePred54 (g D c s m : ℕ) : ℕ := g * ((D + c + s + 3) * m * g + 2)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem witt_subspace_prop_lem_1018 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : ArtinGaloisNs80 γ s Φ B}
    {g g' : ℕ} (h : PolynomialRingsNs1628 g 𝓜) (hg : g ≤ g') : PolynomialRingsNs1628 g' 𝓜 :=
  ⟨h.1.trans hg, witt_subspace_prop_of_mvpoly_poly_lem_190 h.2.1 hg, ⟨h.2.2.1.1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.2.1.2 k) hg⟩,
    fun f => ⟨(h.2.2.2.1 f).1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 ((h.2.2.2.1 f).2 k) hg⟩,
    fun β => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.2.2.2 β) hg⟩

private theorem abelian_heights_le_lem_4 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b x : ℕ} (hx : x ≤ b) (i : ℕ) : x ≤ G^[i] b :=
  hx.trans (hG.core_arithmetic_le_lem_262 i b)

private theorem matrix_linear_le_lem_1536 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (i b : ℕ) : 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := hG.witt_subspace_le_lem_236 (G^[i] b)
  omega

private theorem abelian_heights_le_lem_42 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hji : j ≤ i) : x + y ≤ G^[i + 1] b :=
  hG.log_le_lem_14 hx (hG.up hy hji)

private theorem abelian_heights_le_lem_214 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b x y : ℕ} (hx : x ≤ G^[j] b) (hy : y ≤ G^[i] b)
    (hji : j ≤ i) : x + y ≤ G^[i + 1] b :=
  hG.log_le_lem_14 (hG.up hx hji) hy

private theorem abelian_heights_le_lem_36 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g D c s m b : ℕ} (hg : g ≤ b) (h_step_hyp_3686 : D + c ≤ G g)
    (hs : s ≤ b) (hm : m ≤ b) : IsMvpolyPolyLePred54 g D c s m ≤ G^[7] b := by
  have h1 : D + c ≤ G^[1] b := by
    rw [Function.iterate_one]; exact h_step_hyp_3686.trans (hG.1 hg)
  have h2 : D + c + s ≤ G^[2] b := abelian_heights_le_lem_42 hG h1 (abelian_heights_le_lem_4 hG hs 0) (by norm_num)
  have h3 : D + c + s + 3 ≤ G^[3] b := hG.log_le_lem_14 h2 ((by norm_num : 3 ≤ 1000).trans (hG.core_arithmetic_le_lem_2840 b))
  have h4 : (D + c + s + 3) * m ≤ G^[4] b := hG.tensor_liouville_le_lem_8 h3 (abelian_heights_le_lem_4 hG hm 3)
  have h5 : (D + c + s + 3) * m * g ≤ G^[5] b := hG.tensor_liouville_le_lem_8 h4 (abelian_heights_le_lem_4 hG hg 4)
  have core_arithmetic_eq_lem_23628 : (D + c + s + 3) * m * g + 2 ≤ G^[6] b := hG.log_le_lem_14 h5 (matrix_linear_le_lem_1536 hG 4 b)
  exact hG.tensor_liouville_le_lem_8 (abelian_heights_le_lem_4 hG hg 6) core_arithmetic_eq_lem_23628

private theorem abelian_heights_le_lem_160 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g l b : ℕ} (hg : g ≤ b) (hl : l ≤ G^[7] b) :
    G (g + l) ≤ G^[9] b ∧ g + G (g + l) ≤ G^[10] b ∧ G (g + G (g + l)) ≤ G^[11] b := by
  have h_dvd_hyp_98 : g + l ≤ G^[8] b := abelian_heights_le_lem_214 hG (abelian_heights_le_lem_4 hG hg 0) hl (by norm_num)
  have h_eq_hyp_32 : G (g + l) ≤ G^[9] b := hG.abelian_heights_le_lem_2 h_dvd_hyp_98
  have h_step_hyp_48100 : g + G (g + l) ≤ G^[10] b := abelian_heights_le_lem_214 hG (abelian_heights_le_lem_4 hG hg 0) h_eq_hyp_32 (by norm_num)
  exact ⟨h_eq_hyp_32, h_step_hyp_48100, hG.abelian_heights_le_lem_2 h_step_hyp_48100⟩

private theorem abelian_heights_le_lem_280 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g m b : ℕ} (hg : g ≤ b) (hm : m ≤ b) :
    3 * m * g + 4 ≤ G^[5] b := by
  have h2 : 3 * m ≤ G^[3] b :=
    hG.tensor_liouville_le_lem_8 ((by norm_num : 3 ≤ 1000).trans (hG.core_arithmetic_le_lem_2840 b)) (abelian_heights_le_lem_4 hG hm 2)
  have h3 : 3 * m * g ≤ G^[4] b := hG.tensor_liouville_le_lem_8 h2 (abelian_heights_le_lem_4 hG hg 3)
  have h4 : 4 ≤ G^[4] b := hG.up ((by norm_num : 4 ≤ 1000).trans (hG.core_arithmetic_le_lem_2840 b)) (by norm_num)
  exact hG.log_le_lem_14 h3 h4

private theorem abelian_heights_le_lem_84 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g g' m D l k W A C₁ : ℕ} (hg : g ≤ g') (hm : m ≤ g')
    (hD : D ≤ G g) (hl : l ≤ G^[7] g') (h_eq_hyp_678 : k + W ≤ G (g + l)) (hA : A = W + 1) (hC₁ : C₁ = 3 * m * g + 4) :
    G (g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1) ≤ G^[19] g' := by
  obtain ⟨h_eq_hyp_32, h_step_hyp_48100, -⟩ := abelian_heights_le_lem_160 hG hg hl
  have hk : k ≤ G^[9] g' := le_trans (by omega) h_eq_hyp_32
  have hW : W ≤ G^[9] g' := le_trans (by omega) h_eq_hyp_32
  have hA' : A ≤ G^[10] g' := by
    rw [hA]
    exact hG.log_le_lem_14 hW ((by norm_num : 1 ≤ 2).trans (matrix_linear_le_lem_1536 hG 8 g'))
  have hD' : D ≤ G^[1] g' := by rw [Function.iterate_one]; exact hD.trans (hG.1 hg)
  have hC' : C₁ ≤ G^[5] g' := hC₁ ▸ abelian_heights_le_lem_280 hG hg hm
  have s1 : g' + (g + G (g + l)) ≤ G^[11] g' := abelian_heights_le_lem_214 hG (abelian_heights_le_lem_4 hG le_rfl 0) h_step_hyp_48100 (by norm_num)
  have s2 : g' + (g + G (g + l)) + l ≤ G^[12] g' := abelian_heights_le_lem_42 hG s1 hl (by norm_num)
  have witt_subspace_eq_lem_2272 : g' + (g + G (g + l)) + l + D ≤ G^[13] g' := abelian_heights_le_lem_42 hG s2 hD' (by norm_num)
  have witt_subspace_eq_lem_3180 : g' + (g + G (g + l)) + l + D + (k + A) ≤ G^[14] g' :=
    abelian_heights_le_lem_42 hG witt_subspace_eq_lem_2272 (abelian_heights_le_lem_214 hG hk hA' (by norm_num)) (by norm_num)
  have witt_subspace_le_lem_560 : g' + (g + G (g + l)) + l + D + (k + A) + C₁ ≤ G^[15] g' := abelian_heights_le_lem_42 hG witt_subspace_eq_lem_3180 hC' (by norm_num)
  have core_arithmetic_eq_lem_5898 : g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W ≤ G^[16] g' := abelian_heights_le_lem_42 hG witt_subspace_le_lem_560 hW (by norm_num)
  have val_mem_lem_44 : g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1 ≤ G^[17] g' :=
    hG.log_le_lem_14 core_arithmetic_eq_lem_5898 ((by norm_num : 1 ≤ 2).trans (matrix_linear_le_lem_1536 hG 15 g'))
  exact hG.up (hG.abelian_heights_le_lem_2 val_mem_lem_44) (by norm_num)

private theorem artin_galois_le_lem_436 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 3 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
  exact h2.trans (h1.trans (hG.2 b))

theorem abelian_heights_eq_lem_32 : IsWittSubspaceEqPred1120 := by
  intro h_step_hyp_12044 h_step_hyp_13276 G G' hG h_eq_hyp_862 h_step_hyp_56570 γ Φ B _ _ _ s 𝓜 I g δ C hs h_step_hyp_908 h_step_hyp_51684 val_fld_5832 hδ hC
  have h_eq_hyp_7670 : CoreArithmeticNs3170 G := hG.1
  obtain ⟨D, c₀, h_step_hyp_3686, h_step_hyp_5132⟩ := h_eq_hyp_862 γ Φ B s 𝓜 g hs val_fld_5832
  have hsg : s ≤ g := by have := val_fld_5832.1; omega
  have h_step_hyp_30718 : Fintype.card Φ ≤ g := by have := val_fld_5832.1; omega
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_mem_hyp_1704 : max C 0 ≤ g := max_le hC hg0
  obtain ⟨l, h_step_hyp_316⟩ : ∃ l, l = IsMvpolyPolyLePred54 g D c₀ s (Fintype.card Φ) := ⟨_, rfl⟩
  have hl : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ := by
    have hX : (0 : ℝ) ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ := by positivity
    have e1 : (l : ℝ) * δ = (((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2) * (g * δ) := by
      rw [h_step_hyp_316, IsMvpolyPolyLePred54]; push_cast; ring
    rw [e1]
    have h2 := mul_le_mul_of_nonneg_left h_mem_hyp_1704 hX
    have h3 : (0 : ℝ) ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left hδ h3
    rw [mul_one] at h4
    linarith
  obtain ⟨n, W, k, h_eq_hyp_7320, hn, h_step_hyp_39816⟩ := h_step_hyp_5132 l
  have h_le_hyp_9780 : g ≤ g + G (g + l) := Nat.le_add_right _ _
  obtain ⟨e, he, hF⟩ := h_step_hyp_56570 γ Φ B s 𝓜 I n k (g + G (g + l)) C h_step_hyp_908 h_step_hyp_51684 (witt_subspace_prop_lem_1018 val_fld_5832 h_le_hyp_9780) hn
    (by omega) (hC.trans (by exact_mod_cast h_le_hyp_9780))
  refine ⟨e, he.trans (hG.le (abelian_heights_le_lem_160 h_eq_hyp_7670 le_rfl (h_step_hyp_316 ▸ abelian_heights_le_lem_36 h_eq_hyp_7670 le_rfl h_step_hyp_3686 hsg h_step_hyp_30718)).2.2
    (by norm_num)), fun g' r hg' hr => ?_⟩
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.mp h)
    linarith
  have h_le_hyp_5274 : l ≤ G^[7] g' := h_step_hyp_316 ▸ abelian_heights_le_lem_36 h_eq_hyp_7670 (by omega) h_step_hyp_3686 (by omega) (by omega)
  obtain ⟨A, hA⟩ : ∃ A, A = W + 1 := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 3 * Fintype.card Φ * g + 4 := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ = g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1 := ⟨_, rfl⟩
  have hG₂ : G g₂ ≤ G' g' :=
    hG.le (hg₂ ▸ abelian_heights_le_lem_84 h_eq_hyp_7670 (by omega) (by omega) (le_trans (by omega) h_step_hyp_3686) h_le_hyp_5274 (by omega) hA hC₁)
      (by norm_num)
  have hsize : ∀ κ ∈ {κ : WittSubspaceNs76 Φ B s | κ.MatrixLinearNs106 l c₀ W A}, EffectiveForm.PolynomialRingsNs52.IsWittSubspaceLePred56 g₂ κ := by
    intro κ hκ
    obtain ⟨h_step_hyp_22132, hκ⟩ := hκ
    refine ⟨fun i => (h_step_hyp_22132 i).trans (by omega), ?_⟩
    rcases hκ with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · have := min_le_right (l + c₀ + ∑ i, (κ.e i).natAbs) W
      omega
    · omega
  have hmax : max k A ≤ k + A := max_le (by omega) (by omega)
  have h_le_hyp_7554 : (g' : ℝ) ≤ g₂ := by exact_mod_cast (show g' ≤ g₂ by omega)
  obtain ⟨ρ', h_le_hyp_10960, h_step_hyp_60498⟩ := hF {κ | κ.MatrixLinearNs106 l c₀ W A} l D (max k A) g₂ (C₁ : ℝ) r (by omega)
    (by exact_mod_cast (show C₁ ≤ g₂ by omega))
    (by have := mul_le_mul_of_nonneg_right h_le_hyp_7554 hr0.le; linarith) hsize (h_step_hyp_39816 A I h_step_hyp_908)
  have h_lt_hyp_2194 : 0 < ρ' := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G g₂) : (0 : ℝ) ≤ G g₂) (not_lt.mp h)
    linarith
  have h_eq_hyp_5340 : (0 : ℝ) < 3 * W + 1 := by positivity
  have h_eq_hyp_5290 : (3 * W + 1 : ℝ) ≤ G' g' := by
    have := artin_galois_le_lem_436 h_eq_hyp_7670 g₂
    exact_mod_cast (show 3 * W + 1 ≤ G' g' by omega)
  have h_step_hyp_40434 : (G g₂ : ℝ) ≤ G' g' := by exact_mod_cast hG₂
  have h_le_hyp_11490 : 1 ≤ G' g' := by have := h_eq_hyp_7670.core_arithmetic_le_lem_36 g₂; omega
  refine ⟨min ρ' (1 / (3 * W + 1 : ℝ)), ?_, ?_⟩
  · rcases min_cases ρ' (1 / (3 * W + 1 : ℝ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · have := mul_le_mul_of_nonneg_right h_step_hyp_40434 h_lt_hyp_2194.le
      linarith
    · rw [mul_one_div, le_div_iff₀ h_eq_hyp_5340]; linarith
  intro F _ _ J c t ϑ v h_step_hyp_53560 h_step_hyp_34274 hc val_fld_2606 core_arithmetic_eq_lem_15176 h_discr_eq_hyp_4 hW h_step_hyp_4898 a b h_step_hyp_6654
  have h_step_hyp_20774 : IsUnit (abelianHeightsDef_36 c t 𝓜.dl) := isUnit_iff_ne_zero.2 h_discr_eq_hyp_4
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (h_step_hyp_908 F c t ϑ v h_step_hyp_34274 h_step_hyp_20774 hW h_step_hyp_4898).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', h_eq_hyp_2228⟩ :=
    h_step_hyp_13276 γ Φ B s 𝓜 l D c₀ W A (by omega) F v a b hInv
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    exact_mod_cast this
  obtain ⟨h_step_hyp_49492, h_step_hyp_12544⟩ := h_step_hyp_12044 F
  have hm0 : 0 < min ρ' (1 / (3 * W + 1 : ℝ)) := lt_min h_lt_hyp_2194 (by positivity)
  have h_mem_hyp_942 : min ρ' (1 / (3 * W + 1 : ℝ)) ≤ 1 / (3 * W + 1 : ℝ) := min_le_right _ _
  have val_fld_3716 : 1 / (3 * W + 1 : ℝ) ≤ 1 := by
    rw [div_le_one h_eq_hyp_5340]
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    linarith
  have h_card_le_hyp_190 : 1 ≤ min ρ' (1 / (3 * W + 1 : ℝ)) * J := ((h_step_hyp_12544 _).1).trans h_step_hyp_53560
  have h_lt_hyp_1466 : 0 < J := by
    rcases le_or_gt J 0 with h_lt_hyp_1466 | h_lt_hyp_1466
    · linarith [mul_nonpos_of_nonneg_of_nonpos hm0.le h_lt_hyp_1466]
    · exact h_lt_hyp_1466
  have h_le_hyp_7582 : (3 * W + 1 : ℝ) ≤ J := by
    have h1 : 1 ≤ 1 / (3 * W + 1 : ℝ) * J := h_card_le_hyp_190.trans (mul_le_mul_of_nonneg_right h_mem_hyp_942 h_lt_hyp_1466.le)
    rw [one_div_mul_eq_div, le_div_iff₀ h_eq_hyp_5340, one_mul] at h1
    exact h1
  have h_step_hyp_34698 : min ρ' (1 / (3 * W + 1 : ℝ)) * J ≤ J := by
    have := mul_le_mul_of_nonneg_right (h_mem_hyp_942.trans val_fld_3716) h_lt_hyp_1466.le
    linarith
  have h_step_hyp_57678 : min ρ' (1 / (3 * W + 1 : ℝ)) * J ≤ ρ' * J := mul_le_mul_of_nonneg_right (min_le_left _ _) h_lt_hyp_1466.le
  have hFE : finrankLogDef_14 F ≤ J := by
    rw [← h_step_hyp_49492]
    exact (((h_step_hyp_12544 1).2.2 _ h_le_hyp_11490).trans h_step_hyp_53560).trans h_step_hyp_34698
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < finrank ℚ F := by linarith
  have h_le_hyp_1782 : ∀ f, logHeight₁ (v f) ≤ finrank ℚ F * max C 0 * J := by
    intro f
    have h := core_arithmetic_eq_lem_15176 f
    simp only [AbcStatement.ht] at h
    rw [div_le_iff₀ core_arithmetic_exists_lem_828] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg h_lt_hyp_1466.le core_arithmetic_exists_lem_828.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * finrank ℚ F * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (finrank ℚ F : ℝ) * max C 0 * J :=
          Finset.sum_le_sum fun f _ => h_le_hyp_1782 f
      _ = Fintype.card Φ * finrank ℚ F * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_step_hyp_31774 : ∑ f, ht (v f) ≤ Fintype.card Φ * g * J := by
    calc ∑ f, ht (v f) ≤ ∑ _f : Φ, (g : ℝ) * J :=
          Finset.sum_le_sum fun f _ => (core_arithmetic_eq_lem_15176 f).trans (mul_le_mul_of_nonneg_right hC h_lt_hyp_1466.le)
      _ = Fintype.card Φ * g * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_step_hyp_28524 : (A : ℝ) = W + 1 := by rw [hA]; push_cast; ring
  have h_ne_zero_hyp_1938 : (0 : ℝ) < A := by rw [h_step_hyp_28524]; positivity
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ (W : ℝ) / (A : ℝ) := by positivity
  have polynomial_rings_eq_lem_774 : (W : ℝ) / (A : ℝ) ≤ 1 := by
    rw [div_le_one h_ne_zero_hyp_1938, h_step_hyp_28524]; linarith
  have val_fld_5822 : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) ≤
      3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) := by
    have e1 : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) / (A : ℝ)) := by ring
    rw [e1]
    calc 3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) / (A : ℝ))
        ≤ 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) * ((W : ℝ) / (A : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) polynomial_rings_eq_lem_1442
      _ ≤ 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) * 1 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_774 (by positivity)
      _ = 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) := mul_one _
  have val_fld_6406 : (W : ℝ) * (3 * finrank ℚ F) ≤ finrank ℚ F * J := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_7582 core_arithmetic_exists_lem_828.le
    linarith
  have h_le_hyp_3272 : (0 : ℝ) ≤ finrank ℚ F * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left h_step_hyp_6654 (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl h_le_hyp_3272
  have val_fld_3972 := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine h_step_hyp_60498 F J c t ϑ v u a' b' (((h_step_hyp_12544 _).2.2 _ hG₂).trans (h_step_hyp_53560.trans h_step_hyp_57678)) h_step_hyp_34274
    (fun g => (hc g).trans h_step_hyp_57678) val_fld_2606 core_arithmetic_eq_lem_15176 ?_ h_discr_eq_hyp_4 hW h_step_hyp_4898
    (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · intro j
    refine (hu j).trans ?_
    have h_card_eq_hyp_6 : (C₁ : ℝ) = 3 * Fintype.card Φ * g + 4 := by rw [hC₁]; push_cast; ring
    rw [h_card_eq_hyp_6]
    linarith
  · have hsplit : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ) + 3 * finrank ℚ F) =
        (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) + (W : ℝ) * (3 * finrank ℚ F) := by ring
    rw [hsplit] at h_eq_hyp_2228
    linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
