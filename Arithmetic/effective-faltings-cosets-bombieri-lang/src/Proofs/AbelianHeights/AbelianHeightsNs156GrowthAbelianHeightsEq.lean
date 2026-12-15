module
public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart54
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open Module AbcStatement CombinatoricsGraphPointsNs Arithmetic2.V.EffectiveForm

variable {F : Type} [Field F] {d : ℕ}

private theorem abelian_heights_eq_lem_1780 (f : CombinatoricsGraphPointsNs F d) (α : Fin 2 → F) (m : ℕ) :
    f.zmodZmodDef_10 α (m + 1) = f.apply (f.zmodZmodDef_10 α m) :=
  Function.iterate_succ_apply' _ _ _

private theorem abelian_heights_eq_lem_874 (f : CombinatoricsGraphPointsNs F d) {α : Fin 2 → F}
    (hα : ¬ f.IsAbelianHeightsExistsPred256 α) {m k : ℕ} (hm : f.zmodZmodDef_10 α m 1 = 0) (hk : f.zmodZmodDef_10 α k 1 = 0) :
    m = k := by
  by_contra coeff_ne_zero_of_val_lem
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
  · exact hα ⟨m, k, h, by simp [abelianHeightsDef_592, hm, hk]⟩
  · exact hα ⟨k, m, h, by simp [abelianHeightsDef_592, hm, hk]⟩

private theorem abelian_heights_eq_lem_558 (f : CombinatoricsGraphPointsNs F d) {α : Fin 2 → F} (hα : ¬ f.IsAbelianHeightsExistsPred256 α)
    {m k : ℕ} (hm : f.zmodZmodDef_10 α m 1 ≠ 0) (hk : f.zmodZmodDef_10 α k 1 ≠ 0)
    (h : mvpoly_poly_finrank_eq_zero_lem (f.zmodZmodDef_10 α m) = mvpoly_poly_finrank_eq_zero_lem (f.zmodZmodDef_10 α k)) : m = k := by
  rw [mvpoly_poly_finrank_eq_zero_lem, mvpoly_poly_finrank_eq_zero_lem, div_eq_div_iff hm hk] at h
  by_contra coeff_ne_zero_of_val_lem
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hlt
  · exact hα ⟨m, k, hlt, by rw [abelianHeightsDef_592]; linear_combination h⟩
  · exact hα ⟨k, m, hlt, by rw [abelianHeightsDef_592]; linear_combination -h⟩

variable [NumberField F]

private theorem log_height_le_lem_62 (x : Fin 2 → F) : 0 ≤ primeSpectrumLogHeightFinrankDef x :=
  div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

section Growth

variable {f : CombinatoricsGraphPointsNs F d} {α : Fin 2 → F} {C : ℝ} (hd : 2 ≤ d)
  (h : ∀ x, d * primeSpectrumLogHeightFinrankDef x ≤ primeSpectrumLogHeightFinrankDef (f.apply x) + C)
include hd h

private theorem abelian_heights_le_lem_48 (m : ℕ) :
    2 * primeSpectrumLogHeightFinrankDef (f.zmodZmodDef_10 α m) ≤ primeSpectrumLogHeightFinrankDef (f.zmodZmodDef_10 α (m + 1)) + C := by
  rw [abelian_heights_eq_lem_1780]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [h (f.zmodZmodDef_10 α m), log_height_le_lem_62 (f.zmodZmodDef_10 α m)]

private theorem log_card_sum_le_lem_2 (N : ℕ) :
    ∑ m ∈ Finset.range N, primeSpectrumLogHeightFinrankDef (f.zmodZmodDef_10 α m) ≤
      primeSpectrumLogHeightFinrankDef (f.zmodZmodDef_10 α N) - primeSpectrumLogHeightFinrankDef (f.zmodZmodDef_10 α 0) + N * C := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith [abelian_heights_le_lem_48 hd h (α := α) N]

private theorem core_arithmetic_le_lem_2208 (m k : ℕ) :
    2 ^ k * (primeSpectrumLogHeightFinrankDef (f.zmodZmodDef_10 α m) - C) ≤ primeSpectrumLogHeightFinrankDef (f.zmodZmodDef_10 α (m + k)) - C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← add_assoc]
    linarith [abelian_heights_le_lem_48 hd h (α := α) (m + k)]

end Growth

private theorem polynomial_rings_le_lem_26 {G : ℕ → ℕ} (hpc : MatrixLinearStruct260 G) {g : ℕ} (hF : finrank ℚ F ≤ g)
    {f : CombinatoricsGraphPointsNs F d} {α : Fin 2 → F} (hα : ¬ f.IsAbelianHeightsExistsPred256 α) {C n : ℕ}
    (hn : ∀ m ≤ n, primeSpectrumLogHeightFinrankDef (f.zmodZmodDef_10 α m) ≤ C + 1) : n ≤ G (C + 1 + g) := by
  classical
  set S := (Finset.range (n + 1)).filter fun m => f.zmodZmodDef_10 α m 1 ≠ 0
  have hT : ((Finset.range (n + 1)).filter fun m => ¬ f.zmodZmodDef_10 α m 1 ≠ 0).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm k hk => ?_
    simp only [Finset.mem_filter, not_not] at hm hk
    exact abelian_heights_eq_lem_874 f hα hm.2 hk.2
  have hS := Finset.card_filter_add_card_filter_not (s := Finset.range (n + 1))
    (fun m => f.zmodZmodDef_10 α m 1 ≠ 0)
  have hinj : Set.InjOn (fun m => mvpoly_poly_finrank_eq_zero_lem (f.zmodZmodDef_10 α m)) S := fun m hm k hk artin_galois_eq_lem_782 =>
    abelian_heights_eq_lem_558 f hα (Finset.mem_filter.1 hm).2 (Finset.mem_filter.1 hk).2 artin_galois_eq_lem_782
  have hsub : (↑(S.image fun m => mvpoly_poly_finrank_eq_zero_lem (f.zmodZmodDef_10 α m)) : Set F) ⊆
      {x : F | ht x ≤ ((C + 1 + g : ℕ) : ℝ)} := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    simp only [S, Finset.mem_filter, Finset.mem_range] at hm
    simp only [Set.mem_ofPred_eq]
    rw [abelian_heights_eq_lem_1474 F _ hm.2]
    have := hn m (by omega)
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hcard := (Set.encard_le_encard hsub).trans (hpc (C + 1 + g) F (by omega))
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj] at hcard
  have := ENat.natCast_le_natCast.1 hcard
  rw [Finset.card_range] at hS
  change S.card + _ = n + 1 at hS
  omega

theorem abelian_heights_eq_lem_50 : IsAbelianHeightsEqPred442 := by
  intro G G' hGG' polynomial_rings_le_of_mvpoly_poly_lem_152 hpc g F _ _ d f α hF hd hf _ hα N
  have hG := hGG'.1
  have h_eq_hyp_1262 := polynomial_rings_le_of_mvpoly_poly_lem_152 g F d f (by omega) hf
  set K := G (G g + 1 + g)
  have h1 : G g ≤ G^[1] g := by simp
  have h0 : 1 ≤ G^[1] g := by
    have := hG.witt_subspace_le_lem_236 g
    rw [Function.iterate_one]
    omega
  have hK : K + 1 ≤ G' g := by
    have h2 : G g + 1 ≤ G^[2] g := hG.log_le_lem_14 h1 h0
    have h3 : G g + 1 + g ≤ G^[3] g := hG.log_le_lem_14 h2 (hG.core_arithmetic_le_lem_262 2 g)
    exact hGG'.le (hG.log_le_lem_14 (hG.abelian_heights_le_lem_2 h3) (hG.up h0 (by norm_num))) (by norm_num)
  have h_lt_hyp_240 : 1 < primeSpectrumLogHeightFinrankDef (f.zmodZmodDef_10 α (K + 1)) - G g := by
    by_contra hle
    refine absurd (polynomial_rings_le_lem_26 hpc hF hα (n := K + 1) (C := G g) fun m hm => ?_) (by omega)
    have deriv_coeff_nat_deg_le_lem_6 := core_arithmetic_le_lem_2208 hd h_eq_hyp_1262 (α := α) m (K + 1 - m)
    rw [Nat.add_sub_cancel' hm] at deriv_coeff_nat_deg_le_lem_6
    have matrix_linear_le_lem_796 : (1 : ℝ) ≤ 2 ^ (K + 1 - m) := one_le_pow₀ one_le_two
    nlinarith [log_height_le_lem_62 (f.zmodZmodDef_10 α m)]
  refine ⟨(log_card_sum_le_lem_2 hd h_eq_hyp_1262 N).trans ?_, fun hN => ?_⟩
  · have h_step_hyp_55322 : (G g : ℝ) ≤ G' g := by exact_mod_cast hGG'.le h1 (by norm_num)
    have := mul_le_mul_of_nonneg_left h_step_hyp_55322 (Nat.cast_nonneg (α := ℝ) N)
    linarith [log_height_le_lem_62 (f.zmodZmodDef_10 α         0)]
  · have deriv_coeff_nat_deg_le_lem_6 := core_arithmetic_le_lem_2208 hd h_eq_hyp_1262 (α := α) (K + 1) (N - (K + 1))
    rw [Nat.add_sub_cancel' (by omega)] at deriv_coeff_nat_deg_le_lem_6
    have h2 : (2 : ℝ) ^ (N - G' g) ≤ 2 ^ (N - (K + 1)) := pow_le_pow_right₀ one_le_two (by omega)
    have hpos : (0 : ℝ) < 2 ^ (N - (K + 1)) := by positivity
    have := mul_lt_mul_of_pos_left h_lt_hyp_240 hpos
    linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]

end Corollaries.AbelianHeightsNs156
