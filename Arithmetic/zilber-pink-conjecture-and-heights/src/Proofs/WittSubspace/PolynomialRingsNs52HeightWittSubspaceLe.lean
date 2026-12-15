import Proofs.WittSubspace.PolynomialRingsNs52PolynomialRingsNs1084
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.AbelianHeights.WittSubspaceNs60HeightFinrankLt70
import Proofs.WittSubspace.WittSubspaceNs60WittSubspaceLePart2

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60 Height
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

namespace WittSubspaceHeightNs2

def IsWittSubspaceLePred62 (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2

theorem abelian_heights_le_lem_614 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b ∧ x * y ≤ G^[max i j + 1] b :=
  ⟨hG.log_le_lem_14 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _)),
    hG.tensor_liouville_le_lem_8 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem witt_subspace_prop_lem_346 {γ ι ζ φ : Type} {𝒜 : CombinatoricsGraphNs30 γ ι ζ φ} {g g' : ℕ} (h : PolynomialRingsNs1084 g 𝒜) (hg : g ≤ g') :
    PolynomialRingsNs1084 g' 𝒜 :=
  ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 h.1 hg, ⟨h.2.1.1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 ((h.2.2.2 f).2 k) hg⟩⟩

section Height
variable {F : Type} [Field F] [NumberField F]

theorem abs_le_lem_162 (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, WittSubspaceWeightNs6.log_height_log_eq_zero_lem_2, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := WittSubspaceWeightNs6.log_height_le_lem_132 (x ^ i) x
    push_cast
    linarith

theorem log_sum_le_lem_168 (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, WittSubspaceWeightNs6.mvpoly_poly_sum_ne_zero_lem_2, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := WittSubspaceWeightNs6.log_le_lem_156 (∑ i ∈ Finset.range m, y i) (y m)
    linarith

theorem sum_le_of_mvpoly_poly_lem_6 {G : ℕ → ℕ} (hQ : IsSumLePred28 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 g P) (c : γ → F) (t : ι → F) {L : ℝ} (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (abelianHeightsDef_36 c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : QuotOfSize g (Sum.elim c t) (abelianHeightsDef_36 c t P) := by
    refine ⟨P, 1, hP, ⟨by simp, ?_⟩, by simp, ?_⟩
    · rw [support_one, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul]
      rfl
  have h := hQ g F (γ ⊕ ι) (Sum.elim c t) _ hq
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i, ht (c i) ≤ card γ * L := by
    calc ∑ i, ht (c i) ≤ ∑ _i : γ, L := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ l, ht (t l) ≤ card ι * L := by
    calc ∑ l, ht (t l) ≤ ∑ _l : ι, L := Finset.sum_le_sum fun l _ => ht' l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (abelianHeightsDef_36 c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_1506

theorem log_sum_le_of_mvpoly_poly_lem {G : ℕ → ℕ} (hQ : IsSumLePred28 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : PolynomialRingsNs1488 g P) (c : γ → F) (t : ι → F) (ϑ : F) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, ht (c i) ≤ L) (ht' : ∀ l, ht (t l) ≤ L) (val_fld_2606 : ht ϑ ≤ L) :
    ht (mvpolyPolyDef_1352 c t ϑ P) ≤ (g + 1) * (1 + G g * (1 + (card γ + card ι) * L) + g * L) := by
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  set B : ℝ := 1 + G g * (1 + (card γ + card ι) * L) + g * L with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold mvpolyPolyDef_1352
  rw [Polynomial.eval₂_eq_sum_range]
  have h_abs_hyp_36 : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (abelianHeightsDef_36 c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := WittSubspaceWeightNs6.log_height_le_lem_132 (abelianHeightsDef_36 c t (P.coeff i)) (ϑ ^ i)
    have h2 := abs_le_lem_162 ϑ i
    have h3 := sum_le_of_mvpoly_poly_lem_6 hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold AbcStatement.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have IsPolyCoeffNatDegLePred6 : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), abelianHeightsDef_36 c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (abelianHeightsDef_36 c t (P.coeff i) * ϑ ^ i)) :=
        log_sum_le_lem_168 _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum h_abs_hyp_36
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right IsPolyCoeffNatDegLePred6 hB0

theorem witt_subspace_le_of_mvpoly_poly_lem_22 {G : ℕ → ℕ} (hQ : IsSumLePred28 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : PolynomialRingsNs1488 g P) (hD : Bounded2 g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (matrix_eq_zero_lem_168 : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J) (val_fld_2606 : ht ϑ ≤ (g + 1) * J) :
    ht (mvpolyPolyDef_1352 c t ϑ P / abelianHeightsDef_36 c t D) ≤ IsWittSubspaceLePred62 G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := log_sum_le_of_mvpoly_poly_lem hQ hP c t ϑ hL hc ht' val_fld_2606
  have h2 := sum_le_of_mvpoly_poly_lem_6 hQ hD c t hc ht'
  have h3 := WittSubspaceWeightNs6.log_height_le_lem_150 (mvpolyPolyDef_1352 c t ϑ P) (abelianHeightsDef_36 c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) := mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 h_ne_zero_hyp_1506
    linarith
  have core_arithmetic_eq_lem_23628 : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 (by positivity : (0 : ℝ) ≤ g + 1)
  unfold IsWittSubspaceLePred62
  push_cast
  nlinarith

end Height

end WittSubspaceHeightNs2

open WittSubspaceHeightNs2 WittSubspaceWeightNs6 in
theorem polynomial_rings_eq_lem_3074 : WittSubspaceHeightNs2 := by
  intro denominator G G' hGG' computable_eq_lem_998 merge mvpolyPolyDef_368 input h_step_hyp_34756 quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C0 r hW hn h_step_hyp_44322 h_step_hyp_44314 hsize hcover hδ val_fld_5594 hr
  classical
  have hG := hGG'.1
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := finrank_lt_lem_84
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have h_eq_hyp_9244 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have prop_fld_1244 : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hr0 : 0 < r := by
    by_contra h
    have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g := by rw [Fintype.card_sum]; omega
  have hnk : n * k ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨den, cof, num, h_step_hyp_6708, h_step_hyp_32674, h_step_hyp_42096, hpres⟩ := mvpolyPolyDef_368 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + g * g) hW
    (by omega) (witt_subspace_prop_lem_346 hcover (by omega))
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G (g + g * g) + g) den cof num hn hW hpres (by omega)
    (witt_subspace_prop_lem_346 hcover (by omega)) (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_6708 (by omega)) (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_32674 (by omega))
    (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_step_hyp_42096 l) (by omega))
  obtain ⟨MatrixLinearNs942, h_eq_hyp_5310⟩ : ∃ MatrixLinearNs942 : ℕ, MatrixLinearNs942 = IsWittSubspaceLePred62 G g := ⟨_, rfl⟩
  obtain ⟨MatrixLinearNs1586, h_step_hyp_3968, h_eq_hyp_1912⟩ := merge ζ φ d (n * k) (MatrixLinearNs942 + g * g + g) (MatrixLinearNs942 : ℝ) (by omega)
    (by exact_mod_cast (show MatrixLinearNs942 ≤ MatrixLinearNs942 + g * g + g by omega))
  obtain ⟨km, artin_galois_eq_lem_8704⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + MatrixLinearNs1586 + (g + 1) ^ 4 := ⟨_, rfl⟩
  have matrix_linear_eq_lem_5466 : d ≤ g := by omega
  have h_step_hyp_20286 : card (σ ⊕ ν) ≤ g := by omega
  have h_le_hyp_6776 : 2 * g * g * g + g * g + 2 * g + 1 ≤ (g + 1) ^ 4 := by ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), Nat.zero_le g]
  have hdc : 2 * d * card (σ ⊕ ν) * g ≤ 2 * g * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl matrix_linear_eq_lem_5466) h_step_hyp_20286) le_rfl
  have h_ne_hyp_162 : d * card γ ≤ g * g := Nat.mul_le_mul matrix_linear_eq_lem_5466 (by omega)
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have h_le_hyp_916 : k + 1 ≤ km := by omega
  have h_lt_hyp_722 : 0 < km := by omega
  have h_le_hyp_13218 : (MatrixLinearNs1586 : ℝ) ≤ km := by exact_mod_cast (show MatrixLinearNs1586 ≤ km by omega)
  have det_ne_zero_fld : 2 * d * card (σ ⊕ ν) * (g : ℝ) ≤ km := by exact_mod_cast (show 2 * d * card (σ ⊕ ν) * g ≤ km by omega)
  have h_card_le_hyp_420 : (d : ℝ) * card γ ≤ km := by exact_mod_cast (show d * card γ ≤ km by omega)
  have h_le_hyp_3980 : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have h_lt_hyp_1962 : (0 : ℝ) < km := by exact_mod_cast h_lt_hyp_722
  have h_step_hyp_55174 : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ h_lt_hyp_1962 two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right h_le_hyp_3980 prop_fld_1244.le, hδ]
  obtain ⟨polynomialRingsDef_390, h_le_hyp_15442⟩ : ∃ polynomialRingsDef_390 : ℕ, polynomialRingsDef_390 = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have h_step_hyp_21298 : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_le_hyp_9642 : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨h_step_hyp_35240, h_le_hyp_9262, h_step_hyp_3164⟩ := computable_eq_lem_998 (Option γ) (WittSubspaceNs64 (σ ⊕ ν) φ) (WittSubspaceStruct6 ζ φ) (Option σ) den num
    WittSubspaceNs64.wittSubspaceDef_16 (.inr (.inr 0)) n km d e polynomialRingsDef_390 r hn h_lt_hyp_722
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      linarith)
    (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_6708 (by omega)) (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_step_hyp_42096 l) (by omega))
    (by
      have : (g : ℝ) ≤ polynomialRingsDef_390 := by exact_mod_cast (show g ≤ polynomialRingsDef_390 by omega)
      nlinarith only [mul_le_mul_of_nonneg_right this hr0.le, hr])
  have h_lt_hyp_798 : 0 < h_step_hyp_35240 := by
    by_contra h
    have : (G polynomialRingsDef_390 : ℝ) * h_step_hyp_35240 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith only [h_le_hyp_9262, this]
  obtain ⟨IsCoreArithmeticExistsPred468, h_lt_hyp_894⟩ : ∃ IsCoreArithmeticExistsPred468 : ℝ,
      IsCoreArithmeticExistsPred468 = min 1 (min (h_step_hyp_35240 / (2 * d * card γ + 1)) (δ / (2 * (d + 1) * MatrixLinearNs1586 + 1))) := ⟨_, rfl⟩
  have h_lt_hyp_950 : 0 < IsCoreArithmeticExistsPred468 := by rw [h_lt_hyp_894]; positivity
  have h_le_hyp_13988 : IsCoreArithmeticExistsPred468 ≤ 1 := by rw [h_lt_hyp_894]; exact min_le_left _ _
  have h_le_hyp_316 : IsCoreArithmeticExistsPred468 ≤ h_step_hyp_35240 / (2 * d * card γ + 1) := by
    rw [h_lt_hyp_894]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h_le_hyp_6010 : IsCoreArithmeticExistsPred468 ≤ δ / (2 * (d + 1) * MatrixLinearNs1586 + 1) := by
    rw [h_lt_hyp_894]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h_ne_zero_hyp_1938 : (0 : ℝ) < 2 * d * card γ + 1 := by positivity
  have h_lt_hyp_1470 : (0 : ℝ) < 2 * (d + 1) * MatrixLinearNs1586 + 1 := by positivity
  have h_card_le_hyp_18 : 2 * d * card γ * IsCoreArithmeticExistsPred468 ≤ h_step_hyp_35240 := by
    have := (le_div_iff₀ h_ne_zero_hyp_1938).mp h_le_hyp_316
    linear_combination this + h_lt_hyp_950.le
  have h_le_hyp_186 : ((d : ℝ) + 1) * MatrixLinearNs1586 * IsCoreArithmeticExistsPred468 ≤ δ / 2 := by
    have := (le_div_iff₀ h_lt_hyp_1470).mp h_le_hyp_6010
    linear_combination this / 2 + h_lt_hyp_950.le / 2
  have h_le_hyp_6354 : 1 ≤ (G' g : ℝ) * IsCoreArithmeticExistsPred468 := by
    obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (2 * d * card γ + 1) * G polynomialRingsDef_390 + (2 * (d + 1) * MatrixLinearNs1586 + 1) * g + 1 := ⟨_, rfl⟩
    have convexMeasureDef_642 : g ≤ G^[0] g := le_rfl
    have prop_fld_1360 : G g ≤ G^[1] g := le_rfl
    have l1 : g + 1 ≤ G^[1] g := by have := hG.witt_subspace_le_lem_236 g; show g + 1 ≤ G g; omega
    have h_step_hyp_9674 : 1 ≤ G^[1] g := by have := hG.witt_subspace_le_lem_236 g; show 1 ≤ G g; omega
    have h_le_hyp_9598 : 2 ≤ G^[1] g := by have := hG.witt_subspace_le_lem_236 g; show 2 ≤ G g; omega
    have h_le_hyp_12616 : 4 ≤ G^[1] g := by
      show 4 ≤ G g
      have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have := hG.2 g
      omega
    have h_le_hyp_10962 : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)
    have ld : d ≤ G^[0] g := matrix_linear_eq_lem_5466
    have h_le_hyp_6092 : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have matrix_linear_eq_lem_7214 : d + 1 ≤ G^[1] g := by omega
    have sq := hG.artin_galois_le_of_nat_deg_lem l1 h_le_hyp_9598
    have core_arithmetic_exists_lem_1208 := hG.artin_galois_le_of_nat_deg_lem l1 h_le_hyp_12616
    have a1 := (abelian_heights_le_lem_614 hG prop_fld_1360 sq).2
    have a2 := (abelian_heights_le_lem_614 hG convexMeasureDef_642 l1).2
    have a3 := (abelian_heights_le_lem_614 hG h_step_hyp_9674 a1).1
    have polynomial_rings_le_lem_1128 := (abelian_heights_le_lem_614 hG a3 a2).1
    have polynomial_rings_le_lem_1056 := (abelian_heights_le_lem_614 hG l1 polynomial_rings_le_lem_1128).2
    have polynomial_rings_exists_lem_148 := (le_of_eq h_eq_hyp_5310).trans (abelian_heights_le_lem_614 hG polynomial_rings_le_lem_1056 a1).1
    have mvpoly_poly_eq_lem_1986 := (abelian_heights_le_lem_614 hG convexMeasureDef_642 convexMeasureDef_642).2
    have polynomial_rings_eq_lem_3516 := (abelian_heights_le_lem_614 hG (abelian_heights_le_lem_614 hG polynomial_rings_exists_lem_148 mvpoly_poly_eq_lem_1986).1 convexMeasureDef_642).1
    have nm := h_step_hyp_3968.trans (hG.abelian_heights_le_lem_2 polynomial_rings_eq_lem_3516)
    have c2 := hG.abelian_heights_le_lem_2 (abelian_heights_le_lem_614 hG convexMeasureDef_642 mvpoly_poly_eq_lem_1986).1
    have combinatoricsGraphDef_634 := hG.abelian_heights_le_lem_2 (abelian_heights_le_lem_614 hG c2 convexMeasureDef_642).1
    have h_eq_hyp_3716 := (le_of_eq artin_galois_eq_lem_8704).trans (abelian_heights_le_lem_614 hG (abelian_heights_le_lem_614 hG combinatoricsGraphDef_634 nm).1 core_arithmetic_exists_lem_1208).1
    have h_eq_hyp_4216 := (le_of_eq h_le_hyp_15442).trans (abelian_heights_le_lem_614 hG (abelian_heights_le_lem_614 hG h_eq_hyp_3716 c2).1 (abelian_heights_le_lem_614 hG h_le_hyp_10962 sq).2).1
    have f1 := hG.abelian_heights_le_lem_2 h_eq_hyp_4216
    have matrix_linear_le_lem_2088 := (abelian_heights_le_lem_614 hG (abelian_heights_le_lem_614 hG (abelian_heights_le_lem_614 hG h_le_hyp_9598 ld).2 h_le_hyp_6092).2 h_step_hyp_9674).1
    have matrix_linear_lt_lem_352 := (abelian_heights_le_lem_614 hG matrix_linear_le_lem_2088 f1).2
    have matrix_linear_eq_lem_1684 := (abelian_heights_le_lem_614 hG (abelian_heights_le_lem_614 hG (abelian_heights_le_lem_614 hG h_le_hyp_9598 matrix_linear_eq_lem_7214).2 nm).2 h_step_hyp_9674).1
    have t10 := (abelian_heights_le_lem_614 hG (abelian_heights_le_lem_614 hG matrix_linear_lt_lem_352 (abelian_heights_le_lem_614 hG matrix_linear_eq_lem_1684 convexMeasureDef_642).2).1 h_step_hyp_9674).1
    have h_step_hyp_47444 : T ≤ G' g := hGG'.le ((le_of_eq hT).trans t10) (by decide)
    have hTR : (T : ℝ) = (2 * d * card γ + 1) * G polynomialRingsDef_390 + (2 * (d + 1) * MatrixLinearNs1586 + 1) * g + 1 := by rw [hT]; push_cast; ring
    have h_le_hyp_8548 : (0 : ℝ) ≤ G polynomialRingsDef_390 := Nat.cast_nonneg _
    have val_fld_4070 : (0 : ℝ) ≤ MatrixLinearNs1586 := Nat.cast_nonneg _
    have val_fld_5822 : 1 ≤ (T : ℝ) * IsCoreArithmeticExistsPred468 := by
      rw [h_lt_hyp_894, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (2 * d * card γ + 1) * G polynomialRingsDef_390 + (2 * (d + 1) * MatrixLinearNs1586 + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ h_ne_zero_hyp_1938, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left h_le_hyp_9262 h_ne_zero_hyp_1938.le
        have h2 : (0 : ℝ) ≤ ((2 * (d + 1) * MatrixLinearNs1586 + 1) * g + 1) * h_step_hyp_35240 := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ h_lt_hyp_1470, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ h_lt_hyp_1470.le
        have h2 : (0 : ℝ) ≤ ((2 * d * card γ + 1) * G polynomialRingsDef_390 + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact val_fld_5822.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_47444) h_lt_hyp_950.le)
  refine ⟨IsCoreArithmeticExistsPred468, h_le_hyp_6354, ?_⟩
  intro F _ _ hd J c t ϑ a b hdisc hI hc h_ne_hyp_304 val_fld_2606 hD witt_subspace_prop_of_mvpoly_poly_lem_138 hβ hfin hinf horder
  have h_le_hyp_5180 : discrLogAbsDef_6 F ≤ IsCoreArithmeticExistsPred468 * J := hdisc
  have h_le_hyp_2258 : 1 ≤ discrLogAbsDef_6 F := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).1
  have h_lt_hyp_1466 : 0 < J := by
    by_contra h
    have : IsCoreArithmeticExistsPred468 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_lt_hyp_950.le (not_lt.mp h)
    linarith only [this, h_le_hyp_5180, h_le_hyp_2258]
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left h_lt_hyp_1466.le h_le_hyp_13988
    linarith only [this, h_le_hyp_5180, h_le_hyp_2258]
  have h_le_hyp_554 : discrLogAbsDef_6 F ≤ J := h_le_hyp_5180.trans (mul_le_of_le_one_left h_lt_hyp_1466.le h_le_hyp_13988)
  have h_step_hyp_46088 : ∀ x : 𝓞 F, 0 ≤ logHeightFinrankDef_2 x := fun x => ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x 0).2.2.2.1
  have h_step_hyp_32622 : ∀ m : ℤ, logHeightFinrankDef_2 (m : 𝓞 F) = artinGaloisDef m := fun m => ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have h_step_hyp_36114 : (0 : ℝ) ≤ g * J := by positivity
  have h_abs_le_hyp_124 : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right val_fld_5594 h_lt_hyp_1466.le
  have h_le_hyp_7098 : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [h_lt_hyp_1466]
  have prop_fld_2202 : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by
    have := mul_le_mul_of_nonneg_right h_le_hyp_13988 h_lt_hyp_1466.le
    linarith only [hc i, this, h_step_hyp_36114]
  have h_step_hyp_16722 : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (h_ne_hyp_304 l).trans (h_abs_le_hyp_124.trans h_le_hyp_7098)
  have h_le_hyp_12176 : ht ϑ ≤ (g + 1) * J := val_fld_2606.trans (h_abs_le_hyp_124.trans h_le_hyp_7098)
  have hz : ∀ f i, ht (mvpolyPolyDef_1352 c t ϑ (𝒜.z f i) / abelianHeightsDef_36 c t 𝒜.D) ≤ (MatrixLinearNs942 : ℝ) * J := fun f i => by
    rw [h_eq_hyp_5310]; exact witt_subspace_le_of_mvpoly_poly_lem_22 quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ prop_fld_2202 h_step_hyp_16722 h_le_hyp_12176
  have h_step_hyp_19736 : ∀ f, mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D ≠ 0 ∧
      ht (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) ≤ (MatrixLinearNs942 : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [h_eq_hyp_5310]; exact witt_subspace_le_of_mvpoly_poly_lem_22 quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ prop_fld_2202 h_step_hyp_16722 h_le_hyp_12176⟩
  obtain ⟨ArtinGaloisNs452, absDef_186, h_step_hyp_56140, h_step_hyp_24528, hyc⟩ := denominator F γ c
  obtain ⟨PolynomialRingsNs1072, convex_measure_eq_lem_4552, h_step_hyp_47576, h_step_hyp_15816, polynomial_rings_le_lem_1006⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (IsCoreArithmeticExistsPred468 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, IsCoreArithmeticExistsPred468 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J := Finset.sum_le_sum fun l _ => (h_ne_hyp_304 l).trans h_abs_le_hyp_124
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_log_le_hyp_410 : Real.log ArtinGaloisNs452 ≤ d * (Fintype.card γ * (IsCoreArithmeticExistsPred468 * J)) := by
    rw [← hdR]; exact h_step_hyp_24528.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have h_step_hyp_27478 : ∀ g, logHeightFinrankDef_2 (absDef_186 g) ≤ 2 * d * (Fintype.card γ * (IsCoreArithmeticExistsPred468 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have h_log_le_hyp_908 : Real.log PolynomialRingsNs1072 ≤ d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := by
    rw [← hdR]; exact h_step_hyp_15816.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have h_step_hyp_40762 : ∀ l, logHeightFinrankDef_2 (convex_measure_eq_lem_4552 l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (polynomial_rings_le_lem_1006 l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have h_step_hyp_16640 : logHeightFinrankDef_2 (ArtinGaloisNs452 : 𝓞 F) = Real.log ArtinGaloisNs452 := by
    rw [← log_abs_eq_lem_2 ArtinGaloisNs452 h_step_hyp_56140, ← h_step_hyp_32622]; norm_cast
  have h_step_hyp_54780 : logHeightFinrankDef_2 (PolynomialRingsNs1072 : 𝓞 F) = Real.log PolynomialRingsNs1072 := by
    rw [← log_abs_eq_lem_2 PolynomialRingsNs1072 h_step_hyp_47576, ← h_step_hyp_32622]; norm_cast
  have h_step_hyp_45688 : 2 * d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right det_ne_zero_fld h_lt_hyp_1466.le
    linarith only [this]
  obtain ⟨nn, ww, polynomialRingsDef_766, gg, U, M, μ, h_lt_hyp_1802, h_step_hyp_44584, h_step_hyp_41738, hyg, h_norm_lt_hyp_24, h_step_hyp_62558, h_le_hyp_6554, h_le_hyp_5316, prop_fld_1538, h_step_hyp_33772, h_step_hyp_31348, hS0, coreArithmeticDef_2274, hnorm⟩ :=
    h_eq_hyp_1912 F hd J (fun f i => mvpolyPolyDef_1352 c t ϑ (𝒜.z f i) / abelianHeightsDef_36 c t 𝒜.D)
      (fun f => mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) a b h_le_hyp_554 hz h_step_hyp_19736 hfin hinf
  obtain ⟨linear_recurrence_eq_lem_96, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_lt_hyp_468 : 0 ≤ h_lt_hyp_1802 := (h_step_hyp_46088 _).trans (h_step_hyp_41738 linear_recurrence_eq_lem_96 true).2.1
  have h_le_hyp_13360 : 0 ≤ h_step_hyp_44584 := (h_step_hyp_46088 _).trans (hyg linear_recurrence_eq_lem_96).1
  let x : WittSubspaceNs64 (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (PolynomialRingsNs1072 : 𝓞 F) convex_measure_eq_lem_4552)
    (Sum.elim (fun q => if q.2 = 2 then polynomialRingsDef_766 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : WittSubspaceStruct6 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let submoduleDef_176 : WittSubspaceNs64 (σ ⊕ ν) φ ⊕ WittSubspaceStruct6 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (ArtinGaloisNs452 : 𝓞 F) absDef_186
  let τ : WittSubspaceNs64 (σ ⊕ ν) φ ⊕ WittSubspaceStruct6 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then h_step_hyp_44584 / J else if q.2 = 3 then (km : ℝ) else h_lt_hyp_1802 / J)
        (fun j => if j = 0 then (km : ℝ) else logHeightFinrankDef_2 M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_lt_hyp_1802 / J)
  have hxd : ∀ f s, x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = polynomialRingsDef_766 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      show algebraMap (𝓞 F) F (absDef_186 g) = algebraMap (𝓞 F) F (ArtinGaloisNs452 : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      show algebraMap (𝓞 F) F (convex_measure_eq_lem_4552 l) = algebraMap (𝓞 F) F (PolynomialRingsNs1072 : 𝓞 F) * t l
      rw [map_natCast]; exact (polynomial_rings_le_lem_1006 l).1) witt_subspace_prop_of_mvpoly_poly_lem_138
  dsimp only at hP
  obtain ⟨h_step_hyp_15726, -, h_step_hyp_18180⟩ := hP
  have h_step_hyp_20798 := fun j s => sum_prod_eq_lem_186 (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (abelianHeightsDef_36 c t 𝒜.D)
    (fun f => mvpolyPolyDef_1352 c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) ^ (n * k)
      / (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) =
      ∑ f, (polynomialRingsDef_766 f : F) * nn f true ^ (n * k) / (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have val_fld_3972 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f false)) ^ (n * k)
      / (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ f, mvpolyPolyDef_1352 c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have coeff_ne_zero_of_val_lem : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (abelianHeightsDef_36 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_step_hyp_15726.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem (Nat.cast_ne_zero.mpr h_step_hyp_56140.ne'))
    · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem (Nat.cast_ne_zero.mpr h_step_hyp_47576.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem (h_step_hyp_41738 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem h_le_hyp_6554)
      · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem prop_fld_1538)
    · rw [h_step_hyp_20798, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero mvpoly_poly_tot_deg_le_lem_206 hS0)
  have hden : algebraMap (𝓞 F) F (abelianHeightsDef_36 c' x den) =
      abelianHeightsDef_36 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := abelian_heights_eq_of_mvpoly_poly_lem_82 _ _ _
  have hrel := (h_step_hyp_18180 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show abelianHeightsDef_36 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (mvpolyPolyDef_1352 c t ϑ (𝒜.z f i) / abelianHeightsDef_36 c t 𝒜.D) := ((h_step_hyp_41738 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_step_hyp_20798, h_step_hyp_20798, hS, val_fld_3972]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, mvpolyPolyDef_1352 c t ϑ (𝒜.β f)) * coreArithmeticDef_2274⟩
  have h_le_hyp_380 : (MatrixLinearNs1586 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right h_le_hyp_13218 h_lt_hyp_1466.le
  have h_step_hyp_17692 : 2 * ((d : ℝ) * (Fintype.card γ * (IsCoreArithmeticExistsPred468 * J))) ≤ h_step_hyp_35240 * J := by
    have := mul_le_mul_of_nonneg_right h_card_le_hyp_18 h_lt_hyp_1466.le
    linear_combination this
  have h_le_hyp_9090 : 0 ≤ (d : ℝ) * (Fintype.card γ * (IsCoreArithmeticExistsPred468 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := by positivity
  have matrix_linear_exists_lem_288 : PolynomialRingsNs2298 den num km h_step_hyp_35240 J c' submoduleDef_176 τ (ArtinGaloisNs452 : ℤ) := by
    refine ⟨h_le_hyp_5180.trans (mul_le_mul_of_nonneg_right ?_ h_lt_hyp_1466.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : IsCoreArithmeticExistsPred468 ≤ h_step_hyp_35240 := h_le_hyp_316.trans (div_le_self h_lt_hyp_798.le (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        show logHeightFinrankDef_2 (ArtinGaloisNs452 : 𝓞 F) ≤ h_step_hyp_35240 * J
        rw [h_step_hyp_16640]
        linear_combination h_log_le_hyp_410 + h_le_hyp_9090 + h_step_hyp_17692
      | some g =>
        show logHeightFinrankDef_2 (absDef_186 g) ≤ h_step_hyp_35240 * J
        linear_combination h_step_hyp_27478 g + h_step_hyp_17692
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show logHeightFinrankDef_2 (PolynomialRingsNs1072 : 𝓞 F) ≤ km * J
          rw [h_step_hyp_54780]
          linear_combination h_log_le_hyp_908 + hpost + h_step_hyp_45688
        | some l =>
          exact ⟨(h_step_hyp_40762 l).trans h_step_hyp_45688, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · show logHeightFinrankDef_2 (nn f false) ≤ h_lt_hyp_1802 / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact (h_step_hyp_41738 f false).2.1
          · show h_lt_hyp_1802 / J ≤ km
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_norm_lt_hyp_24.trans h_le_hyp_380
        · refine ⟨?_, ?_⟩
          · show logHeightFinrankDef_2 (nn f true) ≤ h_lt_hyp_1802 / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact (h_step_hyp_41738 f true).2.1
          · show h_lt_hyp_1802 / J ≤ km
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_norm_lt_hyp_24.trans h_le_hyp_380
        · refine ⟨?_, ?_⟩
          · show logHeightFinrankDef_2 (polynomialRingsDef_766 f) ≤ h_step_hyp_44584 / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact (hyg f).1
          · show h_step_hyp_44584 / J ≤ km
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_step_hyp_62558.trans h_le_hyp_380
        · refine ⟨?_, le_rfl⟩
          show logHeightFinrankDef_2 (gg f) ≤ km * J
          exact (hyg f).2.trans h_le_hyp_380
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show logHeightFinrankDef_2 U ≤ km * J
          exact h_le_hyp_5316.trans h_le_hyp_380
        · refine ⟨?_, ?_⟩
          · show logHeightFinrankDef_2 M ≤ logHeightFinrankDef_2 M / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']
          · show logHeightFinrankDef_2 M / J ≤ km
            rw [div_le_iff₀ h_lt_hyp_1466]
            exact (h_step_hyp_33772.trans (mul_le_mul_of_nonneg_left h_le_hyp_554 (Nat.cast_nonneg MatrixLinearNs1586))).trans h_le_hyp_380
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show logHeightFinrankDef_2 μ ≤ km * J
          exact h_step_hyp_31348.trans h_le_hyp_380
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show logHeightFinrankDef_2 (ww f s i) ≤ h_lt_hyp_1802 / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact ((h_step_hyp_41738 f s).2.2 i).2
          · show h_lt_hyp_1802 / J ≤ km
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_norm_lt_hyp_24.trans h_le_hyp_380
    · intro h0
      have h_deriv_hyp_28 : abelianHeightsDef_36 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h_deriv_hyp_28, map_zero])
    · intro l
      show abelianHeightsDef_36 c' x den * w' l = abelianHeightsDef_36 c' x (num l)
      apply inj
      rw [map_mul, hden, abelian_heights_eq_of_mvpoly_poly_lem_82]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr h_step_hyp_56140.ne', ?_⟩
      rw [log_abs_eq_lem_2 ArtinGaloisNs452 h_step_hyp_56140]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h_lt_hyp_1466.le h_le_hyp_13988)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right h_card_le_hyp_420 h_lt_hyp_1466.le
      linear_combination h_log_le_hyp_410 + h1 + h2
  have h_le_hyp_14758 : 0 ≤ logHeightFinrankDef_2 M / J + h_step_hyp_44584 / J + ((n * k : ℕ) : ℝ) * (h_lt_hyp_1802 / J) := by
    have := h_step_hyp_46088 M
    positivity
  have h_step_hyp_36638 : ((d : ℝ) * (logHeightFinrankDef_2 M / J + h_step_hyp_44584 / J + ((n * k : ℕ) : ℝ) * (h_lt_hyp_1802 / J)) + 1 / km) * J ≤
      artinGaloisDef (Algebra.norm ℤ (submoduleDef_176 (.inl (.inr (.inr 0))))) := by
    show _ ≤ artinGaloisDef (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (logHeightFinrankDef_2 M / J + h_step_hyp_44584 / J + ((n * k : ℕ) : ℝ) * (h_lt_hyp_1802 / J)) + 1 / km) * J =
        d * logHeightFinrankDef_2 M + d * (h_step_hyp_44584 + ((n * k : ℕ) : ℝ) * h_lt_hyp_1802) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * logHeightFinrankDef_2 M ≤ d * (MatrixLinearNs1586 * discrLogAbsDef_6 F) := mul_le_mul_of_nonneg_left h_step_hyp_33772 (Nat.cast_nonneg d)
    have h_le_hyp_15134 : ((d : ℝ) + 1) * MatrixLinearNs1586 * discrLogAbsDef_6 F ≤ ((d : ℝ) + 1) * MatrixLinearNs1586 * (IsCoreArithmeticExistsPred468 * J) :=
      mul_le_mul_of_nonneg_left h_le_hyp_5180 (by positivity)
    have h_c : ((d : ℝ) + 1) * MatrixLinearNs1586 * IsCoreArithmeticExistsPred468 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_le_hyp_186 h_lt_hyp_1466.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_step_hyp_55174 h_lt_hyp_1466.le
    linear_combination hnorm + horder + h_a + h_le_hyp_15134 + h_c + h_e
  have sumDef_588 : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (ArtinGaloisNs452 : ℤ) → ∀ s : 𝓞 F →+* WittVector p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p),
      AbelianHeightsStateNs p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) WittSubspaceNs64.wittSubspaceDef_16 (.inr (.inr 0)) τ
        (logHeightFinrankDef_2 M / J + h_step_hyp_44584 / J + ((n * k : ℕ) : ℝ) * (h_lt_hyp_1802 / J)) e km := by
    intro p _ hp h_dvd_hyp_62 s
    have h_dvd_hyp_114 : ¬ p ∣ ArtinGaloisNs452 := fun h => h_dvd_hyp_62 (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (ArtinGaloisNs452 : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (ArtinGaloisNs452 : WittVector p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)).coeff 0 =
          WittVector.constantCoeff (ArtinGaloisNs452 : WittVector p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => h_dvd_hyp_114 ((CharP.cast_eq_zero_iff (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) p ArtinGaloisNs452).mp h0)
    have hu : s (ArtinGaloisNs452 : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_exists_hyp_278 := abelian_heights_eq_of_mvpoly_poly_lem_4 hI ArtinGaloisNs452 absDef_186 (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, infPlaceFinPlaceDiscrDef, h_step_hyp_48972, h_log_abs_mem_hyp, hQ⟩ := h_step_hyp_44314 p (by omega) _ h_exists_hyp_278
    have h_step_hyp_42952 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (absDef_186 g)) := fun g => by
      show s (absDef_186 g) = s (ArtinGaloisNs452 : 𝓞 F) * (↑hsN.unit⁻¹ * s (absDef_186 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) ≤ h_lt_hyp_1802 / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ h_step_hyp_44584 / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ h_lt_hyp_1802 / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ h_step_hyp_42952 m Q A R h infPlaceFinPlaceDiscrDef h_step_hyp_48972 h_log_abs_mem_hyp hQ τ (h_lt_hyp_1802 / J) (h_step_hyp_44584 / J) (div_nonneg h_lt_hyp_468 h_lt_hyp_1466.le) hτ km hkk'
  have sumDef_264 := h_step_hyp_3164 F hd J _ c' submoduleDef_176 τ (ArtinGaloisNs452 : ℤ) matrix_linear_exists_lem_288 h_le_hyp_14758 h_step_hyp_36638 sumDef_588
  exact abelian_heights_prop_lem_234 witt_subspace_eq_of_mvpoly_poly_lem_350 _ (PolynomialRingsNs1072 : 𝓞 F) (Nat.cast_ne_zero.mpr h_step_hyp_47576.ne') (fun l => convex_measure_eq_lem_4552 (.inl l))
    (fun l => t (.inl l)) rfl (fun l => rfl) (fun l => by rw [map_natCast]; exact (polynomial_rings_le_lem_1006 (.inl l)).1) sumDef_264

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
