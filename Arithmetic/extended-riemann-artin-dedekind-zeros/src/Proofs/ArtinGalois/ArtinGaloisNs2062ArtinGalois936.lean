module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois166
public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart13
public import Proofs.ArtinGalois.SchemesCurvesNs564SumMem1200
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13
public import Proofs.ConvexMeasure.ArtinGaloisNs2062ConvexMeasureLt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2062
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]



open Classical in
def artinGaloisDef_936 (E : SchemesCurvesNs564 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : ConvexMeasureNs1294 L :=
  fun τ j k => if (τ, j) = V then 0 else E.IsArtinGaloisLtPred38 σ r τ j k

open Classical in
def IsArtinGaloisNeZeroPred24 (E : SchemesCurvesNs564 L) (F : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : ArtinGaloisNs950 L :=
  fun τ j => if j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) = (τ, j) ∧ (τ, j) ≠ V then F else 0

theorem artin_galois_eq_lem_5468 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → ArtinGaloisNs950 L} {n m F : ℕ} {Λ : ℝ}
    {q : ℕ} [NeZero q] {a : ι} {τ : L ≃ₐ[ℚ] L} {i : ℕ} (hI : E.ArtinGaloisStruct502 f n m F Λ) (matrix_eq_lem_2288 : f a τ i ≠ 0)
    (hq : ConvexMeasureNs1540 E.w E.sc m q) :
    E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (E.artinGaloisDef_1282 (sumDef_508 f)) F) =
        E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred86 (E.artinGaloisDef_1282 (sumDef_508 f) (E.IsLogExpLePred8 (τ, i))) F (E.IsLogExpLePred8 (τ, i))) +
          E.convex_measure_ne_zero_lem_166 (artinGaloisDef_936 E (E.artinGaloisDef_1282 (sumDef_508 f)) F (E.IsLogExpLePred8 (τ, i))) ∧
      E.ArtinGaloisNs1154 m (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred86 (E.artinGaloisDef_1282 (sumDef_508 f) (E.IsLogExpLePred8 (τ, i))) F (E.IsLogExpLePred8 (τ, i)))) q ∧
      E.ArtinGaloisNs1154 m (E.convex_measure_ne_zero_lem_166 (artinGaloisDef_936 E (E.artinGaloisDef_1282 (sumDef_508 f)) F (E.IsLogExpLePred8 (τ, i)))) q ∧
      E.ArtinGaloisNs1154 m (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (E.artinGaloisDef_1282 (sumDef_508 f)) F)) q ∧
      E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i (f a τ i))) q ∧
      (∀ τ' j μ, E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred86 (E.artinGaloisDef_1282 (sumDef_508 f) (E.IsLogExpLePred8 (τ, i))) F (E.IsLogExpLePred8 (τ, i))) τ' j μ ≤
        E.IsSubmoduleIffPred (artinGaloisDef_1080 (E.IsLogExpLePred8 (τ, i)).1 (E.IsLogExpLePred8 (τ, i)).2 F) τ' j μ) ∧
      (∀ τ' j μ, E.convex_measure_ne_zero_lem_166 (artinGaloisDef_936 E (E.artinGaloisDef_1282 (sumDef_508 f)) F (E.IsLogExpLePred8 (τ, i))) τ' j μ ≤
        E.IsSubmoduleIffPred (IsArtinGaloisNeZeroPred24 E F (E.IsLogExpLePred8 (τ, i))) τ' j μ) ∧
      (∀ τ' j, artinGaloisDef_1080 (E.IsLogExpLePred8 (τ, i)).1 (E.IsLogExpLePred8 (τ, i)).2 F τ' j ≤ m) ∧
      (∀ τ' j, IsArtinGaloisNeZeroPred24 E F (E.IsLogExpLePred8 (τ, i)) τ' j ≤ m) ∧
      E.IsArtinGaloisNeZeroPred16 (artinGaloisDef_1080 (E.IsLogExpLePred8 (τ, i)).1 (E.IsLogExpLePred8 (τ, i)).2 F) (IsArtinGaloisNeZeroPred24 E F (E.IsLogExpLePred8 (τ, i))) ∧
      ((E.matrix_linear_eq_lem_60 (artinGaloisDef_1080 (E.IsLogExpLePred8 (τ, i)).1 (E.IsLogExpLePred8 (τ, i)).2 F) +
          E.matrix_linear_eq_lem_60 (IsArtinGaloisNeZeroPred24 E F (E.IsLogExpLePred8 (τ, i))) : ℕ) : ℝ) ≤ E.Z ^ 3 ∧
      (∀ W, E.sumDef_312 (artinGaloisDef_1080 (E.IsLogExpLePred8 (τ, i)).1 (E.IsLogExpLePred8 (τ, i)).2 F) W ≤ F) ∧
      (∀ W, E.sumDef_312 (IsArtinGaloisNeZeroPred24 E F (E.IsLogExpLePred8 (τ, i))) W ≤ F) := by
  classical
  set V := E.IsLogExpLePred8 (τ, i) with h_step_hyp_56340
  set σ := E.artinGaloisDef_1282 (sumDef_508 f) with h_step_hyp_62168
  have h_step_hyp_53404 : i < E.CoreArithmeticNs2718 := by have := hI.prop_fld_2128 a τ i matrix_eq_lem_2288; omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718 : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 h_step_hyp_53404⟩
  have h_mem_hyp_4026 : ∀ {τ' : L ≃ₐ[ℚ] L} {j : ℕ}, j < E.CoreArithmeticNs2718 → E.IsLogExpLePred8 (τ', j) = (τ', j) → (τ', j) ∈ E.IsSumProdNeZeroPred := by
    intro τ' j hj ht
    unfold SchemesCurvesNs564.IsSumProdNeZeroPred
    exact Finset.mem_image.2 ⟨(τ', j), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩, ht⟩
  have h_exp_le_hyp_62 : E.IsLogExpLePred8 V = V := PolynomialRingsNs304.artin_galois_lt_lem_890 E (τ, i)
  have hV2 : V.2 < E.CoreArithmeticNs2718 := PolynomialRingsNs304.convex_measure_lt_lem_72 E (x := (τ, i)) h_step_hyp_53404
  have h_step_hyp_31414 : ∀ W ∈ E.IsSumProdNeZeroPred, ∀ k, σ W k ≤ E.A := fun W hW k => (E.artin_galois_le_lem_390 hI hW k).trans hI.prop_fld_646
  have hanti : ∀ W ∈ E.IsSumProdNeZeroPred, Antitone (σ W) := fun W hW => (E.artin_galois_le_lem_1994 (sumDef_508 f) hW).1
  have h_eq_hyp_1120 : F ≤ m := hI.prop_fld_1832
  have hm1 : 1 ≤ m := hI.core_arithmetic_le_lem_838.trans hI.n_le_m
  have zmodZmodDef_176 : ∀ τ' j k, E.IsArtinGaloisLtPred38 σ F τ' j k ≤ 1 := by
    intro τ' j k
    simp only [SchemesCurvesNs564.IsArtinGaloisLtPred38]
    split_ifs with hc
    · have h1 : σ (τ', j) k / (E.A : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (h_step_hyp_31414 _ (h_mem_hyp_4026 hc.1 hc.2.1) k) E.A.coe_nonneg
      exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
    · exact zero_le_one
  have h_step_hyp_10816 : ∀ τ' j k, E.IsArtinGaloisLtPred38 σ F τ' j (k + 1) ≤ E.IsArtinGaloisLtPred38 σ F τ' j k := by
    intro τ' j k
    simp only [SchemesCurvesNs564.IsArtinGaloisLtPred38]
    by_cases hc : j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ', j) = (τ', j) ∧ k + 1 < F
    · have hc' : j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ', j) = (τ', j) ∧ k < F := ⟨hc.1, hc.2.1, by omega⟩
      rw [if_pos hc, if_pos hc']
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (hanti _ (h_mem_hyp_4026 hc.1 hc.2.1) (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  have h_le_hyp_14050 : ∀ τ' j k, F ≤ k → E.IsArtinGaloisLtPred38 σ F τ' j k = 0 := by
    intro τ' j k hk
    simp only [SchemesCurvesNs564.IsArtinGaloisLtPred38]
    rw [if_neg]
    rintro ⟨-, -, h⟩
    omega
  have h_le_hyp_3628 : ∀ τ' j k, m ≤ k → E.IsArtinGaloisLtPred38 σ F τ' j k = 0 := fun τ' j k hk => h_le_hyp_14050 τ' j k (h_eq_hyp_1120.trans hk)
  have hT : ∀ τ' j k, E.IsArtinGaloisLtPred86 (σ V) F V τ' j k = if (τ', j) = V then E.IsArtinGaloisLtPred38 σ F τ' j k else 0 := by
    intro τ' j k
    by_cases h : (τ', j) = V
    · have hj : j = V.2 := by rw [← h]
      have h_step_hyp_45132 : j < E.CoreArithmeticNs2718 := hj ▸ hV2
      rw [if_pos h]
      simp [SchemesCurvesNs564.IsArtinGaloisLtPred86,   SchemesCurvesNs564.IsArtinGaloisLtPred38, h, h_exp_le_hyp_62, h_step_hyp_45132]
    · rw [if_neg h]
      simp [SchemesCurvesNs564.IsArtinGaloisLtPred86, h]
  have hR : ∀ τ' j k, artinGaloisDef_936 E σ F V τ' j k = if (τ', j) = V then 0 else E.IsArtinGaloisLtPred38 σ F τ' j k :=
    fun _ _ _ => rfl
  have hsplit : E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F) = E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred86 (σ V) F V) + E.convex_measure_ne_zero_lem_166 (artinGaloisDef_936 E σ F V) := by
    funext τ' k μ
    simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT, hR, ← add_mul]
    congr 1
    split_ifs <;> simp
  have h_step_hyp_34246 : ∀ τ' j k, E.IsArtinGaloisLtPred86 (σ V) F V τ' j k ≤ 1 := by
    intro τ' j k; rw [hT]; split_ifs
    · exact zmodZmodDef_176 _ _ _
    · exact zero_le_one
  have h_step_hyp_26840 : ∀ τ' j k, E.IsArtinGaloisLtPred86 (σ V) F V τ' j (k + 1) ≤ E.IsArtinGaloisLtPred86 (σ V) F V τ' j k := by
    intro τ' j k; rw [hT, hT]; split_ifs
    · exact h_step_hyp_10816 _ _ _
    · exact le_rfl
  have h_le_hyp_2718 : ∀ τ' j k, m ≤ k → E.IsArtinGaloisLtPred86 (σ V) F V τ' j k = 0 := by
    intro τ' j k hk; rw [hT]; split_ifs
    · exact h_le_hyp_3628 _ _ _ hk
    · rfl
  have h_le_hyp_3534 : ∀ τ' j k, artinGaloisDef_936 E σ F V τ' j k ≤ 1 := by
    intro τ' j k; rw [hR]; split_ifs
    · exact zero_le_one
    · exact zmodZmodDef_176 _ _ _
  have h_step_hyp_6820 : ∀ τ' j k, artinGaloisDef_936 E σ F V τ' j (k + 1) ≤ artinGaloisDef_936 E σ F V τ' j k := by
    intro τ' j k; rw [hR, hR]; split_ifs
    · exact le_rfl
    · exact h_step_hyp_10816 _ _ _
  have h_le_hyp_8032 : ∀ τ' j k, m ≤ k → artinGaloisDef_936 E σ F V τ' j k = 0 := by
    intro τ' j k hk; rw [hR]; split_ifs
    · rfl
    · exact h_le_hyp_3628 _ _ _ hk
  have h_step_hyp_47076 : E.ArtinGaloisNs1154 m (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred86 (σ V) F V)) q :=
    ⟨hm1, hI.combinatorics_graph_le_lem_680, hI.prop_fld_72, PolynomialRingsNs304.convex_measure_prop_lem_1750 E h_step_hyp_34246 h_step_hyp_26840 h_le_hyp_2718, hq⟩
  have h_step_hyp_46990 : E.ArtinGaloisNs1154 m (E.convex_measure_ne_zero_lem_166 (artinGaloisDef_936 E σ F V)) q :=
    ⟨hm1, hI.combinatorics_graph_le_lem_680, hI.prop_fld_72, PolynomialRingsNs304.convex_measure_prop_lem_1750 E h_le_hyp_3534 h_step_hyp_6820 h_le_hyp_8032, hq⟩
  have h_mem_hyp_3406 : E.ArtinGaloisNs1154 m (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F)) q :=
    ⟨hm1, hI.combinatorics_graph_le_lem_680, hI.prop_fld_72, PolynomialRingsNs304.convex_measure_prop_lem_1750 E zmodZmodDef_176 h_step_hyp_10816 h_le_hyp_3628, hq⟩
  have h_step_hyp_10708 : E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i (f a τ i))) q := by
    refine E.artin_galois_prop_lem_2568 _ (fun τ' j => ?_) hm1 hI.combinatorics_graph_le_lem_680 hI.prop_fld_72 hq
    unfold artinGaloisDef_1080
    split_ifs
    · exact (hI.depth_le a τ i).trans hI.n_le_m
    · exact Nat.zero_le _
  have h_step_hyp_24592 : ∀ τ' j μ, E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred86 (σ V) F V) τ' j μ ≤ E.IsSubmoduleIffPred (artinGaloisDef_1080 V.1 V.2 F) τ' j μ := by
    refine PolynomialRingsNs304.artin_galois_le_lem_3650 E h_step_hyp_34246 (fun τ' j k hk => ?_)
    rw [hT]
    split_ifs with h
    · have h1 : τ' = V.1 := by rw [← h]
      have h2 : j = V.2 := by rw [← h]
      simp only [artinGaloisDef_1080, h1, h2, and_self, if_true] at hk
      exact h_le_hyp_14050 _ _ _ (not_lt.1 hk)
    · rfl
  have h_le_hyp_16 : ∀ τ' j μ, E.convex_measure_ne_zero_lem_166 (artinGaloisDef_936 E σ F V) τ' j μ ≤ E.IsSubmoduleIffPred (IsArtinGaloisNeZeroPred24 E F V) τ' j μ := by
    refine PolynomialRingsNs304.artin_galois_le_lem_3650 E h_le_hyp_3534 (fun τ' j k hk => ?_)
    rw [hR]
    split_ifs with h
    · rfl
    · by_cases hc : j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ', j) = (τ', j)
      · have hg : IsArtinGaloisNeZeroPred24 E F V τ' j = F := by
          simp only [IsArtinGaloisNeZeroPred24]
          rw [if_pos ⟨hc.1, hc.2, h⟩]
        rw [hg] at hk
        exact h_le_hyp_14050 _ _ _ (not_lt.1 hk)
      · simp only [SchemesCurvesNs564.IsArtinGaloisLtPred38]
        rw [if_neg]
        rintro ⟨h1, h2, -⟩
        exact hc ⟨h1, h2⟩
  have h_mem_hyp_2414 : ∀ τ' j, artinGaloisDef_1080 V.1 V.2 F τ' j ≤ m := by
    intro τ' j; unfold artinGaloisDef_1080; split_ifs
    · exact h_eq_hyp_1120
    · exact Nat.zero_le _
  have hdR : ∀ τ' j, IsArtinGaloisNeZeroPred24 E F V τ' j ≤ m := by
    intro τ' j; unfold IsArtinGaloisNeZeroPred24; split_ifs
    · exact h_eq_hyp_1120
    · exact Nat.zero_le _
  have hap : E.IsArtinGaloisNeZeroPred16 (artinGaloisDef_1080 V.1 V.2 F) (IsArtinGaloisNeZeroPred24 E F V) := by
    intro x y _ _ hfx hgy
    have hxV : x = V := by
      unfold artinGaloisDef_1080 at hfx
      split_ifs at hfx with hc
      · exact Prod.ext hc.1 hc.2
      · exact absurd rfl hfx
    unfold IsArtinGaloisNeZeroPred24 at hgy
    split_ifs at hgy with hc
    · have hy' : E.IsLogExpLePred8 y = y := by simpa using hc.2.1
      have hyV : y ≠ V := by simpa using hc.2.2
      rw [hxV, h_exp_le_hyp_62, hy']
      exact fun h => hyV h.symm
    · exact absurd rfl hgy
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    rw [E.w.finrank_card_le_lem_2, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have h_step_hyp_17532 : ∀ g : ArtinGaloisNs950 L, (∀ τ' j, g τ' j ≤ F) → E.matrix_linear_eq_lem_60 g ≤ Fintype.card E.w.D * E.CoreArithmeticNs2718 * F := by
    intro g hg
    unfold SchemesCurvesNs564.matrix_linear_eq_lem_60
    calc ∑ τ', ∑ j ∈ Finset.range E.CoreArithmeticNs2718, g τ' j ≤ ∑ h_step_hyp_16500 : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.CoreArithmeticNs2718, F :=
          Finset.sum_le_sum fun τ' _ => Finset.sum_le_sum fun j _ => hg τ' j
      _ = Fintype.card E.w.D * E.CoreArithmeticNs2718 * F := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ, hcard, smul_eq_mul,
            smul_eq_mul, mul_assoc]
  have hgV : ∀ τ' j, artinGaloisDef_1080 V.1 V.2 F τ' j ≤ F := by
    intro τ' j; unfold artinGaloisDef_1080; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have h_eq_hyp_9244 : ∀ τ' j, IsArtinGaloisNeZeroPred24 E F V τ' j ≤ F := by
    intro τ' j; unfold IsArtinGaloisNeZeroPred24; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have h_le_hyp_7034 : ((E.matrix_linear_eq_lem_60 (artinGaloisDef_1080 V.1 V.2 F) + E.matrix_linear_eq_lem_60 (IsArtinGaloisNeZeroPred24 E F V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h1 := h_step_hyp_17532 _ hgV
    have h2 := h_step_hyp_17532 _ h_eq_hyp_9244
    have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
    have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card E.w.D := by exact_mod_cast E.w.card_le_lem_8
    have hdc : (Fintype.card E.w.D : ℝ) ≤ E.w.artinGaloisDef_1328 := E.w.finrank_card_le_lem_22
    have polynomial_rings_eq_lem_148 : E.w.artinGaloisDef_1328 ^ 10 ≤ E.Z := E.artin_galois_le_lem_1856
    have has_deriv_eq_lem_62 : (Fintype.card E.w.D : ℝ) ^ 2 ≤ E.Z := by
      have a1 : (Fintype.card E.w.D : ℝ) ^ 2 ≤ (Fintype.card E.w.D : ℝ) ^ 10 := pow_le_pow_right₀ core_arithmetic_eq_lem_3242 (by norm_num)
      have a2 : (Fintype.card E.w.D : ℝ) ^ 10 ≤ E.w.artinGaloisDef_1328 ^ 10 := pow_le_pow_left₀ (by linarith) hdc 10
      linarith
    have h_step_hyp_33460 : 2 * (Fintype.card E.w.D : ℝ) ≤ E.Z := by nlinarith
    have h_eq_hyp_3408 : (E.CoreArithmeticNs2718 : ℝ) ≤ E.Z := by
      have hK : E.CoreArithmeticNs2718 ≤ E.g.K := by
        rw [E.matrix_linear_eq_lem_10742]
        have := E.prop_fld_1156
        nlinarith
      exact (Nat.cast_le.2 hK).trans E.core_arithmetic_ne_lem_180
    have h_step_hyp_45158 : (F : ℝ) ≤ E.Z := (Nat.cast_le.2 h_eq_hyp_1120).trans hI.prop_fld_72
    have hsum : ((E.matrix_linear_eq_lem_60 (artinGaloisDef_1080 V.1 V.2 F) + E.matrix_linear_eq_lem_60 (IsArtinGaloisNeZeroPred24 E F V) : ℕ) : ℝ) ≤
        2 * ((Fintype.card E.w.D : ℝ) * E.CoreArithmeticNs2718 * F) := by
      have := Nat.add_le_add h1 h2
      have h' : ((E.matrix_linear_eq_lem_60 (artinGaloisDef_1080 V.1 V.2 F) + E.matrix_linear_eq_lem_60 (IsArtinGaloisNeZeroPred24 E F V) : ℕ) : ℝ) ≤
          ((Fintype.card E.w.D * E.CoreArithmeticNs2718 * F + Fintype.card E.w.D * E.CoreArithmeticNs2718 * F : ℕ) : ℝ) := Nat.cast_le.2 this
      push_cast at h' ⊢
      linarith
    have h_le_hyp_14556 : (0 : ℝ) ≤ E.CoreArithmeticNs2718 := Nat.cast_nonneg _
    have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
    calc ((E.matrix_linear_eq_lem_60 (artinGaloisDef_1080 V.1 V.2 F) + E.matrix_linear_eq_lem_60 (IsArtinGaloisNeZeroPred24 E F V) : ℕ) : ℝ)
        ≤ 2 * ((Fintype.card E.w.D : ℝ) * E.CoreArithmeticNs2718 * F) := hsum
      _ = (2 * (Fintype.card E.w.D : ℝ)) * E.CoreArithmeticNs2718 * F := by ring
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul (mul_le_mul h_step_hyp_33460 h_eq_hyp_3408 h_le_hyp_14556 (by linarith)) h_step_hyp_45158 hF0 (by positivity)
      _ = E.Z ^ 3 := by ring
  have h_step_hyp_3706 : ∀ W, E.sumDef_312 (artinGaloisDef_1080 V.1 V.2 F) W ≤ F := by
    intro W
    unfold SchemesCurvesNs564.sumDef_312
    calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).filter (fun x => E.IsLogExpLePred8 x = W), artinGaloisDef_1080 V.1 V.2 F x.1 x.2
        ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).filter (fun x => E.IsLogExpLePred8 x = W), if x = V then F else 0 := by
          refine Finset.sum_le_sum fun x _ => ?_
          unfold artinGaloisDef_1080
          by_cases h : x = V
          · rw [if_pos h]
            split_ifs
            · exact le_rfl
            · exact Nat.zero_le _
          · rw [if_neg h, if_neg]
            exact fun hc => h (Prod.ext hc.1 hc.2)
      _ ≤ F := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
  have h_step_hyp_48942 : ∀ W, E.sumDef_312 (IsArtinGaloisNeZeroPred24 E F V) W ≤ F := by
    intro W
    unfold SchemesCurvesNs564.sumDef_312
    calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).filter (fun x => E.IsLogExpLePred8 x = W), IsArtinGaloisNeZeroPred24 E F V x.1 x.2
        ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).filter (fun x => E.IsLogExpLePred8 x = W), if x = W then F else 0 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxW : E.IsLogExpLePred8 x = W := (Finset.mem_filter.1 hx).2
          unfold IsArtinGaloisNeZeroPred24
          split_ifs with hc h
          · exact le_rfl
          · exfalso
            have hx' : E.IsLogExpLePred8 x = x := by simpa using hc.2.1
            exact h (hx'.symm.trans hxW)
          · exact Nat.zero_le _
          · exact Nat.zero_le _
      _ ≤ F := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
  exact ⟨hsplit, h_step_hyp_47076, h_step_hyp_46990, h_mem_hyp_3406, h_step_hyp_10708, h_step_hyp_24592, h_le_hyp_16, h_mem_hyp_2414, hdR, hap, h_le_hyp_7034, h_step_hyp_3706, h_step_hyp_48942⟩

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2062

end
