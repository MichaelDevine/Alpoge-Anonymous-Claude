module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart2
public import Proofs.ConvexMeasure.ArtinGaloisNs2494ConvexMeasureLt
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs294ConvexMeasureNot
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart10
public import Proofs.ArtinGalois.ArtinGaloisNs572ArtinGaloisLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs968.ArtinGaloisDefsNs2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Defs

variable {E : SchemesCurvesNs564 L}

open Classical in
def IsArtinGaloisNePred20 (F : E.ArtinGaloisNs3050) : ArtinGaloisNs950 L :=
  fun τ' j => if j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ', j) = (τ', j) ∧ (τ', j) ≠ F.V then F.r else 0

def artinGaloisDef_1350 (F : E.ArtinGaloisNs3050) : ArtinGaloisNs950 L := artinGaloisDef_1080 F.τ F.i F.f + artinGaloisDef_1080 F.V.1 F.V.2 F.r

end Defs

section Lemmas

variable {E : SchemesCurvesNs564 L}

theorem artin_galois_lt_lem_144 (x : (L ≃ₐ[ℚ] L) × ℕ) : E.IsLogExpLePred8 (E.IsLogExpLePred8 x) = E.IsLogExpLePred8 x := by
  have hm : 0 < E.m₁ := E.prop_fld_324
  have hq : (E.CoreArithmeticNs2718 - 1 - (E.IsLogExpLePred8 x).2) / E.m₁ = 0 := by
    show (E.CoreArithmeticNs2718 - 1 - (x.2 + (E.CoreArithmeticNs2718 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0
    rw [← Nat.sub_sub]
    generalize E.CoreArithmeticNs2718 - 1 - x.2 = a
    apply Nat.div_eq_of_lt
    have h1 := Nat.div_add_mod a E.m₁
    have h2 := Nat.mod_lt a hm
    rw [mul_comm] at h1
    generalize a / E.m₁ * E.m₁ = t at h1 ⊢
    omega
  rw [show E.IsLogExpLePred8 (E.IsLogExpLePred8 x) = (E.MatrixLinearNs718⁻¹ ^ ((E.CoreArithmeticNs2718 - 1 - (E.IsLogExpLePred8 x).2) / E.m₁) * (E.IsLogExpLePred8 x).1,
    (E.IsLogExpLePred8 x).2 + (E.CoreArithmeticNs2718 - 1 - (E.IsLogExpLePred8 x).2) / E.m₁ * E.m₁) from rfl, hq]
  simp

theorem artin_galois_lt_lem_456 (F : E.ArtinGaloisNs3050) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.prop_fld_324
  have hq : 0 < (E.CoreArithmeticNs2718 - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.finrank_lt_of_prime_lem_2; omega) hm
  show F.i < F.i + (E.CoreArithmeticNs2718 - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.CoreArithmeticNs2718 - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem artin_galois_eq_lem_7542 (F : E.ArtinGaloisNs3050) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m F.c := by
  unfold ArtinGaloisNs3050.c
  refine ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_prop_lem_1750 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_le_lem_1258 E F.r (fun _ _ k => F.prop_fld_866 k) τ j k
  · split_ifs
    · exact le_rfl
    · exact ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_le_lem_1038 E F.r (fun _ _ => F.val_fld_1466) τ j k
  · split_ifs
    · rfl
    · exact ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_eq_zero_lem_206 E _ (F.r_le.trans hk) τ j

theorem artin_galois_le_lem_2030 (F : E.ArtinGaloisNs3050) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : IsArtinGaloisNePred20 F τ j ≤ F.r := by
  unfold IsArtinGaloisNePred20
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem artin_galois_le_lem_2438 (F : E.ArtinGaloisNs3050) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : artinGaloisDef_1350 F τ j ≤ F.r := by
  have hV := artin_galois_lt_lem_456 F
  have hf := F.val_le_lem_24
  simp only [artinGaloisDef_1350, Pi.add_apply, artinGaloisDef_1080]
  split_ifs with h1 h2 h2
  · exfalso
    have e1 := h1.2
    have e2 := h2.2
    omega
  · omega
  · omega
  · omega

theorem artin_galois_le_lem_3354 (F : E.ArtinGaloisNs3050) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    F.c τ k μ ≤ E.IsSubmoduleIffPred (IsArtinGaloisNePred20 F) τ k μ := by
  simp only [ArtinGaloisNs3050.c, SchemesCurvesNs564.convex_measure_ne_zero_lem_166, SchemesCurvesNs564.IsSubmoduleIffPred]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases hV : (τ, j) = F.V
  · rw [if_pos hV, zero_mul]
    split_ifs
    · exact zero_le
    · exact le_rfl
  · rw [if_neg hV]
    by_cases hc : j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) = (τ, j) ∧ k < F.r
    · have hg : IsArtinGaloisNePred20 F τ j = F.r := by
        unfold IsArtinGaloisNePred20
        rw [if_pos ⟨hc.1, hc.2.1, hV⟩]
      rw [if_pos (by rw [hg]; exact hc.2.2)]
      exact (mul_le_mul_of_nonneg_right
        (ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_le_lem_1258 E F.r (fun _ _ k => F.prop_fld_866 k) τ j k)
        (zero_le)).trans_eq (one_mul _)
    · rw [ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_lt_lem_130, if_neg hc, zero_mul]
      exact zero_le

theorem artin_galois_ne_lem_158 (F : E.ArtinGaloisNs3050) : E.IsArtinGaloisNeZeroPred16 (artinGaloisDef_1350 F) (IsArtinGaloisNePred20 F) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ _ _ hfx hgy
  have hy : E.IsLogExpLePred8 (c, d) = (c, d) ∧ (c, d) ≠ F.V := by
    unfold IsArtinGaloisNePred20 at hgy
    split_ifs at hgy with h
    · exact ⟨h.2.1, h.2.2⟩
    · exact absurd rfl hgy
  have hx : E.IsLogExpLePred8 (a, b) = F.V := by
    simp only [artinGaloisDef_1350, Pi.add_apply, artinGaloisDef_1080] at hfx
    by_cases h1 : a = F.τ ∧ b = F.i
    · rw [h1.1, h1.2]
      rfl
    · rw [if_neg h1, zero_add] at hfx
      split_ifs at hfx with h2
      · have : (a, b) = F.V := Prod.ext h2.1 h2.2
        rw [this]
        exact artin_galois_lt_lem_144 (F.τ, F.i)
      · exact absurd rfl hfx
  rw [hx, hy.1]
  exact fun h => hy.2 h.symm

theorem sum_le_lem_1006 (E : SchemesCurvesNs564 L) (τ₀ : L ≃ₐ[ℚ] L) (i f : ℕ) : E.matrix_linear_eq_lem_60 (artinGaloisDef_1080 τ₀ i f) ≤ f := by
  classical
  unfold SchemesCurvesNs564.matrix_linear_eq_lem_60 artinGaloisDef_1080
  calc (∑ τ, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, if τ = τ₀ ∧ j = i then f else 0)
      ≤ ∑ τ, if τ = τ₀ then f else 0 := by
        refine Finset.sum_le_sum fun τ _ => ?_
        by_cases h : τ = τ₀
        · rw [if_pos h]
          calc (∑ j ∈ Finset.range E.CoreArithmeticNs2718, if τ = τ₀ ∧ j = i then f else 0)
              ≤ ∑ j ∈ Finset.range E.CoreArithmeticNs2718, if j = i then f else 0 :=
                Finset.sum_le_sum fun j _ => by
                  by_cases hj : j = i
                  · simp [h, hj]
                  · simp [hj]
            _ ≤ f := by
                rw [Finset.sum_ite_eq']
                split_ifs <;> simp
        · simp [h]
    _ ≤ f := by
        rw [Finset.sum_ite_eq']
        simp

theorem artin_galois_le_lem_278 (F : E.ArtinGaloisNs3050) : E.matrix_linear_eq_lem_60 (artinGaloisDef_1350 F) ≤ F.f + F.r := by
  have h1 := sum_le_lem_1006 E F.τ F.i F.f
  have h2 := sum_le_lem_1006 E F.V.1 F.V.2 F.r
  have he : E.matrix_linear_eq_lem_60 (artinGaloisDef_1350 F) = E.matrix_linear_eq_lem_60 (artinGaloisDef_1080 F.τ F.i F.f) + E.matrix_linear_eq_lem_60 (artinGaloisDef_1080 F.V.1 F.V.2 F.r) := by
    simp only [SchemesCurvesNs564.matrix_linear_eq_lem_60, artinGaloisDef_1350, Pi.add_apply, Finset.sum_add_distrib]
  omega

theorem card_le_lem_402 (F : E.ArtinGaloisNs3050) :
    E.matrix_linear_eq_lem_60 (IsArtinGaloisNePred20 F) ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.CoreArithmeticNs2718 * F.r) := by
  unfold SchemesCurvesNs564.matrix_linear_eq_lem_60
  calc (∑ τ, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, IsArtinGaloisNePred20 F τ j) ≤ ∑ h_step_hyp_22570 : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.CoreArithmeticNs2718, F.r :=
        Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => artin_galois_le_lem_2030 F τ j
    _ = _ := by simp

theorem sum_le_lem_912 (F : E.ArtinGaloisNs3050) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.sumDef_312 (IsArtinGaloisNePred20 F) V ≤ F.r := by
  classical
  unfold SchemesCurvesNs564.sumDef_312
  calc (∑ x ∈ (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).filter (fun x => E.IsLogExpLePred8 x = V), IsArtinGaloisNePred20 F x.1 x.2)
      ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).filter (fun x => E.IsLogExpLePred8 x = V),
          if V = x then F.r else 0 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' := (Finset.mem_filter.mp hx).2
        unfold IsArtinGaloisNePred20
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          have e : E.IsLogExpLePred8 x = x := by simpa only [Prod.mk.eta] using h1.2.1
          exact h2 (hx'.symm.trans e)
        · exact Nat.zero_le _
        · exact le_rfl
    _ ≤ F.r := by
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp

theorem artin_galois_le_lem_1868 (f : ArtinGaloisNs950 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.sumDef_312 f V ≤ E.matrix_linear_eq_lem_60 f := by
  classical
  unfold SchemesCurvesNs564.sumDef_312 SchemesCurvesNs564.matrix_linear_eq_lem_60
  rw [← Finset.sum_product' (f := fun τ j => f τ j)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem card_le_lem_418 (E : SchemesCurvesNs564 L) : (4 : ℝ) ≤ E.Z := by
  have h1 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  linarith [ConvexMeasureNs294.card_le_lem_338 E]

end Lemmas

theorem coreArithmeticDef_80 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050,
    (∀ τ j μ, F.c τ j μ ≤ E.IsSubmoduleIffPred (IsArtinGaloisNePred20 F) τ j μ) ∧ E.IsArtinGaloisNeZeroPred16 (artinGaloisDef_1350 F) (IsArtinGaloisNePred20 F) ∧
      (∀ V, E.sumDef_312 (artinGaloisDef_1350 F) V ≤ 2 * F.r) ∧ (∀ V, E.sumDef_312 (IsArtinGaloisNePred20 F) V ≤ 2 * F.r) ∧
      ((E.matrix_linear_eq_lem_60 (artinGaloisDef_1350 F) + E.matrix_linear_eq_lem_60 (IsArtinGaloisNePred20 F) : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ (∀ τ j, artinGaloisDef_1350 F τ j ≤ F.m) ∧
      ∀ τ j, IsArtinGaloisNePred20 F τ j ≤ F.m := by
  refine ⟨0, fun E _ F => ?_⟩
  have hf := F.val_le_lem_24
  have hr := F.r_le
  refine ⟨artin_galois_le_lem_3354 F, artin_galois_ne_lem_158 F, fun V => ?_, fun V => ?_, ?_, fun τ j => (artin_galois_le_lem_2438 F τ j).trans hr,
    fun τ j => (artin_galois_le_lem_2030 F τ j).trans hr⟩
  · have := (artin_galois_le_lem_1868 (artinGaloisDef_1350 F) V).trans (artin_galois_le_lem_278 F)
    omega
  · have := sum_le_lem_912 F V
    omega
  · have IsConvexMeasureExistsPred82 := card_le_lem_418 E
    have hG := ConvexMeasureNs294.card_le_lem_338 E
    have hK := ConvexMeasureNs294.convex_measure_le_lem_1506 E
    have hs := artin_galois_le_lem_278 F
    have hg := card_le_lem_402 F
    have h_mem_hyp_2948 := F.prop_fld_72
    have hrR : (F.r : ℝ) ≤ F.m := by exact_mod_cast hr
    have hfR : (F.f : ℝ) ≤ F.r := by exact_mod_cast hf
    have h_lt_hyp_96 : (E.matrix_linear_eq_lem_60 (artinGaloisDef_1350 F) : ℝ) ≤ F.f + F.r := by exact_mod_cast hs
    have h_eq_hyp_9244 : (E.matrix_linear_eq_lem_60 (IsArtinGaloisNePred20 F) : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.CoreArithmeticNs2718 * F.r) := by exact_mod_cast hg
    have hr0 : (0 : ℝ) ≤ F.r := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ E.CoreArithmeticNs2718 := Nat.cast_nonneg _
    have hKr : (E.CoreArithmeticNs2718 : ℝ) * F.r ≤ E.Z / 2 * E.Z := mul_le_mul hK (hrR.trans h_mem_hyp_2948) hr0 (by linarith)
    have h_card_le_hyp_182 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.CoreArithmeticNs2718 * F.r) ≤ E.Z / 4 * (E.Z / 2 * E.Z) :=
      mul_le_mul hG hKr (mul_nonneg hK0 hr0) (by linarith)
    push_cast
    nlinarith

theorem core_arithmetic_eq_lem_110 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k' : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050,
    E.ArtinGaloisNs1166 F.m (2 * F.r) (E.Z ^ k')⁻¹ F.c ∧ E.ArtinGaloisNs1166 F.m (2 * F.r) (E.Z ^ k')⁻¹ F.y := by
  intro k'
  obtain ⟨c, hc⟩ := SchemesCurvesNs564.artin_galois_le_lem_806 hH k'
  refine ⟨c, fun E hE F => ?_⟩
  have IsConvexMeasureExistsPred82 := card_le_lem_418 E
  have h_mem_hyp_2948 := F.prop_fld_72
  have hrR : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
  have h_le_hyp_7764 : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h_lin_indep_hyp_70 : (F.r : ℝ) ≤ E.Z := hrR.trans h_mem_hyp_2948
    have h3 : 2 * E.Z ≤ E.Z ^ 3 := by
      have e : E.Z ^ 3 = E.Z ^ 2 * E.Z := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    push_cast
    linarith
  have hf := F.val_le_lem_24
  have hr := F.r_le
  constructor
  · exact hc E hE F.m (2 * F.r) _ (IsArtinGaloisNePred20 F) F.prop_fld_1336 F.prop_fld_72 F.m_le_n h_le_hyp_7764
      (fun τ j => (artin_galois_le_lem_2030 F τ j).trans hr) (artin_galois_eq_lem_7542 F) (artin_galois_le_lem_3354 F)
      (fun V => (sum_le_lem_912 F V).trans (by omega))
  · have h_lin_indep_not_hyp : ∀ τ j, artinGaloisDef_1080 F.τ F.i F.f τ j ≤ F.m := fun τ j => by
      simp only [artinGaloisDef_1080]
      split_ifs
      · omega
      · exact Nat.zero_le _
    have key := hc E hE F.m (2 * F.r) (ArtinGaloisNs572.IsArtinGaloisLtPred18 (artinGaloisDef_1080 F.τ F.i F.f)) (artinGaloisDef_1080 F.τ F.i F.f)
      F.prop_fld_1336 F.prop_fld_72 F.m_le_n h_le_hyp_7764 h_lin_indep_not_hyp
      (by rw [ArtinGaloisNs572.sum_le_lem_316]; exact ArtinGaloisNs1624.convex_measure_le_lem_3034 E h_lin_indep_not_hyp)
      (fun τ j μ => by rw [ArtinGaloisNs572.sum_le_lem_316])
      (fun V => ((artin_galois_le_lem_1868 _ V).trans (sum_le_lem_1006 E _ _ _)).trans (by omega))
    rw [ArtinGaloisNs572.sum_le_lem_316] at key
    exact key

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs968.ArtinGaloisDefsNs2

end
