import Proofs.WittSubspace.RelativeFormWittSubspaceLePart4
import Proofs.AbelianHeights.ExplicitInequalitiesAbelianHeightsEqPart2

noncomputable section
namespace Arithmetic2.RelativeForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
open WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open AbcStatement (ht)
open Arithmetic2.V.WittSubspaceNs60 (specialize AbelianHeightsStateNs CoreArithmeticNs596 WittSubspaceNs64 WittSubspaceStruct6 CoreArithmeticNs3336)
open Fintype (card)

open Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities.WittSubspaceHeightNs2 Arithmetic2.V.WittSubspaceNs60.WittSubspaceWeightNs6 in
theorem polynomial_rings_eq_lem_4082 : IsMvpolyPolyIdealLtPred18 := by
  intro scale denominator γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e k' K B B' N den cof num δ C H r ρ ρ' hpres
    h_step_hyp_62718 h_step_hyp_61552 h_le_hyp_4790 h_step_hyp_3164 hquot hB' hBB' h_le_hyp_820 hkk' h_le_hyp_6190 h_le_hyp_12630 h_step_hyp_2942 h_step_hyp_19152 h_lt_hyp_894 h_le_hyp_10326 h_le_hyp_794 h_step_hyp_8166
  classical
  have house := Arithmetic2.V.WittSubspaceNs60.finrank_lt_lem_84
  intro F _ _ J c t ϑ a b h_step_hyp_22378 hI hc h_ne_hyp_304 val_fld_2606 hD witt_subspace_prop_of_mvpoly_poly_lem_138 hβ hfin hinf horder
  have hs1 : 1 ≤ mvpolyPolyIdealDef_30 B' F := ((scale F).2 B').1
  have hfE : finrankLogDef_14 F ≤ mvpolyPolyIdealDef_30 B' F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ hB'
  have hsB : mvpolyPolyIdealDef_30 B F ≤ mvpolyPolyIdealDef_30 B' F := ((scale F).2 B).2.2 _ hBB'
  have h_lt_hyp_1466 : 0 < J := by
    by_contra h
    have : ρ * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_lt_hyp_894.le (not_lt.mp h)
    linarith only [this, h_step_hyp_22378, hs1]
  have h_le_hyp_4602 : ρ * J ≤ J := mul_le_of_le_one_left h_lt_hyp_1466.le h_le_hyp_10326
  have hJ1 : 1 ≤ J := by linarith only [h_le_hyp_4602, h_step_hyp_22378, hs1]
  have h_le_hyp_7156 : finrankLogDef_14 F ≤ ρ * J := hfE.trans h_step_hyp_22378
  have h_le_hyp_12784 : finrankLogDef_14 F ≤ J := h_le_hyp_7156.trans h_le_hyp_4602
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have h_le_hyp_12310 : (card γ : ℝ) + 2 ≤ k' := by exact_mod_cast h_step_hyp_2942
  have h_le_hyp_11796 : (N : ℝ) ≤ k' := by exact_mod_cast h_le_hyp_6190
  have h_le_hyp_5530 : ρ ≤ ρ' := by
    have : (0 : ℝ) ≤ (card γ + 1) * ρ := by positivity
    nlinarith only [h_le_hyp_794, this]
  have h_step_hyp_55174 : 1 / (k' : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ core_arithmetic_exists_lem_758 two_pos]
    nlinarith only [h_step_hyp_19152]
  obtain ⟨hz, h_step_hyp_57952⟩ := hquot F J c t ϑ hJ1 (fun g => (hc g).trans h_le_hyp_4602) h_ne_hyp_304 val_fld_2606
  have h_step_hyp_19736 : ∀ f, mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D ≠ 0 ∧
      ht (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) ≤ H * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, h_step_hyp_57952 f⟩
  obtain ⟨polynomial_rings_eq_of_matrix_lem_166, absDef_186, h_step_hyp_56928, h_step_hyp_51818, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, convex_measure_eq_lem_4552, h_step_hyp_4570, h_step_hyp_57718, polynomial_rings_le_lem_1006⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (ρ * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, ρ * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * (C * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, C * J := Finset.sum_le_sum fun l _ => h_ne_hyp_304 l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_eq_hyp_5226 : ∑ g ∈ Finset.univ, ht (c g) + 2 * finrankLogDef_14 F ≤ ρ' * J := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_794 h_lt_hyp_1466.le
    nlinarith only [hSc, h_le_hyp_7156, this]
  have h_sum_mem_hyp_92 : ∑ g ∈ Finset.univ, ht (c g) + 2 * finrankLogDef_14 F ≤ k' * J := by
    have h1 := mul_le_mul_of_nonneg_right h_le_hyp_12310 h_lt_hyp_1466.le
    have h2 : (card γ : ℝ) * (ρ * J) ≤ card γ * J :=
      mul_le_mul_of_nonneg_left h_le_hyp_4602 (Nat.cast_nonneg _)
    nlinarith only [hSc, h_le_hyp_12784, h1, h2]
  have h_step_hyp_23630 : ∑ l ∈ Finset.univ, ht (t l) + 2 * finrankLogDef_14 F ≤ k' * J := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_12630 h_lt_hyp_1466.le
    nlinarith only [hSt, h_le_hyp_12784, this]
  obtain ⟨nn, ww, polynomialRingsDef_766, gg, U, M, μ, h_lt_hyp_1802, h_step_hyp_44584, h_step_hyp_41738, hyg, h_norm_lt_hyp_24, h_step_hyp_62558, h_le_hyp_6554, h_le_hyp_5316, prop_fld_1538, h_step_hyp_33772, h_step_hyp_31348, hS0, coreArithmeticDef_2274,
      hnorm⟩ :=
    h_le_hyp_4790 F J (fun f i => mvpolyPolyDef_1352 c t ϑ (𝒜.z f i) / abelianHeightsDef_36 c t 𝒜.D)
      (fun f => mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) a b h_le_hyp_12784 hz h_step_hyp_19736 hfin hinf
  obtain ⟨linear_recurrence_eq_lem_96, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_step_hyp_46088 : ∀ x : 𝓞 F, 0 ≤ logHeightFinrankDef_2 x := fun x => ((house F).2 x 0).2.2.2.1
  have h_lt_hyp_468 : 0 ≤ h_lt_hyp_1802 := (h_step_hyp_46088 _).trans (h_step_hyp_41738 linear_recurrence_eq_lem_96 true).2.1
  let x : WittSubspaceNs64 (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt convex_measure_eq_lem_4552)
    (Sum.elim (fun q => if q.2 = 2 then polynomialRingsDef_766 q.1 else if q.2 = 3 then gg q.1
        else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : WittSubspaceStruct6 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let submoduleDef_176 : WittSubspaceNs64 (σ ⊕ ν) φ ⊕ WittSubspaceStruct6 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim polynomial_rings_eq_of_matrix_lem_166 absDef_186
  let τ : WittSubspaceNs64 (σ ⊕ ν) φ ⊕ WittSubspaceStruct6 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (k' : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then h_step_hyp_44584 / J else if q.2 = 3 then (k' : ℝ) else h_lt_hyp_1802 / J)
        (fun j => if j = 0 then (k' : ℝ) else logHeightFinrankDef_2 M / J)))
    (fun o => o.elim (k' : ℝ) fun _ => h_lt_hyp_1802 / J)
  have hxd : ∀ f s, x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = polynomialRingsDef_766 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (polynomial_rings_le_lem_1006 l (Finset.mem_univ _)).1) witt_subspace_prop_of_mvpoly_poly_lem_138
  dsimp only at hP
  obtain ⟨h_step_hyp_15726, -, h_step_hyp_18180⟩ := hP
  have h_step_hyp_20798 := fun j s => sum_prod_eq_lem_186 (n * k) (fun v => algebraMap (𝓞 F) F (x v))
    (abelianHeightsDef_36 c t 𝒜.D) (fun f => mvpolyPolyDef_1352 c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) ^ (n * k) /
        (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) =
      ∑ f, (polynomialRingsDef_766 f : F) * nn f true ^ (n * k) / (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have val_fld_3972 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f false)) ^ (n * k) /
        (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ f, mvpolyPolyDef_1352 c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have coeff_ne_zero_of_val_lem : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (abelianHeightsDef_36 (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_step_hyp_15726.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem h_step_hyp_56928)
    · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem h_step_hyp_4570)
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
      abelianHeightsDef_36 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    abelian_heights_eq_of_mvpoly_poly_lem_82 _ _ _
  have hrel := (h_step_hyp_18180 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change abelianHeightsDef_36 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (mvpolyPolyDef_1352 c t ϑ (𝒜.z f i) / abelianHeightsDef_36 c t 𝒜.D) := ((h_step_hyp_41738 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_step_hyp_20798, h_step_hyp_20798, hS, val_fld_3972]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, mvpolyPolyDef_1352 c t ϑ (𝒜.β f)) * coreArithmeticDef_2274⟩
  have h_le_hyp_380 : (N : ℝ) * J ≤ k' * J := mul_le_mul_of_nonneg_right h_le_hyp_11796 h_lt_hyp_1466.le
  have matrix_linear_exists_lem_288 : MvpolyPolyStruct200 den num k' B ρ' J c' submoduleDef_176 τ polynomial_rings_eq_of_matrix_lem_166 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hsB.trans (h_step_hyp_22378.trans (mul_le_mul_of_nonneg_right h_le_hyp_5530 h_lt_hyp_1466.le))
    · intro o
      cases o with
      | none => exact h_step_hyp_51818.trans h_eq_hyp_5226
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans h_eq_hyp_5226
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨h_step_hyp_57718.trans h_step_hyp_23630, le_rfl⟩
        | some l => exact ⟨(polynomial_rings_le_lem_1006 l (Finset.mem_univ _)).2.trans h_step_hyp_23630, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change logHeightFinrankDef_2 (nn f false) ≤ h_lt_hyp_1802 / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact (h_step_hyp_41738 f false).2.1
          · change h_lt_hyp_1802 / J ≤ k'
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_norm_lt_hyp_24.trans h_le_hyp_380
        · refine ⟨?_, ?_⟩
          · change logHeightFinrankDef_2 (nn f true) ≤ h_lt_hyp_1802 / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact (h_step_hyp_41738 f true).2.1
          · change h_lt_hyp_1802 / J ≤ k'
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_norm_lt_hyp_24.trans h_le_hyp_380
        · refine ⟨?_, ?_⟩
          · change logHeightFinrankDef_2 (polynomialRingsDef_766 f) ≤ h_step_hyp_44584 / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact (hyg f).1
          · change h_step_hyp_44584 / J ≤ k'
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_step_hyp_62558.trans h_le_hyp_380
        · refine ⟨?_, le_rfl⟩
          change logHeightFinrankDef_2 (gg f) ≤ k' * J
          exact (hyg f).2.trans h_le_hyp_380
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change logHeightFinrankDef_2 U ≤ k' * J
          exact h_le_hyp_5316.trans h_le_hyp_380
        · refine ⟨?_, ?_⟩
          · change logHeightFinrankDef_2 M ≤ logHeightFinrankDef_2 M / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']
          · change logHeightFinrankDef_2 M / J ≤ k'
            rw [div_le_iff₀ h_lt_hyp_1466]
            exact (h_step_hyp_33772.trans (mul_le_mul_of_nonneg_left h_le_hyp_12784 (Nat.cast_nonneg N))).trans h_le_hyp_380
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change logHeightFinrankDef_2 μ ≤ k' * J
          exact h_step_hyp_31348.trans h_le_hyp_380
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change logHeightFinrankDef_2 (ww f s i) ≤ h_lt_hyp_1802 / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact ((h_step_hyp_41738 f s).2.2 i).2
          · change h_lt_hyp_1802 / J ≤ k'
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_norm_lt_hyp_24.trans h_le_hyp_380
    · intro h0
      have h_deriv_hyp_28 : abelianHeightsDef_36 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h_deriv_hyp_28, map_zero])
    · intro l
      change abelianHeightsDef_36 c' x den * w' l = abelianHeightsDef_36 c' x (num l)
      apply inj
      rw [map_mul, hden, abelian_heights_eq_of_mvpoly_poly_lem_82]
      exact hrel l
    · exact ⟨h_step_hyp_56928, (finrank_le_lem_330 polynomial_rings_eq_of_matrix_lem_166).trans (h_step_hyp_51818.trans h_sum_mem_hyp_92)⟩
  have h_le_hyp_14758 : 0 ≤ logHeightFinrankDef_2 M / J + h_step_hyp_44584 / J + ((n * k : ℕ) : ℝ) * (h_lt_hyp_1802 / J) := by
    have := h_step_hyp_46088 M
    have := (h_step_hyp_46088 _).trans (hyg linear_recurrence_eq_lem_96).1
    positivity
  have h_step_hyp_36638 : (logHeightFinrankDef_2 M / J + h_step_hyp_44584 / J + ((n * k : ℕ) : ℝ) * (h_lt_hyp_1802 / J) + 1 / k') * J ≤
      logNorm (submoduleDef_176 (.inl (.inr (.inr 0)))) := by
    change _ ≤ logNorm U
    have expand : (logHeightFinrankDef_2 M / J + h_step_hyp_44584 / J + ((n * k : ℕ) : ℝ) * (h_lt_hyp_1802 / J) + 1 / k') * J =
        logHeightFinrankDef_2 M + (h_step_hyp_44584 + ((n * k : ℕ) : ℝ) * h_lt_hyp_1802) + 1 / k' * J := by
      field_simp
      ring
    rw [expand]
    have matrix_linear_eq_lem_1488 : δ * J ≤
        infPlaceFinPlaceDef_2 (fun f => mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ core_arithmetic_exists_lem_828]; linarith only [horder]
    have h_a : (N : ℝ) * finrankLogDef_14 F ≤ N * (ρ * J) :=
      mul_le_mul_of_nonneg_left h_le_hyp_7156 (Nat.cast_nonneg N)
    have h_c : 4 * (N : ℝ) * ρ * J ≤ δ * J := mul_le_mul_of_nonneg_right h_step_hyp_8166 h_lt_hyp_1466.le
    have h_e : 1 / (k' : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_step_hyp_55174 h_lt_hyp_1466.le
    nlinarith only [hnorm, matrix_linear_eq_lem_1488, h_step_hyp_33772, h_a, h_c, h_e]
  have sumDef_588 : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittSubspaceNs46 p), k' < p → IsUnit (s polynomial_rings_eq_of_matrix_lem_166) →
      AbelianHeightsStateNs p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) WittSubspaceNs64.wittSubspaceDef_16
        (.inr (.inr 0)) τ (logHeightFinrankDef_2 M / J + h_step_hyp_44584 / J + ((n * k : ℕ) : ℝ) * (h_lt_hyp_1802 / J)) e k' := by
    intro p _ s hp hsN
    have hu : s polynomial_rings_eq_of_matrix_lem_166 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_exists_hyp_278 := polynomial_rings_eq_of_mvpoly_poly_lem_948 hI polynomial_rings_eq_of_matrix_lem_166 absDef_186 (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    have himp := h_step_hyp_62718 p (by omega) _ h_exists_hyp_278
    have h_step_hyp_42952 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (absDef_186 g)) := fun g => by
      change s (absDef_186 g) = s polynomial_rings_eq_of_matrix_lem_166 * (↑hsN.unit⁻¹ * s (absDef_186 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) ≤ h_lt_hyp_1802 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ h_step_hyp_44584 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ h_lt_hyp_1802 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact h_step_hyp_61552 ⟨linear_recurrence_eq_lem_96⟩ p (s ∘ c') _ h_step_hyp_42952 himp τ (h_lt_hyp_1802 / J) (h_step_hyp_44584 / J) (div_nonneg h_lt_hyp_468 h_lt_hyp_1466.le) hτ k' h_le_hyp_820
  have sumDef_264 := h_step_hyp_3164 F J _ c' submoduleDef_176 τ polynomial_rings_eq_of_matrix_lem_166 matrix_linear_exists_lem_288 h_le_hyp_14758 h_step_hyp_36638 sumDef_588
  exact abelian_heights_prop_lem_234 house _ mt h_step_hyp_4570 (fun l => convex_measure_eq_lem_4552 (.inl l)) (fun l => t (.inl l)) rfl
    (fun l => rfl) (fun l => (polynomial_rings_le_lem_1006 (.inl l) (Finset.mem_univ _)).1) sumDef_264

end Arithmetic2.RelativeForm

end

namespace Arithmetic2.RelativeForm
open Arithmetic2.V.WittSubspaceNs66

section IsArtinGaloisLePred26
variable {M x y i j : ℕ}

private theorem convex_measure_le_lem_3190 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem core_arithmetic_le_lem_2208 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

private theorem core_arithmetic_le_lem_2770 (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j

end IsArtinGaloisLePred26

section WittSubspaceNs138
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem abelian_heights_le_lem_8 (hG : WittSubspaceNs1180 a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have h_le_hyp_11280 : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans h_le_hyp_11280)
    _ ≤ G b := hG.2 b

private theorem core_arithmetic_le_lem_6282 (hG : WittSubspaceNs1180 a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact abelian_heights_le_lem_8 hG hE hx

private theorem polynomial_rings_prop_lem_456 (hG : WittSubspaceNs1180 a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => core_arithmetic_le_lem_6282 hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem core_arithmetic_le_lem_1820 (hG : WittSubspaceNs1180 a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem witt_subspace_le_lem_906 {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem core_arithmetic_le_lem_5296 {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem core_arithmetic_le_lem_2978 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem core_arithmetic_le_lem_6072 {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega

private theorem core_arithmetic_le_lem_6116 {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this

end WittSubspaceNs138

theorem core_arithmetic_eq_lem_8486 : IsWittSubspaceLePred184 := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : WittSubspaceNs1180 a G := hS.1
  have mono := polynomial_rings_prop_lem_456 (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have core_arithmetic_exists_lem_758 : k ≤ G^[0] s := hk
  have h_le_hyp_9234 : s + a ≤ G^[1] s :=
    core_arithmetic_le_lem_6282 hG 0 (by norm_num) (convex_measure_le_lem_3190 (by omega) (witt_subspace_le_lem_906 hs0) (core_arithmetic_le_lem_2978 le_rfl))
  have h_le_hyp_2586 : s + n * k ≤ G^[1] s :=
    core_arithmetic_le_lem_6282 hG 0 (by norm_num) (convex_measure_le_lem_3190 (by omega) (witt_subspace_le_lem_906 hs0)
      (core_arithmetic_le_lem_2208 (core_arithmetic_le_lem_2978 hn) (witt_subspace_le_lem_906 core_arithmetic_exists_lem_758)))
  have h_step_hyp_20396 : G (s + a) ≤ G^[2] s := core_arithmetic_le_lem_1820 hG h_le_hyp_9234
  have h_step_hyp_13678 : G (s + n * k) ≤ G^[2] s := core_arithmetic_le_lem_1820 hG h_le_hyp_2586
  have h_le_hyp_11324 : s + a ≤ G^[2] s := h_le_hyp_9234.trans (mono (by norm_num))
  have core_arithmetic_eq_lem_1694 : k ≤ G^[2] s := core_arithmetic_exists_lem_758.trans (mono (by norm_num))
  have SchemesCurvesNs650 : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := witt_subspace_le_lem_906 (a := a) h_le_hyp_11324
  have h_eq_hyp_4638 := core_arithmetic_le_lem_5296 (a := a) h_le_hyp_11324
  have mvpoly_poly_eq_lem_222 := witt_subspace_le_lem_906 (a := a) h_step_hyp_20396
  have ta := core_arithmetic_le_lem_2208 mvpoly_poly_eq_lem_222 (core_arithmetic_le_lem_2770 h_eq_hyp_4638 2)
  have prod_eq_of_matrix_sum_lem := convex_measure_le_lem_3190 SchemesCurvesNs650 (convex_measure_le_lem_3190 SchemesCurvesNs650 p1 ta) (core_arithmetic_le_lem_2208 pS h_eq_hyp_4638)
  have core_arithmetic_eq_lem_17194 := convex_measure_le_lem_3190 SchemesCurvesNs650 (core_arithmetic_le_lem_2208 h_eq_hyp_4638 prod_eq_of_matrix_sum_lem) ta
  have hq3 : V.EffectiveForm.PolynomialRingsNs52.WittSubspaceHeightNs2.IsWittSubspaceLePred62 G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    core_arithmetic_le_lem_6282 hG 2 (by norm_num) (convex_measure_le_lem_3190 SchemesCurvesNs650 (convex_measure_le_lem_3190 SchemesCurvesNs650 core_arithmetic_eq_lem_17194 pS)
      (core_arithmetic_le_lem_2208 (core_arithmetic_le_lem_2978 hn) (witt_subspace_le_lem_906 core_arithmetic_eq_lem_1694)))
  have h_step_hyp_37814 : G (s + n * k) + (s + a) ≤ G^[3] s :=
    core_arithmetic_le_lem_6282 hG 2 (by norm_num) (convex_measure_le_lem_3190 SchemesCurvesNs650 (witt_subspace_le_lem_906 h_step_hyp_13678) pS)
  have val_fld_5996 : N ≤ G^[4] s := hN.trans (core_arithmetic_le_lem_1820 hG hq3)
  have h_step_hyp_31948 : G (G (s + n * k) + (s + a)) ≤ G^[4] s := core_arithmetic_le_lem_1820 hG h_step_hyp_37814
  have h_le_hyp_294 : s + a ≤ G^[4] s := h_le_hyp_9234.trans (mono (by norm_num))
  have h_step_hyp_28604 : G (s + n * k) ≤ G^[4] s := h_step_hyp_13678.trans (mono (by norm_num))
  have h_le_hyp_1842 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have h_eq_hyp_1426 : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have ArtinGaloisNs1758 : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have h_eq_hyp_9138 := core_arithmetic_le_lem_5296 (a := a) h_le_hyp_294
  have matrixLinearDef_1332 := witt_subspace_le_lem_906 (a := a) val_fld_5996
  have h_step_hyp_31060 : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    core_arithmetic_le_lem_6282 hG 4 (by norm_num) (convex_measure_le_lem_3190 ArtinGaloisNs1758 (convex_measure_le_lem_3190 ArtinGaloisNs1758 (convex_measure_le_lem_3190 ArtinGaloisNs1758
      (convex_measure_le_lem_3190 ArtinGaloisNs1758 (witt_subspace_le_lem_906 h_step_hyp_31948) matrixLinearDef_1332) (core_arithmetic_le_lem_2770 h_eq_hyp_9138 4)) (witt_subspace_le_lem_906 h_step_hyp_28604))
      (core_arithmetic_le_lem_2208 core_arithmetic_le_lem_6116 (core_arithmetic_le_lem_2770 h_eq_hyp_9138 2)))
  have h_step_hyp_37202 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    core_arithmetic_le_lem_6282 hG 4 (by norm_num) (convex_measure_le_lem_3190 ArtinGaloisNs1758 (convex_measure_le_lem_3190 ArtinGaloisNs1758 (convex_measure_le_lem_3190 ArtinGaloisNs1758 (witt_subspace_le_lem_906 h_eq_hyp_1426)
      (core_arithmetic_le_lem_6072 (by norm_num))) (core_arithmetic_le_lem_2208 (convex_measure_le_lem_3190 ArtinGaloisNs1758
        (core_arithmetic_le_lem_2208 (core_arithmetic_le_lem_6072 (by norm_num)) matrixLinearDef_1332) r1) (witt_subspace_le_lem_906 h_le_hyp_1842))) r1)
  have h_eq_hyp_7966 := core_arithmetic_le_lem_1820 hG h_step_hyp_31060
  have h_step_hyp_35692 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := h_step_hyp_37202.trans (mono (by norm_num))
  have h7 := core_arithmetic_le_lem_6282 hG 6 (by norm_num) (convex_measure_le_lem_3190 (by omega) (witt_subspace_le_lem_906 h_eq_hyp_7966) (witt_subspace_le_lem_906 h_step_hyp_35692))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)

end Arithmetic2.RelativeForm
