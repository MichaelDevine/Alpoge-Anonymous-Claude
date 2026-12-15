import Proofs.WittSubspace.Data2Log42Part2
import Proofs.CombinatoricsGraph.FNormLe1184Part2
import Proofs.CoreArithmetic.FIdealNormIdeal

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open scoped nonZeroDivisors

namespace WittSubspaceNs822
variable {F : Type} [Field F] [NumberField F]

theorem inf_place_log_le_lem (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem inf_place_le_lem_24 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem inf_place_log_le_lem_4 (w : InfinitePlace F) (a b c : F) : w (a - b * c) ≤ w a + w b * w c := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub, map_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_mul])

theorem log_le_lem_598 (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : logHeightFinrankDef_2 x ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

theorem log_le_lem_1014 (x y : 𝓞 F) {B : ℝ} (hB : 1 ≤ B)
    (h : house (x : F) ≤ B * max 1 (house (y : F))) :
    logHeightFinrankDef_2 x ≤ Real.log B + logHeightFinrankDef_2 y := by
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  calc logHeightFinrankDef_2 x ≤ Real.log (B * max 1 (house (y : F))) :=
        log_le_lem_598 x (one_le_mul_of_one_le_of_one_le hB hy) h
    _ = Real.log B + logHeightFinrankDef_2 y := Real.log_mul (by linarith) (by linarith)

theorem inf_place_prop_of_ideal_norm_ideal_lem (x y : 𝓞 F) (hx : x ≠ 0) (hμ : 0 < finrankExpDef_4 F)
    (hN : Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logDef_42 F) :
    ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 ∧
      ((FractionalIdeal.absNorm ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :
          ℚ) : ℝ) ≤
        ∏ w : InfinitePlace F, (3 * finrankExpDef_4 F) ^ w.mult := by
  refine ⟨?_, ?_⟩
  · rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    intro h
    have hmem : x ∈ (Ideal.span {x, y} : Ideal (𝓞 F)) := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hmem
    exact hx hmem
  · rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    push_cast
    rcases (Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span {x, y}))).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · calc ((Ideal.absNorm (Ideal.span {x, y}) : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * logDef_42 F) :=
            (Real.log_le_iff_le_exp hpos).1 hN
        _ = (3 * finrankExpDef_4 F) ^ finrank ℚ F := by
            rw [logDef_42, ← Real.log_pow, Real.exp_log (by positivity)]

end WittSubspaceNs822

open WittSubspaceNs822 in
theorem witt_subspace_le_lem_1078 (hB : InfPlaceIdealNormIdealStruct18) (hR : InfPlaceStruct2) (hC : FinrankLogStruct8) :
    WittSubspaceNs822 := by
  intro F _ _ x y hx hx1 hN
  have hμ : 2 ≤ finrankExpDef_4 F := (hC F).2.1
  obtain ⟨hI0, hnorm⟩ := inf_place_prop_of_ideal_norm_ideal_lem x y hx (by linarith) hN
  obtain ⟨u, h_mem_hyp_2442, hu⟩ := hB F _ (fun _ => 3 * finrankExpDef_4 F) hI0 (fun _ => by positivity) hnorm
  obtain ⟨M, hMI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 h_mem_hyp_2442
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.1 hMI
  obtain ⟨c, hc⟩ := hR F t x hx
  set μ := finrankExpDef_4 F with h_step_hyp_50600
  have hM : ∀ w : InfinitePlace F, 3 * μ ^ 2 ≤ w (M : F) ∧ w (M : F) ≤ 9 * μ ^ 2 := fun w => by
    have := hu w
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  have hℓ : logDef_42 F = Real.log (3 * μ) := rfl
  refine ⟨s + c * y, t - c * x, M, by rw [← hst]; ring, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    rintro rfl
    have := (hM w₀).1
    simp only [map_zero] at this
    nlinarith
  · have h_eq_hyp_32 : house (M : F) ≤ (3 * μ) ^ 2 :=
      inf_place_log_le_lem _ (by positivity) fun w => (hM w).2.trans (by nlinarith)
    calc logHeightFinrankDef_2 M ≤ Real.log ((3 * μ) ^ 2) := log_le_lem_598 M (one_le_pow₀ (by linarith)) h_eq_hyp_32
      _ = 2 * logDef_42 F := by rw [Real.log_pow, hℓ]; norm_num
  · have ht : house (((t - c * x : 𝓞 F)) : F) ≤ (3 * μ) * max 1 (house (x : F)) :=
      inf_place_log_le_lem _ (by positivity) fun w => (hc w).trans (by
        have h1 : w (x : F) ≤ max 1 (house (x : F)) := (inf_place_le_lem_24 w _).trans (le_max_right _ _)
        have h2 : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)])
    have := log_le_lem_1014 (t - c * x) x (by linarith) ht
    rw [hℓ]; linarith
  · have key : ∀ w : InfinitePlace F, w ((s + c * y : 𝓞 F) : F) ≤ 9 * μ ^ 2 + μ * w (y : F) :=
        fun w => by
      have e : ((s + c * y : 𝓞 F) : F) * (x : F) = (M : F) - ((t - c * x : 𝓞 F) : F) * (y : F) := by
        rw [← hst]; push_cast; ring
      have hmul : w (((s + c * y : 𝓞 F) : F) * (x : F)) =
          w ((s + c * y : 𝓞 F) : F) * w (x : F) := by
        simp only [← InfinitePlace.norm_embedding_eq, map_mul]
      have hy0 : 0 ≤ w (y : F) := (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq w _)
      have h1 : w ((s + c * y : 𝓞 F) : F) * w (x : F) ≤ 9 * μ ^ 2 + μ * w (x : F) * w (y : F) := by
        rw [← hmul, e]
        refine (inf_place_log_le_lem_4 w _ _ _).trans ?_
        nlinarith [(hM w).2, mul_le_mul_of_nonneg_right (hc w) hy0]
      have h_eq_hyp_7864 := hx1 w
      rcases le_or_gt (w ((s + c * y : 𝓞 F) : F) - μ * w (y : F)) 0 with h | h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_7864 h.le]
    have hs : house (((s + c * y : 𝓞 F)) : F) ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) := by
      refine inf_place_log_le_lem _ (by positivity) fun w => (key w).trans ?_
      have h1 : w (y : F) ≤ max 1 (house (y : F)) := (inf_place_le_lem_24 w _).trans (le_max_right _ _)
      have h2 : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
      calc 9 * μ ^ 2 + μ * w (y : F) ≤ (9 * μ ^ 2 + μ) * max 1 (house (y : F)) := by
            nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)]
        _ ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have := log_le_lem_1014 (s + c * y) y (one_le_pow₀ (by linarith)) hs
    rw [Real.log_pow, ← hℓ] at this
    push_cast at this
    linarith

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm

variable {F : Type} [Field F] [NumberField F]

private theorem mvpoly_poly_eq_lem_864 {R : Type} [CommRing R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra coeff_ne_zero_of_val_lem
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero coeff_ne_zero_of_val_lem)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem witt_subspace_ne_zero_of_mvpoly_poly_lem_2 {R : Type} [CommRing R] [IsDomain R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a)
    (core_arithmetic_eq_lem_15176 : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have abelianHeightsDef_556 : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [abelianHeightsDef_556]
  rw [mvpoly_poly_eq_lem_864 hG, mvpoly_poly_eq_lem_864 hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) core_arithmetic_eq_lem_15176 h1.symm

private theorem log_le_of_inf_place_lem_30 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B)
    (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    logHeightFinrankDef_2 x ≤ Real.log B := by
  unfold logHeightFinrankDef_2
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

private theorem log_exp_le_lem_150 {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) :
    logHeightFinrankDef_2 x ≤ H := by
  unfold logHeightFinrankDef_2
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H

theorem witt_subspace_prop_lem_522 (hB : WittSubspaceNs840) (hC : FinrankLogStruct8) (hSC : Arithmetic2.WittSubspaceNs82.CombinatoricsGraphNs912)
    (hSA : Arithmetic2.WittSubspaceNs82.PolynomialRingsNs1438) (hSK : Arithmetic2.WittSubspaceNs82.MvpolyPolyLogStruct8)
    (hV : Arithmetic2.WittSubspaceNs82.PolynomialRingsNs354)
    (hR : Arithmetic2.WittSubspaceNs82.PolynomialRingsNs380) (hTS : Arithmetic2.WittSubspaceNs82.AbelianHeightsNs418)
    (h_step_hyp_36386 : Arithmetic2.WittSubspaceNs82.MvpolyPolyStruct32) : MvpolyPolyInfPlaceStruct2 := by
  intro F _ _ q G H a b hG hH hcoeff hb core_arithmetic_eq_lem_15176 hL
  obtain ⟨-, hμ, -, -, -⟩ := hC F
  obtain ⟨a₁, b₁, hb₁, hab, h_step_hyp_14294, hnorm⟩ := hB F a b hb
  set h := AbcStatement.ht ((a : F) / b)
  set μ := finrankExpDef_4 F
  set L := Real.log (2 * (finrank ℚ F + q + 1))
  have h_ne_zero_hyp_1506 : G ≠ 0 := by rintro rfl; simp at core_arithmetic_eq_lem_15176
  have h_lt_hyp_1674 : 0 < μ := by linarith
  have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_eq_hyp_1946 : Real.log 2 ≤ Real.log μ := Real.log_le_log (by norm_num) hμ
  have h_le_hyp_4022 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := by linarith
  have h_log_le_hyp_1030 : Real.log (3 * μ * Real.exp h) = logDef_42 F + h := by
    rw [Real.log_mul (by positivity) (Real.exp_pos h).ne', Real.log_exp]; rfl
  have hB1 : 1 ≤ 3 * μ * Real.exp h := by nlinarith [Real.one_le_exp infPlaceFinPlaceDiscrDef]
  have h_step_hyp_61000 : ∀ w : InfinitePlace F, h + Real.log μ ≤ Real.log (max (w (a₁ : F)) (w (b₁ : F))) := by
    intro w
    calc h + Real.log μ = Real.log (μ * Real.exp h) := by
          rw [Real.log_mul h_lt_hyp_1674.ne' (Real.exp_pos h).ne', Real.log_exp]; ring
      _ ≤ _ := Real.log_le_log (by positivity) (h_step_hyp_14294 w).1
  obtain ⟨j, hj, h_sum_le_hyp_66, hwx⟩ := hSC F q G h_ne_zero_hyp_1506 hG a₁ b₁ _ h_step_hyp_61000
  obtain ⟨-, h_step_hyp_42384, h_step_hyp_32660, -, -⟩ := hSA (𝓞 F) (j : 𝓞 F) G
  have zmodDef_48 : eval ![a₁ + j * b₁, b₁] (mvpolyPolyMvpolyDef_28 j G) = eval ![a₁, b₁] G := h_step_hyp_42384 a₁ b₁
  have hv₁ : eval ![a₁, b₁] G ≠ 0 := witt_subspace_ne_zero_of_mvpoly_poly_lem_2 hG hb₁ hab core_arithmetic_eq_lem_15176
  have hxc : ((a₁ + j * b₁ : 𝓞 F) : F) = (a₁ : F) + j * b₁ := by push_cast; rfl
  have h_mem_hyp_2074 : Ideal.span {a₁ + (j : 𝓞 F) * b₁, b₁} = Ideal.span {a₁, b₁} :=
    Ideal.span_pair_add_mul_right a₁ b₁ _
  have h_lt_hyp_1456 : ((j : ℝ) + 1) ≤ finrank ℚ F + q + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have h_lt_hyp_842 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_hyp_4094 : ∀ i, logHeightFinrankDef_2 (G.coeff i) ≤ H := fun i => log_exp_le_lem_150 hH (hcoeff i)
  have h_step_hyp_47216 : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → logHeightFinrankDef_2 c ≤
      h + logDef_42 F :=
    fun c hc => (log_le_of_inf_place_lem_30 hB1 hc).trans h_log_le_hyp_1030.le |>.trans (by linarith)
  have ha₁ : logHeightFinrankDef_2 a₁ ≤ h + logDef_42 F := h_step_hyp_47216 a₁ fun w => (le_max_left _ _).trans (h_step_hyp_14294 w).2
  have h_le_hyp_10634 : logHeightFinrankDef_2 b₁ ≤ h + logDef_42 F := h_step_hyp_47216 b₁ fun w => (le_max_right _ _).trans (h_step_hyp_14294 w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, h_le_hyp_10634, ?_,
      ?_, ?_, ?_⟩
  · show Arithmetic2.WittSubspaceNs82.coeffSumDef_4 (Arithmetic2.WittSubspaceNs82.wittSubspaceDef_454 (j : 𝓞 F) G) 0 1 ≠ 0
    rw [h_step_hyp_32660]
    exact h_sum_le_hyp_66
  · rw [zmodDef_48]; exact hv₁
  · intro w
    have h1 := hwx w
    rw [← hxc] at h1
    have h2 : h - L ≤ Real.log (w ((a₁ + j * b₁ : 𝓞 F) : F)) := by linarith
    refine ⟨?_, h2⟩
    by_contra hlt
    have := Real.log_nonpos (apply_nonneg w _) (le_of_lt (not_le.mp hlt))
    linarith
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤
        ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (h_step_hyp_14294 w).2
      have h_step_hyp_18248 := (le_max_right _ _).trans (h_step_hyp_14294 w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq,
          InfinitePlace.norm_embedding_eq]
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine (log_le_of_inf_place_lem_30 (one_le_mul_of_one_le_of_one_le hj1 hB1) hx).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), h_log_le_hyp_1030]
    linarith [Real.log_le_log (by positivity) h_lt_hyp_1456]
  · rw [h_mem_hyp_2074]; exact hnorm
  · rw [zmodDef_48]
    refine (hV F q G H a₁ b₁ hG hH h_step_hyp_4094).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    nlinarith [max_le ha₁ h_le_hyp_10634]
  · have h_integral_hyp_2 := hR F q (Arithmetic2.WittSubspaceNs82.wittSubspaceDef_454 (j : 𝓞 F) G) _ _ hb₁
      (show Arithmetic2.WittSubspaceNs82.coeffSumDef_4 _ _ _ ≠ 0 by rw [h_step_hyp_42384]; exact hv₁)
    rw [h_step_hyp_36386, hTS F q G a b a₁ b₁ hG hb hb₁ hab, h_mem_hyp_2074] at h_integral_hyp_2
    rw [div_le_iff₀ h_lt_hyp_842]
    have : IsMvpolyPolyPrimeSpectrumLtPred q G a b = Arithmetic2.WittSubspaceNs82.IsPrimeSpectrumIdealNormIdealLtPred10 q G a b := rfl
    rw [this]
    exact h_integral_hyp_2.trans (by linarith)
  · intro i
    refine (hSK F q G H j hG hH h_step_hyp_4094 i).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left h_lt_hyp_1456 (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

private theorem witt_subspace_eq_of_mvpoly_poly_lem_460 {R : Type} [CommRing R] {r : ℕ} (z : MvpolyPolyStruct418 r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : MvpolyPolyStruct418 r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : MvpolyPolyStruct418 r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]

private theorem prod_le_of_inf_place_lem_2 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F)
    (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))

private theorem witt_subspace_le_of_inf_place_log_lem_2 (hL : CoreArithmeticNs1100) {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤
        logNorm x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have diff_on_diff_exists_lem_8 : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F,
      w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [diff_on_diff_exists_lem_8] at key
  nlinarith

theorem witt_subspace_prop_lem_306 : ∀ (_ : FinrankLogStruct8) (_ : CoreArithmeticNs1100) (_ : MvpolyPolyInfPlaceStruct2) (_ : WittSubspaceStruct282)
    (_ : WittSubspaceNs446) (_ : WittSubspaceNs146) (_ : WittSubspaceNs822), MvpolyPolyFinrankStruct48 := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH h_step_hyp_40776 hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, h_step_hyp_15620, h_step_hyp_21018, hnorm, h_eq_hyp_1020, h_integral_hyp_2, h_step_hyp_60810⟩ :=
    hP F q G H a b hG hH h_step_hyp_40776 hb hab hh
  set Y := eval ![x, y] (mvpolyPolyMvpolyDef_28 j G) with h_step_hyp_54166
  obtain ⟨β, ζ, s₀, h_step_hyp_5252, hs₀, h_step_hyp_49834, h_step_hyp_15570, h_step_hyp_56844⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, h_step_hyp_59986, h_eq_hyp_7718, hlu, h_step_hyp_10774, h_eq_hyp_1620, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have h_ne_zero_hyp_1598 : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have h_ne_zero_hyp_34 : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) h_ne_zero_hyp_1598
  have h_step_hyp_42620 : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    prod_le_of_inf_place_lem_2 x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, h_step_hyp_27136, h_step_hyp_34322⟩ := hS F β ζ s₀ (x ^ K * ψ) h_step_hyp_5252 h_ne_zero_hyp_34 h_step_hyp_42620
  obtain ⟨s', t', M, h_step_hyp_22856, prop_fld_1538, h_log_le_hyp_124, hlt', h_le_hyp_1380⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have h_log_hyp_534 : AbcStatement.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ logNorm x :=
    witt_subspace_le_of_inf_place_log_lem_2 hL x hx0 _ fun w => (hw w).2
  have hlφ : logNorm (x ^ K * ψ) = K * logNorm x + logNorm ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) h_ne_zero_hyp_1598).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have h_step_hyp_17524 : logHeightFinrankDef_2 (x ^ K * ψ) ≤ K * logHeightFinrankDef_2 x + logHeightFinrankDef_2 ψ := by
    linarith [(Arithmetic2.F.combinatorics_graph_eq_lem_1352 F (x ^ K) ψ).1, Arithmetic2.F.abs_sum_prod_le_lem_6 Arithmetic2.F.combinatorics_graph_eq_lem_1352 x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      schemes_curves_iff_lem_148 := hY
      ne := ⟨hs₀, hn₀, prop_fld_1538, hx0, h_ne_zero_hyp_34⟩
      coeff := h_step_hyp_60810
      const := ⟨h_step_hyp_49834, h_step_hyp_59986, h_log_le_hyp_124⟩
      value := h_eq_hyp_1020
      point := ⟨h_step_hyp_15620, h_step_hyp_21018, h_log_hyp_534⟩
      unit := ⟨h_step_hyp_15570, h_step_hyp_56844⟩
      wittSubspaceDef_534 := ?_
      val_fld_6106 := ?_
      sizes := ⟨h_step_hyp_27136, (by linarith : logHeightFinrankDef_2 ρ' ≤ logHeightFinrankDef_2 β + 3 * logDef_42 F), h_eq_hyp_7718, h_le_hyp_1380, hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [mvpolyPolyMvpolyDef_270, witt_subspace_eq_of_mvpoly_poly_lem_460, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul,
          map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← h_step_hyp_54166]
    · rw [← h_step_hyp_5252]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr h_step_hyp_22856
  · show K * logNorm x + ((1 - 2 / (r : ℝ)) * logNorm Y - IsMvpolyPolyPrimeSpectrumLtPred q G a b - logDef_42 F) ≤
      logNorm (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show logHeightFinrankDef_2 (x ^ K * ψ) ≤ K * logHeightFinrankDef_2 x + logNorm Y + r ^ 4 * logDef_42 F
    linarith

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2

end
