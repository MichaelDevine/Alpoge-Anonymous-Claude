module
public import Proofs.AbelianHeights.WittSubspaceNs60HeightFinrankLt70

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60
open MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Height
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

open WittSubspaceWeightNs6 in
theorem witt_subspace_eq_lem_962 : IsWittSubspaceEqPred830 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 computable_eq_lem_998 merge mvpolyPolyDef_368 input denominator h_step_hyp_34756
  intro γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d hW hn h_step_hyp_44322 h_step_hyp_44314 δ hδ C0
  classical
  obtain ⟨den, cof, num, hpres⟩ := mvpolyPolyDef_368 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e hW
  obtain ⟨k', hk'⟩ := input γ σ ν ζ φ 𝒜 n k e den cof num hn hW hpres
  choose h_matrix_hyp_2 h_step_hyp_46006 h_step_hyp_17798 using fun f i => abelian_heights_le_of_mvpoly_poly_lem_16 (𝒜.z f i)
  choose h_step_hyp_2186 h_step_hyp_63206 h_eq_hyp_5980 using fun f => abelian_heights_le_of_mvpoly_poly_lem_16 (𝒜.β f)
  obtain ⟨ComplexAnalyticNs58, h_step_hyp_10794, hAD⟩ := abelian_heights_le_of_mvpoly_poly_lem_2 𝒜.D
  have h_sum_le_hyp_42 : 0 ≤ ∑ f, ∑ i, h_matrix_hyp_2 f i := Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun i _ => h_step_hyp_46006 f i
  have h_sum_le_hyp_44 : 0 ≤ ∑ f, h_step_hyp_2186 f := Finset.sum_nonneg fun f _ => h_step_hyp_63206 f
  obtain ⟨MatrixLinearNs942, h_eq_hyp_5310⟩ : ∃ MatrixLinearNs942 : ℝ, MatrixLinearNs942 = (∑ f, ∑ i, h_matrix_hyp_2 f i + ∑ f, h_step_hyp_2186 f + ComplexAnalyticNs58) * (|C0| + 2) := ⟨_, rfl⟩
  obtain ⟨MatrixLinearNs1586, h_eq_hyp_1912⟩ := merge ζ φ d (n * k) MatrixLinearNs942
  obtain ⟨km, artin_galois_eq_lem_8704⟩ : ∃ km : ℕ, km = max k' (max (k + 1) (max MatrixLinearNs1586 (max ⌈2 * d * Fintype.card (σ ⊕ ν) * |C0|⌉₊
      (max (d * Fintype.card γ) ⌈2 / δ⌉₊)))) := ⟨_, rfl⟩
  have hkk' : k' ≤ km := by omega
  have h_le_hyp_916 : k + 1 ≤ km := by omega
  have h_lt_hyp_722 : 0 < km := by omega
  have h_le_hyp_13218 : (MatrixLinearNs1586 : ℝ) ≤ km := by exact_mod_cast (show MatrixLinearNs1586 ≤ km by omega)
  have det_ne_zero_fld : 2 * d * Fintype.card (σ ⊕ ν) * |C0| ≤ (km : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 * d * Fintype.card (σ ⊕ ν) * |C0|⌉₊ ≤ km by omega))
  have h_card_le_hyp_420 : (d : ℝ) * Fintype.card γ ≤ km := by exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have h_le_hyp_6022 : 2 / δ ≤ (km : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 / δ⌉₊ ≤ km by omega))
  have h_lt_hyp_1962 : (0 : ℝ) < km := by exact_mod_cast h_lt_hyp_722
  have h_step_hyp_55174 : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ h_lt_hyp_1962 two_pos]
    have := (div_le_iff₀ hδ).mp h_le_hyp_6022
    linarith
  intro r hr
  obtain ⟨h_step_hyp_35240, h_le_hyp_9262, h_step_hyp_3164⟩ := computable_eq_lem_998 (Option γ) (WittSubspaceNs64 (σ ⊕ ν) φ) (WittSubspaceStruct6 ζ φ) (Option σ) den num
    WittSubspaceNs64.wittSubspaceDef_16 (.inr (.inr 0)) n km d e hn h_lt_hyp_722 r hr
  obtain ⟨IsCoreArithmeticExistsPred468, h_lt_hyp_894⟩ : ∃ IsCoreArithmeticExistsPred468 : ℝ,
      IsCoreArithmeticExistsPred468 = min 1 (min (h_step_hyp_35240 / (2 * d * Fintype.card γ + 1)) (δ / (2 * (d + 1) * MatrixLinearNs1586 + 1))) := ⟨_, rfl⟩
  have h_lt_hyp_950 : 0 < IsCoreArithmeticExistsPred468 := by rw [h_lt_hyp_894]; positivity
  have h_le_hyp_13988 : IsCoreArithmeticExistsPred468 ≤ 1 := by rw [h_lt_hyp_894]; exact min_le_left _ _
  have h_le_hyp_316 : IsCoreArithmeticExistsPred468 ≤ h_step_hyp_35240 / (2 * d * Fintype.card γ + 1) := by
    rw [h_lt_hyp_894]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h_le_hyp_6010 : IsCoreArithmeticExistsPred468 ≤ δ / (2 * (d + 1) * MatrixLinearNs1586 + 1) := by
    rw [h_lt_hyp_894]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h_card_le_hyp_18 : 2 * d * Fintype.card γ * IsCoreArithmeticExistsPred468 ≤ h_step_hyp_35240 := by
    have := (le_div_iff₀ (by positivity)).mp h_le_hyp_316
    linear_combination this + h_lt_hyp_950.le
  have h_le_hyp_186 : ((d : ℝ) + 1) * MatrixLinearNs1586 * IsCoreArithmeticExistsPred468 ≤ δ / 2 := by
    have := (le_div_iff₀ (by positivity)).mp h_le_hyp_6010
    linear_combination this / 2 + h_lt_hyp_950.le / 2
  refine ⟨IsCoreArithmeticExistsPred468, h_lt_hyp_950, ?_⟩
  intro F _ _ hd J c t ϑ a b hdisc hI hc h_ne_hyp_304 val_fld_2606 hD witt_subspace_prop_of_mvpoly_poly_lem_138 hβ hfin hinf horder
  have h_le_hyp_5180 : discrLogAbsDef_6 F ≤ IsCoreArithmeticExistsPred468 * J := hdisc
  have h_le_hyp_2258 : 1 ≤ discrLogAbsDef_6 F := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).1
  have h_lt_hyp_1466 : 0 < J := by
    by_contra h
    have : IsCoreArithmeticExistsPred468 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_lt_hyp_950.le (not_lt.mp h)
    linarith
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left h_lt_hyp_1466.le h_le_hyp_13988
    linarith
  have h_le_hyp_554 : discrLogAbsDef_6 F ≤ J := h_le_hyp_5180.trans (mul_le_of_le_one_left h_lt_hyp_1466.le h_le_hyp_13988)
  have h_step_hyp_46088 : ∀ x : 𝓞 F, 0 ≤ logHeightFinrankDef_2 x := fun x => ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x 0).2.2.2.1
  have h_step_hyp_32622 : ∀ m : ℤ, logHeightFinrankDef_2 (m : 𝓞 F) = artinGaloisDef m := fun m => ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (|C0| + 1) * J := ⟨_, rfl⟩
  have h_le_hyp_4022 : 0 ≤ L := by rw [hL]; positivity
  have val_fld_5668 : L + 1 ≤ (|C0| + 2) * J := by rw [hL]; linear_combination hJ1
  have prop_fld_2202 : ∀ g, ht (c g) ≤ L := fun g => (hc g).trans (by
    rw [hL]; exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C0]) h_lt_hyp_1466.le)
  have h_abs_le_hyp_124 : C0 * J ≤ |C0| * J := mul_le_mul_of_nonneg_right (le_abs_self C0) h_lt_hyp_1466.le
  have val_fld_4704 : |C0| * J ≤ L := by rw [hL]; linear_combination h_lt_hyp_1466.le
  have h_step_hyp_16722 : ∀ l, ht (t l) ≤ L := fun l => ((h_ne_hyp_304 l).trans h_abs_le_hyp_124).trans val_fld_4704
  have h_le_hyp_12176 : ht ϑ ≤ L := (val_fld_2606.trans h_abs_le_hyp_124).trans val_fld_4704
  have h_eq_hyp_6942 := hAD F c t L h_le_hyp_4022 prop_fld_2202 h_step_hyp_16722
  have h_eq_hyp_6070 : ∀ A : ℝ, 0 ≤ A → A ≤ ∑ f, ∑ i, h_matrix_hyp_2 f i + ∑ f, h_step_hyp_2186 f → (A + ComplexAnalyticNs58) * (L + 1) ≤ MatrixLinearNs942 * J := by
    intro A h_ne_zero_hyp_1368 hA
    rw [h_eq_hyp_5310]
    calc (A + ComplexAnalyticNs58) * (L + 1) ≤ (∑ f, ∑ i, h_matrix_hyp_2 f i + ∑ f, h_step_hyp_2186 f + ComplexAnalyticNs58) * ((|C0| + 2) * J) :=
          mul_le_mul (by linarith) val_fld_5668 (by linarith) (by positivity)
      _ = _ := by ring
  have hz : ∀ f i, ht (mvpolyPolyDef_1352 c t ϑ (𝒜.z f i) / abelianHeightsDef_36 c t 𝒜.D) ≤ MatrixLinearNs942 * J := by
    intro f i
    have h1 := h_step_hyp_17798 f i F c t ϑ L h_le_hyp_4022 prop_fld_2202 h_step_hyp_16722 h_le_hyp_12176
    have h2 := log_height_le_lem_150 (mvpolyPolyDef_1352 c t ϑ (𝒜.z f i)) (abelianHeightsDef_36 c t 𝒜.D)
    have h3 : h_matrix_hyp_2 f i ≤ ∑ f, ∑ i, h_matrix_hyp_2 f i :=
      (Finset.single_le_sum (fun i _ => h_step_hyp_46006 f i) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun f => ∑ i, h_matrix_hyp_2 f i) (fun f _ => Finset.sum_nonneg fun i _ => h_step_hyp_46006 f i)
          (Finset.mem_univ f))
    have h4 := h_eq_hyp_6070 (h_matrix_hyp_2 f i) (h_step_hyp_46006 f i) (by linarith)
    linear_combination h2 + h1 + h_eq_hyp_6942 + h4
  have h_step_hyp_19736 : ∀ f, mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D ≠ 0 ∧
      ht (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) ≤ MatrixLinearNs942 * J := by
    intro f
    refine ⟨div_ne_zero (hβ f) hD, ?_⟩
    have h1 := h_eq_hyp_5980 f F c t ϑ L h_le_hyp_4022 prop_fld_2202 h_step_hyp_16722 h_le_hyp_12176
    have h2 := log_height_le_lem_150 (mvpolyPolyDef_1352 c t ϑ (𝒜.β f)) (abelianHeightsDef_36 c t 𝒜.D)
    have h3 : h_step_hyp_2186 f ≤ ∑ f, h_step_hyp_2186 f := Finset.single_le_sum (fun f _ => h_step_hyp_63206 f) (Finset.mem_univ f)
    have h4 := h_eq_hyp_6070 (h_step_hyp_2186 f) (h_step_hyp_63206 f) (by linarith)
    linear_combination h2 + h1 + h_eq_hyp_6942 + h4
  obtain ⟨ArtinGaloisNs452, absDef_186, h_step_hyp_56140, h_step_hyp_24528, hyc⟩ := denominator F γ c
  obtain ⟨PolynomialRingsNs1072, convex_measure_eq_lem_4552, h_step_hyp_47576, h_step_hyp_15816, polynomial_rings_le_lem_1006⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (IsCoreArithmeticExistsPred468 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, IsCoreArithmeticExistsPred468 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * (|C0| * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, |C0| * J := Finset.sum_le_sum fun l _ => (h_ne_hyp_304 l).trans h_abs_le_hyp_124
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_log_le_hyp_410 : Real.log ArtinGaloisNs452 ≤ d * (Fintype.card γ * (IsCoreArithmeticExistsPred468 * J)) := by
    rw [← hdR]; exact h_step_hyp_24528.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have h_step_hyp_27478 : ∀ g, logHeightFinrankDef_2 (absDef_186 g) ≤ 2 * d * (Fintype.card γ * (IsCoreArithmeticExistsPred468 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have h_log_le_hyp_908 : Real.log PolynomialRingsNs1072 ≤ d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := by
    rw [← hdR]; exact h_step_hyp_15816.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have h_step_hyp_40762 : ∀ l, logHeightFinrankDef_2 (convex_measure_eq_lem_4552 l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := fun l => by
    rw [← hdR]; exact (polynomial_rings_le_lem_1006 l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have h_step_hyp_16640 : logHeightFinrankDef_2 (ArtinGaloisNs452 : 𝓞 F) = Real.log ArtinGaloisNs452 := by
    rw [← log_abs_eq_lem_2 ArtinGaloisNs452 h_step_hyp_56140, ← h_step_hyp_32622]; norm_cast
  have h_step_hyp_54780 : logHeightFinrankDef_2 (PolynomialRingsNs1072 : 𝓞 F) = Real.log PolynomialRingsNs1072 := by
    rw [← log_abs_eq_lem_2 PolynomialRingsNs1072 h_step_hyp_47576, ← h_step_hyp_32622]; norm_cast
  have h_step_hyp_45688 : 2 * d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right det_ne_zero_fld h_lt_hyp_1466.le
    linarith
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
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := by positivity
  have matrix_linear_exists_lem_288 : PolynomialRingsNs2298 den num km h_step_hyp_35240 J c' submoduleDef_176 τ (ArtinGaloisNs452 : ℤ) := by
    refine ⟨h_le_hyp_5180.trans (mul_le_mul_of_nonneg_right ?_ h_lt_hyp_1466.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : IsCoreArithmeticExistsPred468 ≤ h_step_hyp_35240 := h_le_hyp_316.trans (div_le_self h_le_hyp_9262.le (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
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

end Arithmetic2.V.WittSubspaceNs60
