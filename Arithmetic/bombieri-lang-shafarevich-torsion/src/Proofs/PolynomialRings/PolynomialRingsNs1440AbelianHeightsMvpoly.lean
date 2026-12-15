import Proofs.ArtinGalois.SharpFormLogPrimeEq
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe
import Proofs.CoreArithmetic.SharpFormCoreArithmeticNs2792

noncomputable section
namespace Arithmetic2.V.SharpForm.PolynomialRingsNs1440
open NumberField Module Height MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties SchemesCurvesPointsNs
open AbcStatement (tower)
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs)

private theorem abelian_heights_prop_of_mvpoly_poly_lem_2 {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : ConvexMeasurePermNs 2 b P) : Bounded2 b P :=
  ⟨h.1, h.2⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_112 {σ : Type} {g b : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ b) (h : Bounded2 g P) :
    ConvexMeasurePermNs 2 b P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem abelian_heights_prop_lem_178 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, core_arithmetic_eq_lem_15176⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, core_arithmetic_eq_lem_15176⟩

private theorem polynomial_rings_prop_lem_1934 {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, AlgOfSize g τ f) : IsTranscendenceBasis ℚ τ := by
  rw [hτ.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun f => ?_⟩
  by_contra hf
  obtain ⟨g, H, hH, -, witt_subspace_eq_zero_lem_174⟩ := h f
  have hind := (hτ.option_iff_transcendental f).2 hf
  apply hH
  have h1 : aeval (fun o : Option (Fin n) => o.elim f τ) (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact witt_subspace_eq_zero_lem_174
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hind
    exact hind (h1.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem polynomial_rings_ne_zero_lem_36 {k : Type} [Field k] {V : SchemesCurvesPointsNs k} {D : V.SchemesCurvesNs8}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.IsSchemesCurvesMemPred18 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem polynomial_rings_prop_lem_1316 {F : Type} [Field F] [NumberField F] {𝒢 : Germ F} {Φ Ψ : Set 𝒢.K} (h : Φ ⊆ Ψ)
    {N : ℕ+} {w : Place F} {ℓ : ℝ} (hΦ : 𝒢.IsLogExistsPred50 Φ N w ℓ) : 𝒢.IsLogExistsPred50 Ψ N w ℓ := by
  obtain ⟨u, hu, matrix_eq_zero_lem_168, hle⟩ := hΦ
  exact ⟨u, fun i => h (hu i), matrix_eq_zero_lem_168, hle⟩

def polynomialRingsDef_868 {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s)
    (deriv_sum_eq_of_coeff_lem : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (diff_deriv_eq_lem_12 : ∀ a b, deriv_sum_eq_of_coeff_lem b (𝒜.τ a) = if a = b then 1 else 0) (hτ : IsTranscendenceBasis ℚ 𝒜.τ)
    {F : Type} [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 V.K F) (hloc : Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs82 z)
    (h_eq_hyp_7502 : Subfield.closure (z.A : Set V.K) = ⊤) (hmem : ∀ i, 𝒜.τ i ∈ z.A) : Germ F where
  K := V.K
  s := V.dim
  T := 𝒜.τ
  basis := hτ
  D := ⇑deriv_sum_eq_of_coeff_lem
  dual i j := by
    rw [diff_deriv_eq_lem_12 j i]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  z := z
  isLocal := hloc
  mvpoly_poly_exists_lem_126 := h_eq_hyp_7502
  mem := hmem

variable {F : Type} [Field F] [NumberField F]

open Classical in
def IsLogPrimeExistsPred2 {ι : Type} (κ : ι → F) (φ : F) (c : Place F → ι) (T : Finset (Place F)) (h : T → F)
    (w : Place F) : ℝ :=
  -Real.log (w.norm (κ (c w) / φ * if hw : w ∈ T then h ⟨w, hw⟩ else 1)) - if w ∈ T then w.logNorm else 0

private theorem log_prop_of_supp_lem (hPL : WittSubspaceNs188) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F)
    (hφ : φ ≠ 0) (c : Place F → ι) (T : Finset (Place F)) (h : T → F) (hh : ∀ w, h w ≠ 0) :
    (IsLogPrimeExistsPred2 κ φ c T h).support.Finite ∧ ∑ᶠ w, IsLogPrimeExistsPred2 κ φ c T h w =
      (∑ᶠ w : Place F, -Real.log (w.norm (κ (c w)))) + ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.logNorm) := by
  classical
  obtain ⟨hm, -, hp, -, -⟩ := hPL F
  have hpos : ∀ (w : Place F) (x : F), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  set A : Place F → ℝ := fun w => Real.log (w.norm (κ (c w))) with hA
  set B : Place F → ℝ := fun w => Real.log (w.norm φ) with hB
  set C : Place F → ℝ :=
    fun w => if hw : w ∈ T then Real.log (w.norm (h ⟨w, hw⟩)) + w.logNorm else 0 with hC
  have matrix_linear_exists_lem_288 : ∀ w, IsLogPrimeExistsPred2 κ φ c T h w = -A w + B w - C w := by
    intro w
    have hk := hpos w _ (hκ (c w))
    have hf := hpos w _ hφ
    have hmul : ∀ x y : F, w.norm (x * y) = w.norm x * w.norm y := fun x y => (hm w x y).1
    have hinv : ∀ x : F, w.norm x⁻¹ = (w.norm x)⁻¹ := fun x => (hm w x x).2.1
    by_cases hw : w ∈ T
    · have hx := hpos w _ (hh ⟨w, hw⟩)
      simp only [IsLogPrimeExistsPred2, hA, hB, hC, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv, hinv]
      rw [Real.log_mul (by positivity) hx.ne', Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
    · simp only [IsLogPrimeExistsPred2, hA, hB, hC, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv, hinv]
      have h1 : w.norm 1 = 1 := by
        have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
        have h2 := (hm w 1 1).1
        rw [mul_one] at h2
        exact mul_left_cancel₀ h0 (h2.symm.trans (mul_one _).symm)
      rw [h1, mul_one, Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
  have h_step_hyp_27306 : ∀ w, w ∉ T → C w = 0 := fun w hw => by simp only [hC, hw, ↓reduceDIte]
  have h_step_hyp_352 : (Function.support A).Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨c w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one]
  have hBf : (Function.support B).Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have hCf : (Function.support C).Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (h_step_hyp_27306 w (Finset.mem_coe.not.mp hT))
  have h_supp_eq_hyp_16 : (Function.support fun w => -A w).Finite :=
    h_step_hyp_352.subset fun w hw h0 => hw (show -A w = 0 by rw [h0, neg_zero])
  have hAB : (Function.support fun w => -A w + B w).Finite :=
    (h_supp_eq_hyp_16.union hBf).subset (Function.support_add _ _)
  have heq : IsLogPrimeExistsPred2 κ φ c T h = fun w => -A w + B w - C w := funext matrix_linear_exists_lem_288
  refine ⟨heq ▸ (hAB.union hCf).subset (Function.support_sub _ _), ?_⟩
  rw [heq, finsum_sub_distrib hAB hCf, finsum_add_distrib h_supp_eq_hyp_16 hBf]
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have hsC : ∑ᶠ w, C w = ∑ w : T, (Real.log (w.1.norm (h w)) + w.1.logNorm) := by
    rw [finsum_eq_sum_of_support_subset C (s := T) fun w hw => by
      by_contra hT
      exact hw (h_step_hyp_27306 w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T C]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hC, w.2, ↓reduceDIte]
  have h_sum_hyp_338 : ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.logNorm) =
      -∑ w : T, (Real.log (w.1.norm (h w)) + w.1.logNorm) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsB, hsC, h_sum_hyp_338]
  ring

private theorem abelian_heights_le_of_log_lem_6 {h_step_hyp_19484 MatrixLinearNs718 H Y S B E d idealNormIdealDiscrDef_2 C1 PolynomialRingsNs736 g : ℝ} (hsum : MatrixLinearNs718 = h_step_hyp_19484) (h_eq_hyp_322 : MatrixLinearNs718 ≤ 1 / B * H + E + 2 * d * idealNormIdealDiscrDef_2)
    (hH : H ≤ S * (Y + d * C1)) (h_ne_zero_hyp_280 : 0 ≤ H) (hS : 0 < S) (hSB : (g + 1) * S ≤ B) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hC : 2 * idealNormIdealDiscrDef_2 + C1 ≤ PolynomialRingsNs736) (val_fld_5610 : 0 ≤ C1) : h_step_hyp_19484 ≤ 1 / (g + 1) * Y + (E + d * PolynomialRingsNs736) := by
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hSB
  have h_le_hyp_4622 : 0 ≤ Y + d * C1 := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  have h1 : 1 / B * H ≤ 1 / (g + 1) * (Y + d * C1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hB]
    calc H ≤ S * (Y + d * C1) := hH
      _ = 1 / (g + 1) * (Y + d * C1) * ((g + 1) * S) := by field_simp
      _ ≤ 1 / (g + 1) * (Y + d * C1) * B := by
        apply mul_le_mul_of_nonneg_left hSB
        positivity
  have h2 : 1 / (g + 1) * (d * C1) ≤ d * C1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hd val_fld_5610]
  have h3 : d * (2 * idealNormIdealDiscrDef_2 + C1) ≤ d * PolynomialRingsNs736 := mul_le_mul_of_nonneg_left hC hd
  rw [← hsum]
  nlinarith

structure CoreArithmeticNs2644 (g j β Z C a L : ℕ) (N : ℕ+) : Prop where
  artin_galois_eq_lem_7100 : IsLogPrimeEqPred 1 (size (g + 1 + sumDef_256 (g + 1) 5)) = N
  rank : g + 1 ≤ a
  level : L = a + (g + 1 + sumDef_256 (g + 1) 4)
  size_le : size (L + sumDef_256 a 3) ≤ Z
  count : ∀ q s, q + s ≤ g → (q + 1) * (s + s + size (sumDef_256 g 2) * (g + 2) ^ (2 * g + 3)) ≤ 2 ^ β
  frame : 2 ^ (g + 1 + sumDef_256 (g + 1) 4 + sumDef_256 (g + 1) 2) ≤ β
  family : ∀ s n x, s ≤ g → n ≤ g → x ≤ (g + 2) ^ (2 * g + 3) → s + x ^ n ≤ a ∧ s + s ^ n ≤ a
  slope : (j + 1) * size (g + 1 + sumDef_256 (g + 1) 3) ≤ 2 ^ β
  log_le_lem_222 : ∀ n ≤ g, 2 * Real.log ((N ^ (n + 1) * IsLogPrimeEqPred N (size (L + sumDef_256 a 5)) : ℕ+) : ℕ) +
    (1 + 2 * Real.log (IsLogPrimeEqPred N (size (g + 1 + sumDef_256 (g + 1) 5)) : ℕ)) ≤ C

theorem polynomial_rings_eq_lem_4060 (hPL : WittSubspaceNs188) (h_step_hyp_40508 : AbelianHeightsStruct226) (h_step_hyp_21180 : MvpolyPolySumStruct8) (hLP : SchemesCurvesNs394) (h_step_hyp_1986 : ValStruct54)
    (hSR : ArtinGaloisStruct590) (hCe : NcardAbsStruct10) (h_step_hyp_28634 : NcardStruct) (hBC : ArtinGaloisStruct414) (h_step_hyp_24600 : ArtinGaloisStruct518)
    (h_le_hyp_3870 : ArtinGaloisStruct56) {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (h_le_hyp_14450 : LogHeightDiscrFinrankStruct12 e err) (β : ℕ → ℕ → ℕ)
    (Z B : ℕ → ℕ) (hN : ∀ g j, ∃ a L N, CoreArithmeticNs2644 g j (β g j) (Z g) (B g) a L N) :
    CoreArithmeticNs2792 (fun g j d => e g (β g j) d + Z g) fun g j d L => err g (β g j) d L + (d * B g : ℕ) := by
  intro g j₀ k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  classical
  beta_reduce
  obtain ⟨a₂, L₂, N₁, hn⟩ := hN g j₀
  generalize β g j₀ = β₀ at hn ⊢
  generalize Z g = Z₀ at hn ⊢
  generalize B g = B₀ at hn ⊢
  obtain ⟨L₁, val_fld_5668⟩ : ∃ L₁, L₁ = g + 1 + sumDef_256 (g + 1) 4 := ⟨_, rfl⟩
  by_cases hx : Exceptional (e g β₀ (finrank ℚ F) + Z₀) (P.value_2 ∘ 𝒜.τ)
  · exact Or.inl hx
  right
  intro c T D h hc hD
  have hqs : q + s ≤ g := h𝒜.1
  have hdim : V.dim ≤ s := by
    simpa using Fintype.card_le_of_injective _ 𝒜.independent.injective.of_comp
  have c1 := abelian_heights_le_lem_298 (g + 1) 1
  have h_le_hyp_14082 : 2 * sumDef_256 (g + 1) 1 ≤ sumDef_256 (g + 1) 2 := mvpoly_poly_le_lem_146 (g + 1) 1
  have h_le_hyp_7558 : 2 * sumDef_256 (g + 1) 2 ≤ sumDef_256 (g + 1) 3 := mvpoly_poly_le_lem_146 (g + 1) 2
  have h_step_hyp_49022 : 2 * sumDef_256 (g + 1) 3 ≤ sumDef_256 (g + 1) 4 := mvpoly_poly_le_lem_146 (g + 1) 3
  have hrank := hn.rank
  have h_eq_hyp_9602 := polynomial_rings_le_lem_1804 3 hrank
  have hL2 := hn.level
  have h_le_hyp_13290 : g ≤ size (g + 1) := (Nat.le_succ g).trans (abelian_heights_le_lem_18 _)
  obtain ⟨h_step_hyp_29076, deriv_sum_eq_of_coeff_lem, diff_deriv_eq_lem_12⟩ := h_step_hyp_40508 k V 𝒜.τ 𝒜.independent
  have hτ := polynomial_rings_prop_lem_1934 𝒜.independent h_step_hyp_29076
  obtain ⟨z, witt_subspace_prop_lem_538, h_mem_hyp_1534, h_step_hyp_16736, h_step_hyp_14458⟩ := hLP k V F P
  have h_mem_hyp_3280 : ∀ i j, 𝒜.t i j ∈ z.A := fun i j =>
    (h_mem_hyp_1534 _).2 (((𝒜.mvpolyPolyDef_1202 i) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (hP i))
  let 𝒢 : Germ F := polynomialRingsDef_868 𝒜 deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12 hτ z h_step_hyp_16736 h_step_hyp_14458 fun i => h_mem_hyp_3280 0 (𝒜.base i)
  have zmodDef_48 : z.val ∘ 𝒢.T = P.value_2 ∘ 𝒜.τ := by
    rw [witt_subspace_prop_lem_538]
    rfl
  have h_not_hyp_186 : ¬ Exceptional Z₀ (z.val ∘ 𝒢.T) := fun h' =>
    hx (abelian_heights_prop_lem_178 (by omega) (zmodDef_48 ▸ h'))
  have h_not_hyp_152 : ¬ Exceptional (e g β₀ (finrank ℚ F)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (abelian_heights_prop_lem_178 (by omega) (zmodDef_48 ▸ h'))
  have h_le_hyp_4028 : ∀ a' L k', V.dim ≤ a' → a' ≤ L → L + sumDef_256 a' k' ≤ L₂ + sumDef_256 a₂ 3 → 𝒢.SchemesCurvesNs180 a' 2 L k' := by
    intro a' L k' h1 h2 h3
    exact ⟨h1, h2, le_rfl, fun H hH hs h0 => h_not_hyp_186 ⟨H, hH,
      ⟨(abelian_heights_prop_of_mvpoly_poly_lem_2 hs).1.trans ((polynomial_rings_le_lem_1326 h3).trans hn.size_le), (abelian_heights_prop_of_mvpoly_poly_lem_2 hs).2.trans
        (Nat.pow_le_pow_right two_pos ((polynomial_rings_le_lem_1326 h3).trans hn.size_le))⟩, h0⟩⟩
  have h_step_hyp_14068 : ∀ k', k' ≤ 4 → 𝒢.SchemesCurvesNs180 (g + 1) 2 (g + 1) k' := fun k' hk' =>
    h_le_hyp_4028 _ _ _ (by omega) le_rfl (by have := abelian_heights_le_lem_308 (g + 1) hk'; omega)
  have hR1 : 𝒢.SchemesCurvesNs180 (g + 1) 2 L₁ 3 := h_le_hyp_4028 _ _ _ (by omega) (by omega) (by omega)
  have h_le_hyp_668 : 𝒢.SchemesCurvesNs180 a₂ 2 L₂ 3 :=
    h_le_hyp_4028 _ _ _ (by omega) (by omega) (by omega)
  have log_height_finrank_log_le_lem_8 : ∀ f, AlgOfSize g 𝒜.τ f → Sized2 2 (g + 1) 𝒢.T f := by
    rintro f ⟨H, hH, hb, h0⟩
    exact ⟨H, hH, polynomial_rings_prop_of_mvpoly_poly_lem_112 h_le_hyp_13290 hb, h0⟩
  have h_step_hyp_46094 : ∀ i j, 𝒢.MatrixLinearNs2330 2 (g + 1) (𝒜.t i j) := fun i j => ⟨h_mem_hyp_3280 i j, log_height_finrank_log_le_lem_8 _ (h𝒜.2 i j)⟩
  have hreg : ∀ f, AlgOfSize g 𝒜.τ f → 𝒢.MatrixLinearNs2330 2 (g + 1) f := fun f hf =>
    hSR F (Fin s) 𝒢 (g + 1) 2 (g + 1) (𝒜.t 0) (h_step_hyp_14068 3 (by norm_num)) (h_step_hyp_46094 0) 𝒜.schemes_curves_ne_zero_lem_170 f (log_height_finrank_log_le_lem_8 f hf)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 := fun L => (h_step_hyp_21180 F 𝒢 (g + 1) 2 L).2.2.2.1
  have hs1 : 𝒢.s ≤ g + 1 := show V.dim ≤ g + 1 by omega
  have log_height_le_lem_26 : ∀ x y : V.K, 𝒢.MatrixLinearNs2330 2 (g + 1) x → 𝒢.MatrixLinearNs2330 2 (g + 1) y → y ≠ 0 →
      𝒢.MatrixLinearNs2330 2 (g + 2 + sumDef_256 (g + 1) 1) (x / y) ∧ z.val (x / y) = z.val x / z.val y ∧ z.val y ≠ 0 := by
    intro x y hx' hy hy0
    obtain ⟨coeff_ne_zero_of_val_lem, hyi⟩ := (h_step_hyp_21180 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 y (h_step_hyp_14068 0 (by norm_num)) hy
    have hx2 : 𝒢.MatrixLinearNs2330 2 (g + 2) x := 𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) hx'
    have hmul := matrix_linear_prop_lem_2382 𝒢 (matrix_linear_eq_of_mvpoly_poly_lem_444 (g + 2)) (by omega) (by omega) (by omega) le_rfl hx2 hyi
    have e2 : (y * y⁻¹ : V.K) = 1 := mul_inv_cancel₀ hy0
    have hv1 : z.val y * z.val y⁻¹ = 1 :=
      calc z.val y * z.val y⁻¹ = z.val (y * y⁻¹) := (artin_galois_mem_lem_24 z hy.1 hyi.1).symm
        _ = z.val 1 := by rw [e2]
        _ = 1 := tensor_liouville_eq_zero_lem_2 z
    refine ⟨by rw [div_eq_mul_inv]; exact hmul, ?_, coeff_ne_zero_of_val_lem hy0⟩
    calc z.val (x / y) = z.val (x * y⁻¹) := by rw [div_eq_mul_inv]
      _ = z.val x * z.val y⁻¹ := artin_galois_mem_lem_24 z hx2.1 hyi.1
      _ = z.val x / z.val y := by rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hv1]
  have h_step_hyp_53464 : ∀ x y : V.K, 𝒢.MatrixLinearNs2330 2 (g + 2 + sumDef_256 (g + 1) 1) x → 𝒢.MatrixLinearNs2330 2 (g + 1) y →
      𝒢.MatrixLinearNs2330 2 (g + 2 + sumDef_256 (g + 1) 1 + sumDef_256 (g + 1) 1) (x * y) ∧ z.val (x * y) = z.val x * z.val y := by
    intro x y hx' hy
    have hy2 : 𝒢.MatrixLinearNs2330 2 (g + 2 + sumDef_256 (g + 1) 1) y := 𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) hy
    exact ⟨matrix_linear_prop_lem_2382 𝒢 (matrix_linear_eq_of_mvpoly_poly_lem_444 _) (by omega) (by omega) (by omega) le_rfl hx' hy2, artin_galois_mem_lem_24 z hx'.1 hy.1⟩
  have matrix_linear_le_lem_796 : ∀ i j, 𝒢.MatrixLinearNs2330 2 L₁ (1 + 𝒜.t i j : V.K) := by
    intro i j
    have hS := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_le_lem_1276
    have h1 := (matrix_linear_eq_of_mvpoly_poly_lem_444 (g + 1)) (Fin 1) ![𝒜.t i j] (C 1 + X 0) hs1 (by omega) le_rfl
      (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow) (fun l => by fin_cases l; exact h_step_hyp_46094 i j)
      (matrix_linear_prop_of_mvpoly_poly_lem_368 (by norm_num) _ ((hS (Fin 1) 2 1 1 _ _ le_rfl).2.2.1
        (mvpoly_poly_prop_lem_94 le_rfl 1 (by norm_num)) (mvpoly_poly_prop_lem_50 (by norm_num) 0)))
    simp only [map_add, map_one, aeval_X] at h1
    exact 𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) h1
  have h_eq_hyp_9410 := h_step_hyp_1986 k V q s 𝒜 deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12
  have hbc := hBC F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t (h_step_hyp_14068 1 (by norm_num)) (by omega)
    (fun i j => ⟨𝒜.ne_zero i j, h_step_hyp_46094 i j⟩) h_eq_hyp_9410.1
  rw [hn.artin_galois_eq_lem_7100] at hbc
  have hb1 : ∀ (w : Place F) (N : ℕ+), 1 ≤ w.bound N := fun w N => ((hPL F).2.1 w N 1).1
  have h_step_hyp_7160 : ∀ (w : Place F) j, w.norm (z.val (𝒜.t (c w) j)) ≤ w.bound N₁ := by
    intro w j
    obtain ⟨i, hi⟩ := hbc w
    have hi' : ∀ j, w.norm (P.value_2 (𝒜.t i j)) ≤ w.bound N₁ := by
      intro j
      rw [← witt_subspace_prop_lem_538]
      exact hi j
    rw [witt_subspace_prop_lem_538]
    exact (hc w).2 i (hP i) _ (hb1 w _) hi' j
  have h_step_hyp_58350 : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 :=
    hA.2.2.2.restrictScalars (algebraMap ℚ k).injective
  have h_step_hyp_32836 := h_le_hyp_3870 F 𝒢 (g + 1) (g + 1) (q + 1) s m 𝒜.t a σ (h_step_hyp_14068 3 (by norm_num)) (by omega) hA.1 (by omega)
    (fun i j => h_step_hyp_46094 i j) (fun i => ⟨polynomial_rings_ne_zero_lem_36 ⟨P.pt, hP i⟩ (ha i).1, hreg _ (ha i).2⟩)
    (fun l => hreg _ (hσ l)) hA.2.1 h_step_hyp_58350
    (fun i O hO l => (h_eq_hyp_9410.2 i ⟨P.pt, hP i⟩).2 A m (a i) (σ l) (ha i).1 (hA.2.2.1 l) O hO) c N₁ h_step_hyp_7160
  have prop_fld_860 := hCe V.K V.dim g 𝒜.τ (by omega) 𝒜.independent
  have matrix_eq_lem_1888 : ∀ i f, AlgOfSize g 𝒜.τ f → (IsAbsExistsPred330 (⇑deriv_sum_eq_of_coeff_lem) (𝒜.t i) f).Finite ∧
      (IsAbsExistsPred330 (⇑deriv_sum_eq_of_coeff_lem) (𝒜.t i) f).ncard ≤ (g + 2) ^ (2 * g + 3) ∧
      ∀ u ∈ IsAbsExistsPred330 (⇑deriv_sum_eq_of_coeff_lem) (𝒜.t i) f, 𝒢.MatrixLinearNs2330 2 L₁ u := fun i f hf =>
    val_fld_5668 ▸ h_step_hyp_28634 F 𝒢 (g + 1) 2 (g + 1) s (𝒜.t i) f (h_step_hyp_14068 4 le_rfl) (by omega) (h_step_hyp_46094 i) (hreg f hf)
  let fs : Fin (q + 1) → V.K → Finset V.K := fun i f =>
    if hf : (IsAbsExistsPred330 (⇑deriv_sum_eq_of_coeff_lem) (𝒜.t i) f).Finite then hf.toFinset else ∅
  let Φ : Finset V.K := Finset.univ.biUnion fun i =>
    (Finset.univ.image (𝒜.t i) ∪ Finset.univ.image fun j => 1 + 𝒜.t i j) ∪ prop_fld_860.1.toFinset.biUnion (fs i)
  have h_mem_hyp_1708 : ∀ i f, AlgOfSize g 𝒜.τ f → ∀ u ∈ IsAbsExistsPred330 (⇑deriv_sum_eq_of_coeff_lem) (𝒜.t i) f, u ∈ Φ := by
    intro i f hf u hu
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨f, prop_fld_860.1.mem_toFinset.2 hf, ?_⟩)⟩
    simp only [fs, (matrix_eq_lem_1888 i f hf).1, ↓reduceDIte, Set.Finite.mem_toFinset]
    exact hu
  have h_step_hyp_56492 : ∀ i j, 𝒜.t i j ∈ Φ := fun i j => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩
  have h_mem_hyp_2744 : ∀ i j, 1 + 𝒜.t i j ∈ Φ := fun i j => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => 1 + 𝒜.t i j) (Finset.mem_univ j)))⟩
  have h_mem_hyp_4130 : ∀ u ∈ Φ, 𝒢.MatrixLinearNs2330 2 L₁ u := by
    intro u hu
    obtain ⟨i, -, hu⟩ := Finset.mem_biUnion.1 hu
    rcases Finset.mem_union.1 hu with hu | hu
    · rcases Finset.mem_union.1 hu with hu | hu
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact 𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) (h_step_hyp_46094 i j)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact matrix_linear_le_lem_796 i j
    · obtain ⟨f, hf, hu⟩ := Finset.mem_biUnion.1 hu
      have hf' : AlgOfSize g 𝒜.τ f := prop_fld_860.1.mem_toFinset.1 hf
      simp only [fs, (matrix_eq_lem_1888 i f hf').1, ↓reduceDIte, Set.Finite.mem_toFinset] at hu
      exact (matrix_eq_lem_1888 i f hf').2.2 u hu
  have h_card_le_hyp_4 : Φ.card ≤ 2 ^ β₀ := by
    refine le_trans ?_ (hn.count q s hqs)
    refine Finset.card_biUnion_le.trans ?_
    have core_arithmetic_le_lem_6836 : ∀ i ∈ (Finset.univ : Finset (Fin (q + 1))),
        ((Finset.univ.image (𝒜.t i) ∪ Finset.univ.image fun j => 1 + 𝒜.t i j) ∪
          prop_fld_860.1.toFinset.biUnion (fs i)).card ≤ s + s + size (sumDef_256 g 2) * (g + 2) ^ (2 * g + 3) := by
      intro i _
      refine (Finset.card_union_le _ _).trans
        (add_le_add ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
      · refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ ((g + 2) ^ (2 * g + 3)) fun f hf => ?_).trans ?_
        · have hf' : AlgOfSize g 𝒜.τ f := prop_fld_860.1.mem_toFinset.1 hf
          simp only [fs, (matrix_eq_lem_1888 i f hf').1, ↓reduceDIte]
          rw [← Set.ncard_eq_toFinset_card _ (matrix_eq_lem_1888 i f hf').1]
          exact (matrix_eq_lem_1888 i f hf').2.1
        · rw [smul_eq_mul, ← Set.ncard_eq_toFinset_card _ prop_fld_860.1]
          exact Nat.mul_le_mul_right _ prop_fld_860.2
    refine (Finset.sum_le_card_nsmul _ _ _ core_arithmetic_le_lem_6836).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rcases h_le_hyp_14450 F 𝒢 g (g + 1) L₁ β₀ Φ (show V.dim ≤ g by omega) hR1
      (by rw [val_fld_5668]; exact hn.frame) h_card_le_hyp_4 h_mem_hyp_4130 with hex | hgf
  · exact absurd hex h_not_hyp_152
  rw [← witt_subspace_prop_lem_538]
  have h_ne_zero_hyp_34 : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have h_le_hyp_5262 : ∀ i, κ i ≠ 0 := fun i => polynomial_rings_ne_zero_lem_36 ⟨P.pt, hP i⟩ (hκ i).1
  have infPlaceFinPlaceDiscrDef : ∀ w : T, h w ≠ 0 := fun w => polynomial_rings_ne_zero_lem_36 ⟨P.pt, hP _⟩ (hD w).2.1
  have h_ne_zero_hyp_1860 : ∀ f : V.K, AlgOfSize g 𝒜.τ f → f ≠ 0 → z.val f ≠ 0 := fun f hf core_arithmetic_eq_zero_lem_46 =>
    ((h_step_hyp_21180 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 f (h_step_hyp_14068 0 (by norm_num)) (hreg f hf)).1 core_arithmetic_eq_zero_lem_46
  obtain ⟨hfin, h_step_hyp_41832⟩ := log_prop_of_supp_lem hPL (fun i => z.val (κ i)) (fun i => h_ne_zero_hyp_1860 _ (hκ i).2 (h_le_hyp_5262 i))
    (z.val φ) (h_ne_zero_hyp_1860 _ hφ h_ne_zero_hyp_34) c T (fun w => z.val (h w)) (fun w => h_ne_zero_hyp_1860 _ (hD w).2.2 (infPlaceFinPlaceDiscrDef w))
  have sumDef_588 := fun (n' : ℕ) (hn' : n' ≤ (g + 2) ^ (2 * g + 3)) =>
    hn.family s V.dim n' (show s ≤ g by omega) (show V.dim ≤ g by omega) hn'
  have key := hgf (N₁ ^ (𝒢.s + 1) * IsLogPrimeEqPred N₁ (size (L₂ + sumDef_256 a₂ 5)))
    (IsLogPrimeExistsPred2 (fun i => z.val (κ i)) (z.val φ) c T fun w => z.val (h w))
    hfin (fun w => by
      obtain ⟨hq, hqv, -⟩ := log_height_le_lem_26 (κ (c w)) φ (hreg _ (hκ _).2) (hreg _ hφ) h_ne_zero_hyp_34
      by_cases hw : w ∈ T
      · obtain ⟨hb, hbv⟩ := h_step_hyp_53464 _ (h ⟨w, hw⟩) hq (hreg _ (hD ⟨w, hw⟩).2.2)
        have hfr := ((h_eq_hyp_9410.2 (c w) ⟨P.pt, hP _⟩).1 K φ (κ (c w)) hK (hκ _).1).2 (D ⟨w, hw⟩) (h ⟨w, hw⟩)
          (hD ⟨w, hw⟩).1 (hD ⟨w, hw⟩).2.1
        have hF := matrix_eq_lem_1888 (c w) (h ⟨w, hw⟩) (hD ⟨w, hw⟩).2.2
        have matrix_eq_lem_2288 := (h_step_hyp_24600 F 𝒢 a₂ L₂ s (𝒜.t (c w)) (κ (c w) / φ * h ⟨w, hw⟩ : V.K) w
          N₁ h_le_hyp_668 (fun j => 𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) (h_step_hyp_46094 _ j))
          (𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) hb) (h_step_hyp_7160 w)).1 _ hF.1 (sumDef_588 _ hF.2.1).1
          (fun u hu => 𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) (hF.2.2 u hu)) hfr
        have h_abs_hyp_36 : IsLogPrimeExistsPred2 (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w)) w =
            -Real.log (w.norm (z.val (κ (c w) / φ * h ⟨w, hw⟩))) - w.logNorm := by
          simp only [IsLogPrimeExistsPred2, hw, ↓reduceDIte, ↓reduceIte, hbv, hqv]
        rw [h_abs_hyp_36]
        exact polynomial_rings_prop_lem_1316 (fun u hu => h_mem_hyp_1708 _ _ (hD ⟨w, hw⟩).2.2 u hu) matrix_eq_lem_2288
      · have matrix_eq_lem_2288 := (h_step_hyp_24600 F 𝒢 a₂ L₂ s (𝒜.t (c w)) (κ (c w) / φ : V.K) w
          N₁ h_le_hyp_668 (fun j => 𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) (h_step_hyp_46094 _ j))
          (𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) hq) (h_step_hyp_7160 w)).2 (sumDef_588 0 (Nat.zero_le _)).2
          ((h_eq_hyp_9410.2 (c w) ⟨P.pt, hP _⟩).1 K φ (κ (c w)) hK (hκ _).1).1
        have h_abs_hyp_36 : IsLogPrimeExistsPred2 (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w)) w =
            -Real.log (w.norm (z.val (κ (c w) / φ))) := by
          simp only [IsLogPrimeExistsPred2, hw, ↓reduceDIte, ↓reduceIte, hqv, mul_one, sub_zero]
        rw [h_abs_hyp_36]
        refine polynomial_rings_prop_lem_1316 (fun u hu => ?_) matrix_eq_lem_2288
        rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact h_step_hyp_56492 _ j
        · exact h_mem_hyp_2744 _ j)
  have h_ne_zero_hyp_280 : 0 ≤ ∑ i, logHeight₁ (z.val (𝒢.T i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hC := hn.log_le_lem_222 𝒢.s (show V.dim ≤ g by omega)
  have hS := mvpoly_poly_le_lem_124 (g + 1 + sumDef_256 (g + 1) 3)
  have hSB := hn.slope
  generalize size (g + 1 + sumDef_256 (g + 1) 3) = S at h_step_hyp_32836 hS hSB
  generalize IsLogPrimeEqPred N₁ (size (g + 1 + sumDef_256 (g + 1) 5)) = N₃ at h_step_hyp_32836 hC
  generalize N₁ ^ (𝒢.s + 1) * IsLogPrimeEqPred N₁ (size (L₂ + sumDef_256 a₂ 5)) = N₂ at key hC
  have val_fld_5610 : 0 ≤ 1 + 2 * Real.log ((N₃ : ℕ) : ℝ) := by positivity
  rw [Nat.cast_mul]
  exact abelian_heights_le_of_log_lem_6 h_step_hyp_41832 key h_step_hyp_32836 h_ne_zero_hyp_280 (by exact_mod_cast hS) (by exact_mod_cast hSB) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hC val_fld_5610

end Arithmetic2.V.SharpForm.PolynomialRingsNs1440
