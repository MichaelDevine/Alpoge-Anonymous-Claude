module
public import Proofs.AbelianHeights.ArtinGaloisNs2892AbelianHeights132
public import Proofs.PolynomialRings.ArtinGaloisNs2892IndependenceDerivEqMvpoly
public import Proofs.CoreArithmetic.ArtinGaloisNs2892CoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs2892IdealEqPrime
public import Proofs.AbelianHeights.ArtinGaloisNs2892CountAbelianHeightsEq
public import Proofs.ArtinGalois.ArtinGaloisNs2892PrimeSpectrumIdeal
public import Proofs.SchemesCurves.ArtinGaloisNs2892SumExists292

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron
open NumberField IsDedekindDomain Module
open scoped nonZeroDivisors

namespace ArtinGaloisNs2892

theorem core_arithmetic_le_lem_4308 {n z P Q E matrixLinearDef_900 : ℝ} (hE : 0 < E) (hQ : 0 < Q) (hP : 0 ≤ P) (hlg : 0 ≤ matrixLinearDef_900)
    (h : E * n ≤ -z) : n * P / Q * matrixLinearDef_900 ≤ -(z * P / (E * Q)) * matrixLinearDef_900 := by
  have e1 : n * P / Q = (E * n) * P / (E * Q) := by
    field_simp
  rw [e1, show -(z * P / (E * Q)) = (-z) * P / (E * Q) by ring]
  gcongr

theorem sum_mem_lem_22 {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem polynomial_rings_ne_zero_lem_492 {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {ω : ⋀[K]^g Ω[K⁄L]} {I : FractionalIdeal (𝓞 L)⁰ L} (hI : (I : Set L) = smoothMultipliers L (𝓞 L) ω) :
    ω ≠ 0 := by
  rintro rfl
  have huniv : ∀ b : L, b ∈ I := by
    intro b
    have hb : b ∈ (I : Set L) := by
      rw [hI]
      intro O _ _
      rw [smul_zero]
      exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
    exact hb
  obtain ⟨a, ha, hint⟩ := I.isFractional
  have ha0 : algebraMap (𝓞 L) L a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 (nonZeroDivisors.ne_zero ha)
  apply RingOfIntegers.not_isField L
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {r} hr => ?_⟩
  have hr0 : algebraMap (𝓞 L) L r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hr
  obtain ⟨t, ht⟩ := hint ((algebraMap (𝓞 L) L (a * r))⁻¹) (huniv _)
  refine ⟨t, IsFractionRing.injective (𝓞 L) L ?_⟩
  rw [map_mul, ht, Algebra.smul_def, map_mul, map_one]
  field_simp

theorem abelian_heights_prop_lem_522 {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : AbelianHeightsNs168 L K g) {L₁ K₁ L₄ val_fld_1698 : Type} [Field L₁] [NumberField L₁] [Algebra L L₁] [Field K₁]
    [Algebra L₁ K₁] [Algebra K K₁] [Field L₄] [NumberField L₄] [Field val_fld_1698] [Algebra L L₄] [Algebra L₁ L₄]
    [Algebra L₄ val_fld_1698] [Algebra K val_fld_1698] [Algebra K₁ val_fld_1698] [Algebra L₁ val_fld_1698] [IsScalarTower L L₁ L₄]
    [IsScalarTower L₁ L₄ val_fld_1698] [IsScalarTower L₁ K₁ val_fld_1698] [IsScalarTower K K₁ val_fld_1698]
    (h_step_hyp_7594 : SumStruct150) (zmodDef_48 : PrimeSpectrumValStruct14)
    (w : HeightOneSpectrum (𝓞 L)) (w₁ : HeightOneSpectrum (𝓞 L₁)) (w₄ : HeightOneSpectrum (𝓞 L₄))
    (I : FractionalIdeal (𝓞 L₁)⁰ L₁) (O₁ : Subalgebra (𝓞 L₁) K₁) (h_step_hyp_61884 : Subalgebra (𝓞 L₄) val_fld_1698) (T : Fin g → K₁)
    (hw₁ : IsAbovePlace w w₁) (hw₄ : IsAbovePlace w₁ w₄) (hT : IsChart w₁ O₁ T)
    (hT₄ : IsChart w₄ h_step_hyp_61884 (algebraMap K₁ val_fld_1698 ∘ T)) (hsub : ∀ x ∈ O₁, algebraMap K₁ val_fld_1698 x ∈ h_step_hyp_61884)
    (h_exists_hyp_178 : ∀ c : L₁, c ≠ 0 → RegularOn L₁ O₁ (algebraMap L₁ K₁ c • m.primeSpectrumCoeffDef L₁ K₁) →
      FractionalIdeal.count L₁ w₁ I ≤ placeOrder w₁ c)
    (coeff_ne_zero_of_val_lem : m.primeSpectrumCoeffDef L₄ val_fld_1698 ≠ 0) :
    ∀ t ∈ m.primeSpectrumDef_46 w w₄ (abelianHeightsDef_132 h_step_hyp_61884 hT₄.smooth.1), primeSpectrumIdealDef_4 w w₁ I ≤ t := by
  classical
  choose A hA using fun j : Fin g =>
    sum_mem_lem_916 (L := L₁) (O₁ : Set K₁) hT.smooth.1 T hT.span (algebraMap K K₁ (m.coord j : K))
  have h_step_hyp_33844 : m.primeSpectrumCoeffDef L₁ K₁ = (algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det) •
      exteriorPower.ιMulti K₁ g (fun i => KaehlerDifferential.D L₁ K₁ (T i)) := by
    unfold AbelianHeightsNs168.primeSpectrumCoeffDef
    simp_rw [hA]
    rw [matrix_det_sum_eq_lem_38, smul_smul]
  have h_step_hyp_28442 : ∀ j, KaehlerDifferential.D L₄ val_fld_1698 (algebraMap K val_fld_1698 (m.coord j : K)) =
      ∑ i, algebraMap K₁ val_fld_1698 (A j i) • KaehlerDifferential.D L₄ val_fld_1698 (algebraMap K₁ val_fld_1698 (T i)) := by
    intro j
    rw [IsScalarTower.algebraMap_apply K K₁ val_fld_1698]
    exact sum_eq_lem_360 T _ (A j) (hA j)
  have h_step_hyp_51690 : m.primeSpectrumCoeffDef L₄ val_fld_1698 = algebraMap K₁ val_fld_1698 (algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det) •
      exteriorPower.ιMulti val_fld_1698 g (fun i => KaehlerDifferential.D L₄ val_fld_1698 ((algebraMap K₁ val_fld_1698 ∘ T) i)) := by
    unfold AbelianHeightsNs168.primeSpectrumCoeffDef
    simp_rw [h_step_hyp_28442]
    rw [matrix_det_sum_eq_lem_38, smul_smul, IsScalarTower.algebraMap_apply K K₁ val_fld_1698 (m.coeff : K), map_mul,
      RingHom.map_det]
    rfl
  set h₁ := algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det with h_step_hyp_31136
  set W := exteriorPower.ιMulti val_fld_1698 g (fun i => KaehlerDifferential.D L₄ val_fld_1698 ((algebraMap K₁ val_fld_1698 ∘ T) i))
  have hW : W ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by rw [h_step_hyp_51690, h, smul_zero])
  have hh₁ : algebraMap K₁ val_fld_1698 h₁ ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by rw [h_step_hyp_51690, h, zero_smul])
  have h_ne_zero_hyp_1404 : h₁ ≠ 0 := fun h => hh₁ (by rw [h, map_zero])
  rintro t ⟨c, hc0, h_step_hyp_25350, rfl⟩
  have h_eq_hyp_7528 := zmodDef_48 L₄ val_fld_1698 w₄ h_step_hyp_61884 hT₄.smooth hT₄.above
  obtain ⟨a, ha, heq⟩ := h_step_hyp_7594 L₄ val_fld_1698 g (abelianHeightsDef_132 h_step_hyp_61884 hT₄.smooth.1) (algebraMap K₁ val_fld_1698 ∘ T) hT₄.span
    (fun y hy => by
      obtain ⟨c', hc', h1, h2⟩ := h_eq_hyp_7528 y hy
      exact ⟨c', (map_ne_zero _).2 hc', h1, h2⟩) (algebraMap L₄ val_fld_1698 c) _ h_step_hyp_25350
  have hψ : algebraMap K₁ val_fld_1698 h₁ = algebraMap L₄ val_fld_1698 c * a := by
    have h0 : (algebraMap K₁ val_fld_1698 h₁ - algebraMap L₄ val_fld_1698 c * a) • W = 0 := by
      rw [sub_smul, mul_smul, ← heq, ← h_step_hyp_51690, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hW)
  obtain ⟨c₀, hc₀, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := zmodDef_48 L₁ K₁ w₁ O₁ hT.smooth hT.above h₁ h_ne_zero_hyp_1404
  have hreg : RegularOn L₁ O₁ (algebraMap L₁ K₁ c₀⁻¹ • m.primeSpectrumCoeffDef L₁ K₁) := by
    refine ⟨1, fun _ => h₁ / algebraMap L₁ K₁ c₀, fun _ => T, fun _ => ⟨polynomial_rings_eq_lem_774, hT.mem⟩, ?_⟩
    rw [h_step_hyp_33844, smul_smul, Fin.sum_univ_one, map_inv₀, div_eq_mul_inv, mul_comm]
  have h_card_hyp_132 := h_exists_hyp_178 c₀⁻¹ (inv_ne_zero hc₀) hreg
  rw [abelian_heights_eq_lem_2658] at h_card_hyp_132
  have polynomial_rings_eq_lem_496 : algebraMap L₁ L₄ c₀ ≠ 0 := (map_ne_zero _).2 hc₀
  have hmem : algebraMap L₄ val_fld_1698 (algebraMap L₁ L₄ c₀ / c) ∈ h_step_hyp_61884 := by
    have h2 := mul_mem (hsub _ norm_le_lem_540) ha
    convert h2 using 1
    have h_eq_hyp_1426 : algebraMap L₄ val_fld_1698 c ≠ 0 := (map_ne_zero _).2 hc0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hψ
      exact hh₁ hψ
    rw [map_div₀, ← IsScalarTower.algebraMap_apply L₁ L₄ val_fld_1698, IsScalarTower.algebraMap_apply L₁ K₁ val_fld_1698,
      map_div₀ (algebraMap K₁ val_fld_1698), hψ]
    field_simp
  have core_arithmetic_eq_lem_15176 := (hT₄.above _).1 hmem
  rw [val_iff_lem_10 _ (div_ne_zero polynomial_rings_eq_lem_496 hc0), div_eq_mul_inv, abelian_heights_eq_lem_956 _ polynomial_rings_eq_lem_496 (inv_ne_zero hc0),
    abelian_heights_eq_lem_2658] at core_arithmetic_eq_lem_15176
  obtain ⟨e, he, hmul⟩ := abelian_heights_ne_zero_lem_72 hw₄
  rw [hmul c₀ hc₀] at core_arithmetic_eq_lem_15176
  have val_fld_4070 := ideal_norm_ideal_ne_zero_lem w
  have hP := ideal_norm_ideal_lt_lem w
  have hQ : 0 < placeOrder w₁ (algebraMap L L₁ (Ideal.absNorm w.asIdeal : L)) :=
    (val_iff_lem_4 _ ((map_ne_zero _).2 val_fld_4070)).1 ((hw₁ _).2 ((val_iff_lem_4 w val_fld_4070).2 hP))
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (Ideal.absNorm w.asIdeal) := by
    have hn : Ideal.absNorm w.asIdeal ≠ 0 := fun h => val_fld_4070 (by simp [h])
    exact Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn))
  have hz : e * FractionalIdeal.count L₁ w₁ I ≤ -placeOrder w₄ c := by nlinarith
  have h_mem_hyp_2100 : (e : ℝ) * FractionalIdeal.count L₁ w₁ I ≤ -(placeOrder w₄ c : ℝ) := by exact_mod_cast hz
  unfold primeSpectrumIdealDef_4 normalizedLogAbs
  rw [IsScalarTower.algebraMap_apply L L₁ L₄, hmul _ ((map_ne_zero _).2 val_fld_4070)]
  rw [Int.cast_mul]
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hQR : (0 : ℝ) < placeOrder w₁ (algebraMap L L₁ (Ideal.absNorm w.asIdeal : L)) := by exact_mod_cast hQ
  have hPR : (0 : ℝ) < placeOrder w (Ideal.absNorm w.asIdeal : L) := by exact_mod_cast hP
  exact core_arithmetic_le_lem_4308 heR hQR hPR.le diff_on_diff_exists_lem_8 h_mem_hyp_2100


theorem ideal_prop_of_prime_spectrum_val_lem_2 {L : Type} [Field L] [NumberField L] {L₄ val_fld_1698 : Type} [Field L₄]
    [NumberField L₄] [Field val_fld_1698] [Algebra L L₄] [Algebra L₄ val_fld_1698]
    (zmodDef_48 : PrimeSpectrumValStruct14) (w : HeightOneSpectrum (𝓞 L)) (w₄ : HeightOneSpectrum (𝓞 L₄))
    (h_step_hyp_61884 : Subalgebra (𝓞 L₄) val_fld_1698) (hw₄ : IsAbovePlace w w₄) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsSmoothPlace L₄ h_step_hyp_61884)
    (h_step_hyp_46372 : ∀ c : L₄, algebraMap L₄ val_fld_1698 c ∈ h_step_hyp_61884 ↔ w₄.valuation L₄ c ≤ 1) :
    ∀ x : val_fld_1698, ∃ k : ℕ, algebraMap L₄ val_fld_1698 (algebraMap L L₄ ((Ideal.absNorm w.asIdeal : L) ^ k)) * x ∈ h_step_hyp_61884 := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  obtain ⟨c, hc, hxc, -⟩ := zmodDef_48 L₄ val_fld_1698 w₄ h_step_hyp_61884 polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_46372 x hx
  obtain ⟨e, he, hmul⟩ := abelian_heights_ne_zero_lem_72 hw₄
  have val_fld_4070 := ideal_norm_ideal_ne_zero_lem w
  have val_fld_5996 : algebraMap L L₄ (Ideal.absNorm w.asIdeal : L) ≠ 0 := (map_ne_zero _).2 val_fld_4070
  have hpo : 0 < placeOrder w₄ (algebraMap L L₄ (Ideal.absNorm w.asIdeal : L)) := by
    rw [hmul _ val_fld_4070]
    exact mul_pos he (ideal_norm_ideal_lt_lem w)
  refine ⟨(-placeOrder w₄ c).toNat, ?_⟩
  set k := (-placeOrder w₄ c).toNat
  have hc' : algebraMap L₄ val_fld_1698 c ≠ 0 := (map_ne_zero _).2 hc
  have key : algebraMap L₄ val_fld_1698 (algebraMap L L₄ ((Ideal.absNorm w.asIdeal : L) ^ k)) * x =
      algebraMap L₄ val_fld_1698 (algebraMap L L₄ (Ideal.absNorm w.asIdeal : L) ^ k * c) * (x / algebraMap L₄ val_fld_1698 c) := by
    rw [map_pow, map_mul]
    field_simp
  rw [key]
  refine mul_mem ?_ hxc
  rw [h_step_hyp_46372, val_iff_lem_10 _ (mul_ne_zero (pow_ne_zero _ val_fld_5996) hc),
    abelian_heights_eq_lem_956 _ (pow_ne_zero _ val_fld_5996) hc, ← zpow_natCast, ideal_norm_ideal_ne_zero_lem_6]
  have hk : -placeOrder w₄ c ≤ (k : ℤ) := Int.self_le_toNat _
  nlinarith

theorem abelian_heights_prop_lem_42 (mvpoly_poly_ideal_exists_lem_42 : MatrixLinearNs1212) (hres : IsPrimeSpectrumEqPred) (IsSumExistsPred28 : IsPrimeSpectrumInjEqPred2)
    (hch : PrimeSpectrumValStruct16) (zmodDef_48 : PrimeSpectrumValStruct14) (hsum : IsPrimeSpectrumIdealSuppLePred) (hnorm : PrimeSpectrumIdealNormIdealStruct20)
    (hcomp : ArtinGaloisStruct648) (h_eq_hyp_3546 : PrimeSpectrumStruct32) (h_exists_hyp_178 : PrimeSpectrumIdealValStruct8) (h_step_hyp_7594 : SumStruct150) :
    IsFinrankLePred60 := by
  intro g L K _ _ _ _ m H halg hreg hstab
  obtain ⟨L₁, _, _, a, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hstab
  letI : Algebra L L₁ := a.toAlgebra
  obtain ⟨K₁, _, _, _, hK₁, val_prod_le_lem_4⟩ := hcomp L K L₁ g (fun j => (m.coord j : K)) halg m.isTranscendenceBasis
  obtain ⟨I, hI0, h_step_hyp_19400, h_mem_hyp_962⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12 L₁ K₁ (RingHom.id L₁) hK₁
  obtain ⟨IsCoreArithmeticExistsPred526, prop_fld_1984, hfin, hle⟩ := hnorm L L₁ I hI0
  have hloc : ∀ w, ((primeSpectrumIdealDef_4 w (IsCoreArithmeticExistsPred526 w) I : ℝ) : EReal) ≤ m.PrimeSpectrumInjPrimeSpectrumStruct w := by
    intro w
    apply IsSumExistsPred28 g L K m w
    intro L₃ _ _ _ K₃ _ _ _ _ _ _ w₃ hinj hadj hw₃
    obtain ⟨L₄, val_fld_1698, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w₄, h_step_hyp_27294, complex_analytic_lt_lem_12, h_le_hyp_15204, hc1⟩ :=
      h_eq_hyp_3546 L K L₁ K₁ L₃ K₃ w (IsCoreArithmeticExistsPred526 w) w₃ halg hK₁ hinj hadj (prop_fld_1984 w) hw₃
    obtain ⟨O₁, h_eq_hyp_5482, h_step_hyp_14898, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := h_exists_hyp_178 L₁ K₁ g (m.primeSpectrumCoeffDef L₁ K₁) I hI0 h_step_hyp_19400 (IsCoreArithmeticExistsPred526 w)
    obtain ⟨T, hT⟩ := hch L₁ K₁ g (IsCoreArithmeticExistsPred526 w) O₁ _ val_prod_le_lem_4 h_eq_hyp_5482 h_step_hyp_14898
    obtain ⟨h_step_hyp_61884, hT₄, hsub⟩ := mvpoly_poly_ideal_exists_lem_42 L₁ K₁ g (IsCoreArithmeticExistsPred526 w) O₁ T hT L₄ val_fld_1698 w₄ hc1 h_step_hyp_27294
    have h_step_hyp_1684 : IsCompositum ((algebraMap L₁ L₄).comp a) (algebraMap L K) (algebraMap L₄ val_fld_1698) (algebraMap K val_fld_1698) := by
      rwa [show (algebraMap L₁ L₄).comp a = algebraMap L L₄ from (IsScalarTower.algebraMap_eq L L₁ L₄).symm]
    obtain ⟨h_step_hyp_9548, -, h_step_hyp_34750, -⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12 L₄ val_fld_1698 (algebraMap L₁ L₄) h_step_hyp_1684
    have coeff_ne_zero_of_val_lem := polynomial_rings_ne_zero_lem_492 h_step_hyp_34750
    obtain ⟨h_step_hyp_46486, h_step_hyp_20318⟩ := hres g L K m w _ L₃ L₄ K₃ val_fld_1698 w₃ w₄ (abelianHeightsDef_132 h_step_hyp_61884 hT₄.smooth.1) complex_analytic_lt_lem_12 hT₄.above
      (abelian_heights_prop_lem_522 m h_step_hyp_7594 zmodDef_48 w (IsCoreArithmeticExistsPred526 w) w₄ I O₁ h_step_hyp_61884 T (prop_fld_1984 w) h_step_hyp_27294 hT hT₄ hsub supp_coeff_le_of_mvpoly_poly_lem_80 coeff_ne_zero_of_val_lem)
    refine ⟨_, h_step_hyp_46486, ?_, h_step_hyp_20318⟩
    have hw₄ : IsAbovePlace w w₄ := fun c => by rw [IsScalarTower.algebraMap_apply L L₃ L₄, complex_analytic_lt_lem_12, hw₃]
    intro x
    obtain ⟨k, hk⟩ := ideal_prop_of_prime_spectrum_val_lem_2 zmodDef_48 w w₄ h_step_hyp_61884 hw₄ hT₄.smooth hT₄.above (algebraMap K₃ val_fld_1698 x)
    refine ⟨k, ?_⟩
    rw [ValuationSubring.mem_comap, map_mul, IsScalarTower.algebraMap_apply L L₃ K₃,
      ← IsScalarTower.algebraMap_apply L₃ K₃ val_fld_1698, IsScalarTower.algebraMap_apply L₃ L₄ val_fld_1698,
      ← IsScalarTower.algebraMap_apply L L₃ L₄]
    exact hk
  have hS := hsum g L K m _ hfin hloc
  have h_mem_hyp_368 : ∀ s, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.IsCoeffNormSumEqPred s) =
      ((Real.log (m.IsCoeffNormSumEqPred s).toReal / 2 : ℝ) : EReal) := by
    intro s
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
    congr 1
    ring
  have h_sum_hyp_348 : ∑ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.IsCoeffNormSumEqPred s) =
      ((∑ s : L →+* ℂ, Real.log (m.IsCoeffNormSumEqPred s).toReal / 2 : ℝ) : EReal) := by
    simp_rw [h_mem_hyp_368]
    exact (sum_mem_lem_22 _ _).symm
  unfold AbelianHeightsNs168.mvpolyPolyIdealDef_80
  rw [h_sum_hyp_348]
  set A := ∑ s : L →+* ℂ, Real.log (m.IsCoeffNormSumEqPred s).toReal / 2
  set S := ∑ᶠ w, primeSpectrumIdealDef_4 w (IsCoreArithmeticExistsPred526 w) I
  have hd : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hd₁ : (0 : ℝ) < finrank ℚ L₁ := by exact_mod_cast Module.finrank_pos
  have h_eq_hyp_6764 : -(S + A) ≤ finrank ℚ L * H := by
    have h2 := mul_le_mul_of_nonneg_left h_mem_hyp_962 hd.le
    have e1 : (finrank ℚ L : ℝ) * -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L₁ + A / finrank ℚ L) =
        -((finrank ℚ L : ℝ) / finrank ℚ L₁ * Real.log (FractionalIdeal.absNorm I)) - A := by
      field_simp
      ring
    linarith
  calc -(m.primeSpectrumSumDef + (A : EReal)) ≤ -((S : EReal) + A) := EReal.neg_le_neg_iff.2 (add_le_add_left hS _)
    _ = ((-(S + A) : ℝ) : EReal) := by rw [EReal.coe_neg, EReal.coe_add]
    _ ≤ _ := EReal.coe_le_coe_iff.2 h_eq_hyp_6764

end ArtinGaloisNs2892

open ArtinGaloisNs2892 in
public theorem abelian_heights_eq_lem_1350 : ArtinGaloisNs2892 := fun mvpoly_poly_ideal_exists_lem_42 hres IsSumExistsPred28 =>
  abelian_heights_prop_lem_42 mvpoly_poly_ideal_exists_lem_42 hres IsSumExistsPred28 polynomial_rings_eq_lem_6030 polynomial_rings_eq_lem_4674 abelian_heights_eq_lem_926 artin_galois_eq_lem_6770
    core_arithmetic_eq_lem_4406 artin_galois_eq_lem_10158 ideal_eq_lem_84 sum_exists_lem_292

end Arithmetic2.AbelianHeights.Neron
