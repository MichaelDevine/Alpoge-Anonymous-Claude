import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.CoreArithmetic.ArtinGaloisNs2220CoreArithmeticEq

noncomputable section

namespace Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220

open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace CoreArithmeticNs2640

variable {S K : Type} [CommRing S] [CommRing K] {g : ℕ}

theorem inj_prop_lem_2 (ρ : S →+* K) (hρ : Function.Injective ρ) {x y : S⸨X⸩}
    (h : x.map ρ = y.map ρ) : x = y := by
  ext n
  apply hρ
  have := congrArg (fun z : K⸨X⸩ => z.coeff n) h
  simpa using this

def IsTensorLiouvilleEqPred8 (ρ : S →+* K) : S⸨X⸩ →+ K⸨X⸩ where
  toFun x := x.map ρ
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem map_smul' (ρ : S →+* K) (a : S) (x : S⸨X⸩) : (a • x).map ρ = ρ a • x.map ρ := by
  ext n
  simp [HahnSeries.coeff_smul]

theorem sum_eq_of_inj_lem_2 (ρ : S →+* K) (hρ : Function.Injective ρ) (b : ℕ → S) (F : ℕ → S⸨X⸩) :
    (∑ᶠ l, b l • F l).map ρ = ∑ᶠ l, ρ (b l) • (F l).map ρ := by
  have h_eq_hyp_9734 : (fun l => ρ (b l) • (F l).map ρ) = fun l => IsTensorLiouvilleEqPred8 ρ (b l • F l) := by
    funext l
    simp [IsTensorLiouvilleEqPred8, map_smul']
  rw [h_eq_hyp_9734]
  show IsTensorLiouvilleEqPred8 ρ _ = _
  by_cases hfin : (Function.support fun l => b l • F l).Finite
  · exact (IsTensorLiouvilleEqPred8 ρ).map_finsum hfin
  · have hs : (Function.support fun l => IsTensorLiouvilleEqPred8 ρ (b l • F l)) =
        Function.support fun l => b l • F l := by
      ext l
      simp only [Function.mem_support, ne_eq]
      constructor
      · intro h h0
        apply h
        rw [h0]
        exact map_zero _
      · intro h h0
        apply h
        apply inj_prop_lem_2 ρ hρ
        rw [show (b l • F l).map ρ = IsTensorLiouvilleEqPred8 ρ (b l • F l) from rfl, h0]
        exact (map_zero (IsTensorLiouvilleEqPred8 ρ)).symm
    rw [finsum_of_infinite_support hfin, finsum_of_infinite_support (by rwa [hs])]
    exact map_zero _

theorem core_arithmetic_prop_lem_28 (matrixLinearDef_486 : MatrixLinearNs1716) (ρ : S →+* K) (hρ : Function.Injective ρ) (C₀ : CoreArithmeticNs2430 S g)
    (hC₀ : C₀.CoreArithmeticModelNs) (w : S⸨X⸩) (hw : w.map ρ ∈ (C₀.map ρ).ring) : w ∈ C₀.ring := by
  have hB := matrixLinearDef_486 S g C₀ hC₀
  have hV : (C₀.map ρ).CoreArithmeticModelNs := (hB.2.2.2.2.2.1 K ρ).1
  have h1 := ((matrixLinearDef_486 K g (C₀.map ρ) hV).1 (w.map ρ)).1 hw
  refine (hB.1 w).2 (inj_prop_lem_2 ρ hρ ?_)
  rw [sum_eq_of_inj_lem_2 ρ hρ]
  exact h1

theorem core_arithmetic_le_lem_2530 (hg : 0 < g) : 2 * g ∣ small g := by
  unfold small
  apply Nat.dvd_factorial (by omega)
  calc 2 * g ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

end CoreArithmeticNs2640

theorem CoreArithmeticNs2640 : IsCoreArithmeticEqPred2198 := by
  intro cells
  have cl := cells.core_arithmetic_eq_lem_24118.val_fld_4804
  have IsMvpolyPolyCoeffNeZeroPred := cells.core_arithmetic_eq_lem_24118.root
  have matrixLinearDef_486 := cells.core_arithmetic_eq_lem_24118.val_fld_5560
  intro K _ g C D μ Φ hg hiso hD
  classical
  have hsymm : IsCoeffEqZeroPred6 μ⁻¹ Φ.symm := (((cl K).2 μ).2 Φ hiso.1).1
  have h_step_hyp_52434 : ∀ m < -((2 * g : ℕ) : ℤ),
      (HahnSeries.single (-((2 * g : ℕ) : ℤ)) (1 : K)).coeff m = 0 :=
    fun m hm => HahnSeries.coeff_single_of_ne (ne_of_lt hm)
  have hz := hsymm (-((2 * g : ℕ) : ℤ)) _ h_step_hyp_52434
  set z : K⸨X⸩ := Φ.symm (HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1) with h_step_hyp_5108
  refine ⟨(Finset.range (2 * g + 1)).image (fun l : ℕ => z.coeff (-(l : ℤ))), ?_⟩
  intro S _ ρ C₀ D₀ μ₀ hρ hT h_step_hyp_47216 hC₀ h_eq_hyp_3386 hC hD' hμ
  subst hC hD'
  have hB := matrixLinearDef_486 S g C₀ hC₀
  have hBD := matrixLinearDef_486 S g D₀ h_eq_hyp_3386
  have h_step_hyp_35444 : (C₀.map ρ).CoreArithmeticModelNs := (hB.2.2.2.2.2.1 K ρ).1
  have h_mem_hyp_2268 : z ∈ (C₀.map ρ).ring := by
    have h1 : (D₀.map ρ).f (2 * g) ∈ (D₀.map ρ).ring := Algebra.subset_adjoin ⟨2 * g, rfl⟩
    rw [← hiso.2] at h1
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 h1
    have hxe' : Φ x = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
      rw [← hD]
      simpa using hxe
    have : z = x := by
      rw [h_step_hyp_5108, ← hxe', AlgEquiv.symm_apply_apply]
    rw [this]
    exact hx
  have core_arithmetic_prop_lem_2620 : ∀ l : ℕ, z.coeff (-(l : ℤ)) ∈ Set.range ρ := by
    intro l
    by_cases hl : l ≤ 2 * g
    · exact hT (Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩))
    · have h0 : z.coeff (-(l : ℤ)) = 0 := (hz.1 _ (by push_cast; omega))
      exact ⟨0, by rw [h0, map_zero]⟩
  let a : ℕ → S := fun l => (core_arithmetic_prop_lem_2620 l).choose
  have ha : ∀ l, ρ (a l) = z.coeff (-(l : ℤ)) := fun l => (core_arithmetic_prop_lem_2620 l).choose_spec
  let z₀ : S⸨X⸩ := ∑ᶠ l, a l • C₀.f l
  have h_step_hyp_43246 : z₀.map ρ = z := by
    have matrix_linear_eq_lem_5150 := ((matrixLinearDef_486 K g _ h_step_hyp_35444).1 z).1 h_mem_hyp_2268
    calc z₀.map ρ = ∑ᶠ l, ρ (a l) • (C₀.f l).map ρ := CoreArithmeticNs2640.sum_eq_of_inj_lem_2 ρ hρ _ _
      _ = ∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) • (C₀.map ρ).f l := by simp only [ha]; rfl
      _ = z := matrix_linear_eq_lem_5150.symm
  have h_step_hyp_44694 : ∀ n, ρ (z₀.coeff n) = z.coeff n := by
    intro n
    rw [← h_step_hyp_43246]
    simp
  have h_mem_hyp_712 : z₀ ∈ C₀.ring :=
    CoreArithmeticNs2640.core_arithmetic_prop_lem_28 matrixLinearDef_486 ρ hρ C₀ hC₀ z₀ (by rw [h_step_hyp_43246]; exact h_mem_hyp_2268)
  have h_step_hyp_27380 : Units.map (ρ : S →* K) μ₀ = μ := Units.ext (by simpa using hμ)
  have h_eq_hyp_736 : ρ ((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ) : S) = ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) := by
    rw [← h_step_hyp_27380, ← map_zpow]
    rfl
  have hunit :
      ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) * ((μ⁻¹ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one]
  let y₀ : S⸨X⸩ := ((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ) : S) • z₀
  have h_step_hyp_17598 : ∀ n, ρ (y₀.coeff n) = ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) * z.coeff n := by
    intro n
    simp only [y₀, HahnSeries.coeff_smul, smul_eq_mul, map_mul, h_eq_hyp_736, h_step_hyp_44694]
  have h_step_hyp_18768 : CoreArithmeticEchelonNs2 (2 * g) y₀ := by
    constructor
    · apply hρ
      rw [h_step_hyp_17598, hz.2, HahnSeries.coeff_single_same, mul_one, hunit, map_one]
    · intro n hn
      apply hρ
      rw [h_step_hyp_17598, hz.1 n hn, mul_zero, map_zero]
  have h2g : IsUnit (((2 * g : ℕ)) : S) := by
    obtain ⟨c, hc⟩ := CoreArithmeticNs2640.core_arithmetic_le_lem_2530 hg
    rw [hc, Nat.cast_mul] at h_step_hyp_47216
    exact isUnit_of_mul_isUnit_left h_step_hyp_47216
  obtain ⟨Ψ, ⟨hΨ, h_step_hyp_7876⟩, -⟩ := IsMvpolyPolyCoeffNeZeroPred S (2 * g) y₀ (by omega) h2g h_step_hyp_18768
  obtain ⟨Λ, hΛ, h_cont_hyp_170⟩ := ((cl S).2 μ₀).1
  have h_step_hyp_60184 : IsCoeffEqZeroPred6 μ₀ (Ψ.trans Λ) := by
    have := (((cl S).2 1).2 Ψ hΨ).2.1 μ₀ Λ hΛ
    rwa [one_mul] at this
  have h_step_hyp_23966 : z₀ = (((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ)⁻¹ : Sˣ) : S) • y₀ := by
    simp only [y₀, smul_smul, Units.inv_mul, one_smul]
  have h_eq_hyp_2676 : (Ψ.trans Λ) z₀ = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [AlgEquiv.trans_apply, h_step_hyp_23966, core_arithmetic_eq_lem_21502, h_step_hyp_7876, core_arithmetic_eq_lem_21502]
    ext n
    rw [HahnSeries.coeff_smul, h_cont_hyp_170, HahnSeries.coeff_single]
    split_ifs with h
    · subst h
      simp
    · simp
  obtain ⟨Φ', h_step_hyp_48670, h_step_hyp_19742⟩ := (((cl S).2 μ₀).2 (Ψ.trans Λ) h_step_hyp_60184).2.2.1 K ρ
  rw [h_step_hyp_27380] at h_step_hyp_48670
  have h_step_hyp_16326 : Φ' z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [← h_step_hyp_43246, h_step_hyp_19742, h_eq_hyp_2676]
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp
  have h_eq_hyp_240 : Φ z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [h_step_hyp_5108, AlgEquiv.apply_symm_apply]
  obtain ⟨Λ', h_eq_hyp_8132, h_step_hyp_59582⟩ := ((cl K).2 μ⁻¹).1
  have hA : IsCoeffEqZeroPred6 1 (Φ.trans Λ') := by
    have := (((cl K).2 μ).2 Φ hiso.1).2.1 μ⁻¹ Λ' h_eq_hyp_8132
    rwa [mul_inv_cancel] at this
  have hA' : IsCoeffEqZeroPred6 1 (Φ'.trans Λ') := by
    have := (((cl K).2 μ).2 Φ' h_step_hyp_48670).2.1 μ⁻¹ Λ' h_eq_hyp_8132
    rwa [mul_inv_cancel] at this
  let schemesCurvesDef_414 : K⸨X⸩ := ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) • z
  have h_step_hyp_22932 : CoreArithmeticEchelonNs2 (2 * g) schemesCurvesDef_414 := by
    constructor
    · simp only [schemesCurvesDef_414, HahnSeries.coeff_smul, smul_eq_mul]
      rw [hz.2, HahnSeries.coeff_single_same, mul_one, hunit]
    · intro n hn
      simp only [schemesCurvesDef_414, HahnSeries.coeff_smul, smul_eq_mul]
      rw [hz.1 n hn, mul_zero]
  have h_step_hyp_11410 : IsUnit (((2 * g : ℕ)) : K) := by
    have := h2g.map ρ
    rwa [map_natCast] at this
  have mvpoly_poly_supp_mem_lem_114 : ∀ F : K⸨X⸩ ≃ₐ[K] K⸨X⸩, F z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 →
      (F.trans Λ') schemesCurvesDef_414 = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    intro F hF
    rw [AlgEquiv.trans_apply, core_arithmetic_eq_lem_21502, hF, core_arithmetic_eq_lem_21502]
    ext n
    rw [HahnSeries.coeff_smul, h_step_hyp_59582, HahnSeries.coeff_single]
    split_ifs with h
    · subst h
      rw [smul_eq_mul, mul_one]
      exact hunit
    · simp
  obtain ⟨h_step_hyp_19362, -, huniq⟩ := IsMvpolyPolyCoeffNeZeroPred K (2 * g) schemesCurvesDef_414 (by omega) h_step_hyp_11410 h_step_hyp_22932
  have hAB : Φ.trans Λ' = Φ'.trans Λ' :=
    (huniq _ ⟨hA, mvpoly_poly_supp_mem_lem_114 Φ h_eq_hyp_240⟩).trans (huniq _ ⟨hA', mvpoly_poly_supp_mem_lem_114 Φ' h_step_hyp_16326⟩).symm
  have h_step_hyp_4870 : Φ' = Φ := by
    refine AlgEquiv.ext fun x => ?_
    apply Λ'.injective
    have := congrArg (fun F : K⸨X⸩ ≃ₐ[K] K⸨X⸩ => F x) hAB
    simpa using this.symm
  refine ⟨Ψ.trans Λ, h_step_hyp_60184, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    apply CoreArithmeticNs2640.core_arithmetic_prop_lem_28 matrixLinearDef_486 ρ hρ D₀ h_eq_hyp_3386
    show ((Ψ.trans Λ) x).map ρ ∈ _
    rw [← h_step_hyp_19742, h_step_hyp_4870, ← hiso.2]
    exact Subalgebra.mem_map.2 ⟨x.map ρ, (hB.2.2.2.2.2.1 K ρ).2.2.2.1 x hx, rfl⟩
  · intro hy
    refine Subalgebra.mem_map.2 ⟨(Ψ.trans Λ).symm y, ?_, by simp⟩
    apply CoreArithmeticNs2640.core_arithmetic_prop_lem_28 matrixLinearDef_486 ρ hρ C₀ hC₀
    have h1 : Φ (((Ψ.trans Λ).symm y).map ρ) = y.map ρ := by
      rw [← h_step_hyp_4870, h_step_hyp_19742, AlgEquiv.apply_symm_apply]
    have h2 : y.map ρ ∈ (C₀.map ρ).ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) := by
      rw [hiso.2]
      exact (hBD.2.2.2.2.2.1 K ρ).2.2.2.1 y hy
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 h2
    have h3 : ((Ψ.trans Λ).symm y).map ρ = x := by
      apply Φ.injective
      rw [h1]
      simpa using hxe.symm
    rw [h3]
    exact hx

end Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220
