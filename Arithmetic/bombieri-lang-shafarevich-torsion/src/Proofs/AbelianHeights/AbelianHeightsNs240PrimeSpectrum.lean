import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CorePrimeSpectrumPrime
import Proofs.AbelianHeights.VAbs186
import Proofs.ArtinGalois.FFramesFrame
import Proofs.AbelianHeights.FAbelianHeightsEq
import Proofs.AbelianHeights.CInjExistsPred34
import Proofs.WittSubspace.GInfPlaceProd
import Proofs.AbelianHeights.AbelianHeightsNs240CyclicIdealNormIdeal
import Proofs.CoreArithmetic.FCoreArithmeticEqPart3
import Proofs.AbelianHeights.CAbelianHeightsEqPart2
import Proofs.AbelianHeights.AbelianHeightsNs270AbelianHeightsNe
import Proofs.CombinatoricsGraph.ArtinGaloisNs866MainAbsEqZero
import Proofs.AbelianHeights.AbelianHeightsNs78ProdMem284
import Proofs.CoreArithmetic.VCoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.F.AbelianHeightsNs240

open NumberField IsDedekindDomain

noncomputable section

section h_step_hyp_17408

variable {E : Type} [Field E] [NumberField E]

open Classical in
def valPrimeSpectrumDef (w : HeightOneSpectrum (𝓞 E)) : AddValuation E (WithTop ℤ) :=
  AddValuation.of
    (fun x => if x = 0 then ⊤ else (((-(WithZero.log (w.valuation E x))) : ℤ) : WithTop ℤ))
    (by simp) (by simp)
    (by
      intro x y
      by_cases hxy : x + y = 0
      · simp [hxy]
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp only [hx, hy, hxy, if_false]
      have hvx : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hvy : w.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      have h_val_hyp_100 : w.valuation E (x + y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hxy
      have hle := (w.valuation E).map_add x y
      rw [← WithTop.coe_min, WithTop.coe_le_coe]
      rcases le_total (w.valuation E x) (w.valuation E y) with h | h
      · rw [max_eq_right h] at hle
        have := (WithZero.log_le_log h_val_hyp_100 hvy).mpr hle
        have := min_le_right (-(WithZero.log (w.valuation E x))) (-(WithZero.log (w.valuation E y)))
        omega
      · rw [max_eq_left h] at hle
        have := (WithZero.log_le_log h_val_hyp_100 hvx).mpr hle
        have := min_le_left (-(WithZero.log (w.valuation E x))) (-(WithZero.log (w.valuation E y)))
        omega)
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      have hvx : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hvy : w.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      simp only [hx, hy, mul_eq_zero, or_self, if_false, map_mul, WithZero.log_mul hvx hvy]
      rw [← WithTop.coe_add]
      congr 1
      ring)

theorem val_eq_of_prime_spectrum_lem_76 (w : HeightOneSpectrum (𝓞 E)) {x : E} (hx : x ≠ 0) :
    valPrimeSpectrumDef w x = (((-(WithZero.log (w.valuation E x))) : ℤ) : WithTop ℤ) := by
  simp [valPrimeSpectrumDef, AddValuation.of_apply, hx]

variable {F : Type} [Field F] [NumberField F] [Algebra F E]

theorem prime_spectrum_ideal_prop_lem (v : HeightOneSpectrum (𝓞 F)) :
    ∃ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal := by
  obtain ⟨Q, hQ, hlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
  have coeff_ne_zero_of_val_lem : Q ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [hlo.over, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
  exact ⟨⟨Q, hQ.isPrime, coeff_ne_zero_of_val_lem⟩, hlo⟩

theorem ideal_val_eq_of_prime_spectrum_lem_4 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] {x : F} (hx : x ≠ 0) :
    valPrimeSpectrumDef w (algebraMap F E x) =
      ((((v.asIdeal.ramificationIdx' w.asIdeal : ℕ) : ℤ) * (-(WithZero.log (v.valuation F x))) : ℤ) :
        WithTop ℤ) := by
  rw [val_eq_of_prime_spectrum_lem_76 w ((map_ne_zero _).mpr hx), ← HeightOneSpectrum.valuation_liesOver E v w,
    WithZero.log_pow]
  congr 1
  simp

theorem ideal_lt_of_prime_spectrum_lem (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] : 0 < v.asIdeal.ramificationIdx' w.asIdeal :=
  Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot)

end h_step_hyp_17408

end

end AbelianHeightsNs446.F.AbelianHeightsNs240

namespace AbelianHeightsNs446.F.AbelianHeightsNs240

open AbelianHeightsNs446 AbelianHeightsNs446.F NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem ideal_norm_ideal_eq_of_prime_spectrum_lem_30 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (hx : x ≠ 0) : Core.primeSpectrumPrimeSpectrumDef_4 v x =
      (Ideal.absNorm v.asIdeal : ℝ) ^ ((WithZero.log (v.valuation F x) : ℤ) : ℝ) := by
  have core_arithmetic_eq_lem_15176 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  show (NumberField.HeightOneSpectrum.adicAbv F v) x = _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176]
  have : (WithZero.unzero core_arithmetic_eq_lem_15176).toAdd = WithZero.log (v.valuation F x) := by
    revert core_arithmetic_eq_lem_15176
    generalize v.valuation F x = y
    intro hy
    obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    rfl
  rw [this, Real.rpow_intCast]
  push_cast
  rfl

theorem abelian_heights_prop_lem_584 (val_fld_3622 : AbelianHeightsNs446.C.PolynomialRingsNs2338) (h_step_hyp_4798 : AbelianHeightsNs446.C.IsCoeffNeZeroPred8) (h_step_hyp_27976 : AbelianHeightsNs446.C.IsAbelianHeightsNeZeroPred48) (h_step_hyp_53364 : V.LogStruct24) (h_poly_mem_hyp : AbelianHeightsNs446.F.IsAbelianHeightsExistsPred48)
    {F L h_step_hyp_47390 : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [DecidableEq L] [Field h_step_hyp_47390] [CharZero h_step_hyp_47390] [DecidableEq h_step_hyp_47390] (φ : L →+* h_step_hyp_47390) (ψ : F →+* h_step_hyp_47390)
    (hψ : ∀ x, φ (algebraMap F L x) = ψ x)
    (derivAbsDef_4 : F) (h0 : derivAbsDef_4 ≠ 0) (h1 : derivAbsDef_4 ≠ 1) (lL : L) (h_step_hyp_45838 : algebraMap F L derivAbsDef_4 = lL)
    (N : ℕ) (hN : 0 < N)
    (core_arithmetic_le_lem_1384 : (CoreArithmeticNs2748 lL).toAffine.Point) (h_mem_hyp_3310 : addOrderOf core_arithmetic_le_lem_1384 = N)
    (m : (CoreArithmeticNs2748 lL).toAffine.Point →+ (CoreArithmeticNs2748 (φ lL)).toAffine.Point)
    (hm : Function.Injective m)
    (hms : ∀ (x y : L) (h : (CoreArithmeticNs2748 lL).toAffine.Nonsingular x y),
        ∃ h' : (CoreArithmeticNs2748 (φ lL)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h')
    (h_exists_hyp_264 : ∀ n, n ∣ N → ∀ i, ∃ c : F, ψ c =
      (CoreArithmeticNs3878 (φ lL) (AddSubgroup.zmultiples ((N / n) • m core_arithmetic_le_lem_1384))).coeff i)
    (v : HeightOneSpectrum (𝓞 F)) (matrix_linear_eq_lem_4296 : v.valuation F (2 * (N : F)) = 1)
    (h_step_hyp_914 : v.valuation F derivAbsDef_4 < 1) :
    ∃ α, α ∣ N ∧ ∃ γ : F, γ ≠ 0 ∧
      ψ γ = V.artinGaloisDef_1432 (φ lL) (AddSubgroup.zmultiples ((N / α) • m core_arithmetic_le_lem_1384)) ∧
      Core.primeSpectrumPrimeSpectrumDef_4 v γ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
      affineHeight γ ≤ 2 * affineHeight derivAbsDef_4 + 20 * Real.log (2 * N) := by
  have h_inj_hyp_332 : Function.Injective (algebraMap F L) := (algebraMap F L).injective
  have h_ne_zero_hyp_608 : lL ≠ 0 := by rw [← h_step_hyp_45838]; exact (_root_.map_ne_zero _).mpr h0
  have val_fld_1682 : lL ≠ 1 := fun h => h1 (h_inj_hyp_332 (by rw [h_step_hyp_45838, h, map_one]))
  set CoreArithmeticNs2082 := AddSubgroup.zmultiples core_arithmetic_le_lem_1384 with val_fld_4704
  have h_card_hyp_34 : Nat.card CoreArithmeticNs2082 = N := by rw [val_fld_4704, Nat.card_zmultiples, h_mem_hyp_3310]
  have : Finite CoreArithmeticNs2082 := Nat.finite_of_card_ne_zero (by omega)
  have h_step_hyp_45614 : nat_deg_exists_lem lL CoreArithmeticNs2082 = N := h_card_hyp_34
  have h_step_hyp_47556 : CoreArithmeticNs2082.map m = AddSubgroup.zmultiples (m core_arithmetic_le_lem_1384) := by
    rw [val_fld_4704, AddMonoidHom.map_zmultiples]
  have h_step_hyp_14092 : addOrderOf (m core_arithmetic_le_lem_1384) = N := by rw [addOrderOf_injective m hm core_arithmetic_le_lem_1384, h_mem_hyp_3310]
  set K0 : Subfield L := (algebraMap F L).fieldRange with hK0
  have h_step_hyp_17644 : ∀ c : L, (∃ f : F, ψ f = φ c) → c ∈ K0 := by
    rintro c ⟨f, hf⟩
    refine ⟨f, φ.injective ?_⟩
    rw [hψ, hf]
  have h_step_hyp_35544 : ∀ i, (CoreArithmeticNs3878 lL CoreArithmeticNs2082).coeff i ∈ K0 := by
    intro i
    apply h_step_hyp_17644
    obtain ⟨c, hc⟩ := h_exists_hyp_264 N dvd_rfl i
    refine ⟨c, ?_⟩
    rw [hc, Nat.div_self hN, one_smul, ← h_step_hyp_47556, (h_poly_mem_hyp L h_step_hyp_47390 φ lL m hms CoreArithmeticNs2082).2.2.1,
      Polynomial.coeff_map]
  obtain ⟨w, hw⟩ := prime_spectrum_ideal_prop_lem (E := L) v
  set e := v.asIdeal.ramificationIdx' w.asIdeal with he
  have h_lt_hyp_36 : 0 < e := ideal_lt_of_prime_spectrum_lem v w
  have h_val_ne_zero_hyp : v.valuation F derivAbsDef_4 ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have h_step_hyp_26148 : WithZero.log (v.valuation F derivAbsDef_4) < 0 := by
    have := (WithZero.log_lt_log h_val_ne_zero_hyp one_ne_zero).mpr h_step_hyp_914
    simpa using this
  set o : ℕ := (-(WithZero.log (v.valuation F derivAbsDef_4))).toNat with ho
  have h_step_hyp_36296 : ((o : ℕ) : ℤ) = -(WithZero.log (v.valuation F derivAbsDef_4)) := by
    rw [ho, Int.toNat_of_nonneg (by omega)]
  have h_lt_hyp_2024 : 0 < o := by omega
  have hwl : valPrimeSpectrumDef w lL = ((((e * o : ℕ)) : ℤ) : WithTop ℤ) := by
    rw [← h_step_hyp_45838, ideal_val_eq_of_prime_spectrum_lem_4 v w h0]
    congr 1
    push_cast
    rw [h_step_hyp_36296]
  have h_step_hyp_18246 : valPrimeSpectrumDef w (2 * (nat_deg_exists_lem lL CoreArithmeticNs2082 : L)) = 0 := by
    have h2 : (2 * (nat_deg_exists_lem lL CoreArithmeticNs2082 : L)) = algebraMap F L (2 * (N : F)) := by
      rw [h_step_hyp_45614, map_mul, map_natCast, map_ofNat]
    have h_ne_zero_hyp_740 : (2 * (N : F)) ≠ 0 := by
      have : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      exact mul_ne_zero two_ne_zero this
    rw [h2, ideal_val_eq_of_prime_spectrum_lem_4 v w h_ne_zero_hyp_740, matrix_linear_eq_lem_4296]
    simp
  have log_height_le_lem_26 : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, valPrimeSpectrumDef w x = (((e : ℤ) * k : ℤ) : WithTop ℤ) := by
    rintro x ⟨f, rfl⟩ hx
    have hf : f ≠ 0 := fun h => hx (by rw [h, map_zero])
    exact ⟨_, ideal_val_eq_of_prime_spectrum_lem_4 v w hf⟩
  obtain ⟨C0, h_step_hyp_38250, he0, hineq⟩ := val_fld_3622 L (valPrimeSpectrumDef w) lL h_ne_zero_hyp_608 val_fld_1682 CoreArithmeticNs2082 K0 e (e * o) h_step_hyp_18246 hwl
    (Nat.mul_pos h_lt_hyp_36 h_lt_hyp_2024) ⟨derivAbsDef_4, h_step_hyp_45838⟩ h_step_hyp_35544 log_height_le_lem_26
  have h_le_hyp_12100 : C0 ≤ CoreArithmeticNs2082 := fun T hT => ((h_step_hyp_38250 T).mp hT).1
  have : Finite C0 := Finite.of_injective _ (AddSubgroup.inclusion_injective h_le_hyp_12100)
  set α := Nat.card C0 with hα
  have h_lt_hyp_1922 : 0 < α := Nat.card_pos
  have h_le_hyp_15236 : α ∣ N := h_card_hyp_34 ▸ AddSubgroup.card_dvd_of_le h_le_hyp_12100
  have h_abs_le_hyp_192 : N ≤ 4 * o * α ^ 2 := by
    rw [h_step_hyp_45614] at hineq
    have : N * e ≤ (4 * o * α ^ 2) * e := by
      calc N * e ≤ 4 * (e * o) * α ^ 2 := hineq
        _ = (4 * o * α ^ 2) * e := by ring
    exact Nat.le_of_mul_le_mul_right this h_lt_hyp_36
  have h_step_hyp_35542 : C0.map m = AddSubgroup.zmultiples ((N / α) • m core_arithmetic_le_lem_1384) := by
    have hle : C0.map m ≤ AddSubgroup.zmultiples (m core_arithmetic_le_lem_1384) := h_step_hyp_47556 ▸ AddSubgroup.map_mono h_le_hyp_12100
    have := card_eq_lem_572 (m core_arithmetic_le_lem_1384) N h_step_hyp_14092 hN (C0.map m) hle
    rwa [AddSubgroup.card_map_of_injective hm] at this
  have h_eq_hyp_9604 := h_poly_mem_hyp L h_step_hyp_47390 φ lL m hms C0
  have h_step_hyp_10950 : ∀ i, (CoreArithmeticNs3878 lL C0).coeff i ∈ K0 := by
    intro i
    apply h_step_hyp_17644
    obtain ⟨c, hc⟩ := h_exists_hyp_264 α h_le_hyp_15236 i
    refine ⟨c, ?_⟩
    rw [hc, ← h_step_hyp_35542, h_eq_hyp_9604.2.2.1, Polynomial.coeff_map]
  obtain ⟨γ, hγ⟩ := h_step_hyp_4798 L lL h_ne_zero_hyp_608 val_fld_1682 C0 he0 K0 ⟨derivAbsDef_4, h_step_hyp_45838⟩ h_step_hyp_10950
  have h_eq_hyp_2116 := h_step_hyp_27976 L (valPrimeSpectrumDef w) lL h_ne_zero_hyp_608 val_fld_1682 C0 (by
    intro T hT
    rcases ((h_step_hyp_38250 T).mp hT.1).2 with h | h
    · exact absurd h hT.2
    · exact h)
  rw [hwl] at h_eq_hyp_2116
  have h_le_hyp_8336 : γ ≠ 0 := by
    intro h
    rw [← hγ, h, map_zero, AddValuation.map_zero] at h_eq_hyp_2116
    exact WithTop.top_ne_coe (by rw [h_eq_hyp_2116]; rfl)
  rw [← hγ, ideal_val_eq_of_prime_spectrum_lem_4 v w h_le_hyp_8336] at h_eq_hyp_2116
  have h_step_hyp_50110 : nat_deg_exists_lem lL C0 = α := rfl
  rw [h_step_hyp_50110, ← WithTop.coe_nsmul, WithTop.coe_inj] at h_eq_hyp_2116
  have zmodDef_48 : -(WithZero.log (v.valuation F γ)) = (α * o : ℕ) := by
    have h3 : (e : ℤ) * (-(WithZero.log (v.valuation F γ))) = (e : ℤ) * ((α * o : ℕ) : ℤ) := by
      rw [h_eq_hyp_2116]; push_cast; ring
    exact mul_left_cancel₀ (by exact_mod_cast h_lt_hyp_36.ne') h3
  refine ⟨α, h_le_hyp_15236, γ, h_le_hyp_8336, ?_, ?_, ?_⟩
  · rw [← hψ, hγ, ← h_eq_hyp_9604.2.2.2, h_step_hyp_35542]
  · rw [ideal_norm_ideal_eq_of_prime_spectrum_lem_30 v h_le_hyp_8336]
    have h_step_hyp_38658 : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
      have : Ideal.absNorm v.asIdeal ≠ 0 :=
        Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    apply Real.rpow_le_rpow_of_exponent_le h_step_hyp_38658
    have diff_on_diff_exists_lem_8 : ((WithZero.log (v.valuation F γ) : ℤ) : ℝ) = -((α * o : ℕ) : ℝ) := by
      have : WithZero.log (v.valuation F γ) = -((α * o : ℕ) : ℤ) := by omega
      rw [this]; push_cast; ring
    rw [diff_on_diff_exists_lem_8, neg_le_neg_iff]
    have hsq : Real.sqrt N ≤ 2 * ((α * o : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (N : ℝ) ≤ 4 * o * α ^ 2 := by exact_mod_cast h_abs_le_hyp_192
      have h_le_hyp_1830 : (1 : ℝ) ≤ o := by exact_mod_cast h_lt_hyp_2024
      push_cast
      nlinarith
    linarith
  · have hh := h_step_hyp_53364 L lL h_ne_zero_hyp_608 val_fld_1682 C0 he0
    have hlh : affineHeight lL = affineHeight derivAbsDef_4 := by rw [← h_step_hyp_45838]; exact AbelianHeightsNs446.G.WittSubspaceStruct78 F L _ derivAbsDef_4
    rw [← hγ, AbelianHeightsNs446.G.WittSubspaceStruct78 F L (algebraMap F L), hlh] at hh
    refine le_trans hh ?_
    have hα1 : (1 : ℝ) ≤ α := by exact_mod_cast h_lt_hyp_1922
    have h_le_hyp_1330 : (α : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN h_le_hyp_15236
    have : Real.log (2 * (nat_deg_exists_lem lL C0 : ℝ)) ≤ Real.log (2 * N) := by
      rw [h_step_hyp_50110]; exact Real.log_le_log (by positivity) (by linarith)
    linarith

end

end AbelianHeightsNs446.F.AbelianHeightsNs240

namespace AbelianHeightsNs446.F.AbelianHeightsNs240

open AbelianHeightsNs446 AbelianHeightsNs446.F NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem abelian_heights_ne_zero_lem_48 {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} (fr : Frame W) :
    fr.lam ≠ 0 := by
  have h_le_hyp_11598 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  exact div_ne_zero h_le_hyp_11598 (abelian_heights_ne_zero_lem_166 fr)

theorem abelian_heights_ne_lem_14 {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} (fr : Frame W) :
    fr.lam ≠ 1 := by
  intro h
  have h1 := abelian_heights_ne_zero_lem_166 fr
  have h2 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem val_eq_of_prime_spectrum_lem_50 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (h : Core.primeSpectrumPrimeSpectrumDef_4 v x = 1) : v.valuation F x = 1 := by
  have hs := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
  apply hs.injective
  rw [map_one]
  have h' : (NumberField.HeightOneSpectrum.adicAbv F v) x = 1 := h
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'
  exact_mod_cast h'

theorem val_lt_of_prime_spectrum_lem_8 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (h : Core.primeSpectrumPrimeSpectrumDef_4 v x < 1) : v.valuation F x < 1 := by
  have hs := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
  rw [← hs.lt_iff_lt, map_one]
  have h' : (NumberField.HeightOneSpectrum.adicAbv F v) x < 1 := h
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'
  exact_mod_cast h'

theorem abelian_heights_prop_of_prime_spectrum_lem_32 (h_step_hyp_39566 : AbelianHeightsNs446.F.GaloisStruct24) (h_step_hyp_24286 : AbelianHeightsNs446.C.IsInjExistsPred34) (h_step_hyp_38210 : AbelianHeightsNs446.C.BijStruct2) (h_step_hyp_55364 : CoeffStruct18)
    (val_fld_3622 : AbelianHeightsNs446.C.PolynomialRingsNs2338) (h_step_hyp_4798 : AbelianHeightsNs446.C.IsCoeffNeZeroPred8) (h_step_hyp_27976 : AbelianHeightsNs446.C.IsAbelianHeightsNeZeroPred48) (h_step_hyp_53364 : V.LogStruct24) (h_poly_mem_hyp : AbelianHeightsNs446.F.IsAbelianHeightsExistsPred48)
    (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (T : ArtinGaloisNs1088 W) (hS : MatrixLinearNs708 W N T) (fr : Frame W) (fr' : Frame W)
    (h_sum_eq_hyp_18 : fr' ∈ ({fr, fr.artinGaloisDef_204, fr.artinGaloisDef_514} : Set (Frame W)))
    (v : HeightOneSpectrum (𝓞 (CoreArithmeticNs2718 W))) (h_step_hyp_18246 : Core.primeSpectrumPrimeSpectrumDef_4 v (2 * (N : CoreArithmeticNs2718 W)) = 1)
    (val_fld_4140 : Core.primeSpectrumPrimeSpectrumDef_4 v fr'.artinGaloisDef_810 < 1) :
    ∃ α : ℕ, α ∣ N ∧ ∃ hγ : V.artinGaloisDef_1432 fr'.lam (fr'.ArtinGaloisNs2926 N T α) ∈ CoreArithmeticNs2718 W,
      V.artinGaloisDef_1432 fr'.lam (fr'.ArtinGaloisNs2926 N T α) ≠ 0 ∧
      Core.primeSpectrumPrimeSpectrumDef_4 v (⟨V.artinGaloisDef_1432 fr'.lam (fr'.ArtinGaloisNs2926 N T α), hγ⟩ : CoreArithmeticNs2718 W) ≤
          (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
        affineHeight (V.artinGaloisDef_1432 fr'.lam (fr'.ArtinGaloisNs2926 N T α)) ≤ 2 * affineHeight fr'.lam + 20 * Real.log (2 * N) := by
  obtain ⟨hNF, _, hsub, hfr⟩ := h_step_hyp_39566 K W N T hS fr
  obtain ⟨hl, core_arithmetic_le_lem_1384, h_step_hyp_384, hx, hy⟩ := hfr fr' h_sum_eq_hyp_18
  let _ : NumberField (SchemesCurvesNs922 fr T) := hNF
  let ι : CoreArithmeticNs2718 W →+* SchemesCurvesNs922 fr T :=
    (algebraMap (CoreArithmeticNs2718 W) (AlgebraicClosure K)).codRestrict (SchemesCurvesNs922 fr T) (fun x => hsub x x.2)
  let _ : Algebra (CoreArithmeticNs2718 W) (SchemesCurvesNs922 fr T) := ι.toAlgebra
  let φ : SchemesCurvesNs922 fr T →+* AlgebraicClosure K := algebraMap (SchemesCurvesNs922 fr T) (AlgebraicClosure K)
  let ψ : CoreArithmeticNs2718 W →+* AlgebraicClosure K := algebraMap (CoreArithmeticNs2718 W) (AlgebraicClosure K)
  have hψ : ∀ x, φ (algebraMap (CoreArithmeticNs2718 W) (SchemesCurvesNs922 fr T) x) = ψ x := fun x => by
    rw [RingHom.algebraMap_toAlgebra]; exact IntermediateField.algebraMap_apply (SchemesCurvesNs922 fr T) (ι x)
  have hN : 0 < N := hS.1
  have matrix_linear_le_lem_250 : ∀ P Q : ArtinGaloisNs1088 W, fr'.IsConvexMeasureExistsPred2 (P + Q) = fr'.IsConvexMeasureExistsPred2 P + fr'.IsConvexMeasureExistsPred2 Q := (h_step_hyp_38210 K W fr').2.1
  let h_step_hyp_9138 : ArtinGaloisNs1088 W →+ (CoreArithmeticNs2748 fr'.lam).toAffine.Point := AddMonoidHom.mk' fr'.IsConvexMeasureExistsPred2 matrix_linear_le_lem_250
  have h_inj_hyp_26 : Function.Injective fr'.IsConvexMeasureExistsPred2 := (h_step_hyp_38210 K W fr').2.2.1
  have h_step_hyp_52660 : addOrderOf (fr'.IsConvexMeasureExistsPred2 T) = N := by
    have := addOrderOf_injective h_step_hyp_9138 h_inj_hyp_26 T
    rw [← hS.2.1]; exact this
  obtain ⟨m, hm, hms⟩ := h_step_hyp_24286 (SchemesCurvesNs922 fr T) (AlgebraicClosure K) φ ⟨fr'.lam, hl⟩
  have h_le_hyp_7224 : m core_arithmetic_le_lem_1384 = fr'.IsConvexMeasureExistsPred2 T := by
    have h_step_hyp_14092 : addOrderOf (m core_arithmetic_le_lem_1384) = N := by rw [addOrderOf_injective m hm core_arithmetic_le_lem_1384, h_step_hyp_384]
    revert hx hy h_step_hyp_14092
    rcases core_arithmetic_le_lem_1384 with _ | ⟨x, y, hxy⟩
    · intro _ _ h_step_hyp_14092
      change addOrderOf (m 0) = N at h_step_hyp_14092
      change m 0 = fr'.IsConvexMeasureExistsPred2 T
      rw [map_zero] at h_step_hyp_14092 ⊢
      have hN1 : N = 1 := by rw [← h_step_hyp_14092, addOrderOf_zero]
      rw [hN1] at h_step_hyp_52660
      exact (AddMonoid.addOrderOf_eq_one_iff.mp h_step_hyp_52660).symm
    · intro hx hy _
      obtain ⟨h', hm'⟩ := hms x y hxy
      rw [hm']
      revert hx hy h_step_hyp_52660
      rcases fr'.IsConvexMeasureExistsPred2 T with _ | ⟨x', y', hxy'⟩
      · intro h_step_hyp_52660 _ _
        exfalso
        change addOrderOf (0 : (CoreArithmeticNs2748 fr'.lam).toAffine.Point) = N at h_step_hyp_52660
        rw [addOrderOf_zero] at h_step_hyp_52660
        rw [← h_step_hyp_52660] at h_step_hyp_384
        exact Point.some_ne_zero hxy (AddMonoid.addOrderOf_eq_one_iff.mp h_step_hyp_384)
      · intro _ hx hy
        have hx' : φ x = x' := hx
        have hy' : φ y = y' := hy
        subst hx' hy'
        rfl
  have h_le_hyp_2696 : ∀ n, fr'.ArtinGaloisNs2926 N T n = AddSubgroup.zmultiples ((N / n) • m core_arithmetic_le_lem_1384) := by
    intro n
    rw [h_le_hyp_7224]
    show AddSubgroup.zmultiples (fr'.IsConvexMeasureExistsPred2 ((N / n) • T)) = _
    rw [show fr'.IsConvexMeasureExistsPred2 ((N / n) • T) = h_step_hyp_9138 ((N / n) • T) from rfl, map_nsmul]
    rfl
  have h_exists_hyp_264 : ∀ n, n ∣ N → ∀ i, ∃ c : CoreArithmeticNs2718 W, ψ c =
      (CoreArithmeticNs3878 (φ ⟨fr'.lam, hl⟩) (AddSubgroup.zmultiples ((N / n) • m core_arithmetic_le_lem_1384))).coeff i := by
    intro n hn i
    have := h_step_hyp_55364 K W N T hS fr' n hn i
    rw [h_le_hyp_2696 n] at this
    exact ⟨⟨_, this⟩, rfl⟩
  have h_step_hyp_45838 : algebraMap (CoreArithmeticNs2718 W) (SchemesCurvesNs922 fr T) fr'.artinGaloisDef_810 = ⟨fr'.lam, hl⟩ := Subtype.ext rfl
  have h0 : fr'.artinGaloisDef_810 ≠ 0 := fun h => abelian_heights_ne_zero_lem_48 fr' (congrArg Subtype.val h)
  have h1 : fr'.artinGaloisDef_810 ≠ 1 := fun h => abelian_heights_ne_lem_14 fr' (congrArg Subtype.val h)
  obtain ⟨α, h_le_hyp_15236, γ, h_le_hyp_8336, h_step_hyp_35006, habs, hh⟩ := abelian_heights_prop_lem_584 val_fld_3622 h_step_hyp_4798 h_step_hyp_27976 h_step_hyp_53364 h_poly_mem_hyp φ ψ hψ
    fr'.artinGaloisDef_810 h0 h1 ⟨fr'.lam, hl⟩ h_step_hyp_45838 N hN core_arithmetic_le_lem_1384 h_step_hyp_384 m hm hms h_exists_hyp_264 v
    (val_eq_of_prime_spectrum_lem_50 v h_step_hyp_18246) (val_lt_of_prime_spectrum_lem_8 v val_fld_4140)
  have val_fld_1074 : V.artinGaloisDef_1432 fr'.lam (fr'.ArtinGaloisNs2926 N T α) = ψ γ := by rw [h_le_hyp_2696 α, h_step_hyp_35006]; rfl
  have hmem : V.artinGaloisDef_1432 fr'.lam (fr'.ArtinGaloisNs2926 N T α) ∈ CoreArithmeticNs2718 W := by rw [val_fld_1074]; exact γ.2
  refine ⟨α, h_le_hyp_15236, hmem, ?_, ?_, ?_⟩
  · rw [val_fld_1074]; exact (_root_.map_ne_zero ψ).mpr h_le_hyp_8336
  · have : (⟨V.artinGaloisDef_1432 fr'.lam (fr'.ArtinGaloisNs2926 N T α), hmem⟩ : CoreArithmeticNs2718 W) = γ := Subtype.ext val_fld_1074
    rw [this]; exact habs
  · rw [val_fld_1074, AbelianHeightsNs446.G.WittSubspaceStruct78 (CoreArithmeticNs2718 W) (AlgebraicClosure K) ψ, ← log_le_lem_396]
    exact hh

end

end AbelianHeightsNs446.F.AbelianHeightsNs240

namespace AbelianHeightsNs446.F

open AbelianHeightsNs446 NumberField IsDedekindDomain

theorem abelian_heights_eq_lem_314 (h_step_hyp_39566 : GaloisStruct24) (h_poly_mem_hyp : IsAbelianHeightsExistsPred48) : IsTendstoEqPred14 := by
  intro K _ _ W _ N T hS fr fr' h_sum_eq_hyp_18 v h2 hl
  obtain ⟨α, h_le_hyp_15236, hγ, h_le_hyp_8336, habs, hh⟩ := AbelianHeightsNs240.abelian_heights_prop_of_prime_spectrum_lem_32 h_step_hyp_39566 AbelianHeightsNs446.C.abelian_heights_eq_lem_282 AbelianHeightsNs446.C.abelian_heights_eq_lem_3244
    AbelianHeightsNs446.F.core_arithmetic_eq_lem_23044 AbelianHeightsNs446.C.core_arithmetic_eq_lem_19328 AbelianHeightsNs446.C.abelian_heights_eq_lem_350 AbelianHeightsNs446.C.abelian_heights_mem_lem_98 AbelianHeightsNs446.V.core_arithmetic_eq_lem_19404 h_poly_mem_hyp
    K W N T hS fr fr' h_sum_eq_hyp_18 v h2 hl
  exact ⟨α, h_le_hyp_15236, h_le_hyp_8336, hγ, habs, hh⟩

theorem tendsto_eq_lem_418 : IsTendstoEqPred10 := by
  intro h_step_hyp_6386 _ _ _ _ _ _ _
  refine AbelianHeightsNs240.abelian_heights_prop_of_prime_spectrum_ideal_norm_lem_4 (AbelianHeightsNs240.abelian_heights_prop_of_prime_spectrum_lem_6 ?_)
  intro K _ _ W _ N T hS fr v h2 hl
  obtain ⟨α, h_le_hyp_15236, h_le_hyp_8336, hγ, habs, hh⟩ := h_step_hyp_6386 K W N T hS fr fr (Set.mem_insert _ _) v h2 hl
  exact ⟨α, h_le_hyp_15236, hγ, h_le_hyp_8336, habs, hh⟩

theorem abelian_heights_eq_lem_2984 (h_step_hyp_39566 : GaloisStruct24) (h_poly_mem_hyp : IsAbelianHeightsExistsPred48) : LogStruct10 :=
  AbelianHeightsNs240.abelian_heights_prop_of_prime_spectrum_ideal_norm_lem_4 (AbelianHeightsNs240.abelian_heights_prop_of_prime_spectrum_lem_6 (fun K _ _ W _ N T hS fr v h2 hl =>
    AbelianHeightsNs240.abelian_heights_prop_of_prime_spectrum_lem_32 h_step_hyp_39566 AbelianHeightsNs446.C.abelian_heights_eq_lem_282 AbelianHeightsNs446.C.abelian_heights_eq_lem_3244 AbelianHeightsNs446.F.core_arithmetic_eq_lem_23044
      AbelianHeightsNs446.C.core_arithmetic_eq_lem_19328 AbelianHeightsNs446.C.abelian_heights_eq_lem_350 AbelianHeightsNs446.C.abelian_heights_mem_lem_98 AbelianHeightsNs446.V.core_arithmetic_eq_lem_19404 h_poly_mem_hyp
      K W N T hS fr fr (Set.mem_insert _ _) v h2 hl))

end AbelianHeightsNs446.F
