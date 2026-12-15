module
public import Proofs.AbelianHeights.CorollariesTorsionPrimeSpectrumAbs
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
public import Proofs.AbelianHeights.CorollariesCoreArithmetic2562Part3
public import Proofs.ArtinGalois.CorollariesArtinGalois1508
import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private theorem abelian_heights_eq_lem_1108 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {x u E R : Ω} {t Λ : ℝ} (ht : 0 < t) (hx : ν x = t) (hu : ν u = 0)
    (hR : ((2 * t : ℝ) : WithTop ℝ) ≤ ν R) (hE : ((Λ : ℝ) : WithTop ℝ) ≤ ν E) (hΛ : t < Λ) :
    ν (u * x + (E + R)) = t := by
  have h_step_hyp_61118 : ν (u * x) = t := by rw [ν.map_mul, hu, hx, zero_add]
  have h1 : ((t : ℝ) : WithTop ℝ) < Λ := WithTop.coe_lt_coe.2 hΛ
  have h2 : ((t : ℝ) : WithTop ℝ) < ((2 * t : ℝ) : WithTop ℝ) := WithTop.coe_lt_coe.2 (by linarith)
  rw [ν.map_add_eq_of_lt_left, h_step_hyp_61118]
  rw [h_step_hyp_61118]
  exact lt_of_lt_of_le (lt_min (lt_of_lt_of_le h1 hE) (lt_of_lt_of_le h2 hR)) (ν.map_add E R)

private theorem abelian_heights_le_lem_16 {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) (n : ℕ) :
    0 ≤ ν (n : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (le_min ih (by simp)) (ν.map_add _ _)

private theorem abelian_heights_le_lem_176 {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) (n : ℤ) :
    0 ≤ ν (n : K) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using abelian_heights_le_lem_16 ν m
  · simpa [ν.map_neg] using abelian_heights_le_lem_16 ν m

private theorem combinatorics_graph_eq_zero_of_has_deriv_lem {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) {a b : K}
    (ha : 0 ≤ ν a) (hb : 0 ≤ ν b) (h : ν (a * b) = 0) : ν a = 0 := by
  rw [ν.map_mul] at h
  exact le_antisymm (calc ν a ≤ ν a + ν b := le_add_of_nonneg_right hb
    _ = 0 := h) ha

private theorem abelian_heights_le_of_prime_lem_8 {L : Type} [Field L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (ν : AddValuation L (WithTop ℝ)) :
    ∃ κ : matrixZmodPrimeDef p →+* L, (∀ z, ι (κ z) = z) ∧ ∀ z, 0 ≤ ν (κ z) := by
  have hpp : p.Prime := Fact.out
  have h_step_hyp_47580 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one h_step_hyp_47580
  have hle : matrixZmodPrimeDef p ≤ ι.range := by
    refine (Subring.closure_le).2 ?_
    rintro _ rfl
    exact ⟨ζ ^ i, by rw [map_pow, hi]⟩
  let e : L ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b h => ι.injective (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  have h_step_hyp_39982 : ∀ y : ι.range, ι (e.symm y) = y := fun y => by
    have h := congrArg Subtype.val (e.apply_symm_apply y)
    exact h
  refine ⟨e.symm.toRingHom.comp (Subring.inclusion hle), fun z => h_step_hyp_39982 _, fun z => ?_⟩
  have key : ∀ c (hc : c ∈ matrixZmodPrimeDef p), ∀ y : L, ι y = c → 0 ≤ ν y := by
    intro c hc
    induction hc using Subring.closure_induction with
    | mem c hc =>
      intro y hy
      rw [Set.mem_singleton_iff] at hc
      have hyp : y ^ p = 1 := ι.injective (by rw [map_pow, hy, hc, h_step_hyp_47580, map_one])
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [zero_pow hpp.ne_zero] at hyp
        exact zero_ne_one hyp
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ((ν.ne_top_iff).2 hy0)
      have h := ν.map_pow y p
      rw [hyp, ν.map_one, ← hr, ← WithTop.coe_nsmul] at h
      have hr0 : p • r = 0 := by exact_mod_cast h.symm
      rw [nsmul_eq_mul, mul_eq_zero] at hr0
      rcases hr0 with h0 | h0
      · exact absurd (by exact_mod_cast h0) hpp.ne_zero
      · rw [← hr, h0]
        rfl
    | zero =>
      intro y hy
      rw [ι.injective (by rw [hy, map_zero] : ι y = ι 0), ν.map_zero]
      exact le_top
    | one =>
      intro y hy
      rw [ι.injective (by rw [hy, map_one] : ι y = ι 1), ν.map_one]
    | add c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc₁
      obtain ⟨y₂, hy₂⟩ := hle hc₂
      rw [ι.injective (by rw [hy, map_add, hy₁, hy₂] : ι y = ι (y₁ + y₂))]
      exact le_trans (le_min (ih₁ y₁ hy₁) (ih₂ y₂ hy₂)) (ν.map_add _ _)
    | neg c hc ih =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc
      rw [ι.injective (by rw [hy, map_neg, hy₁] : ι y = ι (-y₁)), ν.map_neg]
      exact ih y₁ hy₁
    | mul c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc₁
      obtain ⟨y₂, hy₂⟩ := hle hc₂
      rw [ι.injective (by rw [hy, map_mul, hy₁, hy₂] : ι y = ι (y₁ * y₂)), ν.map_mul]
      exact add_nonneg (ih₁ y₁ hy₁) (ih₂ y₂ hy₂)
  exact key z z.2 _ (h_step_hyp_39982 _)

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private theorem abelian_heights_eq_of_prime_spectrum_lem_44 {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (x : F) :
    valPrimeSpectrumDef_6 w (algebraMap F L x) = primeSpectrumIdealPrimeSpectrumDef (F := F) w * valPrimeSpectrumDef_6 v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  have h := HeightOneSpectrum.valuation_liesOver L v w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at h
  unfold valPrimeSpectrumDef_6 primeSpectrumIdealPrimeSpectrumDef
  rw [← h, WithZero.log_pow]
  rw [nsmul_eq_mul]
  ring

theorem abelian_heights_prop_of_galois_lem
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (h_eq_hyp_5290 : IsPrimeZmodNeZeroPred2) (val_fld_4384 : IsPrimeZmodEqPred12)
    (h_step_hyp_20798 : IsPrimeZmodExistsPred22) (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10)
    (h_mem_hyp_1868 : IsAnalyticOrderEqZeroPred) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (h_step_hyp_34676 : IsPrimeZmodExistsPred10) (h_subset_hyp_124 : MvpolyPolyCoeffStruct14)
    (h_step_hyp_9322 : PolyIdealHasSumStruct2) (h_lt_hyp_898 : PolyIdealHasSumStruct) (h_le_hyp_5894 : MvpolyPolyIdealStruct30)
    [FiniteDimensional F L] [IsGalois F L] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v)
    (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0) (core_arithmetic_eq_lem_15176 : 0 < -valPrimeSpectrumDef_6 v (jInv W) ∧ -valPrimeSpectrumDef_6 v (jInv W) < p) :
    ∃ a b : Fin 2 → ZMod p, a ≠ 0 ∧ b ≠ 0 ∧
      (p : ℤ) * valPrimeSpectrumDef_6 w (zmodDef_116 P.e 0 a - zmodDef_116 P.e 0 b) =
        (p - 1) * valPrimeSpectrumDef_6 w (algebraMap F L (jInv W)) := by
  have hpp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hpp.one_lt⟩
  have hN : 0 < primeSpectrumIdealPrimeSpectrumDef (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have h1 : IsInertiaAt w (1 : L ≃ₐ[F] L) := fun x _ => by
    simp only [AlgEquiv.one_apply, sub_self, map_zero]
    exact zero_lt_one
  obtain ⟨Ω, _, _, _, ν, -, hν, -⟩ := PrimeSpectrumStruct34 h1
  set ν' : AddValuation L (WithTop ℝ) := ν.comap (algebraMap L Ω) with hν'
  have h_step_hyp_38388 : ∀ y, ν' y = ν (algebraMap L Ω y) := fun y => rfl
  have h_le_hyp_9434 : valPrimeSpectrumDef_6 w (6 * p : L) = 0 := by
    have h := abelian_heights_eq_of_prime_spectrum_lem_44 hwv (6 * p : F)
    rw [map_mul, map_ofNat, map_natCast, h_le_hyp_9886, mul_zero] at h
    exact h
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have h_step_hyp_16442 : ν' (6 * p : L) = 0 := by
    rw [h_step_hyp_38388, hν _ (mul_ne_zero (by norm_num) hpL), h_le_hyp_9434]
    simp
  have h2 : ν' (2 : L) = 0 := by
    refine combinatorics_graph_eq_zero_of_has_deriv_lem ν' (by exact_mod_cast abelian_heights_le_lem_16 ν' 2)
      (by exact_mod_cast abelian_heights_le_lem_16 ν' (3 * p)) ?_
    rw [← h_step_hyp_16442]
    congr 1
    push_cast
    ring
  have h_step_hyp_45388 : ν' (p : L) = 0 := by
    refine combinatorics_graph_eq_zero_of_has_deriv_lem ν' (abelian_heights_le_lem_16 ν' p) (by exact_mod_cast abelian_heights_le_lem_16 ν' 6) ?_
    rw [← h_step_hyp_16442]
    congr 1
    ring
  have h_step_hyp_7202 : ν' (12 * p : L) = 0 := by
    rw [show (12 * p : L) = 2 * (6 * p) by ring, ν'.map_mul, h2, h_step_hyp_16442, zero_add]
  obtain ⟨κ, hκ, hκν⟩ := abelian_heights_le_of_prime_lem_8 (ι := ι) hζ ν'
  set h_step_hyp_43366 : ℂ := ZMod.stdAddChar (1 : ZMod p) with h_step_hyp_47580
  have h_mem_hyp_290 : h_step_hyp_43366 ∈ matrixZmodPrimeDef p := Subring.subset_closure (Set.mem_singleton _)
  set z₁ : matrixZmodPrimeDef p := ⟨h_step_hyp_43366, h_mem_hyp_290⟩ with hz₁
  set η : L := κ z₁ with hη
  have h_step_hyp_60606 : ι η = h_step_hyp_43366 := hκ z₁
  have h_step_hyp_12940 : h_step_hyp_43366 ^ p = 1 := by
    rw [h_step_hyp_47580, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have h_ne_hyp_44 : h_step_hyp_43366 ≠ 1 := by
    rw [h_step_hyp_47580, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))]
    exact fun h => one_ne_zero (ZMod.injective_stdAddChar h)
  have h_step_hyp_50880 : η ^ p = 1 := ι.injective (by rw [map_pow, h_step_hyp_60606, h_step_hyp_12940, map_one])
  have h_le_hyp_6070 : 1 - η ≠ 0 := fun h => h_ne_hyp_44 (by rw [← h_step_hyp_60606, ← sub_eq_zero.1 h, map_one])
  have hsum : ∑ k ∈ Finset.range p, η ^ k = 0 := by
    have h := mul_neg_geom_sum η p
    rw [h_step_hyp_50880, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left h_le_hyp_6070
  have h_sum_mem_hyp_118 : (1 - η) * ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range k, η ^ j = p := by
    rw [Finset.mul_sum]
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have h_le_hyp_1130 : 0 ≤ ν' η := hκν z₁
  have h_step_hyp_5714 : ν' (1 - η) = 0 := by
    refine combinatorics_graph_eq_zero_of_has_deriv_lem ν' (le_trans (le_min (by simp) h_le_hyp_1130) (ν'.map_sub _ _))
      ?_ (by rw [h_sum_mem_hyp_118, h_step_hyp_45388])
    refine ν'.map_le_sum fun k _ => ν'.map_le_sum fun j _ => ?_
    rw [ν'.map_pow]
    exact nsmul_nonneg h_le_hyp_1130 j
  obtain ⟨c, hc0, hcd, hL⟩ := h_step_hyp_34676 p (by omega)
  have h_step_hyp_54538 : ν' (c : L) = 0 := by
    obtain ⟨d₀, hd₀⟩ := hcd
    refine combinatorics_graph_eq_zero_of_has_deriv_lem ν' (abelian_heights_le_lem_176 ν' c) (abelian_heights_le_lem_176 ν' d₀) ?_
    rw [← Int.cast_mul, ← hd₀]
    push_cast
    exact h_step_hyp_7202
  set t : ℝ := (primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * ((-valPrimeSpectrumDef_6 v (jInv W) : ℤ) : ℝ) / p with ht
  have h_lt_hyp_462 : 0 < t := div_pos (mul_pos (by exact_mod_cast hN) (Int.cast_pos.2 core_arithmetic_eq_lem_15176.1))
    (by exact_mod_cast hpp.pos)
  obtain ⟨-, x, g, -, -, h_le_hyp_538, hM⟩ := abelian_heights_prop_of_prime_lem_2 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168
    h_subset_hyp_124 h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894 hΔ hp hζ P hwv h_le_hyp_9886 core_arithmetic_eq_lem_15176 ν hν κ hκ (t + 1)
  have mvpoly_poly_coeff_eq_lem_106 : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      M.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix M := fun M => rfl
  have h_le_hyp_8646 : (g.1.map ((↑) : ℤ → ZMod p)) * ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)) = 1 := by
    rw [mvpoly_poly_coeff_eq_lem_106, mvpoly_poly_coeff_eq_lem_106, ← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, map_one]
  have h_step_hyp_16948 : ∀ a₀ : Fin 2 → ZMod p, (g.1.map ((↑) : ℤ → ZMod p)).mulVec
      (((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a₀) = a₀ := fun a₀ => by
    rw [Matrix.mulVec_mulVec, h_le_hyp_8646, Matrix.one_mulVec]
  have coeff_ne_zero_of_val_lem : ∀ s : ZMod p, (((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![s, -1]) ≠ 0 := by
    intro s h
    have h' := h_step_hyp_16948 ![s, -1]
    rw [h, Matrix.mulVec_zero] at h'
    exact (neg_ne_zero.2 (one_ne_zero : (1 : ZMod p) ≠ 0)) (by simpa using (congrFun h' 1).symm)
  have hne' : ∀ s : ZMod p, (![s, -1] : Fin 2 → ZMod p) ≠ 0 := fun s h => by
    simpa using congrFun h 1
  set a := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![0, -1] with ha
  set b := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![1, -1] with hb
  obtain ⟨β, hβ, h_step_hyp_9710⟩ := h_le_hyp_7008 0 p ![0, -1] (hne' 0)
  obtain ⟨β', hβ', h_step_hyp_38622⟩ := h_le_hyp_7008 0 p ![1, -1] (hne' 1)
  obtain ⟨h_le_hyp_4022, val_fld_5668⟩ := hL 0 1 β β' h_step_hyp_9710 h_step_hyp_38622
  set B : ℕ → matrixZmodPrimeDef p := fun i => ⟨β i, hβ i⟩ with hB
  set B' : ℕ → matrixZmodPrimeDef p := fun i => ⟨β' i, hβ' i⟩ with hB'
  obtain ⟨D₁, h_le_hyp_11480⟩ := hM 0 a B (coeff_ne_zero_of_val_lem 0) (by rw [h_step_hyp_16948]; exact h_step_hyp_9710)
  obtain ⟨D₂, h_le_hyp_440⟩ := hM 0 b B' (coeff_ne_zero_of_val_lem 1) (by rw [h_step_hyp_16948]; exact h_step_hyp_38622)
  set m := max D₁ D₂ with hm
  have h_step_hyp_23638 := h_le_hyp_11480 (m + 1) (by omega)
  have h_step_hyp_29610 := h_le_hyp_440 (m + 1) (by omega)
  have hB0 : B 0 - B' 0 = 0 := by
    rw [sub_eq_zero]
    exact Subtype.ext h_le_hyp_4022
  have hB1 : B 1 - B' 1 = (c : matrixZmodPrimeDef p) * (1 - z₁) := by
    apply Subtype.ext
    simp only [B, B', z₁, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, OneMemClass.coe_one,
      SubringClass.coe_intCast]
    rw [val_fld_5668, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one]
    rfl
  set f : ℕ → Ω := fun i => algebraMap L Ω (κ (B i - B' i)) * x ^ i with hf
  set u : Ω := algebraMap L Ω (κ (B 1 - B' 1)) with hu
  set R : Ω := ∑ i ∈ Finset.range m, f (i + 1 + 1) with hR
  have hsplit : ∑ i ∈ Finset.range (m + 1 + 1), f i = u * x + R := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [f, hB0, map_zero, zero_mul, add_zero, zero_add, pow_one]
    ring
  set d : L := zmodDef_116 P.e 0 a - zmodDef_116 P.e 0 b with hd
  have h_lt_hyp_1256 : (abelianHeightsDef_274 0 p : L) = 12 * p := by simp [abelianHeightsDef_274]
  have coreArithmeticDef_2274 : algebraMap L Ω ((abelianHeightsDef_274 0 p : L) * d) * x ^ p =
      u * x + ((algebraMap L Ω ((abelianHeightsDef_274 0 p : L) * zmodDef_116 P.e 0 a) * x ^ p -
        ∑ i ∈ Finset.range (m + 1 + 1), algebraMap L Ω (κ (B i)) * x ^ i) -
        (algebraMap L Ω ((abelianHeightsDef_274 0 p : L) * zmodDef_116 P.e 0 b) * x ^ p -
        ∑ i ∈ Finset.range (m + 1 + 1), algebraMap L Ω (κ (B' i)) * x ^ i) + R) := by
    rw [← add_assoc, add_comm (u * x), add_assoc, ← hsplit]
    simp only [f, map_sub, sub_mul, Finset.sum_sub_distrib, hd, mul_sub]
    ring
  have h_le_hyp_668 : ((2 * t : ℝ) : WithTop ℝ) ≤ ν R := by
    refine ν.map_le_sum fun i _ => ?_
    simp only [f]
    rw [ν.map_mul, ν.map_pow, h_le_hyp_538, ← WithTop.coe_nsmul, nsmul_eq_mul]
    calc ((2 * t : ℝ) : WithTop ℝ) ≤ (((i + 1 + 1 : ℕ) : ℝ) * t : ℝ) := by
          refine WithTop.coe_le_coe.2 ?_
          push_cast
          nlinarith
      _ ≤ _ := le_add_of_nonneg_left (hκν _)
  have h_eq_hyp_6270 := ν.map_le_sub h_step_hyp_23638 h_step_hyp_29610
  have h_step_hyp_28876 : ν u = 0 := by
    rw [hu, ← h_step_hyp_38388, hB1, map_mul, map_intCast, map_sub, map_one, ν'.map_mul, h_step_hyp_54538, zero_add]
    exact h_step_hyp_5714
  have zmodDef_48 := abelian_heights_eq_lem_1108 ν h_lt_hyp_462 h_le_hyp_538 h_step_hyp_28876 h_le_hyp_668 h_eq_hyp_6270 (by linarith : t < t + 1)
  rw [← coreArithmeticDef_2274, ν.map_mul, ν.map_pow, h_le_hyp_538, ← h_step_hyp_38388, ν'.map_mul, h_lt_hyp_1256, h_step_hyp_7202, zero_add] at zmodDef_48
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by
    rintro h0
    rw [h0, ν'.map_zero, WithTop.top_add] at zmodDef_48
    exact WithTop.top_ne_coe zmodDef_48
  rw [h_step_hyp_38388, hν d core_arithmetic_exists_lem_828, ← WithTop.coe_nsmul, ← WithTop.coe_add] at zmodDef_48
  have h_eq_hyp_6764 : (valPrimeSpectrumDef_6 w d : ℝ) + p * t = t := by
    have := WithTop.coe_inj.1 zmodDef_48
    rwa [nsmul_eq_mul] at this
  refine ⟨a, b, coeff_ne_zero_of_val_lem 0, coeff_ne_zero_of_val_lem 1, ?_⟩
  rw [abelian_heights_eq_of_prime_spectrum_lem_44 hwv]
  have h_eq_hyp_7056 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have h3 : t * p = (primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * ((-valPrimeSpectrumDef_6 v (jInv W) : ℤ) : ℝ) := by
    rw [ht]
    field_simp
  have key : (p : ℝ) * (valPrimeSpectrumDef_6 w d : ℝ) =
      ((p : ℝ) - 1) * ((primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * (valPrimeSpectrumDef_6 v (jInv W) : ℝ)) := by
    push_cast at h3
    linear_combination (p : ℝ) * h_eq_hyp_6764 - ((p : ℝ) - 1) * h3
  exact_mod_cast key

end Corollaries
