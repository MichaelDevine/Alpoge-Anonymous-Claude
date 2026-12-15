module
public import Proofs.AbelianHeights.CorollariesTorsionPrimeSpectrumAbs
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.ArtinGalois.CorollariesAbelianHeightsEq
public import Proofs.AbelianHeights.CorollariesHelpersZmod226Part3
public import Proofs.AbelianHeights.CorollariesAbelianHeights812
public import Proofs.CombinatoricsGraph.CorollariesMatrixLinearEq

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical WithZero

section h_step_hyp_43856

private lemma abelian_heights_eq_lem_132 {a b : ℤᵐ⁰} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 := by
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  exact (mul_lt_one_of_lt_of_le hlt hb).ne h

variable {K : Type*} [Field K] (V : Valuation K ℤᵐ⁰)

private lemma abelian_heights_le_lem_902 {c₄ c₆ Δ X : K} (hΔ : Δ ≠ 0) (h1728 : V 1728 = 1)
    (hrel : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2) (h₁ : V (c₄ ^ 2 * X ^ 2 / Δ) ≤ 1)
    (h₂ : V (c₆ * X ^ 3 / Δ) ≤ 1) : V (X ^ 12 / Δ ^ 2) ≤ 1 := by
  have hd : V Δ ≠ 0 := (Valuation.ne_zero_iff V).2 hΔ
  have key : ∀ y : K, V (y / Δ) ≤ 1 → V y ≤ V Δ := fun y hy =>
    calc V y = V (y / Δ) * V Δ := by rw [← map_mul, div_mul_cancel₀ _ hΔ]
      _ ≤ 1 * V Δ := mul_le_mul_left hy _
      _ = V Δ := one_mul _
  have k₁ := key _ h₁
  have k₂ := key _ h₂
  simp only [map_mul, map_pow] at k₁ k₂
  have hmax : V Δ ≤ max (V c₄ ^ 3) (V c₆ ^ 2) := by
    have h := V.map_sub (c₄ ^ 3) (c₆ ^ 2)
    rwa [← hrel, map_mul, h1728, one_mul, map_pow, map_pow] at h
  set d := V Δ with h_abs_hyp_130
  set x := V X with h_step_hyp_23350
  have has_deriv_eq_lem_62 : d ^ 2 ≠ 0 := pow_ne_zero _ hd
  have core_arithmetic_eq_lem_23628 : x ^ 6 ≤ d := by
    suffices hs : d ^ 2 * x ^ 6 ≤ d ^ 2 * d by
      calc x ^ 6 = (d ^ 2)⁻¹ * (d ^ 2 * x ^ 6) := by rw [inv_mul_cancel_left₀ has_deriv_eq_lem_62]
        _ ≤ (d ^ 2)⁻¹ * (d ^ 2 * d) := mul_le_mul_right hs _
        _ = d := by rw [inv_mul_cancel_left₀ has_deriv_eq_lem_62]
    rcases le_max_iff.1 hmax with h | h
    · calc d ^ 2 * x ^ 6 ≤ (V c₄ ^ 3) ^ 2 * x ^ 6 :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le h 2) _
        _ = (V c₄ ^ 2 * x ^ 2) ^ 3 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        _ ≤ d ^ 3 := pow_le_pow_left₀ zero_le k₁ 3
        _ = d ^ 2 * d := pow_succ _ _
    · calc d ^ 2 * x ^ 6 = d * (d * x ^ 6) := by rw [pow_two, mul_assoc]
        _ ≤ d * (V c₆ ^ 2 * x ^ 6) := mul_le_mul_right (mul_le_mul_left h _) _
        _ = d * (V c₆ * x ^ 3) ^ 2 := by rw [mul_pow, ← pow_mul]
        _ ≤ d * d ^ 2 := mul_le_mul_right (pow_le_pow_left₀ zero_le k₂ 2) _
        _ = d ^ 2 * d := mul_comm _ _
  rw [map_div₀, map_pow, map_pow, div_eq_mul_inv, ← h_step_hyp_23350, ← h_abs_hyp_130]
  calc x ^ 12 * (d ^ 2)⁻¹ = (x ^ 6) ^ 2 * (d ^ 2)⁻¹ := by rw [← pow_mul]
    _ ≤ d ^ 2 * (d ^ 2)⁻¹ := mul_le_mul_left (pow_le_pow_left₀ zero_le core_arithmetic_eq_lem_23628 2) _
    _ = 1 := mul_inv_cancel₀ has_deriv_eq_lem_62

private lemma abelian_heights_le_lem_168 {A B D : K} (hA : V (A ^ 12 / D ^ 2) ≤ 1)
    (hB : V (B ^ 12 / D ^ 2) ≤ 1) : V ((A - B) ^ 12 / D ^ 2) ≤ 1 := by
  simp only [map_div₀, map_pow] at hA hB ⊢
  simp only [div_eq_mul_inv] at hA hB ⊢
  rcases le_max_iff.1 (V.map_sub A B) with h | h
  · exact (mul_le_mul_left (pow_le_pow_left₀ zero_le h 12) _).trans hA
  · exact (mul_le_mul_left (pow_le_pow_left₀ zero_le h 12) _).trans hB

end h_step_hyp_43856

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma val_eq_lem_284 {p : ℕ} [Fact p.Prime] {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0) :
    w.valuation L (p : L) = 1 ∧ w.valuation L (1728 : L) = 1 := by
  have hp0 : (6 * p : F) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have h := abelian_heights_eq_of_prime_spectrum_lem_44 hwv (6 * p : F)
  rw [h_le_hyp_9886, mul_zero] at h
  have coeff_ne_zero_of_val_lem : w.valuation L (algebraMap F L (6 * p : F)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hp0)
  have diff_on_diff_exists_lem_8 : WithZero.log (w.valuation L (algebraMap F L (6 * p : F))) = 0 := by
    unfold valPrimeSpectrumDef_6 at h
    omega
  have h1 : w.valuation L (algebraMap F L (6 * p : F)) = 1 := by
    rw [← WithZero.exp_log coeff_ne_zero_of_val_lem, diff_on_diff_exists_lem_8]
    rfl
  rw [map_mul, map_ofNat, map_natCast, map_mul] at h1
  have hn : ∀ n : ℕ, w.valuation L (n : L) ≤ 1 := fun n => by
    simpa using w.valuation_le_one (n : 𝓞 L)
  have h_val_le_hyp_14 : w.valuation L (6 : L) ≤ 1 := by exact_mod_cast hn 6
  have core_arithmetic_eq_lem_23628 : w.valuation L (6 : L) = 1 := abelian_heights_eq_lem_132 h_val_le_hyp_14 (hn p) h1
  have hp : w.valuation L (p : L) = 1 :=
    abelian_heights_eq_lem_132 (hn p) h_val_le_hyp_14 (by rw [mul_comm]; exact h1)
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, core_arithmetic_eq_lem_23628]
  have h2 : w.valuation L (2 : L) = 1 :=
    abelian_heights_eq_lem_132 (by exact_mod_cast hn 2) (by exact_mod_cast hn 3) h23
  refine ⟨hp, ?_⟩
  rw [show (1728 : L) = 6 ^ 3 * 2 ^ 3 by norm_num, map_mul, map_pow, map_pow, core_arithmetic_eq_lem_23628, h2, one_pow,
    one_mul]

private lemma abelian_heights_iff_lem_24 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private lemma abelian_heights_iff_lem_66 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (z : ℂ) :
    z ∈ (abelianHeightsDef_192 τ).lattice ↔ Λ.ω₂ * z ∈ Λ.lattice := by
  have hc := abelian_heights_iff_lem_24 Λ
  simp only [PeriodPair.mem_lattice, abelianHeightsDef_192, hτ]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, h⟩
    refine ⟨n, m, mul_left_cancel₀ hc ?_⟩
    rw [← h]
    field_simp
    ring

private lemma abelian_heights_eq_of_prime_zmod_lem_18 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    ι (((P.e a).xRep 0 - (P.e b).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2) =
      zmodDef_236 p a b P.τ := by
  obtain ⟨Λ, ⟨hg₂, hg₃⟩, hτ, hx⟩ := P.lattice
  have hc := abelian_heights_iff_lem_24 Λ
  obtain ⟨nat_deg_eq_of_mvpoly_poly_lem_12, hG₂, h_le_hyp_9182⟩ :=
    abelian_heights_eq_lem_2524 Λ (abelianHeightsDef_192 P.τ) Λ.ω₂ hc (abelian_heights_iff_lem_66 hτ)
  rw [WeierstrassCurve.map_c₄, RingHom.comp_apply] at hg₂
  rw [WeierstrassCurve.map_c₆, RingHom.comp_apply] at hg₃
  have hrel := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  have hD : ι (algebraMap F L W.Δ) ≠ 0 := (map_ne_zero ι).2 ((map_ne_zero _).2 hΔ)
  have h_step_hyp_55418 : abelianHeightsDef_74 P.τ = Λ.ω₂ ^ 12 * ι (algebraMap F L W.Δ) := by
    rw [abelianHeightsDef_74, abelianHeightsDef_246, abelianHeightsDef_328, hG₂, h_le_hyp_9182, hg₂, hg₃]
    linear_combination (-Λ.ω₂ ^ 12 / 1728) * hrel
  have hX : ∀ c : Fin 2 → ZMod p, c ≠ 0 →
      zmodZmodDef_50 p c P.τ = Λ.ω₂ ^ 2 * (ι ((P.e c).xRep 0) + ι (algebraMap F L W.b₂) / 12) := by
    intro c hc0
    rw [zmodZmodDef_50, nat_deg_eq_of_mvpoly_poly_lem_12, hx c hc0, polynomialRingsDef_88]
    congr 2
    rw [sub_add_cancel]
    congr 1
    rw [hτ]
    field_simp
  rw [zmodDef_236, hX a ha, hX b hb, h_step_hyp_55418, map_div₀, map_pow, map_pow, map_sub]
  field_simp
  ring

private lemma val_le_of_prime_spectrum_prime_lem_2 {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (w : HeightOneSpectrum (𝓞 L)) {y : ℂ} (hy : y ∈ matrixZmodPrimeDef p) :
    ∃ y' : L, ι y' = y ∧ w.valuation L y' ≤ 1 := by
  have hle : matrixZmodPrimeDef p ≤ (w.valuation L).integer.map ι := by
    unfold matrixZmodPrimeDef
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have hι := hζ.map_of_injective ι.injective
    have deriv_coeff_nat_deg_le_lem_6 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one deriv_coeff_nat_deg_le_lem_6
    refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
    change w.valuation L (ζ ^ i) ≤ 1
    rw [map_pow]
    refine pow_le_one' (not_lt.1 fun h => ?_) _
    have h1 := one_lt_pow' h (Fact.out : p.Prime).ne_zero
    rw [← map_pow, hζ.pow_eq_one, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨y', hy', rfl⟩ := Subring.mem_map.1 (hle hy)
  exact ⟨y', rfl, hy'⟩

variable [FiniteDimensional F L] [IsGalois F L]

theorem abelian_heights_prop_of_prime_spectrum_prime_lem
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (val_fld_4384 : IsPrimeZmodEqPred12) (h_step_hyp_20798 : IsPrimeZmodExistsPred22)
    (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0)
    (hj : 0 ≤ valPrimeSpectrumDef_6 v (jInv W)) (a : Fin 2 → ZMod p) (ha : a ≠ 0) :
    w.valuation L (((P.e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 12 / algebraMap F L W.Δ ^ 2) ≤ 1 := by
  have h₁ : w.valuation L (algebraMap F L W.c₄ ^ 2 * ((P.e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 2 /
      algebraMap F L W.Δ) ≤ 1 :=
    abelian_heights_prop_of_prime_spectrum_prime_lem_6 h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 matrix_eq_zero_lem_168 hΔ hp hζ P hwv h_le_hyp_9886 hj 1 ha
  have h₂ : w.valuation L (algebraMap F L W.c₆ * ((P.e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 3 /
      algebraMap F L W.Δ) ≤ 1 :=
    abelian_heights_prop_of_prime_spectrum_prime_lem_6 h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 matrix_eq_zero_lem_168 hΔ hp hζ P hwv h_le_hyp_9886 hj 2 ha
  have hrel : (1728 : L) * algebraMap F L W.Δ = algebraMap F L W.c₄ ^ 3 - algebraMap F L W.c₆ ^ 2 := by
    have h := congrArg (algebraMap F L) W.c_relation
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using h
  exact abelian_heights_le_lem_902 _ ((map_ne_zero _).2 hΔ)
    (val_eq_lem_284 hwv h_le_hyp_9886).2 hrel h₁ h₂

theorem abelian_heights_prop_of_prime_spectrum_prime_lem_2
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (val_fld_4384 : IsPrimeZmodEqPred12) (h_step_hyp_20798 : IsPrimeZmodExistsPred22)
    (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0)
    (hj : 0 ≤ valPrimeSpectrumDef_6 v (jInv W)) (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hab' : a ≠ -b) :
    w.valuation L (((P.e a).xRep 0 - (P.e b).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2) = 1 := by
  have h_step_hyp_45388 := (val_eq_lem_284 hwv h_le_hyp_9886).1
  let U : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → L := fun x =>
    ((P.e x.1).xRep 0 - (P.e x.2).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w.valuation L (U x) ≤ 1 := by
    intro x h₁ h₂
    have hsub : (P.e x.1).xRep 0 - (P.e x.2).xRep 0 =
        ((P.e x.1).xRep 0 + algebraMap F L W.b₂ / 12) -
          ((P.e x.2).xRep 0 + algebraMap F L W.b₂ / 12) := by ring
    simp only [U]
    rw [hsub]
    exact abelian_heights_le_lem_168 _
      (abelian_heights_prop_of_prime_spectrum_prime_lem h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 matrix_eq_zero_lem_168 hΔ hp hζ P hwv h_le_hyp_9886 hj _ h₁)
      (abelian_heights_prop_of_prime_spectrum_prime_lem h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 matrix_eq_zero_lem_168 hΔ hp hζ P hwv h_le_hyp_9886 hj _ h₂)
  obtain ⟨s, k, m, c, y, convex_measure_prop_lem_1812, hk, hs, -, hy, h_mem_hyp_4048, mvpoly_poly_tot_deg_le_lem_206⟩ :=
    prod_zmod_exists_of_prime_lem_2 h_step_hyp_22306 h_mem_hyp_3164 p a b ha hb hab hab'
  obtain ⟨y', h_step_hyp_26730, h_step_hyp_41982⟩ := val_le_of_prime_spectrum_prime_lem_2 hζ w hy
  set u : L := (∏ x ∈ s, (p : L) ^ 24 * U x) ^ k with hu
  have h_step_hyp_24304 : ι u = c := by
    rw [← mvpoly_poly_tot_deg_le_lem_206 P.τ, hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (abelian_heights_eq_of_prime_zmod_lem_18 hΔ P (hs x hx).1 (hs x hx).2.1)
  have huy : u * y' = (p : L) ^ m :=
    ι.injective (by rw [map_mul, h_step_hyp_24304, h_step_hyp_26730, h_mem_hyp_4048, map_pow, map_natCast])
  have IsSumExistsPred28 : 1 ≤ w.valuation L u := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w.valuation L) huy
    rw [map_mul, map_pow (w.valuation L) (p : L) m, h_step_hyp_45388, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt h_step_hyp_41982).ne h
  have hvu : w.valuation L u = (∏ x ∈ s, w.valuation L (U x)) ^ k := by
    rw [hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, h_step_hyp_45388, one_pow, one_mul]
  show w.valuation L (U (a, b)) = 1
  refine le_antisymm (hint (a, b) ha hb) (not_lt.1 fun hlt => ?_)
  have hlt' : ∏ x ∈ s, w.valuation L (U x) < 1 := by
    rw [← Finset.mul_prod_erase s _ convex_measure_prop_lem_1812]
    refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
    have hxs := hs x (Finset.mem_of_mem_erase hx)
    exact hint x hxs.1 hxs.2.1
  have h := pow_lt_one₀ zero_le hlt' hk.ne'
  rw [← hvu] at h
  exact absurd IsSumExistsPred28 (not_le.2 h)

end Corollaries
