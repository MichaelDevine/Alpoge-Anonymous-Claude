module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart110
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.PolynomialRingsNs2332IdealNormIdeal
public import Proofs.ArtinGalois.FieldArtinGaloisGalois

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2502

def mvpolyPolyDef_18 (p : CoreArithmeticNs226 L) (τ : L ≃ₐ[ℚ] L) : CoreArithmeticNs226 L :=
  ⟨⟨p.1.P, p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)⟩, p.2⟩

theorem artin_galois_eq_lem_4438 (p : CoreArithmeticNs226 L) (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L) : (mvpolyPolyDef_18 p τ).1.ι a = p.1.ι (τ • a) := rfl

theorem artin_galois_eq_lem_2632 (p : CoreArithmeticNs226 L) (τ : L ≃ₐ[ℚ] L) :
    (mvpolyPolyDef_18 p τ).1.prime_eventually_lem = RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) := rfl

theorem card_eq_lem_24 (p : CoreArithmeticNs226 L) (τ : L ≃ₐ[ℚ] L) :
    Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Nat.card (𝓞 L ⧸ (mvpolyPolyDef_18 p τ).1.prime_eventually_lem) := by
  have hr : (mvpolyPolyDef_18 p τ).1.ι.range = p.1.ι.range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨τ • x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨τ⁻¹ • x, ?_⟩
      rw [artin_galois_eq_lem_4438, smul_inv_smul]
  calc Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Nat.card p.1.ι.range :=
        Nat.card_congr (RingHom.quotientKerEquivRange p.1.ι).toEquiv
    _ = Nat.card (mvpolyPolyDef_18 p τ).1.ι.range := (congrArg (fun S : Subring (PrimeZmodPrimeStruct (mvpolyPolyDef_18 p τ).1.P) => Nat.card S) hr).symm
    _ = Nat.card (𝓞 L ⧸ (mvpolyPolyDef_18 p τ).1.prime_eventually_lem) :=
        (Nat.card_congr (RingHom.quotientKerEquivRange (mvpolyPolyDef_18 p τ).1.ι).toEquiv).symm

theorem artin_galois_ne_lem_134 (σ : L ≃ₐ[ℚ] L) {a : 𝓞 L} (ha : ∀ n : ℤ, a = (n : 𝓞 L) → 0 ≤ n) (n : ℤ)
    (hn : n < 0) : σ • a ≠ (n : 𝓞 L) := by
  intro h
  have h_step_hyp_12912 : σ • ((n : ℤ) : 𝓞 L) = (n : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ _ σ) n
  rw [← h_step_hyp_12912] at h
  have := ha n (MulAction.injective σ h)
  omega

theorem artin_galois_eq_lem_3660 (p : CoreArithmeticNs226 L) {τ τ' : L ≃ₐ[ℚ] L}
    (det_exists_lem_30 : RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')))
    {a b : 𝓞 L} (h : p.1.ι (τ' • a) = p.1.ι (τ' • b)) : p.1.ι (τ • a) = p.1.ι (τ • b) := by
  have h1 : a - b ∈ RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) :=
    (RingHom.sub_mem_ker_iff (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))).2 h
  rw [← det_exists_lem_30] at h1
  exact (RingHom.sub_mem_ker_iff (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ))).1 h1

theorem ideal_norm_ideal_le_lem_6 (E : SchemesCurvesNs564 L) (τ : L ≃ₐ[ℚ] L) :
    (Ideal.absNorm (mvpolyPolyDef_18 E.p τ).1.prime_eventually_lem : ℝ) ≤ E.Z := by
  obtain ⟨hN, -, hfd⟩ := Quantitative.PolynomialRingsNs2332.ideal_norm_ideal_finrank_le_lem_8 (mvpolyPolyDef_18 E.p τ)
  have hd : Module.finrank ℚ L = Fintype.card E.w.D := Module.finrank_eq_card_basis E.w.b
  have hP1 : (1 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.p.1.P.2.one_lt.le
  rw [hN]
  push_cast
  calc ((E.p.1.P : ℕ) : ℝ) ^ idealNormIdealIdealDef L (mvpolyPolyDef_18 E.p τ).1.P (mvpolyPolyDef_18 E.p τ).1.prime_eventually_lem
      ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_right₀ hP1 (hd ▸ hfd)
    _ ≤ E.Z := E.pow_le

theorem finrank_card_le_lem_6 (E : SchemesCurvesNs564 L) : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
  have hd : Module.finrank ℚ L = Fintype.card E.w.D := Module.finrank_eq_card_basis E.w.b
  have hP1 : (1 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.p.1.P.2.one_lt.le
  have h_lt_hyp_842 : 1 ≤ Fintype.card E.w.D := by rw [← hd]; exact Module.finrank_pos
  calc ((E.p.1.P : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_right₀ hP1 h_lt_hyp_842
    _ ≤ E.Z := E.pow_le

theorem artin_galois_le_lem_882 (E : SchemesCurvesNs564 L) {k : ℕ} (hk : k ≤ 10) : E.w.artinGaloisDef_1328 ^ k ≤ E.Z := by
  have hc1 : 1 ≤ E.w.artinGaloisDef_1328 := (CoreArithmeticNs134.artin_galois_prop_of_galois_lem_18 E.w.val_fld_6436 1).one_le
  exact le_trans (pow_le_pow_right₀ hc1 hk) E.artin_galois_le_lem_1856

theorem ideal_norm_ideal_exists_lem_2 (E : SchemesCurvesNs564 L) (hE : E.ConvexMeasureSitesNs2 1) : 1 ≤ E.Z ∧ E.Z ≤ E.sc.T := by
  refine ⟨le_trans (by norm_num) E.prop_fld_1142, ?_⟩
  simpa using hE.2.1

theorem artin_galois_exists_lem_144 {D : Type} [Fintype D] (b : Module.Basis D ℤ (𝓞 L)) {c Z : ℝ} (hb : MatrixLinearBoxNs b c)
    (h_eq_hyp_2230 : c ^ 3 ≤ Z) {𝔞 : Ideal (𝓞 L)} (prop_fld_466 : 𝔞 ≠ ⊥) (hN : (Ideal.absNorm 𝔞 : ℝ) ≤ Z ^ 2) (x : 𝓞 L) :
    ∃ y : 𝓞 L, y - x ∈ 𝔞 ∧ NumberField.house (y : L) ≤ Z ^ 3 := by
  obtain ⟨rep, hrep, h_step_hyp_17786⟩ := hb.core_arithmetic_exists_of_abs_lem prop_fld_466
  have hd : Fintype.card D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card D := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have hc1 : 1 ≤ c := hb.one_le
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm 𝔞 := by
    have : Ideal.absNorm 𝔞 ≠ 0 := (Ideal.absNorm_eq_zero_iff (I := 𝔞)).not.2 prop_fld_466
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ Z ^ 2 := by
    calc (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ (Ideal.absNorm 𝔞 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1
          rw [div_le_one (by linarith)]; exact core_arithmetic_eq_lem_3242
      _ ≤ Z ^ 2 := by rw [Real.rpow_one]; exact hN
  refine ⟨rep (Ideal.Quotient.mk 𝔞 x), Ideal.Quotient.eq.1 (hrep _), ?_⟩
  calc NumberField.house ((rep (Ideal.Quotient.mk 𝔞 x) : 𝓞 L) : L)
      ≤ c ^ 2 * coreArithmeticDef_548 b (rep (Ideal.Quotient.mk 𝔞 x)) := hb.core_arithmetic_le_lem_194 _
    _ ≤ c ^ 2 * (c * Z ^ 2) := by
        gcongr
        exact (h_step_hyp_17786 _).trans (mul_le_mul_of_nonneg_left witt_subspace_prop_of_mvpoly_poly_lem_138 (by linarith))
    _ = c ^ 3 * Z ^ 2 := by ring
    _ ≤ Z * Z ^ 2 := by gcongr
    _ = Z ^ 3 := by ring

end ArtinGaloisNs2502

open ArtinGaloisNs2502

theorem inj_card_exists_lem : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ τ τ' : L ≃ₐ[ℚ] L,
    RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ v₁ : C) (ul : C → 𝓞 L),
      ul c₀ = 0 ∧ ul v₁ = 1 ∧ Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) = Fintype.card C ∧
      (Fintype.card C : ℝ) ≤ E.sc.T ∧ Function.Injective (fun v => E.p.1.ι (τ • ul v)) ∧
      Function.Injective (fun v => E.p.1.ι (τ' • ul v)) ∧
      (∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) ∧ (∀ v (n : ℤ), n < 0 → τ' • ul v ≠ (n : 𝓞 L)) ∧
      ∀ v, NumberField.house (ul v : L) ≤ E.sc.T ^ 62 := by
  classical
  refine ⟨1, fun E hE τ τ' det_exists_lem_30 => ?_⟩
  have hb := CoreArithmeticNs134.artin_galois_prop_of_galois_lem_18 E.w.val_fld_6436 1
  obtain ⟨C, hC, c₀, ul, h0, hinj, hsurj, hcard, -, h_step_hyp_7268, hneg⟩ := Quantitative.PolynomialRingsNs2332.IdealNormIdealInjStruct _ hb (mvpolyPolyDef_18 E.p τ)
  obtain ⟨v₁, hv₁⟩ := hsurj 1
  rw [map_one] at hv₁
  obtain ⟨val_fld_588, hZT⟩ := ideal_norm_ideal_exists_lem_2 E hE
  have val_fld_5822 : 1 ≤ E.sc.T := le_trans val_fld_588 hZT
  let h_step_hyp_1582 : C → 𝓞 L := Function.update ul v₁ 1
  have hι : ∀ v, (mvpolyPolyDef_18 E.p τ).1.ι (h_step_hyp_1582 v) = (mvpolyPolyDef_18 E.p τ).1.ι (ul v) := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v = v₁
    · subst core_arithmetic_eq_lem_15176
      simp only [h_step_hyp_1582, Function.update_self, hv₁, map_one]
    · simp only [h_step_hyp_1582, Function.update_of_ne core_arithmetic_eq_lem_15176]
  have hc₀ : c₀ ≠ v₁ := by
    intro h
    rw [← h, h0, map_zero] at hv₁
    exact zero_ne_one hv₁
  have h_inj_hyp_128 : Function.Injective (fun v => E.p.1.ι (τ • h_step_hyp_1582 v)) := by
    intro v w hvw
    have h' : (mvpolyPolyDef_18 E.p τ).1.ι (h_step_hyp_1582 v) = (mvpolyPolyDef_18 E.p τ).1.ι (h_step_hyp_1582 w) := hvw
    rw [hι, hι] at h'
    exact hinj h'
  have hnn : ∀ v (n : ℤ), h_step_hyp_1582 v = (n : 𝓞 L) → 0 ≤ n := by
    intro v n hn
    by_cases core_arithmetic_eq_lem_15176 : v = v₁
    · subst core_arithmetic_eq_lem_15176
      simp only [h_step_hyp_1582, Function.update_self] at hn
      have : n = 1 := by exact_mod_cast hn.symm
      omega
    · simp only [h_step_hyp_1582, Function.update_of_ne core_arithmetic_eq_lem_15176] at hn
      exact hneg v n hn
  have h_step_hyp_40406 : (Fintype.card C : ℝ) ≤ E.Z := by
    rw [hcard]; exact ideal_norm_ideal_le_lem_6 E τ
  refine ⟨C, hC, inferInstance, c₀, v₁, h_step_hyp_1582, ?_, ?_, ?_, le_trans h_step_hyp_40406 hZT, h_inj_hyp_128, ?_, ?_, ?_, ?_⟩
  · simp only [h_step_hyp_1582, Function.update_of_ne hc₀, h0]
  · simp only [h_step_hyp_1582, Function.update_self]
  · rw [card_eq_lem_24 E.p τ, hcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  · intro v w hvw
    exact h_inj_hyp_128 (artin_galois_eq_lem_3660 E.p det_exists_lem_30 hvw)
  · exact fun v n hn => artin_galois_ne_lem_134 τ (hnn v) n hn
  · exact fun v n hn => artin_galois_ne_lem_134 τ' (hnn v) n hn
  · intro v
    have hZ2 : E.Z ^ 2 ≤ E.sc.T ^ 62 :=
      le_trans (pow_le_pow_left₀ (by linarith) hZT 2) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
    by_cases core_arithmetic_eq_lem_15176 : v = v₁
    · subst core_arithmetic_eq_lem_15176
      simp only [h_step_hyp_1582, Function.update_self]
      have h1 : NumberField.house (((1 : 𝓞 L) : L)) = 1 := by
        simpa using NumberField.house_intCast (K := L) (1 : ℤ)
      rw [h1]
      exact one_le_pow₀ val_fld_5822
    · simp only [h_step_hyp_1582, Function.update_of_ne core_arithmetic_eq_lem_15176]
      calc NumberField.house (ul v : L) ≤ E.w.artinGaloisDef_1328 ^ 5 * ((E.p.1.P : ℕ) : ℝ) := h_step_hyp_7268 v
        _ ≤ E.Z * E.Z := mul_le_mul (artin_galois_le_lem_882 E (by norm_num)) (finrank_card_le_lem_6 E) (by positivity)
            (by linarith)
        _ = E.Z ^ 2 := by ring
        _ ≤ E.sc.T ^ 62 := hZ2

theorem artin_galois_eq_zero_lem_472 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ τ τ' : L ≃ₐ[ℚ] L,
    RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) ≠
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ v : 𝓞 L, E.p.1.ι (τ • v) = 0 ∧ E.p.1.ι (τ' • v) = 1 ∧ NumberField.house (v : L) ≤ E.sc.T ^ 62 := by
  refine ⟨1, fun E hE τ τ' det_exists_lem_30 => ?_⟩
  have hb := CoreArithmeticNs134.artin_galois_prop_of_galois_lem_18 E.w.val_fld_6436 1
  obtain ⟨val_fld_588, hZT⟩ := ideal_norm_ideal_exists_lem_2 E hE
  have val_fld_5822 : 1 ≤ E.sc.T := le_trans val_fld_588 hZT
  have hmax : ∀ σ : L ≃ₐ[ℚ] L, (mvpolyPolyDef_18 E.p σ).1.prime_eventually_lem.IsMaximal := fun σ =>
    (ideal_prop_of_zmod_lem ((mvpolyPolyDef_18 E.p σ).1.P : ℕ) (mvpolyPolyDef_18 E.p σ).1.ι).1
  have hbot : ∀ σ : L ≃ₐ[ℚ] L, (mvpolyPolyDef_18 E.p σ).1.prime_eventually_lem ≠ ⊥ := by
    intro σ h
    have hmem : (((mvpolyPolyDef_18 E.p σ).1.P : ℕ) : 𝓞 L) ∈ (mvpolyPolyDef_18 E.p σ).1.prime_eventually_lem := prime_mem_lem_20 _
    rw [h, Ideal.mem_bot] at hmem
    exact (mvpolyPolyDef_18 E.p σ).1.P.2.ne_zero (by exact_mod_cast hmem)
  have coeff_ne_zero_of_val_lem : (mvpolyPolyDef_18 E.p τ).1.prime_eventually_lem ≠ (mvpolyPolyDef_18 E.p τ').1.prime_eventually_lem := by
    rw [artin_galois_eq_lem_2632, artin_galois_eq_lem_2632]; exact det_exists_lem_30
  have htop := (hmax τ).coprime_of_ne (hmax τ') coeff_ne_zero_of_val_lem
  have h_submodule_mem_hyp_24 : (1 : 𝓞 L) ∈ (mvpolyPolyDef_18 E.p τ).1.prime_eventually_lem ⊔ (mvpolyPolyDef_18 E.p τ').1.prime_eventually_lem := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb', hab⟩ := Submodule.mem_sup.1 h_submodule_mem_hyp_24
  have h_ne_hyp_286 : (mvpolyPolyDef_18 E.p τ).1.prime_eventually_lem * (mvpolyPolyDef_18 E.p τ').1.prime_eventually_lem ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hbot τ, hbot τ'⟩
  have hN : (Ideal.absNorm ((mvpolyPolyDef_18 E.p τ).1.prime_eventually_lem * (mvpolyPolyDef_18 E.p τ').1.prime_eventually_lem) : ℝ) ≤ E.Z ^ 2 := by
    rw [map_mul]; push_cast
    rw [pow_two]
    exact mul_le_mul (ideal_norm_ideal_le_lem_6 E τ) (ideal_norm_ideal_le_lem_6 E τ') (by positivity) (by linarith)
  obtain ⟨y, hya, hy⟩ := artin_galois_exists_lem_144 _ hb (artin_galois_le_lem_882 E (by norm_num)) h_ne_hyp_286 hN a
  have h_val_hyp_138 : (mvpolyPolyDef_18 E.p τ).1.prime_eventually_lem * (mvpolyPolyDef_18 E.p τ').1.prime_eventually_lem ≤ (mvpolyPolyDef_18 E.p τ).1.prime_eventually_lem :=
    Ideal.mul_le_inf.trans inf_le_left
  have h_sum_hyp_116 : (mvpolyPolyDef_18 E.p τ).1.prime_eventually_lem * (mvpolyPolyDef_18 E.p τ').1.prime_eventually_lem ≤ (mvpolyPolyDef_18 E.p τ').1.prime_eventually_lem :=
    Ideal.mul_le_inf.trans inf_le_right
  have hy1 : y - a ∈ (mvpolyPolyDef_18 E.p τ).1.prime_eventually_lem := h_val_hyp_138 hya
  have hy2 : y - a ∈ (mvpolyPolyDef_18 E.p τ').1.prime_eventually_lem := h_sum_hyp_116 hya
  refine ⟨y, ?_, ?_, ?_⟩
  · have polynomial_rings_eq_lem_3176 : y ∈ RingHom.ker (mvpolyPolyDef_18 E.p τ).1.ι := by
      have h := (mvpolyPolyDef_18 E.p τ).1.prime_eventually_lem.add_mem hy1 ha
      rwa [sub_add_cancel] at h
    rw [← artin_galois_eq_lem_4438]
    exact RingHom.mem_ker.1 polynomial_rings_eq_lem_3176
  · have polynomial_rings_eq_lem_496 : (mvpolyPolyDef_18 E.p τ').1.ι b = 0 := RingHom.mem_ker.1 (show b ∈ RingHom.ker (mvpolyPolyDef_18 E.p τ').1.ι from hb')
    have h_step_hyp_16952 : (mvpolyPolyDef_18 E.p τ').1.ι y = (mvpolyPolyDef_18 E.p τ').1.ι a :=
      (RingHom.sub_mem_ker_iff (mvpolyPolyDef_18 E.p τ').1.ι).1 hy2
    have hab' := congrArg (mvpolyPolyDef_18 E.p τ').1.ι hab
    rw [map_add, polynomial_rings_eq_lem_496, add_zero, map_one] at hab'
    exact (artin_galois_eq_lem_4438 E.p τ' y).symm.trans (h_step_hyp_16952.trans hab')
  · calc NumberField.house (y : L) ≤ E.Z ^ 3 := hy
      _ ≤ E.sc.T ^ 3 := pow_le_pow_left₀ (by linarith) hZT 3
      _ ≤ E.sc.T ^ 62 := pow_le_pow_right₀ val_fld_5822 (by norm_num)

end ArtinDedekindLSeries.SchemesCurvesNs564

end
