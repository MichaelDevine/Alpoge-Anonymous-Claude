module
public import Proofs.AbelianHeights.ArtinGaloisNs258Eq216

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs258
open NumberField IsDedekindDomain
open scoped WithZero nonZeroDivisors

theorem schemes_curves_mem_lem_314 (hT : PrimeSpectrumIdealPrimeStruct4) (hG : ArtinGaloisStruct582) (hD : MvpolyPolyStruct24) : ArtinGaloisNs258 := by
  intro hU L K _ _ _ _ g l E w R u D ev hl h_log_height_eq_hyp_10 hu h_eq_hyp_7502 hfin hR matrix_linear_eq_of_mvpoly_poly_lem_12 h_step_hyp_36800 hstab
  obtain ⟨τ, h_step_hyp_34098, h_step_hyp_13324, h_step_hyp_3828⟩ := hT L K g l E w R u D ev hl h_log_height_eq_hyp_10 hR matrix_linear_eq_of_mvpoly_poly_lem_12 h_step_hyp_36800 hstab
  have hR' : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ R := fun c hc => (hR c hc).1
  have hlv : w.valuation L (l : L) < 1 := by
    simpa using (w.valuation_lt_one_iff_mem (l : 𝓞 L)).2 h_log_height_eq_hyp_10
  have h_ne_zero_hyp_608 : (l : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have h_step_hyp_4140 : (l : L) ^ (E + 2) ≠ 0 := pow_ne_zero _ h_ne_zero_hyp_608
  let e : Fin g → (w.valuation L).integer := fun i => ⟨ev (u i), matrix_linear_eq_of_mvpoly_poly_lem_12 _⟩
  let U : Fin g → R := fun i => u i - polynomialRingsDef_1218 R _ hR' (e i)
  let T : Fin g → K := fun i => ((u i : K) - algebraMap L K (ev (u i))) / (l : K) ^ (E + 2)
  have h_eq_hyp_1922 : (l : K) ^ (E + 2) = algebraMap L K ((l : L) ^ (E + 2)) := by simp
  have h_step_hyp_61742 : T = fun i => ((u i : K) - algebraMap L K (ev (u i))) / algebraMap L K ((l : L) ^ (E + 2)) := by
    funext i
    exact congrArg (fun d => ((u i : K) - algebraMap L K (ev (u i))) / d) h_eq_hyp_1922
  have hUK : ∀ i, (U i : K) = algebraMap L K ((l : L) ^ (E + 2)) * T i := by
    intro i
    have : algebraMap L K ((l : L) ^ (E + 2)) ≠ 0 := (map_ne_zero _).2 h_step_hyp_4140
    simp only [U, T, h_eq_hyp_1922]
    field_simp
    rfl
  have h_step_hyp_39528 : ∀ i, τ (U i) = MvPowerSeries.C ((l : L) ^ (E + 2)) * MvPowerSeries.X i := by
    intro i
    have : polynomialRingsDef_1218 R _ hR' (e i) = ⟨algebraMap L K (ev (u i)), hR' _ (matrix_linear_eq_of_mvpoly_poly_lem_12 _)⟩ := rfl
    simp only [U, map_sub, h_step_hyp_13324, this, h_step_hyp_34098 _ _ (matrix_linear_eq_of_mvpoly_poly_lem_12 _)]
    ring
  have hε : ∀ Q, τ (MvPolynomial.eval₂Hom (polynomialRingsDef_1218 R _ hR') U Q) =
      (mvpolyPolyDegDef ((l : L) ^ (E + 2)) (Q.map (w.valuation L).integer.subtype) : MvPowerSeries (Fin g) L) :=
    mvpoly_poly_eq_lem_1412 R _ hR' U τ h_step_hyp_34098 _ h_step_hyp_39528
  have h_step_hyp_1248 : ∀ Q, (MvPolynomial.eval₂Hom (polynomialRingsDef_1218 R _ hR') U Q : K) =
      MvPolynomial.aeval T (mvpolyPolyDegDef ((l : L) ^ (E + 2)) (Q.map (w.valuation L).integer.subtype)) :=
    coe_eval₂Hom R _ hR' U _ T hUK
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range fun i => (u i : K))) K :=
    Algebra.IsAlgebraic.of_finite _ _
  have hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0 := fun r hr =>
    artin_galois_ne_zero_of_mvpoly_poly_lem_10 w R hR' hD u e halg τ h_step_hyp_4140 hε hr
  let ν := mvpolyPolyDef_458 τ hlv h_step_hyp_3828 hG
  have hS : nonZeroDivisors R ≤ ν.supp.primeCompl := by
    intro s hs
    show s ∉ ν.supp
    rw [Valuation.mem_supp_iff]
    intro h0
    exact hinj s (nonZeroDivisors.ne_zero hs) ((core_arithmetic_prop_lem_1618 hlv (h_step_hyp_3828 s)).matrix_linear_iff_lem_8.1 h0)
  let h_step_hyp_59808 := ν.extendToLocalization hS K
  have h_step_hyp_47070 : ∀ r : R, h_step_hyp_59808 (r : K) = supp_eq_lem_16 (w.valuation L) (τ r) := fun r =>
    ν.extendToLocalization_apply_map_apply hS K r
  have zmodDef_48 := val_eq_lem_216 w R τ h_step_hyp_59808 h_step_hyp_47070 hR' h_step_hyp_34098
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) =
      algebraMap L K ((l : L) ^ k) * MvPolynomial.aeval T P ∧
        τ z = MvPowerSeries.C ((l : L) ^ k) * (P : MvPowerSeries (Fin g) L) := by
    intro P
    obtain ⟨k₀, hk⟩ := mvpoly_poly_eq_lem_40 (w.valuation L) hlv h_step_hyp_4140 P
    refine ⟨k₀, fun k hk' => ?_⟩
    obtain ⟨Q, hQ⟩ := hk k hk'
    refine ⟨MvPolynomial.eval₂Hom (polynomialRingsDef_1218 R _ hR') U Q, ?_, ?_⟩
    · rw [h_step_hyp_1248, hQ, map_mul, MvPolynomial.aeval_C]
    · rw [hε, hQ, MvPolynomial.coe_mul, MvPolynomial.coe_C]
  have h_step_hyp_43754 := mvpoly_poly_val_prop_lem w R τ h_step_hyp_59808 h_step_hyp_47070 T h_ne_zero_hyp_608 zmodDef_48 nat_deg_eq_of_mvpoly_poly_lem_12
  have hequiv := Valuation.isEquiv_valuation_valuationSubring h_step_hyp_59808
  have h_step_hyp_55566 : AlgebraicIndependent L T := by
    rw [h_step_hyp_61742]
    exact artin_galois_eq_lem_8624 hu _ h_step_hyp_4140
  have hTfin : FiniteDimensional (IntermediateField.adjoin L (Set.range T)) K := by
    rw [h_step_hyp_61742, artin_galois_eq_lem_1560 _ _ h_step_hyp_4140]
    exact hfin
  have h_step_hyp_13586 : IsPrimeSpectrumPropPred20 w T h_step_hyp_59808.valuationSubring := by
    intro P
    rw [Valuation.mem_valuationSubring_iff]
    constructor
    · intro h d
      rw [← MvPolynomial.coeff_coe]
      exact ((h_step_hyp_43754 P).1 d).trans h
    · intro h
      obtain ⟨α, hα⟩ := (h_step_hyp_43754 P).2
      rw [← hα, MvPolynomial.coeff_coe]
      exact h α
  have h_step_hyp_18382 : ∀ x : K, ∃ c : L, h_step_hyp_59808.valuationSubring.valuation x =
      h_step_hyp_59808.valuationSubring.valuation (algebraMap L K c) := by
    intro x
    obtain ⟨c, hc⟩ := abelian_heights_eq_of_val_lem_8 w R τ h_step_hyp_59808 h_step_hyp_47070 hlv h_step_hyp_3828 hinj zmodDef_48 x
    exact ⟨c, hequiv.val_eq.1 hc⟩
  have hres : ∀ x ∈ h_step_hyp_59808.valuationSubring, ∃ q : Polynomial K, (∀ i, q.coeff i ∈ h_step_hyp_59808.valuationSubring ∧
      q.coeff i ∈ IntermediateField.adjoin L (Set.range T)) ∧
      h_step_hyp_59808.valuationSubring.valuation (q.eval x) < 1 ∧
        h_step_hyp_59808.valuationSubring.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    rw [Valuation.mem_valuationSubring_iff] at hx
    obtain ⟨B, A, b, hb, hB, hA, hlt⟩ :=
      abelian_heights_prop_of_mvpoly_poly_lem_34 w R τ h_step_hyp_59808 h_step_hyp_47070 hlv h_step_hyp_3828 hinj zmodDef_48 T h_step_hyp_43754 h_ne_zero_hyp_608 nat_deg_eq_of_mvpoly_poly_lem_12 hx
    have hvb : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
    have h_step_hyp_50392 : algebraMap L K b ≠ 0 := (map_ne_zero _).2 hb
    let β := MvPolynomial.aeval T B / algebraMap L K b
    let α' := MvPolynomial.aeval T A / algebraMap L K b
    have hβ : h_step_hyp_59808 β = 1 := by
      simp only [β, map_div₀, hB, zmodDef_48]
      exact div_self hvb
    have hα' : h_step_hyp_59808 α' ≤ 1 := by
      simp only [α', map_div₀, zmodDef_48]
      exact (div_le_one₀ (zero_lt_iff.2 hvb)).2 hA
    have hmem : ∀ P, MvPolynomial.aeval T P / algebraMap L K b ∈ IntermediateField.adjoin L (Set.range T) :=
      fun P => div_mem (artin_galois_mem_of_mvpoly_poly_lem_28 T P) (IntermediateField.algebraMap_mem _ _)
    refine ⟨Polynomial.C β * Polynomial.X - Polynomial.C α', fun i => ?_, ?_, ?_⟩
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [sub_zero]
        exact ⟨(Valuation.mem_valuationSubring_iff _ _).2 hβ.le, hmem B⟩
      · rw [zero_sub]
        exact ⟨neg_mem ((Valuation.mem_valuationSubring_iff _ _).2 hα'), neg_mem (hmem A)⟩
      · rw [sub_zero]
        exact ⟨zero_mem _, zero_mem _⟩
    · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      apply (Valuation.isEquiv_iff_val_lt_one.1 hequiv).1
      have : β * x - α' = (MvPolynomial.aeval T B * x - MvPolynomial.aeval T A) / algebraMap L K b := by
        simp only [β, α']
        ring
      rw [this, map_div₀, zmodDef_48]
      exact (div_lt_one₀ (zero_lt_iff.2 hvb)).2 hlt
    · simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X, Polynomial.derivative_C, sub_zero,
        Polynomial.eval_C]
      exact (Valuation.isEquiv_iff_val_eq_one.1 hequiv).1 hβ
  obtain ⟨O', -, h_step_hyp_260⟩ := hU L K g w h_step_hyp_59808.valuationSubring T h_step_hyp_55566 hTfin h_step_hyp_13586 h_step_hyp_18382 hres
  exact ⟨O', h_step_hyp_260⟩

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs258
