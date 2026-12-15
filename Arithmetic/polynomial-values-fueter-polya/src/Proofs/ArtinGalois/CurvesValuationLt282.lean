module
public import Proofs.ArtinGalois.CurvesMvpolyPolyCoeff
public import Proofs.SchemesCurves.CurvesValuationSchemesCurvesNe

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial KaehlerDifferential IntermediateField SchemesCurvesValuationNs

section Valuation
variable {E M : Type} [Field E] [CharZero E] [Field M] [CharZero M] [IsAlgClosed M] [Algebra E M]

private theorem val_lt_lem_282 (alg : Arithmetic2.V.CoreArithmeticNs144.ArtinGaloisStruct72) (CombinatoricsGraphNs324 : Derivation ℚ M M)
    {O : ValuationSubring M} (hE : ∀ a : E, algebraMap E M a ∈ O) {τ : M} (hτ : τ ≠ 0)
    (hσ : O.valuation τ⁻¹ < 1) (hD0 : ∀ a : E, CombinatoricsGraphNs324 (algebraMap E M a) = 0) (h_step_hyp_32778 : CombinatoricsGraphNs324 τ = τ) {m : M}
    (hm : m ∈ O) (halg : IsAlgebraic E⟮τ⟯ m) : O.valuation (τ⁻¹ * CombinatoricsGraphNs324 m) < 1 := by
  obtain ⟨h_step_hyp_29174, h_step_hyp_60028, himp⟩ := alg M O (fun q => by rw [← map_ratCast (algebraMap E M)]; exact hE q)
    (E⟮τ⟯.restrictScalars ℚ) m halg
  have diff_on_diff_exists_lem_8 : Arithmetic2.V.CoreArithmeticNs144.IsValLePred10 O False CombinatoricsGraphNs324 m := himp False CombinatoricsGraphNs324 fun z hz =>
    ⟨(O.valuation_le_one_iff _).2
      (matrix_linear_mem_lem_926 hE hσ hτ CombinatoricsGraphNs324 hD0 h_step_hyp_32778 ((mem_restrictScalars ℚ).1 (h_step_hyp_60028 z hz))),
      False.elim⟩
  by_cases hm0 : m = 0
  · simp [hm0]
  have hd : τ⁻¹ * CombinatoricsGraphNs324 m = τ⁻¹ * (CombinatoricsGraphNs324 m / m * m) := by rw [div_mul_cancel₀ _ hm0]
  rw [hd, map_mul, map_mul]
  have h1 := diff_on_diff_exists_lem_8.1
  have h2 := (O.valuation_le_one_iff _).2 hm
  calc _ ≤ O.valuation τ⁻¹ * (1 * 1) := by gcongr
    _ < 1 := by simpa using hσ

end Valuation

section Term
variable {F K : Type} [Field F] [Field K] [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K)
  {E : Type} [Field E] {M : Type} [Field M] [Algebra E M]

private def matrixLinearDef_914 (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) : K →+* M :=
  IsFractionRing.lift (g := (ιM : PowerSeries E →+* M).comp φ) fun _ _ h => hinj (hι h)

private theorem artin_galois_eq_of_inj_lem_50 (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (f : Q) :
    matrixLinearDef_914 ιM hι φ hinj (f : K) = ιM (φ f) :=
  IsFractionRing.lift_algebraMap (g := (ιM : PowerSeries E →+* M).comp φ) _ f

private theorem artin_galois_eq_of_inj_lem_34 [Algebra F E] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM) {Q : ValuationSubring K} (φ : Q →+* PowerSeries E)
    (hinj : Function.Injective φ)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) (c : F) :
    matrixLinearDef_914 ιM hι φ hinj (algebraMap F K c) = algebraMap E M (algebraMap F E c) := by
  have key : ∀ c (h : algebraMap F K c ∈ Q),
      matrixLinearDef_914 ιM hι φ hinj (algebraMap F K c) = algebraMap E M (algebraMap F E c) := fun c h => by
    have := artin_galois_eq_of_inj_lem_50 ιM hι φ hinj ⟨_, h⟩
    rw [hc] at this
    exact this.trans (ιM.commutes _)
  rcases Q.mem_or_inv_mem (algebraMap F K c) with h | h
  · exact key c h
  · rw [← map_inv₀] at h
    have := key _ h
    rw [map_inv₀, map_inv₀, map_inv₀, map_inv₀] at this
    exact inv_injective this

private theorem artin_galois_prop_of_deriv_inj_lem [CharZero E] [CharZero M] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM)
    (CombinatoricsGraphNs324 : Derivation ℚ M M) (h_step_hyp_44440 : ∀ r, CombinatoricsGraphNs324 (ιM r) = ιM (derivDef_36 E r)) {Q : ValuationSubring K}
    (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (h_step_hyp_22374 : 𝓑.t ∈ Q)
    (h_submodule_eq_hyp_14 : ∀ f ∈ Q, 𝓑.D f ∈ Q) (diff_deriv_eq_lem_12 : ∀ f : Q, PowerSeries.derivative (R := E) (φ f) =
      φ ⟨_, h_submodule_eq_hyp_14 f f.2⟩ * PowerSeries.derivative (R := E) (φ ⟨_, h_step_hyp_22374⟩)) (u : K) :
    CombinatoricsGraphNs324 (matrixLinearDef_914 ιM hι φ hinj u) = ιM PowerSeries.X *
      (matrixLinearDef_914 ιM hι φ hinj (𝓑.D u) * ιM (PowerSeries.derivative (R := E) (φ ⟨_, h_step_hyp_22374⟩))) := by
  set Ψ := matrixLinearDef_914 ιM hι φ hinj
  have hQ : ∀ f : Q, CombinatoricsGraphNs324 (Ψ (algebraMap Q K f)) = ιM PowerSeries.X *
      (Ψ (𝓑.D (algebraMap Q K f)) * ιM (PowerSeries.derivative (R := E) (φ ⟨_, h_step_hyp_22374⟩))) :=
      fun f => by
    change CombinatoricsGraphNs324 (Ψ (f : K)) = ιM PowerSeries.X * (Ψ ((⟨_, h_submodule_eq_hyp_14 f f.2⟩ : Q) : K) * _)
    rw [artin_galois_eq_of_inj_lem_50, artin_galois_eq_of_inj_lem_50, h_step_hyp_44440, deriv_exists_lem_10, diff_deriv_eq_lem_12, map_mul, map_mul]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Q) u
  have polynomial_rings_eq_lem_496 : algebraMap Q K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have h_step_hyp_21758 : Ψ (algebraMap Q K b) ≠ 0 := (map_ne_zero Ψ).2 polynomial_rings_eq_lem_496
  rw [map_div₀ Ψ, Derivation.leibniz_div, 𝓑.D.leibniz_div]
  simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀]
  rw [hQ a, hQ b]
  field_simp

private theorem artin_galois_prop_of_poly_inj_lem [Algebra F E] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (h_step_hyp_22374 : 𝓑.t ∈ Q)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c))
    (halg : ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (φ ⟨_, h_step_hyp_22374⟩) = 0)
    (u : K) :
    IsAlgebraic E⟮ιM PowerSeries.X⟯ (matrixLinearDef_914 ιM hι φ hinj u) := by
  set Ψ := matrixLinearDef_914 ιM hι φ hinj
  set τ := ιM PowerSeries.X
  set A : IntermediateField E M := E⟮τ⟯
  have hτ := schemes_curves_prop_of_inj_lem E ιM hι
  have h_le_hyp_8720 : IsAlgebraic A (Ψ 𝓑.t) := by
    obtain ⟨W, h_prod_ne_zero_hyp_6, hW⟩ := halg
    let h_step_hyp_19386 : E[X] →+* A := (aeval (AdjoinSimple.gen E τ)).toRingHom
    have hφA : ∀ p, algebraMap A M (h_step_hyp_19386 p) = aeval τ p := fun p => by
      change algebraMap A M (aeval (AdjoinSimple.gen E τ) p) = _
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    have h_inj_hyp_94 : Function.Injective h_step_hyp_19386 := fun p p' h => by
      apply transcendental_iff_injective.1 hτ
      have := congrArg (algebraMap A M) h
      rwa [hφA, hφA] at this
    have hcomp : (algebraMap A M).comp h_step_hyp_19386 =
        (ιM : PowerSeries E →+* M).comp Polynomial.coeToPowerSeries.ringHom := by
      refine RingHom.ext fun p => ?_
      change algebraMap A M (h_step_hyp_19386 p) = ιM (p : PowerSeries E)
      rw [hφA, schemes_curves_eq_lem_4 E ιM p]
    refine ⟨W.map h_step_hyp_19386, (Polynomial.map_ne_zero_iff h_inj_hyp_94).2 h_prod_ne_zero_hyp_6, ?_⟩
    have h0 := congrArg (ιM : PowerSeries E →+* M) hW
    rw [Polynomial.hom_eval₂, map_zero, ← hcomp, ← eval₂_map] at h0
    rw [show Ψ 𝓑.t = ιM (φ ⟨_, h_step_hyp_22374⟩) from artin_galois_eq_of_inj_lem_50 ιM hι φ hinj ⟨_, h_step_hyp_22374⟩, aeval_def]
    exact h0
  let C : IntermediateField A M := algebraicClosure A M
  have hCE : ∀ e : E, algebraMap E M e ∈ C := fun e => C.algebraMap_mem ⟨_, A.algebraMap_mem e⟩
  have h_le_hyp_604 : Ψ 𝓑.t ∈ C := mem_algebraicClosure_iff.2 h_le_hyp_8720
  have h_mvpoly_poly_ne_zero_hyp_6 : ∀ p : F[X], Ψ (aeval 𝓑.t p) ∈ C := fun p => by
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' => rw [map_add, map_add]; exact C.add_mem hp hp'
    | monomial n a =>
      rw [aeval_monomial, map_mul, map_pow, artin_galois_eq_of_inj_lem_34 ιM hι φ hinj hc]
      exact C.mul_mem (hCE _) (pow_mem h_le_hyp_604 n)
  have hCF : ∀ r : F⟮𝓑.t⟯, Ψ (algebraMap F⟮𝓑.t⟯ K r) ∈ C := fun r => by
    obtain ⟨p, p', hr⟩ := (IntermediateField.mem_adjoin_simple_iff (F := F) _).1 r.2
    change Ψ (r : K) ∈ C
    rw [hr, map_div₀]
    exact C.div_mem (h_mvpoly_poly_ne_zero_hyp_6 p) (h_mvpoly_poly_ne_zero_hyp_6 p')
  have : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  obtain ⟨p, hp0, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F⟮𝓑.t⟯) u
  let h_step_hyp_18318 : F⟮𝓑.t⟯ →+* C := (Ψ.comp (algebraMap F⟮𝓑.t⟯ K)).codRestrict C hCF
  have h_eq_hyp_7768 : IsAlgebraic C (Ψ u) := by
    refine ⟨p.map h_step_hyp_18318, (Polynomial.map_ne_zero_iff h_step_hyp_18318.injective).2 hp0, ?_⟩
    rw [aeval_def, eval₂_map]
    have : (algebraMap C M).comp h_step_hyp_18318 = Ψ.comp (algebraMap F⟮𝓑.t⟯ K) := rfl
    rw [this, ← Polynomial.hom_eval₂, ← aeval_def, hpu, map_zero]
  exact h_eq_hyp_7768.restrictScalars A

private theorem artin_galois_prop_of_inj_val_lem [CharZero E] [CharZero M] [IsAlgClosed M] [Algebra F E]
    (alg : Arithmetic2.V.CoreArithmeticNs144.ArtinGaloisStruct72) (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    (CombinatoricsGraphNs324 : Derivation ℚ M M) (h_step_hyp_44440 : ∀ r, CombinatoricsGraphNs324 (ιM r) = ιM (derivDef_36 E r)) {O : ValuationSubring M}
    (h_step_hyp_38904 : ∀ a : E, algebraMap E M a ∈ O) (hσ : O.valuation (ιM PowerSeries.X)⁻¹ < 1)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (h_step_hyp_22374 : 𝓑.t ∈ Q)
    (h_submodule_eq_hyp_14 : ∀ f ∈ Q, 𝓑.D f ∈ Q)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c))
    (diff_deriv_eq_lem_12 : ∀ f : Q, PowerSeries.derivative (R := E) (φ f) =
      φ ⟨_, h_submodule_eq_hyp_14 f f.2⟩ * PowerSeries.derivative (R := E) (φ ⟨_, h_step_hyp_22374⟩))
    (halg : ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (φ ⟨_, h_step_hyp_22374⟩) = 0)
    {s : K} (h_le_hyp_532 : s ∈ Q) (hreg : LinearRecurrenceNs F 𝓑.t s) :
    O.valuation (ιM (φ ⟨s, h_le_hyp_532⟩ * PowerSeries.derivative (R := E) (φ ⟨_, h_step_hyp_22374⟩))) < 1 := by
  set Ψ := matrixLinearDef_914 ιM hι φ hinj
  set τ := ιM PowerSeries.X
  set w := ιM (PowerSeries.derivative (R := E) (φ ⟨_, h_step_hyp_22374⟩))
  have h_le_hyp_8702 : τ ≠ 0 := fun h => PowerSeries.X_ne_zero (hι (h.trans (map_zero ιM).symm))
  have hD : ∀ r, CombinatoricsGraphNs324 (ιM r) = τ * ιM (PowerSeries.derivative (R := E) r) := fun r => by
    rw [h_step_hyp_44440, deriv_exists_lem_10, map_mul]
  have hD0 : ∀ a : E, CombinatoricsGraphNs324 (algebraMap E M a) = 0 := fun a => by
    rw [← ιM.commutes, hD, Derivation.map_algebraMap, map_zero, mul_zero]
  have h_step_hyp_32778 : CombinatoricsGraphNs324 τ = τ := by rw [hD, PowerSeries.derivative_X, map_one, mul_one]
  have h_step_hyp_47216 : ∀ u : K, Ψ u ∈ O → O.valuation (Ψ (𝓑.D u) * w) < 1 := fun u hu => by
    have h := val_lt_lem_282 alg CombinatoricsGraphNs324 h_step_hyp_38904 h_le_hyp_8702 hσ hD0 h_step_hyp_32778 hu
      (artin_galois_prop_of_poly_inj_lem 𝓑 ιM hι φ hinj h_step_hyp_22374 hc halg u)
    rwa [artin_galois_prop_of_deriv_inj_lem 𝓑 ιM hι CombinatoricsGraphNs324 h_step_hyp_44440 φ hinj h_step_hyp_22374 h_submodule_eq_hyp_14 diff_deriv_eq_lem_12 u, ← mul_assoc,
      inv_mul_cancel₀ h_le_hyp_8702, one_mul] at h
  have hk : ∀ c : F, algebraMap F K c ∈ O.comap Ψ := fun c => by
    rw [ValuationSubring.mem_comap, artin_galois_eq_of_inj_lem_34 ιM hι φ hinj hc]
    exact h_step_hyp_38904 _
  simp only [LinearRecurrenceNs, core_arithmetic_eq_lem_2900, Submodule.mem_iInf] at hreg
  have h_mem_hyp_2074 := hreg (O.comap Ψ) hk
  let lam : Ω[K⁄F] →ₗ[K] K := 𝓑.D.liftKaehlerDifferential
  have val_fld_4140 : lam (s • KaehlerDifferential.D F K 𝓑.t) = s := by simp [lam, 𝓑.prop_fld_716]
  have h_eventually_hyp_60 : Ψ s = ιM (φ ⟨s, h_le_hyp_532⟩) := artin_galois_eq_of_inj_lem_50 ιM hι φ hinj ⟨s, h_le_hyp_532⟩
  suffices h : ∀ ω ∈ Submodule.span F
      {r | ∃ c ∈ O.comap Ψ, ∃ u ∈ O.comap Ψ, r = c • KaehlerDifferential.D F K u},
      O.valuation (Ψ (lam ω) * w) < 1 by
    have := h _ h_mem_hyp_2074
    rwa [val_fld_4140, h_eventually_hyp_60, ← map_mul] at this
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc', u, hu, rfl⟩ := hz
    have e1 : lam (c • KaehlerDifferential.D F K u) = c * 𝓑.D u := by simp [lam]
    rw [e1, map_mul Ψ, mul_assoc, map_mul]
    have h1 := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 hc')
    calc _ ≤ 1 * O.valuation (Ψ (𝓑.D u) * w) := by gcongr
      _ < 1 := by simpa using h_step_hyp_47216 u (ValuationSubring.mem_comap.1 hu)
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    rw [map_add, map_add, add_mul]
    exact Valuation.map_add_lt _ h₁ h₂
  | smul c z _ hz =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul Ψ, mul_assoc, map_mul]
    have h1 : O.valuation (Ψ (algebraMap F K c)) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hk c))
    calc _ ≤ 1 * O.valuation (Ψ (lam z) * w) := by gcongr
      _ < 1 := by simpa using hz

end Term

theorem artin_galois_eq_lem_3116 : IsDerivMemPred2 := by
  intro alg F K _ _ _ _ 𝓑 E _ _ _ _ q ψ v ht hs hD polynomial_rings_eq_of_mvpoly_poly_lem_560 hc diff_deriv_eq_lem_12 hinj halg hsum
  obtain ⟨M, _, _, _, _, ιM, CombinatoricsGraphNs324, hι, h_step_hyp_44440⟩ := InjStruct66 E
  obtain ⟨O, h_step_hyp_38904, hσ⟩ := polynomial_rings_le_lem_1050 (schemes_curves_prop_of_inj_lem E ιM hι)
  funext b
  change v b = 0
  by_contra hb
  have key : ∀ j, O.valuation (ιM (ψ j ⟨_, hs j b⟩ *
      PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩))) < 1 := by
    intro j
    by_cases hw : PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩) = 0
    · simp [hw]
    · exact artin_galois_prop_of_inj_val_lem 𝓑 alg ιM hι CombinatoricsGraphNs324 h_step_hyp_44440 h_step_hyp_38904 hσ (ψ j) (hinj j hw) (ht j) (hD j) (hc j)
        (diff_deriv_eq_lem_12 j) (halg j) (hs j b) (polynomial_rings_eq_of_mvpoly_poly_lem_560 b)
  have hlt : O.valuation (ιM (PowerSeries.C (v b))) < 1 := by
    rw [← hsum b, map_sum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => key j
  have hC : ιM (PowerSeries.C (v b)) = algebraMap E M (v b) := ιM.commutes (v b)
  rw [hC, val_eq_lem_216 h_step_hyp_38904 hb] at hlt
  exact lt_irrefl _ hlt

end Corollaries.Curves
