module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPred18
public import Proofs.CombinatoricsGraph.CorollariesMatrixLinearEq
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical WithZero

@[instance_reducible]
private noncomputable def zmodDef_226 (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    show ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    show ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma abelian_heights_ne_zero_of_matrix_lem_4 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have diff_det_eq_of_matrix_lem_6 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, diff_det_eq_of_matrix_lem_6, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma mvpoly_poly_sum_mem_lem_16 {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset (Equiv.Perm ι))
    (f : ι → ℍ → ℂ) (τ : ℍ) (a : ι) (g : Option ι → Polynomial ℂ) (hg0 : g none = Polynomial.X)
    (hg1 : ∀ b, g (some b) = if b = a then 1 else 0) :
    MvPolynomial.eval₂Hom Polynomial.C g (∏ e ∈ S, (MvPolynomial.X none -
      ∑ b, MvPolynomial.X (some b) * MvPolynomial.C (f (e b) τ))) =
    ∏ e ∈ S, (Polynomial.X - Polynomial.C (f (e a) τ)) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, hg0,
    hg1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma abelian_heights_prop_of_prime_lem_42 {p : ℕ} [Fact p.Prime] {y : ℂ}
    (hy : y ∈ matrixZmodPrimeDef p) : IsIntegral ℤ y := by
  have hle : matrixZmodPrimeDef p ≤ (integralClosure ℤ ℂ).toSubring := by
    unfold matrixZmodPrimeDef
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have deriv_coeff_nat_deg_le_lem_6 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    show IsIntegral ℤ _
    refine ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [deriv_coeff_nat_deg_le_lem_6]
  exact hle hy

private lemma val_le_of_prime_spectrum_prime_lem (hT : AbelianHeightsStruct128) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (w' : HeightOneSpectrum (𝓞 M)) (τ₀ : ℍ) (j₀ : M)
    (prop_fld_236 : ιM j₀ = discrMatrixDef τ₀) (hj₁ : w'.valuation M j₀ ≤ 1) {a : Fin 2 → ZMod p} (ha : a ≠ 0)
    (y : M) (hy : ιM y = abelianHeightsDef_274 0 p * absZmodDef_24 0 p a τ₀) : w'.valuation M y ≤ 1 := by
  set T := (w'.valuation M).integer
  have h_val_eq_hyp : (w'.valuation M).Integers T := Valuation.integer.integers _
  have hinj : Function.Injective ιM := ιM.injective
  set R : Subring ℂ := T.map ιM
  set B : Subalgebra R ℂ := integralClosure R ℂ
  have hAB : ∀ z ∈ matrixZmodPrimeDef p, z ∈ B := fun z hz =>
    (abelian_heights_prop_of_prime_lem_42 hz).tower_top
  have h_lt_hyp_1456 : discrMatrixDef τ₀ ∈ R := prop_fld_236 ▸ ⟨j₀, hj₁, rfl⟩
  have h_val_hyp_168 : discrMatrixDef τ₀ ∈ B := isIntegral_algebraMap (R := R) (x := ⟨discrMatrixDef τ₀, h_lt_hyp_1456⟩)
  let _ := zmodDef_226 p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (abelianHeightsDef_274 0 p : ℂ) * absZmodDef_24 0 p b τ
  have matrix_linear_eq_lem_5150 : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ matrixZmodPrimeDef p) ∧ PolynomialRingsNs2194 p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := hT.val_fld_4086 0 p b hb
      have h1 : Ξ b = fun τ => (abelianHeightsDef_274 0 p : ℂ) * absZmodDef_24 0 p b τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, abelian_heights_ne_zero_of_matrix_lem_4 g hb, ↓reduceIte]
      rw [hT.val_fld_6510 0 p g b τ]
  obtain ⟨H, hH⟩ := hT.symmetric (matrixZmodPrimeDef p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos matrix_linear_eq_lem_5150 hinv
  let ψ : Polynomial (matrixZmodPrimeDef p) →+* B :=
    Polynomial.eval₂RingHom ((matrixZmodPrimeDef p).subtype.codRestrict B fun z => hAB z z.2)
      ⟨discrMatrixDef τ₀, h_val_hyp_168⟩
  have hψ : (algebraMap B ℂ).comp ψ =
      Polynomial.eval₂RingHom (matrixZmodPrimeDef p).subtype (discrMatrixDef τ₀) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [ψ]
      rfl
    · simp [ψ]
  let matrix_linear_eq_of_cont_lem_18 : Option (Fin 2 → ZMod p) → Polynomial B :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let polynomialRingsDef_228 : Option (Fin 2 → ZMod p) → Polynomial ℂ :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial B := MvPolynomial.eval₂Hom Polynomial.C matrix_linear_eq_of_cont_lem_18 (MvPolynomial.map ψ H)
  have key : ∀ Hc : MvPolynomial (Option (Fin 2 → ZMod p)) B,
      (MvPolynomial.eval₂Hom Polynomial.C matrix_linear_eq_of_cont_lem_18 Hc).map (algebraMap B ℂ) =
        MvPolynomial.eval₂Hom Polynomial.C polynomialRingsDef_228 (MvPolynomial.map (algebraMap B ℂ) Hc) := by
    intro Hc
    induction Hc using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f o hf =>
      simp only [map_mul, Polynomial.map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      congr 1
      cases o with
      | none => simp [matrix_linear_eq_of_cont_lem_18, polynomialRingsDef_228]
      | some b => by_cases h : b = a <;> simp [matrix_linear_eq_of_cont_lem_18, polynomialRingsDef_228, h]
  have hQ := congrArg (MvPolynomial.eval₂Hom Polynomial.C polynomialRingsDef_228) (hH τ₀)
  rw [← hψ, ← MvPolynomial.map_map, ← key,
    mvpoly_poly_sum_mem_lem_16 _ _ _ a polynomialRingsDef_228 rfl fun b => rfl] at hQ
  have h_step_hyp_18768 : (Q.map (algebraMap B ℂ)).Monic := by
    rw [← hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  have h_eq_hyp_5318 : Q.Monic := Polynomial.monic_of_injective Subtype.val_injective h_step_hyp_18768
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (Q.map (algebraMap B ℂ)).eval (Ξ a τ₀) = 0 := by
    rw [← hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := Equiv.refl _) ?_ (by simp)
    refine Finset.mem_filter.2 ⟨?_, 1, fun b => one_smul _ b⟩
    convert Finset.mem_univ (Equiv.refl (Fin 2 → ZMod p))
  have h_step_hyp_35344 : IsIntegral B (Ξ a τ₀) := ⟨Q, h_eq_hyp_5318, by rw [← Polynomial.eval_map]; exact witt_subspace_prop_of_mvpoly_poly_lem_138⟩
  obtain ⟨P, h_step_hyp_1450, hP⟩ : IsIntegral R (Ξ a τ₀) := isIntegral_trans _ h_step_hyp_35344
  let eT : T ≃+* R := T.equivMapOfInjective ιM hinj
  have h_step_hyp_61502 : ιM y = Ξ a τ₀ := by simp only [hy, Ξ, ha, ↓reduceIte]
  have hint : IsIntegral T y := by
    refine ⟨P.map (eT.symm : R →+* T), h_step_hyp_1450.map _, hinj ?_⟩
    rw [Polynomial.hom_eval₂, map_zero, h_step_hyp_61502, Polynomial.eval₂_map, ← hP]
    congr 1
    ext x
    change ιM ((eT.symm x : T) : M) = (x : ℂ)
    rw [← Subring.coe_equivMapOfInjective_apply T ιM hinj, RingEquiv.apply_symm_apply]
  exact h_val_eq_hyp.mem_of_integral hint

private lemma val_eq_of_prime_spectrum_ideal_lem_8 {M : Type} [Field M] [NumberField M] {p : ℕ}
    {w' : HeightOneSpectrum (𝓞 M)} (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) {n : ℕ}
    (hn : n ∣ 6 * p) : w'.valuation M (n : M) = 1 := by
  obtain ⟨k, hk⟩ := hn
  rw [← map_natCast (algebraMap (𝓞 M) M), HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro h
  exact hw' (by rw [hk, Nat.cast_mul]; exact w'.asIdeal.mul_mem_right _ h)

private lemma prime_spectrum_ideal_prime_le_lem {x : ℤᵐ⁰} (h : x ^ 12 = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le hx (by norm_num)).ne
  · exact hx
  · exact absurd h (one_lt_pow' hx (by norm_num)).ne'

theorem abelian_heights_prop_of_prime_spectrum_ideal_lem_2 (hT : AbelianHeightsStruct128) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (w' : HeightOneSpectrum (𝓞 M))
    (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) (τ₀ : ℍ) (j₀ : M) (prop_fld_236 : ιM j₀ = discrMatrixDef τ₀)
    (h_val_hyp_84 : w'.valuation M j₀ = 1) (h_val_hyp_242 : w'.valuation M (j₀ - 1728) = 1)
    (Ξ : (Fin 2 → ZMod p) → M) (h_step_hyp_60028 : ∀ v, v ≠ 0 → ιM (Ξ v) = abelianHeightsDef_274 0 p * absZmodDef_24 0 p v τ₀)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    w'.valuation M (Ξ a - Ξ b) = 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hinj : Function.Injective ιM := ιM.injective
  have h_val_hyp_180 : w'.valuation M ((12 * p : ℕ) : M) = 1 := by
    rw [show 12 * p = 2 * (6 * p) by ring, Nat.cast_mul, map_mul,
      val_eq_of_prime_spectrum_ideal_lem_8 hw' (Dvd.dvd.mul_right (by norm_num) p),
      val_eq_of_prime_spectrum_ideal_lem_8 hw' dvd_rfl, one_mul]
  have hvp : w'.valuation M (p : M) = 1 := val_eq_of_prime_spectrum_ideal_lem_8 hw' (dvd_mul_left p 6)
  have hj0 : j₀ ≠ 0 := fun h => by simp [h] at h_val_hyp_84
  have hj1 : j₀ - 1728 ≠ 0 := fun h => by simp [h] at h_val_hyp_242
  set c₄ := abelianHeightsDef_246 τ₀ with h_step_hyp_18814
  set c₆ := abelianHeightsDef_328 τ₀ with h_step_hyp_9026
  set Δ := abelianHeightsDef_74 τ₀ with h_step_hyp_10334
  have matrix_eq_zero_lem_168 : c₄ ^ 3 / Δ = ιM j₀ := by rw [prop_fld_236, ← hT.zmodDef_170 τ₀]; rfl
  have h_ne_zero_hyp_840 : ιM j₀ ≠ 0 := (map_ne_zero ιM).2 hj0
  have hΔ : Δ ≠ 0 := fun h => h_ne_zero_hyp_840 (by rw [← matrix_eq_zero_lem_168, h, div_zero])
  have hc₄ : c₄ ≠ 0 := fun h => h_ne_zero_hyp_840 (by rw [← matrix_eq_zero_lem_168, h]; simp)
  have hrel : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2 := by
    rw [h_step_hyp_10334, abelianHeightsDef_74]; ring
  have hJ' : c₆ ^ 2 / Δ = ιM (j₀ - 1728) := by
    rw [map_sub, ← matrix_eq_zero_lem_168, map_ofNat, eq_comm, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination -hrel
  have h_ne_zero_hyp_1800 : c₆ ≠ 0 := fun h =>
    (map_ne_zero ιM).2 hj1 (by rw [← hJ', h]; simp)
  set D : M := ((12 * p : ℕ) : M) ^ 12 * j₀ ^ 4 * (j₀ - 1728) ^ 6 with h_step_hyp_33764
  have h_ideal_eq_hyp_44 : w'.valuation M D = 1 := by
    simp only [h_step_hyp_33764, map_mul, map_pow, h_val_hyp_180, h_val_hyp_84, h_val_hyp_242, one_pow, one_mul]
  have hD0 : D ≠ 0 := fun h => by simp [h] at h_ideal_eq_hyp_44
  let U : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → M := fun x => (Ξ x.1 - Ξ x.2) ^ 12 / D
  have h_step_hyp_39058 : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      ιM (U x) = zmodDef_236 p x.1 x.2 τ₀ := by
    intro x h₁ h₂
    have h_step_hyp_43180 : ιM D = ((12 * p : ℕ) : ℂ) ^ 12 * (c₄ ^ 3 / Δ) ^ 4 * (c₆ ^ 2 / Δ) ^ 6 := by
      rw [matrix_eq_zero_lem_168, hJ', h_step_hyp_33764]; simp only [map_mul, map_pow, map_natCast]
    have h12 : ((12 * p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    simp only [U, map_div₀, map_pow, map_sub, h_step_hyp_60028 _ h₁, h_step_hyp_60028 _ h₂, h_step_hyp_43180]
    simp only [abelianHeightsDef_274, absZmodDef_24, zmodDef_236, Fin.val_zero, zero_add, pow_one]
    rw [← h_step_hyp_18814, ← h_step_hyp_9026, ← h_step_hyp_10334]
    field_simp
  have h_val_ne_zero_hyp_2 : ∀ v, v ≠ 0 → w'.valuation M (Ξ v) ≤ 1 := fun v core_arithmetic_eq_lem_15176 =>
    val_le_of_prime_spectrum_prime_lem hT ιM p w' τ₀ j₀ prop_fld_236 h_val_hyp_84.le core_arithmetic_eq_lem_15176 (Ξ v) (h_step_hyp_60028 v core_arithmetic_eq_lem_15176)
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w'.valuation M (U x) ≤ 1 := by
    intro x h₁ h₂
    simp only [U, map_div₀, map_pow, h_ideal_eq_hyp_44, div_one]
    refine pow_le_one' ((w'.valuation M).map_sub _ _ |>.trans (max_le (h_val_ne_zero_hyp_2 _ h₁) (h_val_ne_zero_hyp_2 _ h₂))) _
  obtain ⟨s, k, m, c, y, convex_measure_prop_lem_1812, hk, hs, -, hy, h_mem_hyp_4048, mvpoly_poly_tot_deg_le_lem_206⟩ :=
    prod_zmod_exists_of_prime_lem_2 hT.symmetric hT.card_prod_le_lem_2 p a b ha hb hab hab'
  set u : M := (∏ x ∈ s, (p : M) ^ 24 * U x) ^ k with hu
  have h_step_hyp_24304 : ιM u = c := by
    rw [← mvpoly_poly_tot_deg_le_lem_206 τ₀, hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (h_step_hyp_39058 x (hs x hx).1 (hs x hx).2.1)
  have hc0 : c ≠ 0 := by
    intro h
    have hp' : ((p : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp0)
    exact hp' (by rw [← h_mem_hyp_4048, h, zero_mul])
  have hu0 : u ≠ 0 := fun h => hc0 (by rw [← h_step_hyp_24304, h, map_zero])
  set y' : M := (p : M) ^ m / u with h_step_hyp_12556
  have h_step_hyp_26730 : ιM y' = y := by
    rw [h_step_hyp_12556, map_div₀, map_pow, map_natCast, h_step_hyp_24304, ← h_mem_hyp_4048]
    field_simp
  have h_step_hyp_59114 : IsIntegral ℤ y' :=
    (isIntegral_algHom_iff ιM.toIntAlgHom hinj).1 (h_step_hyp_26730 ▸ abelian_heights_prop_of_prime_lem_42 hy)
  have h_step_hyp_41982 : w'.valuation M y' ≤ 1 := w'.valuation_le_one (⟨y', h_step_hyp_59114⟩ : 𝓞 M)
  have huy : u * y' = (p : M) ^ m := by rw [h_step_hyp_12556, mul_div_cancel₀ _ hu0]
  have IsSumExistsPred28 : 1 ≤ w'.valuation M u := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w'.valuation M) huy
    rw [map_mul, map_pow (w'.valuation M) (p : M) m, hvp, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt h_step_hyp_41982).ne h
  have hvu : w'.valuation M u = (∏ x ∈ s, w'.valuation M (U x)) ^ k := by
    rw [hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, hvp, one_pow, one_mul]
  have h_val_hyp_264 : w'.valuation M (U (a, b)) = 1 := by
    refine le_antisymm (hint (a, b) ha hb) (not_lt.1 fun hlt => ?_)
    have hlt' : ∏ x ∈ s, w'.valuation M (U x) < 1 := by
      rw [← Finset.mul_prod_erase s _ convex_measure_prop_lem_1812]
      refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
      have hxs := hs x (Finset.mem_of_mem_erase hx)
      exact hint x hxs.1 hxs.2.1
    have h := pow_lt_one₀ zero_le hlt' hk.ne'
    rw [← hvu] at h
    exact absurd IsSumExistsPred28 (not_le.2 h)
  have deriv_coeff_nat_deg_le_lem_6 : (Ξ a - Ξ b) ^ 12 = U (a, b) * D := by
    simp only [U]
    rw [div_mul_cancel₀ _ hD0]
  have h12 : w'.valuation M (Ξ a - Ξ b) ^ 12 = 1 := by
    rw [← map_pow, deriv_coeff_nat_deg_le_lem_6, map_mul, h_val_hyp_264, h_ideal_eq_hyp_44, one_mul]
  exact prime_spectrum_ideal_prime_le_lem h12

end Corollaries
