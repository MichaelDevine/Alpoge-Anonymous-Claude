module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsGaloisPart2
public import Proofs.ComplexAnalytic.CorollariesMvpolyPolyEq
public import Proofs.AbelianHeights.CorollariesAbelianHeightsMvpoly

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma ideal_eq_of_prime_spectrum_lem_22 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal) (x : F) :
    valPrimeSpectrumDef_6 w (algebraMap F E x) = w.asIdeal.ramificationIdx (𝓞 F) * valPrimeSpectrumDef_6 v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  rw [valPrimeSpectrumDef_6, valPrimeSpectrumDef_6, ← HeightOneSpectrum.valuation_liesOver E v w, WithZero.log_pow,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, nsmul_eq_mul, mul_neg]

private lemma val_eq_lem_126 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : valPrimeSpectrumDef_6 v x = 0) : v.valuation F x = 1 := by
  unfold valPrimeSpectrumDef_6 at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma mvpoly_poly_eq_lem_272 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : Fin 2 → R)
    (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.map f (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) P) =
      MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (f (a k))) (MvPolynomial.map f P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X, map_add,
      MvPolynomial.map_C]

private lemma mvpoly_poly_coeff_le_lem_164 {M : Type} [Field M] [NumberField M]
    (w' : HeightOneSpectrum (𝓞 M)) (P : MvPolynomial (Fin 2) M)
    (hP : ∀ s, w'.valuation M (P.coeff s) ≤ 1) (a : Fin 2 → M) (ha : ∀ k, w'.valuation M (a k) ≤ 1)
    (s : Fin 2 →₀ ℕ) :
    w'.valuation M
      ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) P).coeff s) ≤ 1 := by
  obtain ⟨P', rfl⟩ : P ∈ Set.range (MvPolynomial.map (w'.valuation M).integer.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, hP n⟩, rfl⟩
  have h := mvpoly_poly_eq_lem_272 (w'.valuation M).integer.subtype (fun k => ⟨a k, ha k⟩) P'
  rw [show (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) = fun k =>
    MvPolynomial.X k + MvPolynomial.C ((w'.valuation M).integer.subtype ⟨a k, ha k⟩) from rfl, ← h,
    MvPolynomial.coeff_map]
  exact (((MvPolynomial.aeval fun k => MvPolynomial.X k +
    MvPolynomial.C (⟨a k, ha k⟩ : (w'.valuation M).integer)) P').coeff s).2

private lemma mvpoly_poly_eq_lem_956 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (v : Fin 2 → S)
    (g : Fin 2) (c : Polynomial R) :
    MvPolynomial.eval₂ f v (Polynomial.aeval (MvPolynomial.X g : MvPolynomial (Fin 2) R) c) =
      (c.map f).eval (v g) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private lemma mvpoly_poly_le_of_prime_spectrum_lem {M : Type} [Field M] [NumberField M]
    (w' : HeightOneSpectrum (𝓞 M)) (g : Fin 2) (c : Polynomial M)
    (hc : ∀ k, w'.valuation M (c.coeff k) ≤ 1) (s : Fin 2 →₀ ℕ) :
    w'.valuation M ((Polynomial.aeval (MvPolynomial.X g : MvPolynomial (Fin 2) M) c).coeff s) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
  refine Valuation.map_sum_le _ fun n _ => ?_
  rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
  split_ifs <;> simp [hc]

open Classical in
theorem abelian_heights_prop_of_galois_prime_lem_8 (hT : AbelianHeightsStruct128) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, IsAbelianHeightsEqPred336 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ (τ 0) (τ 1)) (h_le_hyp_2296 : ρ ≠ 0) (l : ℕ) (hl : l.Prime)
    (h_mem_hyp_1610 : 5 ≤ l) (combinatorics_graph_ne_zero_lem_98 : l ≠ p)
    {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (h_step_hyp_62016 : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = zmodDef_408 p)
    (abs_eq_lem_1044 : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → CoreArithmeticNs3616 A τ₀ τ₀ →
      (∃ x : M, ιM x = discrMatrixDef τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = abelianHeightsDef_274 k p * absZmodDef_24 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) (ϖ : K) (hϖ : valPrimeSpectrumDef_6 q ϖ = 1)
    (s g : Fin 2) (hsg : s ≠ g) (hjs : jInv (W s) = 0 ∨ jInv (W s) = 1728)
    (τ₀ : Fin 2 → ℍ) (h_mem_hyp_4058 : τ₀ s = τ s) (A₀ : Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : A₀.det = l)
    (h_step_hyp_22420 : CoreArithmeticNs3616 A₀ (τ₀ g) (τ₀ g)) (j₀ : M) (prop_fld_236 : ιM j₀ = discrMatrixDef (τ₀ g))
    (h_step_hyp_10114 : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = abelianHeightsDef_274 k p * absZmodDef_24 k p v (τ₀ g) ∧
      w'.valuation M (algebraMap L M (abelianHeightsDef_476 k p (W g) (e g v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (h_step_hyp_40824 : CoreArithmeticNs3616 X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (h_step_hyp_39496 : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → CombinatoricsGraphNs160 ψ ((k : ℤ) • X₀))
    (hgen : jInv (W g) ≠ 0 ∧ jInv (W g) ≠ 1728 ∧ valPrimeSpectrumDef_6 q (jInv (W g)) = 0 ∧
      valPrimeSpectrumDef_6 q (jInv (W g) - 1728) = 0)
    (h_eq_hyp_3334 : w'.valuation M ((algebraMap L M (algebraMap K L (jInv (W g))) - j₀) ^ 2) ≤
      w'.valuation M (algebraMap L M (algebraMap K L ϖ))) :
    (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ valPrimeSpectrumDef_6 w ρ := by
  have hwq : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have h_eq_hyp_6678 : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have h_eq_hyp_5876 : ∀ x : K, w'.valuation M (algebraMap L M (algebraMap K L x)) =
      (q.valuation K x ^ q.asIdeal.ramificationIdx' w.asIdeal) ^ w.asIdeal.ramificationIdx' w'.asIdeal := by
    intro x
    rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w]
  have hunit : ∀ x : K, x ≠ 0 → valPrimeSpectrumDef_6 q x = 0 →
      w'.valuation M (algebraMap L M (algebraMap K L x)) = 1 := by
    intro x hx h
    rw [h_eq_hyp_5876, val_eq_lem_126 hx h, one_pow, one_pow]
  set coreArithmeticDef_134 := algebraMap L M (algebraMap K L (jInv (W g))) with hxg
  have hxu : w'.valuation M coreArithmeticDef_134 = 1 := hunit _ hgen.1 hgen.2.2.1
  have h_val_hyp_220 : w'.valuation M (coreArithmeticDef_134 - 1728) = 1 := by
    have h := hunit _ (sub_ne_zero.2 hgen.2.1) hgen.2.2.2
    rwa [map_sub, map_sub, map_ofNat, map_ofNat] at h
  have h_ne_zero_hyp_1776 : ϖ ≠ 0 := by
    rintro rfl
    simp [valPrimeSpectrumDef_6] at hϖ
  have h_val_hyp_154 : q.valuation K ϖ = WithZero.exp (-1) := by
    have h0 : q.valuation K ϖ ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_hyp_1776
    rw [← WithZero.exp_log h0]
    unfold valPrimeSpectrumDef_6 at hϖ
    congr 1
    omega
  have h_val_hyp_236 : w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
    rw [h_eq_hyp_5876, h_val_hyp_154]
    have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      norm_num
    exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)
  have hdiff : w'.valuation M (coreArithmeticDef_134 - j₀) < 1 := by
    have h2 : w'.valuation M (coreArithmeticDef_134 - j₀) ^ 2 < 1 := by
      rw [← map_pow]
      exact h_eq_hyp_3334.trans_lt h_val_hyp_236
    by_contra IsSumExistsPred28
    exact absurd h2 (not_lt.2 (one_le_pow₀ (not_lt.1 IsSumExistsPred28)))
  have h_val_hyp_84 : w'.valuation M j₀ = 1 ∧ w'.valuation M (j₀ - 1728) = 1 := by
    have e₁ : j₀ = coreArithmeticDef_134 - (coreArithmeticDef_134 - j₀) := by ring
    have e₂ : j₀ - 1728 = (coreArithmeticDef_134 - 1728) - (coreArithmeticDef_134 - j₀) := by ring
    constructor
    · rw [e₁, Valuation.map_sub_eq_of_lt_left _ (by rw [hxu]; exact hdiff), hxu]
    · rw [e₂, Valuation.map_sub_eq_of_lt_left _ (by rw [h_val_hyp_220]; exact hdiff), h_val_hyp_220]
  obtain ⟨Q, polynomial_rings_iff_lem_474, h_eq_hyp_5318, h_val_hyp_54, htP, witt_subspace_prop_of_mvpoly_poly_lem_138, hbound⟩ := abelian_heights_prop_of_galois_prime_lem_4 hT ι p hp W hΔ e he τ hτ
    hR ψ hψ ρ hρ l hl h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 ιM h_step_hyp_62016 hζ abs_eq_lem_1044 q hq w hw w' hw' s g hsg hjs τ₀ h_mem_hyp_4058 A₀ hA₀ h_step_hyp_22420 j₀ prop_fld_236
    h_step_hyp_10114 X₀ h_step_hyp_40824 K₀ h_step_hyp_39496 h_val_hyp_84
  have h_step_hyp_15398 : ∀ _ : Fin 2, discrMatrixDef (τ₀ g) ≠ 0 ∧ discrMatrixDef (τ₀ g) ≠ 1728 := by
    intro _
    rw [← prop_fld_236]
    have a₀ : j₀ ≠ 0 := fun h => by
      have h' := h_val_hyp_84.1
      rw [h, map_zero] at h'
      exact zero_ne_one h'
    have a₁ : j₀ - 1728 ≠ 0 := fun h => by
      have h' := h_val_hyp_84.2
      rw [h, map_zero] at h'
      exact zero_ne_one h'
    refine ⟨(map_ne_zero ιM).2 a₀, fun h => a₁ (ιM.injective ?_)⟩
    rw [map_sub, h, map_ofNat, sub_self, map_zero]
  set φ : Polynomial M →+* MvPolynomial (Fin 2) M :=
    (Polynomial.aeval (MvPolynomial.X g : MvPolynomial (Fin 2) M)).toRingHom with hφ
  set Q' := Q.map φ with hQ'
  have h_mvpoly_poly_eq_hyp_22 : Q'.Monic := h_eq_hyp_5318.map φ
  have IsPolyCoeffNatDegLePred6 : Q'.natDegree = Q.natDegree := h_eq_hyp_5318.natDegree_map φ
  have hcoeff : ∀ i, Q'.coeff i = Polynomial.aeval (MvPolynomial.X g : MvPolynomial (Fin 2) M) (Q.coeff i) :=
    fun i => Polynomial.coeff_map _ _
  set x : Fin 2 → M := fun k => if k = g then coreArithmeticDef_134 else j₀ with hx
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i (t : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C ((fun _ => j₀) k)) (Q'.coeff i)).coeff t ≠ 0 →
        (Q'.natDegree - i) * (N * K₀) ≤ t 0 + t 1 := by
    intro i t ht
    by_contra hlt
    apply ht
    apply ιM.injective
    rw [map_zero, ← MvPolynomial.coeff_map, mvpoly_poly_eq_lem_272]
    simp only [prop_fld_236]
    refine mvpoly_poly_coeff_eq_zero_lem_58 hT _ (fun _ => τ₀ g) h_step_hyp_15398 _ ?_ t (not_le.1 hlt)
    obtain ⟨C, δ, hδ, hb⟩ := hbound i
    refine ⟨C, δ, hδ, fun z₁ z₂ ε hε h₁ h₂ => ?_⟩
    rw [hcoeff, MvPolynomial.eval_map, mvpoly_poly_eq_lem_956, IsPolyCoeffNatDegLePred6]
    obtain rfl | rfl : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    · exact hb z₁ ε hε h₁
    · exact hb z₂ ε hε h₂
  have h_mvpoly_poly_eq_zero_hyp : (Q'.map (MvPolynomial.eval x)).eval (algebraMap L M ρ * polynomial_rings_iff_lem_474) = 0 := by
    rw [hQ', Polynomial.map_map]
    convert witt_subspace_prop_of_mvpoly_poly_lem_138 using 3
    ext c
    · simp [φ, MvPolynomial.eval]
    · simp only [φ, MvPolynomial.eval]
      simp
      rw [hx]
      exact (ite_eq_left_iff.2 fun h => absurd rfl h).trans hxg
  have h_ne_zero_hyp_1556 : algebraMap L M ρ ≠ 0 := (map_ne_zero _).2 h_le_hyp_2296
  have h_ne_zero_hyp_1902 : polynomial_rings_iff_lem_474 ≠ 0 := by
    rintro rfl
    simp at htP
  have h_step_hyp_49006 : algebraMap L M (algebraMap K L ϖ) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 h_ne_zero_hyp_1776)
  have key := abelian_heights_prop_of_mvpoly_poly_lem_22 hT.val_fld_3508 w' (N * K₀) (fun _ => j₀) x Q' (algebraMap L M ρ * polynomial_rings_iff_lem_474) h_mvpoly_poly_eq_hyp_22
    (fun k => ⟨h_val_hyp_84.1.le, by simp only [hx]; split_ifs <;> simp [hxu, h_val_hyp_84.1]⟩)
    (fun i t => mvpoly_poly_coeff_le_lem_164 w' (Q'.coeff i)
      (fun t' => by rw [hcoeff]; exact mvpoly_poly_le_of_prime_spectrum_lem w' g _ (h_val_hyp_54 i) t')
      (fun _ => j₀) (fun _ => h_val_hyp_84.1.le) t)
    polynomial_rings_le_of_mvpoly_poly_lem_152 h_mvpoly_poly_eq_zero_hyp _ h_step_hyp_49006
    (fun k => by
      simp only [hx]
      split_ifs
      · exact h_eq_hyp_3334
      · simp)
    (mul_ne_zero h_ne_zero_hyp_1556 h_ne_zero_hyp_1902)
  have hy : valPrimeSpectrumDef_6 w' (algebraMap L M ρ * polynomial_rings_iff_lem_474) = valPrimeSpectrumDef_6 w' (algebraMap L M ρ) := by
    simp only [valPrimeSpectrumDef_6, Valuation.map_mul, htP, mul_one]
  rw [hy, ideal_eq_of_prime_spectrum_lem_22 w w' hw' (algebraMap K L ϖ), ideal_eq_of_prime_spectrum_lem_22 w w' hw' ρ,
    ideal_eq_of_prime_spectrum_lem_22 q w hw ϖ, hϖ] at key
  have he₂ : (0 : ℝ) < w'.asIdeal.ramificationIdx (𝓞 L) := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx w.asIdeal w'.asIdeal w.ne_bot]
    exact_mod_cast Nat.pos_of_ne_zero
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)
  push_cast at key
  have h₂ : (N : ℝ) * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) ≤ 2 * valPrimeSpectrumDef_6 w ρ := by
    refine le_of_mul_le_mul_left ?_ he₂
    linarith
  have h₀ : 0 ≤ (N : ℝ) * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) := by positivity
  linarith

end Corollaries
