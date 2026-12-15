module
public import Proofs.AbelianHeights.CorollariesIdealPrimeSpectrumPart2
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

open Classical in
theorem abelian_heights_prop_of_galois_prime_lem (hT : AbelianHeightsStruct128) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, IsAbelianHeightsEqPred336 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (h_le_hyp_2296 : ρ ≠ 0) (l : ℕ) (hl : l.Prime) (h_mem_hyp_1610 : 5 ≤ l) (combinatorics_graph_ne_zero_lem_98 : l ≠ p)
    {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (h_step_hyp_62016 : ιM.comp (algebraMap L M) = ι) (hζ : ∃ z : M, ιM z = zmodDef_408 p)
    (abs_eq_lem_1044 : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → CoreArithmeticNs3616 A τ₀ τ₀ →
      (∃ x : M, ιM x = discrMatrixDef τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = abelianHeightsDef_274 k p * absZmodDef_24 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) (ϖ : K) (hϖ : valPrimeSpectrumDef_6 q ϖ = 1)
    (hgen : ∀ i, jInv (W i) ≠ 0 ∧ jInv (W i) ≠ 1728 ∧ valPrimeSpectrumDef_6 q (jInv (W i)) = 0 ∧
      valPrimeSpectrumDef_6 q (jInv (W i) - 1728) = 0)
    (τ₀ : Fin 2 → ℍ) (A₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : ∀ i, (A₀ i).det = l)
    (h_step_hyp_22420 : ∀ i, CoreArithmeticNs3616 (A₀ i) (τ₀ i) (τ₀ i)) (j₀ : Fin 2 → M) (prop_fld_236 : ∀ i, ιM (j₀ i) = discrMatrixDef (τ₀ i))
    (h_eq_hyp_3334 : ∀ i, w'.valuation M ((algebraMap L M (algebraMap K L (jInv (W i))) - j₀ i) ^ 2) ≤
      w'.valuation M (algebraMap L M (algebraMap K L ϖ)))
    (h_step_hyp_10114 : ∀ i (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = abelianHeightsDef_274 k p * absZmodDef_24 k p v (τ₀ i) ∧
      w'.valuation M (algebraMap L M (abelianHeightsDef_476 k p (W i) (e i v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (h_step_hyp_40824 : CoreArithmeticNs3616 X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (h_step_hyp_39496 : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → CombinatoricsGraphNs160 ψ ((k : ℤ) • X₀)) :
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
  have hxu : ∀ i, w'.valuation M (algebraMap L M (algebraMap K L (jInv (W i)))) = 1 :=
    fun i => hunit _ (hgen i).1 (hgen i).2.2.1
  have h_val_hyp_220 : ∀ i, w'.valuation M (algebraMap L M (algebraMap K L (jInv (W i))) - 1728) = 1 := by
    intro i
    have h := hunit _ (sub_ne_zero.2 (hgen i).2.1) (hgen i).2.2.2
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
  have hdiff : ∀ i, w'.valuation M (algebraMap L M (algebraMap K L (jInv (W i))) - j₀ i) < 1 := by
    intro i
    have h2 : w'.valuation M (algebraMap L M (algebraMap K L (jInv (W i))) - j₀ i) ^ 2 < 1 := by
      rw [← map_pow]
      exact (h_eq_hyp_3334 i).trans_lt h_val_hyp_236
    by_contra IsSumExistsPred28
    push Not at IsSumExistsPred28
    exact absurd h2 (not_lt.2 (one_le_pow₀ IsSumExistsPred28))
  have h_val_hyp_84 : ∀ i, w'.valuation M (j₀ i) = 1 ∧ w'.valuation M (j₀ i - 1728) = 1 := by
    intro i
    have e₁ : j₀ i = algebraMap L M (algebraMap K L (jInv (W i))) -
        (algebraMap L M (algebraMap K L (jInv (W i))) - j₀ i) := by ring
    have e₂ : j₀ i - 1728 = (algebraMap L M (algebraMap K L (jInv (W i))) - 1728) -
        (algebraMap L M (algebraMap K L (jInv (W i))) - j₀ i) := by ring
    constructor
    · rw [e₁, Valuation.map_sub_eq_of_lt_left _ (by rw [hxu i]; exact hdiff i), hxu i]
    · rw [e₂, Valuation.map_sub_eq_of_lt_left _ (by rw [h_val_hyp_220 i]; exact hdiff i), h_val_hyp_220 i]
  obtain ⟨Q, polynomial_rings_iff_lem_474, h_eq_hyp_5318, h_val_hyp_54, htP, witt_subspace_prop_of_mvpoly_poly_lem_138, hbound⟩ := abelian_heights_prop_of_galois_prime_lem_22 hT ι p hp W hΔ e he τ hτ
    hR ψ hψ ρ hρ l hl h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 ιM h_step_hyp_62016 hζ abs_eq_lem_1044 q hq w hw w' hw' τ₀ A₀ hA₀ h_step_hyp_22420 j₀ prop_fld_236 h_val_hyp_84 h_step_hyp_10114 X₀ h_step_hyp_40824 K₀
    h_step_hyp_39496
  have h_step_hyp_15398 : ∀ i, discrMatrixDef (τ₀ i) ≠ 0 ∧ discrMatrixDef (τ₀ i) ≠ 1728 := by
    intro i
    rw [← prop_fld_236 i]
    have a₀ : j₀ i ≠ 0 := fun h => by
      have h' := (h_val_hyp_84 i).1
      rw [h, map_zero] at h'
      exact zero_ne_one h'
    have a₁ : j₀ i - 1728 ≠ 0 := fun h => by
      have h' := (h_val_hyp_84 i).2
      rw [h, map_zero] at h'
      exact zero_ne_one h'
    refine ⟨(map_ne_zero ιM).2 a₀, fun h => a₁ (ιM.injective ?_)⟩
    rw [map_sub, h, map_ofNat, sub_self, map_zero]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i (s : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (j₀ k)) (Q.coeff i)).coeff s ≠ 0 →
        (Q.natDegree - i) * (N * K₀) ≤ s 0 + s 1 := by
    intro i s hs
    by_contra hlt
    push Not at hlt
    apply hs
    apply ιM.injective
    rw [map_zero, ← MvPolynomial.coeff_map, mvpoly_poly_eq_lem_272]
    simp only [prop_fld_236]
    exact mvpoly_poly_coeff_eq_zero_lem_58 hT _ τ₀ h_step_hyp_15398 _ (hbound i) s hlt
  have h_ne_zero_hyp_1556 : algebraMap L M ρ ≠ 0 := (map_ne_zero _).2 h_le_hyp_2296
  have h_ne_zero_hyp_1902 : polynomial_rings_iff_lem_474 ≠ 0 := by
    rintro rfl
    simp at htP
  have h_step_hyp_49006 : algebraMap L M (algebraMap K L ϖ) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 h_ne_zero_hyp_1776)
  have key := abelian_heights_prop_of_mvpoly_poly_lem_22 hT.val_fld_3508 w' (N * K₀) j₀
    (fun i => algebraMap L M (algebraMap K L (jInv (W i)))) Q (algebraMap L M ρ * polynomial_rings_iff_lem_474) h_eq_hyp_5318
    (fun k => ⟨(h_val_hyp_84 k).1.le, (hxu k).le⟩)
    (fun i s => mvpoly_poly_coeff_le_lem_164 w' (Q.coeff i) (h_val_hyp_54 i) j₀ (fun k => (h_val_hyp_84 k).1.le) s)
    polynomial_rings_le_of_mvpoly_poly_lem_152 witt_subspace_prop_of_mvpoly_poly_lem_138 _ h_step_hyp_49006 h_eq_hyp_3334 (mul_ne_zero h_ne_zero_hyp_1556 h_ne_zero_hyp_1902)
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
