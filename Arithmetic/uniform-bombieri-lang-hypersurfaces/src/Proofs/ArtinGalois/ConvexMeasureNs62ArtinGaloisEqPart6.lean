module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.AbelianHeights.CorollariesHelpersLePrimeSpectrum
public import Proofs.ComplexAnalytic.ConvexMeasureNs62ComplexAnalyticEq
public import Proofs.CombinatoricsGraph.ConvexMeasureNs62Prime128
public import Proofs.ArtinGalois.ConvexMeasureNs62ArtinGaloisEqPart4
public import Proofs.ArtinGalois.ConvexMeasureNs62ArtinGaloisStruct402
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart40
import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma artin_galois_eq_of_mvpoly_poly_lem_8 {R K E : Type*} [CommRing R] [Field K] [Field E] (f : R →+* K)
    (σ : K →+* E) (Q : Polynomial (MvPolynomial (Fin 2) R)) (a : K) :
    (mvpolyPolyDef_586 f Q a).map (mapRingHom σ) = mvpolyPolyDef_586 (σ.comp f) Q (σ a) := by
  unfold mvpolyPolyDef_586
  rw [Polynomial.map_map, MvPolynomial.comp_eval₂Hom]
  congr 2
  · ext x
    simp
  · funext i
    fin_cases i <;> simp

private lemma zmod_prop_of_prime_lem_30 (p : ℕ) [Fact p.Prime] :
    IsAlgebraic ℚ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
  refine (IsIntegral.of_pow (Fact.out : p.Prime).pos ?_).isAlgebraic
  rw [← AddChar.map_nsmul_eq_pow, show p • (1 : ZMod p) = 0 by simp, AddChar.map_zero_eq_one]
  exact isIntegral_one

private lemma polynomial_rings_prop_lem_1644 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (x : L) :
    IsAlgebraic ℚ (ι x) :=
  ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map ι.toRatAlgHom).isAlgebraic

private lemma artin_galois_prop_of_matrix_det_lem_14 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₀ τ₁ : ℍ) (h0 : discrMatrixDef τ₁ ≠ 0)
    (h1728 : discrMatrixDef τ₁ ≠ 1728) (e : ℕ)
    (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (h_step_hyp_3308 : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (discrMatrixDef (ofComplex z) - discrMatrixDef τ₁) ^ e * H z)
    (ha₀ : IsAlgebraic ℚ (discrMatrixDef τ₀)) (ha₁ : IsAlgebraic ℚ (discrMatrixDef τ₁)) :
    IsAlgebraic ℚ (H τ₁) := by
  obtain ⟨Q, hQ, -, hσ⟩ := ConvexMeasureNs256.mvpoly_poly_le_of_matrix_prime_lem hR
  obtain ⟨φ, -, coreArithmeticDef_2274, hfac⟩ := hσ (RingEquiv.refl _)
  have h_dvd_hyp_16 : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (matrixZmodPrimeDef p).subtype
      ![discrMatrixDef z₁, discrMatrixDef z₂]) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
        (X - C (R ψ z₁ z₂)) := by
    intro z₁ z₂
    simpa [coreArithmeticDef_2274 rfl] using hfac z₁ z₂
  set K := algebraicClosure ℚ ℂ
  have hcyc : ∀ x ∈ matrixZmodPrimeDef p, x ∈ K := fun x hx =>
    (Subring.closure_le (t := K.toSubalgebra.toSubring)).2
      (by simpa [K, mem_algebraicClosure_iff] using zmod_prop_of_prime_lem_30 p) hx
  let artinGaloisDef_710 : matrixZmodPrimeDef p →+* K := RingHom.codRestrict (matrixZmodPrimeDef p).subtype K
    fun x => hcyc x.1 x.2
  let σ : K →+* (⊤ : Subfield ℂ) := RingHom.codRestrict K.val.toRingHom ⊤
    fun _ => Subfield.mem_top _
  have hE : ∀ x ∈ matrixZmodPrimeDef p, x ∈ (⊤ : Subfield ℂ) := fun _ _ => Subfield.mem_top _
  let a₀ : K := ⟨discrMatrixDef τ₀, mem_algebraicClosure_iff.2 ha₀⟩
  let a₁ : K := ⟨discrMatrixDef τ₁, mem_algebraicClosure_iff.2 ha₁⟩
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := (complex_analytic_prop_of_mvpoly_poly_lem_26 hR Q hQ h_dvd_hyp_16 ψ hψ τ₀ τ₁ h0 h1728 e hle H hH h_step_hyp_3308 ⊤ hE
    (σ a₀) (σ a₁) rfl rfl (Subfield.mem_top _)).2
  have h_diff_on_diff_hyp : mvpolyPolyDef_586 (primeDef_128 p ⊤ hE) Q (σ a₀) = (mvpolyPolyDef_586 artinGaloisDef_710 Q a₀).map (mapRingHom σ) := by
    rw [artin_galois_eq_of_mvpoly_poly_lem_8]
    rfl
  rw [h_diff_on_diff_hyp, ← polynomial_rings_eq_lem_5756, IsRoot.def, eval_map] at witt_subspace_prop_of_mvpoly_poly_lem_138
  have h_step_hyp_18768 : (coeffNatDegSumDef_4 (mvpolyPolyDef_586 artinGaloisDef_710 Q a₀) a₁ e).Monic :=
    polynomial_rings_prop_lem_1442 (hQ.map _) a₁ e
  have zmodDef_48 := congrArg (fun y : (⊤ : Subfield ℂ) => (y : ℂ)) witt_subspace_prop_of_mvpoly_poly_lem_138
  simp only [Subfield.coe_zero] at zmodDef_48
  refine (IsIntegral.isAlgebraic ⟨_, h_step_hyp_18768, ?_⟩).restrictScalars ℚ
  rw [← zmodDef_48]
  change _ = (⊤ : Subfield ℂ).subtype (eval₂ σ _ _)
  rw [hom_eval₂]
  rfl

theorem artin_galois_prop_of_matrix_prime_lem_6 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) {p : ℕ}
    [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = discrMatrixDef (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = absZmodDef_24 k p v (τ i))
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R)
    (h_step_hyp_52242 : IsAnalyticOrderDetMatrixNePred t R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (hmo : IsMatrixZmodMatrixEqZeroPred ψ (τ 0) (τ 1)) :
    ∃ (e : ℕ) (H : ℂ → ℂ) (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M)
      (_ : FiniteDimensional L M) (_ : IsGalois L M) (κ : M →+* ℂ) (ζ : M)
      (W : WeierstrassCurve L) (P : IsMvpolyPolyInfPlaceExistsPred4 L M W p κ ζ) (γ₀ : SL(2, ℤ)) (M' : Type)
      (_ : Field M') (_ : NumberField M') (_ : Algebra M M') (κ' : M' →+* ℂ) (ρ : M'),
      IsPrimitiveRoot ζ p ∧ κ.comp (algebraMap L M) = ι ∧ W.Δ ≠ 0 ∧ jInv W = j 0 ∧
      P.τ = γ₀ • τ 0 ∧ κ'.comp (algebraMap M M') = κ ∧
      (∀ c : ℕ, c = 0 ∨ c = 1728 → IsPrimeSpectrumZmodMemPred κ'.fieldRange p c) ∧
      κ' ρ = H (τ 1) ∧ ρ ≠ 0 ∧ AnalyticAt ℂ H (τ 1) ∧
      (∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
        R ψ (τ 0) (ofComplex z) = (discrMatrixDef (ofComplex z) - discrMatrixDef (τ 1)) ^ e * H z) ∧
      (∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
        AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
          (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1)) ∧
      e ≤ A / p := by
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have h0 : discrMatrixDef (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (map_ne_zero ι).2 (hτ 1).2.1
  have h1728 : discrMatrixDef (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1, ← map_ofNat ι 1728]
    exact ι.injective.ne (hτ 1).2.2.1
  obtain ⟨e, H, h_analytic_hyp_18, h_ne_zero_hyp_280, h_step_hyp_3308, hle, he⟩ :=
    complex_analytic_exists_of_matrix_det_lem hR h_step_hyp_52242 ψ hψ (τ 0) (τ 1) hmo h0 h1728
  obtain ⟨M, _, _, _, _, _, κ, ζ, W, P, γ₀, hκ, hζ, hΔ, hj, hP⟩ :=
    GaloisPrimeStruct ι p hp' (τ 0) (j 0) (hτ 0).1 (hτ 0).2.1 (hτ 0).2.2.1
  have h_log_height_hyp_50 : IsAlgebraic ℚ (H (τ 1)) := by
    refine artin_galois_prop_of_matrix_det_lem_14 hR ψ hψ (τ 0) (τ 1) h0 h1728 e hle H h_analytic_hyp_18.continuousAt h_step_hyp_3308
      ?_ ?_
    · rw [← (hτ 0).1]
      exact polynomial_rings_prop_lem_1644 ι (j 0)
    · rw [← (hτ 1).1]
      exact polynomial_rings_prop_lem_1644 ι (j 1)
  have hW := core_arithmetic_prop_lem_1950
  obtain ⟨S₀, h_step_hyp_44494, h_step_hyp_34272, h_eq_hyp_2056⟩ := zmod_mem_of_prime_lem hW.2.1 hW.2.2.1
    hW.2.2.2.2.2.1 core_arithmetic_eq_lem_4080 core_arithmetic_eq_lem_25612 core_arithmetic_ne_zero_lem_430 p
    (c := 0) (Or.inl rfl)
  obtain ⟨S₁, h_step_hyp_7980, h_step_hyp_36756, hS₁⟩ := zmod_mem_of_prime_lem hW.2.1 hW.2.2.1
    hW.2.2.2.2.2.1 core_arithmetic_eq_lem_4080 core_arithmetic_eq_lem_25612 core_arithmetic_ne_zero_lem_430 p
    (c := 1728) (Or.inr rfl)
  obtain ⟨M', _, _, _, κ', hκ', hS⟩ := ArtinGaloisStruct402 κ
    (insert (H (τ 1)) (S₀ ∪ S₁)) ((h_step_hyp_44494.union h_step_hyp_7980).insert _)
    (by
      rintro s (rfl | hs | hs)
      · exact h_log_height_hyp_50
      · exact h_step_hyp_34272 s hs
      · exact h_step_hyp_36756 s hs)
  obtain ⟨ρ, hρ⟩ := hS (Set.mem_insert _ _)
  have hmem : ∀ s ∈ S₀ ∪ S₁, s ∈ κ'.fieldRange := fun s hs =>
    RingHom.mem_fieldRange.2 (hS (Set.mem_insert_of_mem _ hs))
  refine ⟨e, H, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, κ, ζ,
    W, P, γ₀, M', inferInstance, inferInstance, inferInstance, κ', ρ, hζ, hκ, hΔ, hj, hP, hκ',
    ?_, hρ, ?_, h_analytic_hyp_18, h_step_hyp_3308, hle, he⟩
  · rintro c (rfl | rfl) γ k a b
    · exact ⟨hmem _ (Or.inl (h_eq_hyp_2056 γ k a b).1), hmem _ (Or.inl (h_eq_hyp_2056 γ k a b).2)⟩
    · exact ⟨hmem _ (Or.inr (hS₁ γ k a b).1), hmem _ (Or.inr (hS₁ γ k a b).2)⟩
  · rintro rfl
    exact h_ne_zero_hyp_280 (by rw [← hρ, map_zero])

end Corollaries.ConvexMeasureNs62
