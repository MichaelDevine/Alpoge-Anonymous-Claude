import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.PolynomialRingsNs966ConvexMeasureNs2086

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1738

variable {K : Type} [Field K] [CharZero K]

def mvpolyPolyDef_16 : ℚ ≃+* (⊥ : IntermediateField ℚ K) :=
  (IntermediateField.botEquiv ℚ K).symm.toRingEquiv

theorem mvpoly_poly_prop_lem_344 {σ : Type} (T : σ → K) (c : MvPolynomial σ ℚ) :
    aeval T (MvPolynomial.mapEquiv σ (mvpolyPolyDef_16 (K := K)) c) = aeval T c := by
  rw [MvPolynomial.mapEquiv_apply]
  change eval₂ (algebraMap _ K) T (map _ c) = eval₂ (algebraMap ℚ K) T c
  rw [eval₂_map]
  congr 1

theorem mvpoly_poly_prop_lem_44 {σ : Type} (c : MvPolynomial σ (⊥ : IntermediateField ℚ K)) :
    ∃ c' : MvPolynomial σ ℚ, MvPolynomial.mapEquiv σ (mvpolyPolyDef_16 (K := K)) c' = c :=
  ⟨_, RingEquiv.apply_symm_apply _ c⟩

theorem matrix_linear_mem_lem_2212 {S : Set K} {x : K}
    (hx : x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S) : x ∈ Algebra.adjoin ℚ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 r.2
    have h : algebraMap (⊥ : IntermediateField ℚ K) K r = algebraMap ℚ K a := ha.symm
    rw [h]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem matrix_linear_mem_lem_2772 {S : Set K} {x : K} (hx : x ∈ Algebra.adjoin ℚ S) :
    x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply ℚ (⊥ : IntermediateField ℚ K) K]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {n : ℕ} (T : Fin n → K)
    (c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K)) :
    aeval T c ∈ Algebra.adjoin ℚ (Set.range T) := by
  apply matrix_linear_mem_lem_2212
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨c, rfl⟩

theorem polynomial_rings_prop_lem_1866 {R : Type} [CommRing R] [Algebra R K] (A : Subalgebra R K) {x : K}
    (hx : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : A))

def IsTensorLiouvilleEqPred10 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) : A₁ →+* A₂ where
  toFun a := ⟨a, h a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem matrix_linear_prop_lem_1936 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsIntegral A₁ x) : IsIntegral A₂ x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (IsTensorLiouvilleEqPred10 A₁ A₂ h), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem core_arithmetic_prop_lem_2166 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K]
    [Algebra R₂ K] (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsAlgebraic A₁ x) : IsAlgebraic A₂ x := by
  obtain ⟨p, hp0, hpx⟩ := hx
  have hf : Function.Injective (IsTensorLiouvilleEqPred10 A₁ A₂ h) := fun a b hab => by
    have h' := congrArg Subtype.val hab
    exact Subtype.ext h'
  refine ⟨p.map (IsTensorLiouvilleEqPred10 A₁ A₂ h), (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  exact hpx

theorem polynomial_rings_prop_lem_1808 {n : ℕ} {T : Fin n → K} (hT : IsTranscendenceBasis ℚ T) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T := by
  obtain ⟨hind, halg⟩ := isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.1 hT
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨?_, ?_⟩
  · refine algebraicIndependent_iff.2 fun p hp => ?_
    obtain ⟨c, rfl⟩ := mvpoly_poly_prop_lem_44 p
    rw [mvpoly_poly_prop_lem_344] at hp
    rw [algebraicIndependent_iff.1 hind c hp, map_zero]
  · exact ⟨fun x => core_arithmetic_prop_lem_2166 _ _ (fun y hy => matrix_linear_mem_lem_2772 hy)
      (halg.isAlgebraic x)⟩

theorem matrix_linear_prop_lem_34 {ι : Type} [Fintype ι] (y : ι → K)
    (hy : IntermediateField.adjoin ℚ (Set.range y) = ⊤) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  classical
  refine ⟨Finset.univ.image y, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
    eq_top_iff, ← hy]
  exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right

theorem val_mem_lem_76 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {x : K}
    (h1 : v x ≤ 1) (h2 : v x⁻¹ ≤ 1) (hx : x ≠ 0) : v x = 1 := by
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have h : v (x * x⁻¹) < 1 := by
    rw [map_mul]
    calc v x * v x⁻¹ ≤ v x * 1 := mul_le_mul_right h2 _
      _ < 1 := by rwa [mul_one]
  rw [mul_inv_cancel₀ hx, map_one] at h
  exact lt_irrefl _ h

theorem det_card_mem_of_submodule_matrix_lem {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => h _ _) _

theorem clear {n : ℕ} (T : Fin n → K) (q : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K))
    (hq : Prime q) (R : Subalgebra ℚ K)
    (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K),
      ¬ q ∣ b ∧ x * aeval T b = aeval T a)
    (x : K) (hx : IsIntegral R x) :
    ∃ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K), ¬ q ∣ c ∧
      IsIntegral (Algebra.adjoin ℚ (Set.range T)) (aeval T c * x) := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  choose A AbelianHeightsNs314 h_step_hyp_16512 hAB using fun k => (hR (p.coeff k : K)).1 (p.coeff k).2
  obtain ⟨N, hN⟩ : ∃ N, p.natDegree = N := ⟨_, rfl⟩
  refine ⟨∏ k ∈ Finset.range (N + 1), AbelianHeightsNs314 k, ?_, ?_⟩
  · rw [hq.dvd_finsetProd_iff]
    rintro ⟨k, -, hk⟩
    exact h_step_hyp_16512 k hk
  set c := ∏ k ∈ Finset.range (N + 1), AbelianHeightsNs314 k with h_step_hyp_53444
  have hcR : aeval T c ∈ R := (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
  set s : R := ⟨aeval T c, hcR⟩
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap R K) (s := s) hpx
  have h_step_hyp_18768 : ((p.scaleRoots s).map (algebraMap R K)).Monic :=
    ((Polynomial.monic_scaleRoots_iff s).2 hp).map _
  have hlift : (p.scaleRoots s).map (algebraMap R K) ∈
      Polynomial.lifts (algebraMap (Algebra.adjoin ℚ (Set.range T)) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, map_mul, map_pow, hN]
    suffices h : (p.coeff k : K) * aeval T c ^ (N - k) ∈ Algebra.adjoin ℚ (Set.range T) from
      ⟨⟨_, h⟩, rfl⟩
    rcases lt_trichotomy k N with hk | hk | hk
    · have hsplit : (p.coeff k : K) * aeval T c =
          aeval T (A k * ∏ j ∈ (Finset.range (N + 1)).erase k, AbelianHeightsNs314 j) := by
        have hc : c = AbelianHeightsNs314 k * ∏ j ∈ (Finset.range (N + 1)).erase k, AbelianHeightsNs314 j :=
          (Finset.mul_prod_erase _ _ (Finset.mem_range.2 (by omega))).symm
        rw [hc, map_mul, ← mul_assoc, hAB k, map_mul]
      obtain ⟨e, he⟩ : ∃ e, N - k = e + 1 := ⟨N - k - 1, by omega⟩
      rw [he, pow_succ', ← mul_assoc, hsplit]
      exact mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 T _) (pow_mem (artin_galois_mem_of_mvpoly_poly_lem_90 T c) e)
    · rw [hk, Nat.sub_self, pow_zero, mul_one, ← hN, hp.coeff_natDegree]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  obtain ⟨Q, hQ, -, h_eq_hyp_5318⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift h_step_hyp_18768
  refine ⟨Q, h_eq_hyp_5318, ?_⟩
  rw [← Polynomial.eval_map, hQ, Polynomial.eval_map]
  exact witt_subspace_prop_of_mvpoly_poly_lem_138

end PolynomialRingsNs1738

theorem PolynomialRingsNs1738 : WittSubspaceNs1030 := by
  intro h_eq_hyp_7458 hPL G h_step_hyp_53834 g d X matrix_linear_le_lem_2438
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_le_hyp_1604⟩ := h_step_hyp_53834 g d X matrix_linear_le_lem_2438
  refine ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, fun m f hf => ?_⟩
  by_contra hρ
  have h_step_hyp_44922 := _root_.Arithmetic2.MilnorWood.PolynomialRingsNs966.PolynomialRingsNs1738.polynomial_rings_prop_lem_1808 X.basis
  obtain ⟨q, v, R, B, e, hq, h_val_lt_hyp_10, h_le_hyp_120, hR, hB, -, h_step_hyp_31994, hunit⟩ :=
    h_eq_hyp_7458 X.K ⊥ (_root_.Arithmetic2.MilnorWood.PolynomialRingsNs966.PolynomialRingsNs1738.matrix_linear_prop_lem_34 X.y X.top) X.n X.τ h_step_hyp_44922 _
      (fun h => hρ (_root_.Arithmetic2.MilnorWood.PolynomialRingsNs966.PolynomialRingsNs1738.matrix_linear_prop_lem_1936 _ _
        (fun x hx =>
          _root_.Arithmetic2.MilnorWood.PolynomialRingsNs966.PolynomialRingsNs1738.matrix_linear_mem_lem_2212 hx) h))
  obtain ⟨q', rfl⟩ := _root_.Arithmetic2.MilnorWood.PolynomialRingsNs966.PolynomialRingsNs1738.mvpoly_poly_prop_lem_44 q
  have hq' : Prime q' := (MulEquiv.prime_iff (MvPolynomial.mapEquiv (Fin X.n)
    (_root_.Arithmetic2.MilnorWood.PolynomialRingsNs966.PolynomialRingsNs1738.mvpolyPolyDef_16 (K := X.K)))).1 hq
  set O := v.valuationSubring with h_step_hyp_53412
  have hE := v.isEquiv_valuation_valuationSubring
  have hmem : ∀ x, x ∈ O ↔ v x ≤ 1 := fun x => v.mem_valuationSubring_iff x
  have h_supp_mem_hyp_58 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
    h_step_hyp_31994 x ((hB x).2 (_root_.Arithmetic2.MilnorWood.PolynomialRingsNs966.PolynomialRingsNs1738.polynomial_rings_prop_lem_1866 R hx))
  have h_step_hyp_15378 : ∀ c : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K), aeval X.τ c ∈ R :=
    fun c => (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
  have h_step_hyp_41750 : ∀ c : MvPolynomial (Fin X.n) ℚ, v (aeval X.τ c) ≤ 1 := fun c => by
    rw [← _root_.Arithmetic2.MilnorWood.PolynomialRingsNs966.PolynomialRingsNs1738.mvpoly_poly_prop_lem_344]
    exact h_supp_mem_hyp_58 _ (h_step_hyp_15378 _)
  have h_step_hyp_4822 : ∀ c : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
      ¬ MvPolynomial.mapEquiv (Fin X.n)
        (_root_.Arithmetic2.MilnorWood.PolynomialRingsNs966.PolynomialRingsNs1738.mvpolyPolyDef_16 (K := X.K)) q' ∣ c →
      v (aeval X.τ c) = 1 := by
    intro c hc
    have coeff_ne_zero_of_val_lem : aeval X.τ c ≠ 0 := by
      intro h0
      apply hc
      rw [algebraicIndependent_iff.1 h_step_hyp_44922.1 c h0]
      exact dvd_zero _
    have hinv : (aeval X.τ c)⁻¹ ∈ R := (hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ coeff_ne_zero_of_val_lem]⟩
    exact _root_.Arithmetic2.MilnorWood.PolynomialRingsNs966.PolynomialRingsNs1738.val_mem_lem_76 v
      (h_supp_mem_hyp_58 _ (h_step_hyp_15378 c)) (h_supp_mem_hyp_58 _ hinv) coeff_ne_zero_of_val_lem
  have h_step_hyp_17356 : ∀ c : MvPolynomial (Fin X.n) ℚ, ¬ q' ∣ c → v (aeval X.τ c) = 1 := by
    intro c hc
    rw [← _root_.Arithmetic2.MilnorWood.PolynomialRingsNs966.PolynomialRingsNs1738.mvpoly_poly_prop_lem_344]
    exact h_step_hyp_4822 _ (by rwa [map_dvd_iff])
  have hcont : SchemesCurvesSchemeNs O X.τ := by
    refine ⟨fun r => (hmem _).2 ?_, fun j => (hmem _).2 ?_⟩
    · have h : (r : X.K) = aeval X.τ (MvPolynomial.C r) := by
        rw [aeval_C]
        exact (eq_ratCast (algebraMap ℚ X.K) r).symm
      rw [h]
      exact h_step_hyp_41750 _
    · have h : X.τ j = aeval X.τ (MvPolynomial.X j : MvPolynomial (Fin X.n) ℚ) :=
        (aeval_X _ _).symm
      rw [h]
      exact h_step_hyp_41750 _
  have h_val_hyp_248 : O.valuation (aeval X.τ q') < 1 := by
    rw [_root_.Arithmetic2.MilnorWood.PolynomialRingsNs966.PolynomialRingsNs1738.mvpoly_poly_prop_lem_344] at h_le_hyp_120
    exact hE.lt_one_iff_lt_one.1 h_le_hyp_120
  obtain ⟨log_height_le_lem_26, diff_on_diff_exists_lem_8⟩ := (hPL d X O).1 q' hq' hcont h_val_hyp_248
    (fun c hc => hE.eq_one_iff_eq_one.1 (h_step_hyp_17356 c hc))
  obtain ⟨u, hu, h_step_hyp_41426⟩ := hf O log_height_le_lem_26
  have hfv : v f ≤ v (matrixLinearDef_1496 X.D u) ^ m := by
    rw [← map_pow]
    refine hE.le_iff_le.2 ?_
    rw [map_pow]
    exact h_step_hyp_41426
  have h_ideal_hyp_20 : aeval X.τ H = aeval X.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) :=
    (MvPolynomial.aeval_map_algebraMap ℚ _ _).symm
  refine absurd h_val_lt_hyp_10 (not_lt.2 ?_)
  by_cases h_ne_zero_hyp_4 : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) H
  · obtain ⟨r, hr⟩ := h_ne_zero_hyp_4
    have h_le_hyp_4384 : v (aeval X.τ H) ≤ v (aeval X.τ q') := by
      rw [h_ideal_hyp_20, hr, map_mul, map_mul]
      exact mul_le_of_le_one_right' (h_step_hyp_41750 r)
    have hL : v (aeval X.τ q' * matrixLinearDef_1496 X.D u) ≤ 1 := (hmem _).1 (diff_on_diff_exists_lem_8 u)
    calc v (aeval X.τ H ^ m * f) = v (aeval X.τ H) ^ m * v f := by rw [map_mul, map_pow]
      _ ≤ v (aeval X.τ q') ^ m * v (matrixLinearDef_1496 X.D u) ^ m :=
          mul_le_mul' (pow_le_pow_left' h_le_hyp_4384 m) hfv
      _ = v (aeval X.τ q' * matrixLinearDef_1496 X.D u) ^ m := by rw [map_mul,   mul_pow]
      _ ≤ 1 := pow_le_one' hL m
  · have h_le_hyp_1782 : v (aeval X.τ H) = 1 := by
      rw [h_ideal_hyp_20]
      exact h_step_hyp_17356 _ h_ne_zero_hyp_4
    obtain ⟨h_step_hyp_58940, diff_deriv_eq_lem_12⟩ := h_le_hyp_1604 O hcont (hE.eq_one_iff_eq_one.1 h_le_hyp_1782)
    have h_mem_hyp_428 : ∀ x y, x ∈ O → v y = 1 → x / y ∈ O := fun x y hx hy => by
      rw [hmem, map_div₀, hy, div_one]
      exact (hmem _).1 hx
    have h_eq_hyp_322 : ∀ z ∈ B, v z = 1 → ∀ j, X.D j z / z ∈ O := by
      intro z hz matrix_linear_eq_lem_13028 j
      obtain ⟨c, hc, hint⟩ :=
        _root_.Arithmetic2.MilnorWood.PolynomialRingsNs966.PolynomialRingsNs1738.clear X.τ _ hq R hR z ((hB z).1 hz)
      have hc1 := h_step_hyp_4822 c hc
      have h_step_hyp_48008 : v (aeval X.τ c * z) = 1 := by rw [map_mul, hc1, matrix_linear_eq_lem_13028, one_mul]
      have h1 : X.D j (aeval X.τ c * z) ∈ O := diff_deriv_eq_lem_12 _ hint j
      have h2 : X.D j (aeval X.τ c) ∈ O :=
        diff_deriv_eq_lem_12 _ (_root_.Arithmetic2.MilnorWood.PolynomialRingsNs966.PolynomialRingsNs1738.polynomial_rings_prop_lem_1866 _
          (_root_.Arithmetic2.MilnorWood.PolynomialRingsNs966.PolynomialRingsNs1738.artin_galois_mem_of_mvpoly_poly_lem_90 X.τ c)) j
      have h_ne_zero_hyp_144 : aeval X.τ c ≠ 0 := fun h => by simp [h] at hc1
      have h_step_hyp_16570 : z ≠ 0 := fun h => by simp [h] at matrix_linear_eq_lem_13028
      have coreArithmeticDef_2274 : X.D j z / z =
          X.D j (aeval X.τ c * z) / (aeval X.τ c * z) - X.D j (aeval X.τ c) / aeval X.τ c := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        field_simp
        ring
      rw [coreArithmeticDef_2274]
      exact sub_mem (h_mem_hyp_428 _ _ h1 h_step_hyp_48008) (h_mem_hyp_428 _ _ h2 hc1)
    have hentry : ∀ j i, X.D j (u i) / u i ∈ O := by
      intro j i
      have hu1 : v (u i) = 1 := hE.eq_one_iff_eq_one.2 (hu h_step_hyp_58940 i)
      obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit (u i) hu1
      have h_step_hyp_9938 : b ≠ 0 := fun h => by simp [h] at hvb
      have hva : v a = 1 := by rw [← hab, map_mul, hu1, hvb, one_mul]
      have hane : a ≠ 0 := fun h => by simp [h] at hva
      have hy : u i = a / b := (eq_div_iff h_step_hyp_9938).2 hab
      have coreArithmeticDef_2274 : X.D j (u i) / u i = X.D j a / a - X.D j b / b := by
        rw [hy, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        field_simp
      rw [coreArithmeticDef_2274]
      exact sub_mem (h_eq_hyp_322 a ha hva j) (h_eq_hyp_322 b hb hvb j)
    have h_step_hyp_62280 : v (matrixLinearDef_1496 X.D u) ≤ 1 :=
      (hmem _).1 (_root_.Arithmetic2.MilnorWood.PolynomialRingsNs966.PolynomialRingsNs1738.det_card_mem_of_submodule_matrix_lem O _
        fun j i => hentry j i)
    calc v (aeval X.τ H ^ m * f) = v f := by rw [map_mul, map_pow, h_le_hyp_1782, one_pow, one_mul]
      _ ≤ v (matrixLinearDef_1496 X.D u) ^ m := hfv
      _ ≤ 1 := pow_le_one' h_step_hyp_62280 m

end Arithmetic2.MilnorWood.PolynomialRingsNs966
