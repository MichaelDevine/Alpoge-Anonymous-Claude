module
public import Proofs.AbelianHeights.CorollariesAbelianHeights154
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
public import Proofs.AbelianHeights.CorollariesMatrixNeZeroPart3
public import Proofs.ArtinGalois.CorollariesAbelianHeightsEq
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraph220
public import Proofs.CoreArithmetic.CorollariesHelpersZmodEq270

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

private lemma matrix_linear_eq_of_matrix_lem_248 {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

private lemma zmod_eq_lem_1190 {p : ℕ} (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
  rw [← matrix_linear_eq_of_matrix_lem_248, mul_inv_cancel]
  simp

private lemma zmod_eq_lem_534 {p : ℕ} (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
  rw [← matrix_linear_eq_of_matrix_lem_248, inv_mul_cancel]
  simp

private lemma val_le_of_prime_spectrum_lem_26 {K : Subfield ℂ} (v' : Valuation K ℝ≥0) {A : Subring ℂ}
    (hA : ∀ z ∈ A, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1) {y : ℂ} (hy : y ∈ K) (hint : IsIntegral A y) :
    v' ⟨y, hy⟩ ≤ 1 := by
  let f : A →+* v'.integer :=
    { toFun := fun z => ⟨⟨z, (hA z z.2).1⟩, (hA z z.2).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨Q, h_eq_hyp_5318, hQ⟩ := hint
  have hint' : IsIntegral v'.integer (⟨y, hy⟩ : K) := by
    refine ⟨Q.map f, h_eq_hyp_5318.map f, Subtype.val_injective ?_⟩
    change K.subtype (Polynomial.eval₂ (algebraMap v'.integer K) ⟨y, hy⟩ (Q.map f)) = K.subtype 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero]
    exact hQ
  exact (Valuation.integer.integers v').mem_of_integral hint'

end Helpers

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma abelian_heights_prop_lem_212 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma abelian_heights_eq_of_matrix_zmod_lem_12 {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : AbelianHeightsOrderNs e σ M) (k : Fin 3)
    (a : Fin 2 → ZMod p) : σ (zmodDef_116 e k a) = zmodDef_116 e k (M *ᵥ a) := by
  have hx : σ ((e a).xRep 0) = (e (M *ᵥ a)).xRep 0 := by
    rw [← hM a, abelian_heights_prop_lem_212]
  fin_cases k <;>
    simp [zmodDef_116, map_div₀, map_mul, map_add, map_pow, AlgEquiv.commutes, hx, map_ofNat]

end Torsion

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem abelian_heights_prop_of_prime_spectrum_prime_lem_22
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (h_eq_hyp_5290 : IsPrimeZmodNeZeroPred2) (val_fld_4384 : IsPrimeZmodEqPred12)
    (h_step_hyp_20798 : IsPrimeZmodExistsPred22) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (h_step_hyp_9322 : PolyIdealHasSumStruct2)
    (h_lt_hyp_898 : PolyIdealHasSumStruct)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0)
    (hj : v.valuation F (jInv W) ≤ 1) {c : ℕ} (hc : c = 0 ∨ c = 1728) {g : SL(2, ℤ)}
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) (schemes_curves_eq_lem_3492 : IsPrimeSpectrumPropPred2 ι w K hK v')
    (h_step_hyp_998 : IsPrimeSpectrumZmodMemPred K p c)
    (hg : IsPrimeSpectrumPropPred26 ι w p (IsPrimeSpectrumEqZeroPred c) P.τ (abelianHeightsDef_154 c) g K v') {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : IsInertiaAt w σ) (hM : AbelianHeightsOrderNs P.e σ M) :
    ∃ U : SL(2, ℤ), U • abelianHeightsDef_154 c = abelianHeightsDef_154 c ∧
      M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set k := IsPrimeSpectrumEqZeroPred c with hk
  set τ₀ := abelianHeightsDef_154 c with h_step_hyp_15398
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := g.1.map ((↑) : ℤ → ZMod p) with hG
  set ArtinGaloisNs1534 : Matrix (Fin 2) (Fin 2) (ZMod p) := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with h_step_hyp_31806
  have h_step_hyp_8310 : G * ArtinGaloisNs1534 = 1 := zmod_eq_lem_1190 g
  have h_zmod_eq_hyp_20 : ArtinGaloisNs1534 * G = 1 := zmod_eq_lem_534 g
  have h_ne_zero_hyp_952 : ∀ b, b ≠ 0 → ArtinGaloisNs1534 *ᵥ b ≠ 0 := by
    intro b hb h
    apply hb
    have := congrArg (G *ᵥ ·) h
    simp only [mulVec_mulVec, h_step_hyp_8310, one_mulVec, mulVec_zero] at this
    exact this
  have h_step_hyp_28838 : ∀ b, absZmodDef_24 k p b (g • τ₀) = absZmodDef_24 k p (ArtinGaloisNs1534 *ᵥ b) τ₀ := by
    intro b
    have h := h_mem_hyp_660 k p g (ArtinGaloisNs1534 *ᵥ b) τ₀
    rwa [mulVec_mulVec, h_step_hyp_8310, one_mulVec] at h
  have h_eq_hyp_7724 := abelian_heights_eq_of_matrix_zmod_lem_12 hM k
  have h_lt_hyp_1186 : ∀ a, a ≠ 0 → M *ᵥ a ≠ 0 := by
    intro a ha h0
    apply ha
    apply P.inj_eq_lem_460
    apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[F] L))
    rw [hM a, h0, map_zero, map_zero]
  have hι : ∀ a, a ≠ 0 → ι (zmodDef_116 P.e k a) = absZmodDef_24 k p a P.τ :=
    fun a ha => abelian_heights_eq_of_prime_zmod_lem_20 hΔ P k ha
  have hint : ∀ b, b ≠ 0 → w.valuation L (zmodDef_116 P.e k b) ≤ 1 := by
    intro b hb
    obtain ⟨h₁, h₂, hle, hlt⟩ := hg b hb
    set x := zmodDef_116 P.e k b with hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have e : (⟨ι x, hK x⟩ : K) = (⟨_, h₁⟩ - ⟨_, h₂⟩) + ⟨_, h₂⟩ := by
      rw [sub_add_cancel]
      exact Subtype.ext (hι b hb)
    have h1 : v' ⟨ι x, hK x⟩ ≤ 1 := by
      rw [e]
      exact (v'.map_add _ _).trans (max_le hlt.le hle)
    rw [schemes_curves_eq_lem_3492 x hx0, zpow_le_one_iff_right₀ one_lt_two, neg_nonpos] at h1
    unfold valPrimeSpectrumDef_6 at h1
    rw [neg_nonneg, ← WithZero.exp_le_exp, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx0),
      WithZero.exp_zero] at h1
    exact h1
  have h_eq_hyp_3334 : ∀ a, a ≠ 0 → ∀ (h₁ : absZmodDef_24 k p (M *ᵥ a) P.τ ∈ K) (h₂ : absZmodDef_24 k p a P.τ ∈ K),
      v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1 := by
    intro a ha h₁ h₂
    set x := zmodDef_116 P.e k (M *ᵥ a) - zmodDef_116 P.e k a with hx
    have e : (⟨_, h₁⟩ - ⟨_, h₂⟩ : K) = ⟨ι x, hK x⟩ :=
      Subtype.ext (by
        change _ - _ = ι x
        rw [hx, map_sub, hι a ha, hι _ (h_lt_hyp_1186 a ha)])
    rw [e]
    by_cases hx0 : x = 0
    · have : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx0])
      rw [this, map_zero]
      exact zero_lt_one
    have hlt : w.valuation L x < 1 := by
      have := hσ _ (hint a ha)
      rwa [h_eq_hyp_7724] at this
    rw [schemes_curves_eq_lem_3492 x hx0, zpow_lt_one_iff_right₀ one_lt_two, neg_neg_iff_pos]
    have abs_sum_le_lem_246 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
    have hl : WithZero.log (w.valuation L x) < 0 := by
      rwa [WithZero.log_lt_iff_lt_exp abs_sum_le_lem_246, WithZero.exp_zero]
    unfold valPrimeSpectrumDef_6
    omega
  have hcyc : ∀ z ∈ matrixZmodPrimeDef p, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
    have hle : matrixZmodPrimeDef p ≤ (v'.integer).map K.subtype := by
      rw [matrixZmodPrimeDef, Subring.closure_le, Set.singleton_subset_iff]
      have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
      have deriv_coeff_nat_deg_le_lem_6 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
        rw [← AddChar.map_nsmul_eq_pow]
        simp
      obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one deriv_coeff_nat_deg_le_lem_6
      refine ⟨⟨ι (ζ ^ i), hK _⟩, ?_, by simp [hi]⟩
      have h1 : (⟨ι (ζ ^ i), hK _⟩ : K) ^ p = 1 := by
        apply Subtype.ext
        simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
        rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, map_one]
      have h2 : v' ⟨ι (ζ ^ i), hK _⟩ ^ p = 1 := by rw [← map_pow, h1, map_one]
      have h3 : v' ⟨ι (ζ ^ i), hK _⟩ ≤ 1 := by
        by_contra h
        push Not at h
        exact (one_lt_pow₀ h hp0).ne' h2
      exact (Valuation.mem_integer_iff _ _).2 h3
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 (hle hz)
    exact ⟨y.2, hy⟩
  have h_step_hyp_16442 : v' ((6 * p : ℕ) : K) = 1 := by
    have hx0 : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ :=
      Subtype.ext (by
        show _ = ι _
        rw [map_natCast]
        norm_cast)
    have ho : valPrimeSpectrumDef_6 w ((6 * p : ℕ) : L) = 0 := by
      have : ((6 * p : ℕ) : L) = algebraMap F L (6 * p : F) := by
        rw [map_mul, map_natCast, map_ofNat]
        push_cast
        ring
      rw [this, abelian_heights_eq_of_prime_spectrum_lem_44 hwv, h_le_hyp_9886, mul_zero]
    rw [e, schemes_curves_eq_lem_3492 _ hx0, ho, neg_zero, zpow_zero]
  have hsep : ∀ a, a ≠ 0 → ∃ U ∈ combinatoricsGraphDef_220 c,
      ArtinGaloisNs1534 *ᵥ (M *ᵥ a) = (U.1.map ((↑) : ℤ → ZMod p)) *ᵥ (ArtinGaloisNs1534 *ᵥ a) := by
    intro a ha
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    obtain ⟨hne', m, hy⟩ := core_arithmetic_prop_of_prime_zmod_lem_24 h_step_hyp_9322 (h_ne_zero_hyp_952 a ha)
      (h_ne_zero_hyp_952 _ (h_lt_hyp_1186 a ha)) coeff_ne_zero_of_val_lem
    obtain ⟨h₁, h₂, -, h_step_hyp_8078⟩ := hg a ha
    obtain ⟨h₁', h₂', -, h_step_hyp_30262⟩ := hg (M *ᵥ a) (h_lt_hyp_1186 a ha)
    rw [← h_step_hyp_28838, ← h_step_hyp_28838] at hne' hy
    set D : K := ⟨_, h₂'⟩ - ⟨_, h₂⟩ with hD
    have hD0 : D ≠ 0 := fun h => hne' (by simpa [hD, sub_eq_zero] using congrArg Subtype.val h)
    have h_step_hyp_54958 : v' D < 1 := by
      have e : D = (⟨_, h₂'⟩ - ⟨_, h₁'⟩) + ((⟨_, h₁'⟩ - ⟨_, h₁⟩) + (⟨_, h₁⟩ - ⟨_, h₂⟩)) := by
        rw [hD]
        ring
      rw [e]
      refine v'.map_add_lt ?_ (v'.map_add_lt (h_eq_hyp_3334 a ha h₁' h₁) h_step_hyp_8078)
      rw [Valuation.map_sub_swap]
      exact h_step_hyp_30262
    set Y : K := ((6 * p : ℕ) : K) ^ m / D with hY
    have h_exists_hyp_348 : (Y : ℂ) = (6 * p : ℂ) ^ m /
        (absZmodDef_24 k p (M *ᵥ a) (g • τ₀) - absZmodDef_24 k p a (g • τ₀)) := by
      rw [hY, hD]
      push_cast
      rfl
    have h_step_hyp_41574 : v' Y ≤ 1 := by
      have := val_le_of_prime_spectrum_lem_26 v' hcyc Y.2 (by rw [h_exists_hyp_348]; exact hy)
      exact this
    have h_eq_hyp_2202 : Y * D = ((6 * p : ℕ) : K) ^ m := div_mul_cancel₀ _ hD0
    have zmodDef_48 := congrArg v' h_eq_hyp_2202
    rw [map_mul, map_pow, h_step_hyp_16442, one_pow] at zmodDef_48
    have hlt : v' Y * v' D < 1 :=
      calc v' Y * v' D ≤ 1 * v' D := mul_le_mul_left h_step_hyp_41574 _
        _ < 1 := by rwa [one_mul]
    exact hlt.ne zmodDef_48
  have hconj : ∀ U : SL(2, ℤ),
      (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) = G * U.1.map (↑) * ArtinGaloisNs1534 := by
    intro U
    rw [matrix_linear_eq_of_matrix_lem_248, matrix_linear_eq_of_matrix_lem_248]
  set μ := (combinatoricsGraphDef_220 c).image
    (fun U : SL(2, ℤ) => (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)) with hμ
  have hcard : μ.card ≤ 6 := Finset.card_image_le.trans (card_le_lem_674 c)
  obtain ⟨U', h_step_hyp_5290, hMU⟩ := h_step_hyp_9506 p μ M 1 (by omega) hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨_, Finset.mem_image_of_mem _ (combinatorics_graph_lt_lem_298 c), by simp [ha]⟩
    · obtain ⟨U, hU, h_step_hyp_40784⟩ := hsep a ha
      refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
      rw [one_mulVec, hconj, ← mulVec_mulVec, ← mulVec_mulVec, ← h_step_hyp_40784, mulVec_mulVec, h_step_hyp_8310,
        one_mulVec])
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 h_step_hyp_5290
  exact ⟨U, (combinatorics_graph_iff_lem_502 c U).2 hU, by rw [hMU, Matrix.mul_one]⟩

end Corollaries
