import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionIdealNe40
import Proofs.ArtinGalois.DeductionIdealNormIdealPart3
import Proofs.WittSubspace.DeductionCardProdLt

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem ideal_eq_of_galois_lem_8 {E L : Type} [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] [IsGalois E L] {p : Ideal (𝓞 E)} (hp : p.IsMaximal) :
    ∃ P : Ideal (𝓞 L), P.IsMaximal ∧ P.under (𝓞 E) = p ∧ IsArithFrobAt (𝓞 E) (convexMeasureDef_12 E L p) P := by
  classical
  have := hp
  obtain ⟨P, h_step_hyp_1450, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral p (S := 𝓞 L)
  have := h_step_hyp_1450
  have : Finite ((𝓞 L) ⧸ P) := inferInstance
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 E) Gal(L/E) P
  have hex : ∃ σ : Gal(L/E), ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 E) = p ∧
      IsArithFrobAt (𝓞 E) σ Q := ⟨σ, P, h_step_hyp_1450, hPl.over.symm, hσ⟩
  obtain ⟨Q', h1, h2, h3⟩ := hex.choose_spec
  refine ⟨Q', h1, h2, ?_⟩
  rw [convexMeasureDef_12, dif_pos hex]
  exact h3

theorem ideal_norm_ideal_eq_of_galois_lem_4 {E L : Type} [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] [IsGalois E L] (ψ : Gal(L/E) →* ℂˣ) {Q : ℕ} (hQ : Q.Prime)
    {ζ : 𝓞 L} (hζ : ζ ^ Q = 1) {I : Ideal (𝓞 E)} (hI : I ≠ ⊥)
    (hIQ : IsCoprime I (Ideal.span {(Q : 𝓞 E)})) :
    ∃ g : Gal(L/E), idealIdealDef_26 E L ψ I = ψ g ∧ g • ζ = ζ ^ Ideal.absNorm I := by
  classical
  revert hI hIQ
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ I hu =>
    intro _ _
    rw [Ideal.isUnit_iff] at hu
    subst hu
    refine ⟨1, ?_, ?_⟩
    · rw [ideal_ne_lem_40, map_one, Units.val_one]
    · rw [Ideal.absNorm_top, pow_one, one_smul]
  | h₃ J p matrix_eq_zero_lem_168 hp ih =>
    intro _ hIQ
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpP : p.IsPrime := (Ideal.prime_iff_isPrime hp0).mp hp
    have matrix_linear_eq_lem_7668 : p.IsMaximal := hpP.isMaximal hp0
    have hpQ : IsCoprime p (Ideal.span {(Q : 𝓞 E)}) := hIQ.of_mul_left_left
    have h_le_hyp_6572 : IsCoprime J (Ideal.span {(Q : 𝓞 E)}) := hIQ.of_mul_left_right
    obtain ⟨g, hg1, hg2⟩ := ih matrix_eq_zero_lem_168 h_le_hyp_6572
    obtain ⟨P, h_step_hyp_1450, hPp, hfr⟩ := ideal_eq_of_galois_lem_8 (L := L) matrix_linear_eq_lem_7668
    have := h_step_hyp_1450
    have hQP : ((Q : ℕ) : 𝓞 L) ∉ P := by
      intro hmem
      have h1 : ((Q : ℕ) : 𝓞 E) ∈ p := by
        rw [← hPp, Ideal.mem_comap, map_natCast]
        exact hmem
      have h2 : Ideal.span {((Q : ℕ) : 𝓞 E)} ≤ p := (Ideal.span_singleton_le_iff_mem p).mpr h1
      rw [Ideal.isCoprime_iff_sup_eq] at hpQ
      apply matrix_linear_eq_lem_7668.ne_top
      rw [eq_top_iff, ← hpQ]
      exact sup_le le_rfl h2
    have hs := ideal_norm_ideal_eq_of_galois_lem (convexMeasureDef_12 E L p) P hfr hζ hQP
    rw [hPp] at hs
    refine ⟨convexMeasureDef_12 E L p * g, ?_, ?_⟩
    · rw [artin_galois_eq_of_ideal_lem_72 ψ hp0 matrix_eq_zero_lem_168, artin_galois_eq_of_ideal_lem_70 ψ matrix_linear_eq_lem_7668 hp0, hg1, map_mul, Units.val_mul]
    · rw [mul_smul, hg2, smul_pow', hs, map_mul, ← pow_mul]

theorem ideal_norm_ideal_eq_of_inf_place_lem_2 {E : Type} [Field E] [NumberField E] {Q : ℕ} {b : 𝓞 E}
    (hb : b ≠ 0) (hb1 : b - 1 ∈ Ideal.span {(Q : 𝓞 E)})
    (hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, 0 < embedding_of_isReal hw (b : E)) :
    ((Ideal.absNorm (Ideal.span {b}) : ℕ) : ZMod Q) = 1 := by
  classical
  have h1 : ((Algebra.norm ℤ b : ℤ) : ZMod Q) = 1 := by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hb1
    have hb' : b = 1 + Q • t := by
      rw [nsmul_eq_mul]
      linear_combination -ht
    rw [Algebra.norm_eq_matrix_det (RingOfIntegers.basis E), hb', map_add, map_one, map_nsmul]
    have h := RingHom.map_det (Int.castRingHom (ZMod Q))
      (1 + Q • Algebra.leftMulMatrix (RingOfIntegers.basis E) t)
    rw [Int.coe_castRingHom] at h
    refine h.trans ?_
    rw [map_add, map_one, map_nsmul]
    have h0 : Q • (Int.castRingHom (ZMod Q)).mapMatrix
        (Algebra.leftMulMatrix (RingOfIntegers.basis E) t) = 0 := by
      ext i j
      simp [nsmul_eq_mul]
    rw [h0, add_zero, Matrix.det_one]
  have h2 : 0 < Algebra.norm ℤ b := by
    have polynomial_rings_eq_lem_496 : (b : E) ≠ 0 := by
      intro h; exact hb (RingOfIntegers.coe_eq_zero_iff.mp h)
    have hq := witt_subspace_lt_of_inf_place_lem_2 (K := ℚ) polynomial_rings_eq_lem_496 hpos Rat.infinitePlace Rat.isReal_infinitePlace
    rw [← Algebra.coe_norm_int, map_intCast] at hq
    exact_mod_cast hq
  rw [Ideal.absNorm_span_singleton, ← Int.cast_natCast, Int.natAbs_of_nonneg h2.le, h1]

theorem artin_galois_prop_of_inf_place_lem_6 {L : Type} [Field L] [NumberField L] {Q : ℕ} (hQ : 2 < Q)
    {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ Q) (w : InfinitePlace L) : w.IsComplex := by
  by_contra hc
  rw [not_isComplex_iff_isReal] at hc
  have hf : Function.Injective ((embedding_of_isReal hc).comp (algebraMap (𝓞 L) L)) := by
    intro x y hxy
    exact RingOfIntegers.coe_injective ((embedding_of_isReal hc).injective hxy)
  have hx := hζ.map_of_injective hf
  set x := ((embedding_of_isReal hc).comp (algebraMap (𝓞 L) L)) ζ
  have hx1 : x ^ Q = 1 := hx.pow_eq_one
  have habs : |x| = 1 := by
    refine (pow_eq_one_iff_of_nonneg (abs_nonneg x) (show Q ≠ 0 by omega)).mp ?_
    rw [pow_abs, hx1, abs_one]
  have hx2 : x ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
  have hd := hx.dvd_of_pow_eq_one 2 hx2
  have := Nat.le_of_dvd (by norm_num) hd
  omega

end

end ArtinGaloisNs1706

end Deduction
