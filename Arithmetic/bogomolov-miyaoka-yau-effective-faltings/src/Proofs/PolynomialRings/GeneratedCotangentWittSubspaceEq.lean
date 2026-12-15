module
public import Proofs.PolynomialRings.GeneratedCotangentSeriesArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

private theorem witt_subspace_eq_of_mvpoly_poly_lem_162 {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PolynomialRingsNs116 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (h_step_hyp_41830 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (wittSubspaceDef_1026 l))) (p : MvPolynomial (Fin (r + 1)) k) :
    e (aeval Z.ξ p) = algebraMap _ _ (aeval (fun l => w (wittSubspaceDef_1026 l)) p) := by
  rw [MvPolynomial.comp_aeval_apply]
  simp_rw [h_step_hyp_41830]
  exact (MvPolynomial.comp_aeval_apply (fun l => w (wittSubspaceDef_1026 l))
    (IsScalarTower.toAlgHom k (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) p).symm

theorem polynomial_rings_prop_of_mvpoly_poly_lem_646 {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_hyp_20042 : Type}
    {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ) (o : Fin (r + 1)) (Z : PolynomialRingsNs116 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (h_mem_hyp_336 : Z.o = o)
    (h_step_hyp_41830 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (wittSubspaceDef_1026 l))) (ν : Fin Z.n ≃ T)
    (h_mvpoly_poly_eq_hyp_4 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.sum_eq_lem_32 ω a (Z.D s)) = algebraMap _ _ (derivSumDef_6 ω o w wittSubspaceDef_1026 a (ν s)) := by
  subst h_mem_hyp_336
  simp only [PolynomialRingsNs116.sum_eq_lem_32, derivSumDef_6, map_sum, map_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [witt_subspace_eq_of_mvpoly_poly_lem_162 Z T w wittSubspaceDef_1026 e h_step_hyp_41830, h_mvpoly_poly_eq_hyp_4 s _ _ (h_step_hyp_41830 l)]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_350 {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_hyp_20042 : Type}
    {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ) (o : Fin (r + 1)) (Z : PolynomialRingsNs116 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (h_mem_hyp_336 : Z.o = o)
    (h_step_hyp_41830 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (wittSubspaceDef_1026 l))) (V : Derivation ℚ Z.K Z.K)
    (coreArithmeticDef_800 : T → MvPowerSeries T F)
    (hV : ∀ (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V y) = algebraMap _ _ (∑ t, coreArithmeticDef_800 t * MvPowerSeries.pderiv t Y)) (a : Fin ω.g) :
    e (Z.sum_eq_lem_32 ω a V) = algebraMap _ _ (∑ t, coreArithmeticDef_800 t * derivSumDef_6 ω o w wittSubspaceDef_1026 a t) := by
  subst h_mem_hyp_336
  simp only [PolynomialRingsNs116.sum_eq_lem_32, derivSumDef_6, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [witt_subspace_eq_of_mvpoly_poly_lem_162 Z T w wittSubspaceDef_1026 e h_step_hyp_41830, hV _ _ (h_step_hyp_41830 l)]
  simp only [map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem polynomial_rings_prop_of_mvpoly_poly_lem_46 {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_hyp_20042 : Type}
    {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ) (o : Fin (r + 1)) (Z : PolynomialRingsNs116 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (h_mem_hyp_336 : Z.o = o)
    (h_step_hyp_41830 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (wittSubspaceDef_1026 l))) (ν : Fin Z.n ≃ T)
    (h_mvpoly_poly_eq_hyp_4 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I : Fin Z.n → Fin ω.g) :
    e (Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω a (Z.D i)) I) = algebraMap _ _ (matrixDetDef_6 ω o w wittSubspaceDef_1026 ν I) := by
  simp only [PolynomialRingsNs116.mvpolyPolyMvpolyDef, matrixDetDef_6, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp [polynomial_rings_prop_of_mvpoly_poly_lem_646 ω o Z T w wittSubspaceDef_1026 e h_mem_hyp_336 h_step_hyp_41830 ν h_mvpoly_poly_eq_hyp_4]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_998 {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_hyp_20042 : Type}
    {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ) (o : Fin (r + 1)) (Z : PolynomialRingsNs116 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (h_mem_hyp_336 : Z.o = o)
    (h_step_hyp_41830 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (wittSubspaceDef_1026 l))) (ν : Fin Z.n ≃ T)
    (h_mvpoly_poly_eq_hyp_4 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (I₀ I : Fin Z.n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (matrixDetDef_6 ω o w wittSubspaceDef_1026 ν I₀) ≠ 0) :
    e (Z.artin_galois_eq_lem_56 ω I₀ I) = algebraMap _ _ (polynomialRingsDef_152 ω o w wittSubspaceDef_1026 ν I₀ I) := by
  have hinv : algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
      (matrixDetDef_6 ω o w wittSubspaceDef_1026 ν I₀)⁻¹ =
      (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
        (matrixDetDef_6 ω o w wittSubspaceDef_1026 ν I₀))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, MvPowerSeries.mul_inv_cancel _ h₀, map_one])
  rw [PolynomialRingsNs116.artin_galois_eq_lem_56, map_div₀, polynomial_rings_prop_of_mvpoly_poly_lem_46 ω o Z T w wittSubspaceDef_1026 e h_mem_hyp_336 h_step_hyp_41830 ν h_mvpoly_poly_eq_hyp_4,
    polynomial_rings_prop_of_mvpoly_poly_lem_46 ω o Z T w wittSubspaceDef_1026 e h_mem_hyp_336 h_step_hyp_41830 ν h_mvpoly_poly_eq_hyp_4, polynomialRingsDef_152, map_mul, hinv, div_eq_mul_inv]

theorem polynomial_rings_prop_lem_898 {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PolynomialRingsNs116 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (h_step_hyp_41830 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (wittSubspaceDef_1026 l))) {d : ℕ} (h_step_hyp_11416 : ι)
    (hcov : ∀ i, i = h_step_hyp_11416 ∨ ∃ l, i = wittSubspaceDef_1026 l) (x : ι → F)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (h_step_hyp_10294 : w h_step_hyp_11416 = algebraMap F (MvPowerSeries T F) (x h_step_hyp_11416)) (V : Fin d → Derivation ℚ Z.K Z.K)
    (h_le_hyp_6934 : Fin d → T → MvPowerSeries T F)
    (hV : ∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V j y) = algebraMap _ _ (∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t Y))
    (hcomm : ∀ i j, ⁅V i, V j⁆ = 0) (i j : Fin d) (t : T) :
    ∑ t', h_le_hyp_6934 i t' * MvPowerSeries.pderiv t' (h_le_hyp_6934 j t) =
      ∑ t', h_le_hyp_6934 j t' * MvPowerSeries.pderiv t' (h_le_hyp_6934 i t) := by
  classical
  have hX : ∀ t' : T, MvPowerSeries.pderiv t' (w t) = if t' = t then 1 else 0 := by
    intro t'
    rw [h_mem_hyp_3222 t, map_add, Derivation.map_algebraMap, zero_add]
    by_cases h : t' = t
    · subst h
      simp [MvPowerSeries.pderiv_X_self]
    · simp [h, MvPowerSeries.pderiv_X_of_ne (Ne.symm h)]
  rcases hcov t with h | ⟨l, hl⟩
  · have h1 := hX t
    rw [h, h_step_hyp_10294, Derivation.map_algebraMap] at h1
    simp at h1
  · have hy : e (Z.ξ l) = algebraMap _ _ (w t) := by rw [h_step_hyp_41830 l, ← hl]
    have h_step_hyp_20016 : ∀ j', e (V j' (Z.ξ l)) = algebraMap _ _ (h_le_hyp_6934 j' t) := fun j' => by
      rw [hV j' _ _ hy]
      simp [hX]
    have hc : V i (V j (Z.ξ l)) = V j (V i (Z.ξ l)) := by
      have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D (Z.ξ l)) (hcomm i j)
      simp only [Derivation.commutator_apply, Derivation.zero_apply] at h
      exact sub_eq_zero.mp h
    apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    rw [← hV i _ _ (h_step_hyp_20016 j), ← hV j _ _ (h_step_hyp_20016 i), hc]

end Corollaries.GeneratedCotangent
