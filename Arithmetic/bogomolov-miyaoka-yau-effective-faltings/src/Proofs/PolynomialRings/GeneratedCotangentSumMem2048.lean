module
public import Proofs.PolynomialRings.GeneratedCotangentSeriesArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent

variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PolynomialRingsNs116 k r) {h_step_hyp_20042 : Type}
  {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ)

private theorem sum_mem_lem_2048 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {m : Type*} (s : Finset m) (δ : m → Derivation R A A) (y : A) :
    (∑ i ∈ s, δ i) y = ∑ i ∈ s, δ i y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

theorem PolynomialRingsNs116.sum_eq_lem_318 {m : Type} [Fintype m] (a : Fin ω.g) (u : m → Z.K)
    (δ : m → Derivation ℚ Z.K Z.K) :
    Z.sum_eq_lem_32 ω a (∑ i, u i • δ i) = ∑ i, u i * Z.sum_eq_lem_32 ω a (δ i) := by
  simp only [PolynomialRingsNs116.sum_eq_lem_32, sum_mem_lem_2048, Derivation.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

variable {o : Fin (r + 1)} {ι F : Type} [Field F] [Algebra k F] {T : Type} [Fintype T]
  {w : ι → MvPowerSeries T F} {wittSubspaceDef_1026 : Fin (r + 1) → ι}
  {e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)} {m : Type} [Fintype m]

theorem deriv_sum_eq_lem_32 {δ : m → Derivation ℚ Z.K Z.K} {b : m → T → MvPowerSeries T F}
    (hδ : ∀ i (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (δ i y) = algebraMap _ _ (∑ t, b i t * MvPowerSeries.pderiv t Y))
    {u : m → Z.K} {U : m → MvPowerSeries T F} (hu : ∀ i, e (u i) = algebraMap _ _ (U i))
    {y : Z.K} {Y : MvPowerSeries T F} (hy : e y = algebraMap _ _ Y) :
    e ((∑ i, u i • δ i) y) =
      algebraMap _ _ (∑ t, (∑ i, U i * b i t) * MvPowerSeries.pderiv t Y) := by
  have key : ∀ i, e ((u i • δ i) y) =
      algebraMap _ _ (U i * ∑ t, b i t * MvPowerSeries.pderiv t Y) := by
    intro i
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, hu, hδ i y Y hy, map_mul]
  rw [sum_mem_lem_2048, map_sum]
  simp_rw [key]
  rw [← map_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem sum_eq_lem_1814 {δ : m → Derivation ℚ Z.K Z.K} {b : m → T → MvPowerSeries T F}
    (hδ : ∀ i a, e (Z.sum_eq_lem_32 ω a (δ i)) = algebraMap _ _ (∑ t, b i t * derivSumDef_6 ω o w wittSubspaceDef_1026 a t))
    {u : m → Z.K} {U : m → MvPowerSeries T F} (hu : ∀ i, e (u i) = algebraMap _ _ (U i))
    (a : Fin ω.g) :
    e (Z.sum_eq_lem_32 ω a (∑ i, u i • δ i)) =
      algebraMap _ _ (∑ t, (∑ i, U i * b i t) * derivSumDef_6 ω o w wittSubspaceDef_1026 a t) := by
  have key : ∀ i, e (u i * Z.sum_eq_lem_32 ω a (δ i)) =
      algebraMap _ _ (U i * ∑ t, b i t * derivSumDef_6 ω o w wittSubspaceDef_1026 a t) := by
    intro i
    rw [map_mul, hu, hδ, map_mul]
  rw [PolynomialRingsNs116.sum_eq_lem_318, map_sum]
  simp_rw [key]
  rw [← map_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

variable [DecidableEq T] {ν : Fin Z.n ≃ T}

theorem deriv_sum_eq_lem_12
    (h_mvpoly_poly_eq_hyp_4 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (s : Fin Z.n) {y : Z.K} {Y : MvPowerSeries T F} (hy : e y = algebraMap _ _ Y) :
    e (Z.D s y) =
      algebraMap _ _ (∑ t, (if t = ν s then 1 else 0) * MvPowerSeries.pderiv t Y) := by
  rw [h_mvpoly_poly_eq_hyp_4 s y Y hy]
  simp [ite_mul]

theorem sum_eq_lem_1316
    (sumDef_264 : ∀ a s, e (Z.sum_eq_lem_32 ω a (Z.D s)) = algebraMap _ _ (derivSumDef_6 ω o w wittSubspaceDef_1026 a (ν s)))
    (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.sum_eq_lem_32 ω a (Z.D s)) =
      algebraMap _ _ (∑ t, (if t = ν s then 1 else 0) * derivSumDef_6 ω o w wittSubspaceDef_1026 a t) := by
  rw [sumDef_264 a s]
  simp [ite_mul]

end Corollaries.GeneratedCotangent
