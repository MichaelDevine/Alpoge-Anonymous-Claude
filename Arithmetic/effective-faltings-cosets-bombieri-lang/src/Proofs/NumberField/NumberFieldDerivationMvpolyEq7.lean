module
public import Proofs.NumberField.NumberFieldMvpolyMatrix86

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389

variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : AuxNs455 k r) {h_step_17734 : Type}
  {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ)

private theorem sum_eq_of_derivation_finset_lem_17 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {m : Type*} (s : Finset m) (δ : m → Derivation R A A) (y : A) :
    (∑ i ∈ s, δ i) y = ∑ i ∈ s, δ i y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

theorem AuxNs455.sum_eq_of_derivation_lem_2 {m : Type} [Fintype m] (a : Fin ω.g) (u : m → Z.K)
    (δ : m → Derivation ℚ Z.K Z.K) :
    Z.aux_sym_198 ω a (∑ i, u i • δ i) = ∑ i, u i * Z.aux_sym_198 ω a (δ i) := by
  simp only [AuxNs455.aux_sym_198, sum_eq_of_derivation_finset_lem_17, Derivation.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

variable {o : Fin (r + 1)} {ι F : Type} [Field F] [Algebra k F] {T : Type} [Fintype T]
  {w : ι → MvPowerSeries T F} {aux_sym_10735 : Fin (r + 1) → ι}
  {e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)} {m : Type} [Fintype m]

theorem mvpoly_alg_hom_of_derivation_lem_2 {δ : m → Derivation ℚ Z.K Z.K} {b : m → T → MvPowerSeries T F}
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
  rw [sum_eq_of_derivation_finset_lem_17, map_sum]
  simp_rw [key]
  rw [← map_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem alg_hom_sum_of_derivation_lem_3 {δ : m → Derivation ℚ Z.K Z.K} {b : m → T → MvPowerSeries T F}
    (hδ : ∀ i a, e (Z.aux_sym_198 ω a (δ i)) = algebraMap _ _ (∑ t, b i t * aux_sym_7259 ω o w aux_sym_10735 a t))
    {u : m → Z.K} {U : m → MvPowerSeries T F} (hu : ∀ i, e (u i) = algebraMap _ _ (U i))
    (a : Fin ω.g) :
    e (Z.aux_sym_198 ω a (∑ i, u i • δ i)) =
      algebraMap _ _ (∑ t, (∑ i, U i * b i t) * aux_sym_7259 ω o w aux_sym_10735 a t) := by
  have key : ∀ i, e (u i * Z.aux_sym_198 ω a (δ i)) =
      algebraMap _ _ (U i * ∑ t, b i t * aux_sym_7259 ω o w aux_sym_10735 a t) := by
    intro i
    rw [map_mul, hu, hδ, map_mul]
  rw [AuxNs455.sum_eq_of_derivation_lem_2, map_sum]
  simp_rw [key]
  rw [← map_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

variable [DecidableEq T] {ν : Fin Z.n ≃ T}

theorem mvpoly_alg_hom_eq_lem_11
    (h_step_3931 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (s : Fin Z.n) {y : Z.K} {Y : MvPowerSeries T F} (hy : e y = algebraMap _ _ Y) :
    e (Z.D s y) =
      algebraMap _ _ (∑ t, (if t = ν s then 1 else 0) * MvPowerSeries.pderiv t Y) := by
  rw [h_step_3931 s y Y hy]
  simp [ite_mul]

theorem alg_hom_sum_eq_lem_5
    (aux_sym_4336 : ∀ a s, e (Z.aux_sym_198 ω a (Z.D s)) = algebraMap _ _ (aux_sym_7259 ω o w aux_sym_10735 a (ν s)))
    (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.aux_sym_198 ω a (Z.D s)) =
      algebraMap _ _ (∑ t, (if t = ν s then 1 else 0) * aux_sym_7259 ω o w aux_sym_10735 a t) := by
  rw [aux_sym_4336 a s]
  simp [ite_mul]

end AuxNs3019.AuxNs4389
