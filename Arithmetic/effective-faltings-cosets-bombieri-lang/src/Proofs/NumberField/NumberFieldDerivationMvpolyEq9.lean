module
public import Proofs.NumberField.NumberFieldMvpolyMatrix86

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

private theorem aux_sym_4266 {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : AuxNs455 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (aux_sym_10735 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (h_step_36913 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (aux_sym_10735 l))) (p : MvPolynomial (Fin (r + 1)) k) :
    e (aeval Z.ξ p) = algebraMap _ _ (aeval (fun l => w (aux_sym_10735 l)) p) := by
  rw [MvPolynomial.comp_aeval_apply]
  simp_rw [h_step_36913]
  exact (MvPolynomial.comp_aeval_apply (fun l => w (aux_sym_10735 l))
    (IsScalarTower.toAlgHom k (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) p).symm

theorem alg_hom_eq_of_number_field_mvpoly_lem_3 {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_17734 : Type}
    {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ) (o : Fin (r + 1)) (Z : AuxNs455 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (aux_sym_10735 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (h_step_3807 : Z.o = o)
    (h_step_36913 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (aux_sym_10735 l))) (ν : Fin Z.n ≃ T)
    (h_step_3931 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.aux_sym_198 ω a (Z.D s)) = algebraMap _ _ (aux_sym_7259 ω o w aux_sym_10735 a (ν s)) := by
  subst h_step_3807
  simp only [AuxNs455.aux_sym_198, aux_sym_7259, map_sum, map_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [aux_sym_4266 Z T w aux_sym_10735 e h_step_36913, h_step_3931 s _ _ (h_step_36913 l)]

theorem alg_hom_sum_eq_of_number_field_lem_3 {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_17734 : Type}
    {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ) (o : Fin (r + 1)) (Z : AuxNs455 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (aux_sym_10735 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (h_step_3807 : Z.o = o)
    (h_step_36913 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (aux_sym_10735 l))) (V : Derivation ℚ Z.K Z.K)
    (aux_sym_3048 : T → MvPowerSeries T F)
    (hV : ∀ (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V y) = algebraMap _ _ (∑ t, aux_sym_3048 t * MvPowerSeries.pderiv t Y)) (a : Fin ω.g) :
    e (Z.aux_sym_198 ω a V) = algebraMap _ _ (∑ t, aux_sym_3048 t * aux_sym_7259 ω o w aux_sym_10735 a t) := by
  subst h_step_3807
  simp only [AuxNs455.aux_sym_198, aux_sym_7259, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [aux_sym_4266 Z T w aux_sym_10735 e h_step_36913, hV _ _ (h_step_36913 l)]
  simp only [map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem alg_hom_eq_of_number_field_mvpoly_lem {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_17734 : Type}
    {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ) (o : Fin (r + 1)) (Z : AuxNs455 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (aux_sym_10735 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (h_step_3807 : Z.o = o)
    (h_step_36913 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (aux_sym_10735 l))) (ν : Fin Z.n ≃ T)
    (h_step_3931 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I : Fin Z.n → Fin ω.g) :
    e (Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω a (Z.D i)) I) = algebraMap _ _ (matrixDetDef_3 ω o w aux_sym_10735 ν I) := by
  simp only [AuxNs455.aux_sym_14, matrixDetDef_3, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp [alg_hom_eq_of_number_field_mvpoly_lem_3 ω o Z T w aux_sym_10735 e h_step_3807 h_step_36913 ν h_step_3931]

theorem alg_hom_eq_of_number_field_mvpoly_lem_4 {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_17734 : Type}
    {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ) (o : Fin (r + 1)) (Z : AuxNs455 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (aux_sym_10735 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (h_step_3807 : Z.o = o)
    (h_step_36913 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (aux_sym_10735 l))) (ν : Fin Z.n ≃ T)
    (h_step_3931 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (I₀ I : Fin Z.n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (matrixDetDef_3 ω o w aux_sym_10735 ν I₀) ≠ 0) :
    e (Z.aux_sym_177 ω I₀ I) = algebraMap _ _ (auxDef_1660 ω o w aux_sym_10735 ν I₀ I) := by
  have hinv : algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
      (matrixDetDef_3 ω o w aux_sym_10735 ν I₀)⁻¹ =
      (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
        (matrixDetDef_3 ω o w aux_sym_10735 ν I₀))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, MvPowerSeries.mul_inv_cancel _ h₀, map_one])
  rw [AuxNs455.aux_sym_177, map_div₀, alg_hom_eq_of_number_field_mvpoly_lem ω o Z T w aux_sym_10735 e h_step_3807 h_step_36913 ν h_step_3931,
    alg_hom_eq_of_number_field_mvpoly_lem ω o Z T w aux_sym_10735 e h_step_3807 h_step_36913 ν h_step_3931, auxDef_1660, map_mul, hinv, div_eq_mul_inv]

theorem mvpoly_sum_of_number_field_lem {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : AuxNs455 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (aux_sym_10735 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (h_step_36913 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (aux_sym_10735 l))) {d : ℕ} (h_step_10021 : ι)
    (hcov : ∀ i, i = h_step_10021 ∨ ∃ l, i = aux_sym_10735 l) (x : ι → F)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (h_step_9057 : w h_step_10021 = algebraMap F (MvPowerSeries T F) (x h_step_10021)) (V : Fin d → Derivation ℚ Z.K Z.K)
    (h_step_24890 : Fin d → T → MvPowerSeries T F)
    (hV : ∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V j y) = algebraMap _ _ (∑ t, h_step_24890 j t * MvPowerSeries.pderiv t Y))
    (hcomm : ∀ i j, ⁅V i, V j⁆ = 0) (i j : Fin d) (t : T) :
    ∑ t', h_step_24890 i t' * MvPowerSeries.pderiv t' (h_step_24890 j t) =
      ∑ t', h_step_24890 j t' * MvPowerSeries.pderiv t' (h_step_24890 i t) := by
  classical
  have hX : ∀ t' : T, MvPowerSeries.pderiv t' (w t) = if t' = t then 1 else 0 := by
    intro t'
    rw [h_step_41654 t, map_add, Derivation.map_algebraMap, zero_add]
    by_cases h : t' = t
    · subst h
      simp [MvPowerSeries.pderiv_X_self]
    · simp [h, MvPowerSeries.pderiv_X_of_ne (Ne.symm h)]
  rcases hcov t with h | ⟨l, hl⟩
  · have h1 := hX t
    rw [h, h_step_9057, Derivation.map_algebraMap] at h1
    simp at h1
  · have hy : e (Z.ξ l) = algebraMap _ _ (w t) := by rw [h_step_36913 l, ← hl]
    have h_step_17710 : ∀ j', e (V j' (Z.ξ l)) = algebraMap _ _ (h_step_24890 j' t) := fun j' => by
      rw [hV j' _ _ hy]
      simp [hX]
    have hc : V i (V j (Z.ξ l)) = V j (V i (Z.ξ l)) := by
      have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D (Z.ξ l)) (hcomm i j)
      simp only [Derivation.commutator_apply, Derivation.zero_apply] at h
      exact sub_eq_zero.mp h
    apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    rw [← hV i _ _ (h_step_17710 j), ← hV j _ _ (h_step_17710 i), hc]

end AuxNs3019.AuxNs4389
