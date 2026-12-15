module
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyIdeal

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial TrivSqZeroExt

namespace PolynomialRingsNs738
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialRingsNs1094 ρ)
  {L : Type} [Field L] [Algebra k L]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R : Type} [CommRing R] [Algebra k R] {φ : MvPolynomial (Fin (r + 1)) k}
    {n : ℕ} (h : φ.IsHomogeneous n) (c : R) (x : Fin (r + 1) → R) : aeval (c • x) φ = c ^ n * aeval x φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 := h (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at IsPolyCoeffNatDegLePred6
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem deriv_sum_eq_of_mvpoly_poly_lem_74 {R : Type} [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun l => (inl (x l) + inr (y l) : DualNumber R)) p =
      inl (aeval x p) + inr (∑ l, y l * aeval x (pderiv l p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => ext <;> simp [algebraMap_eq_inl']
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext <;> simp [mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X]
    ext
    · simp
    · simp only [snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul, op_smul_eq_mul,
        Derivation.leibniz, pderiv_X, map_add, map_mul, aeval_X, Pi.single_apply, mul_add, Finset.sum_add_distrib]
      simp [Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, add_comm, mul_assoc]

theorem convex_measure_eq_lem_6258 {P : T.ArtinGaloisNs1088 L} {x : Fin (r + 1) → L} (h : T.ConvexMeasureNs74 P x) {u : L} (hu : u ≠ 0) : T.ConvexMeasureNs74 P (u • x) := by
  obtain ⟨j, hj, hP⟩ := h
  refine ⟨j, by simp [hj, hu], ?_⟩
  convert hP using 1
  ext l
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem polynomial_rings_exists_lem_134 {P : T.ArtinGaloisNs1088 L} {j : Fin (r + 1)} {v : Fin (r + 1) → L} (h : T.ArtinGaloisNs1958 P j v) : T.ConvexMeasureNs74 P v := by
  simpa using PolynomialRingsNs1918.polynomial_rings_prop_lem_562 T h one_ne_zero

theorem polynomial_rings_ne_zero_lem_196 {P : T.ArtinGaloisNs1088 L} {x y : Fin (r + 1) → L} (hx : T.ConvexMeasureNs74 P x) (hy : T.ConvexMeasureNs74 P y) :
    ∃ u : L, u ≠ 0 ∧ y = u • x := by
  obtain ⟨j, hj, h_step_hyp_54458⟩ := hx
  obtain ⟨i, hi, hPi⟩ := hy
  have h := T.prop_fld_2234 h_step_hyp_54458 hPi
  have hxi : x i ≠ 0 := by
    intro h0
    have := congrFun h j
    simp [h0, hj] at this
  refine ⟨y i / x i, div_ne_zero hi hxi, ?_⟩
  ext l
  have hl := congrFun h l
  simp only [Pi.smul_apply, smul_eq_mul] at hl ⊢
  rw [show x l = x j * ((x j)⁻¹ * x l) by field_simp, hl]
  field_simp

theorem polynomial_rings_eq_lem_6208 {P Q : T.ArtinGaloisNs1088 L} {x : Fin (r + 1) → L} (hP : T.ConvexMeasureNs74 P x) (hQ : T.ConvexMeasureNs74 Q x) : P = Q := by
  obtain ⟨j, hj, h_step_hyp_54458⟩ := hP
  exact T.ext h_step_hyp_54458 (PolynomialRingsNs1918.polynomial_rings_prop_lem_590 T hQ (T.schemes_curves_mem_lem_198 h_step_hyp_54458) hj)

variable {ω : PolynomialRingsNs1216 ρ}

theorem mvpoly_poly_ne_zero_lem_8 (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.ArtinGaloisNs1088 L) :
    ∃ (P' : ω.CoreArithmeticNs62 L) (x : Fin (r + 1) → L), P'.ConvexMeasureNs74 x ∧ T.ConvexMeasureNs74 P x := by
  obtain ⟨j, x, hx⟩ := T.cover P
  have h1 := T.matrix_linear_iff_lem_538 hx
  obtain ⟨P', hP'⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ h1.2 ⟨j, hΛ j, by simp [h1.1]⟩
  exact ⟨P', x, hP', polynomial_rings_exists_lem_134 T hx⟩

def toCoreArithmeticNs62 (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.ArtinGaloisNs1088 L) : ω.CoreArithmeticNs62 L :=
  (mvpoly_poly_ne_zero_lem_8 T hρ hΛ P).choose

theorem polynomial_rings_iff_lem_40 (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.ArtinGaloisNs1088 L) (x : Fin (r + 1) → L) :
    (toCoreArithmeticNs62 T hρ hΛ P).ConvexMeasureNs74 x ↔ T.ConvexMeasureNs74 P x := by
  obtain ⟨x₀, h1, h2⟩ := (mvpoly_poly_ne_zero_lem_8 T hρ hΛ P).choose_spec
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 h1 h
    exact convex_measure_eq_lem_6258 T h2 hu
  · obtain ⟨u, hu, rfl⟩ := polynomial_rings_ne_zero_lem_196 T h2 h
    exact h1.smul hu

theorem bij_prop_lem_30 (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.IsChart j) :
    Function.Bijective (toCoreArithmeticNs62 (L := L) T hρ hΛ) := by
  refine ⟨fun P Q hPQ => ?_, fun P' => ?_⟩
  · obtain ⟨x, h1, h2⟩ := (mvpoly_poly_ne_zero_lem_8 T hρ hΛ P).choose_spec
    have h3 : (toCoreArithmeticNs62 T hρ hΛ Q).ConvexMeasureNs74 x := hPQ ▸ h1
    exact polynomial_rings_eq_lem_6208 T h2 ((polynomial_rings_iff_lem_40 T hρ hΛ Q x).mp h3)
  · have hrep := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P'
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hrep.matrix_linear_ne_zero_lem_18
    have hj' : P'.1.rep j ≠ 0 := hj
    have core_arithmetic_eq_lem_15176 := hrep.smul (inv_ne_zero hj')
    obtain ⟨P, hP⟩ := T.schemes_curves_exists_lem_120 (hT j) (by simp [hj']) (core_arithmetic_eq_lem_15176.mvpoly_poly_iff_lem_6 hρ)
    refine ⟨P, PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext ((polynomial_rings_iff_lem_40 T hρ hΛ P _).mpr (polynomial_rings_exists_lem_134 T hP)) core_arithmetic_eq_lem_15176⟩

def polynomialRingsDef_796 (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.IsChart j) : T.ArtinGaloisNs1088 L ≃ ω.CoreArithmeticNs62 L :=
  Equiv.ofBijective _ (bij_prop_lem_30 T hρ hΛ hT)

theorem polynomial_rings_iff_lem_456 (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.IsChart j) (P : T.ArtinGaloisNs1088 L)
    (x : Fin (r + 1) → L) : (polynomialRingsDef_796 T hρ hΛ hT P).ConvexMeasureNs74 x ↔ T.ConvexMeasureNs74 P x :=
  polynomial_rings_iff_lem_40 T hρ hΛ P x

end PolynomialRingsNs738
end Corollaries.LogCotangent
