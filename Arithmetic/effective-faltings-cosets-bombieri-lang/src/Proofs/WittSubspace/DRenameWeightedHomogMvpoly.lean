import Proofs.WittSubspace.DMatrixLinearEq
import Proofs.WittSubspace.DWeightedHomogIff
import Proofs.PolynomialRings.DPolynomialRingsEqPart8

noncomputable section
namespace Arithmetic2.D
open Polynomial

section Rename
variable {σ τ : Type}

theorem weighted_homog_prop_of_mvpoly_poly_lem_30 {R M : Type} [CommRing R] [AddCommMonoid M] {w : τ → M} {f : σ → τ}
    {φ : MvPolynomial σ R} {m : M} (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra coeff_ne_zero_of_val_lem
  apply hd
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  by_contra hu0
  exact coeff_ne_zero_of_val_lem (by rw [← hu, matrix_linear_eq_lem_7436]; exact h hu0)

end Rename

section Level
variable {K : Type} [Field K]

theorem mvpoly_poly_eq_of_inj_lem : Function.Injective fun j : Fin 3 => (j, (0 : Fin 2)) := fun _ _ e => congrArg Prod.fst e

theorem weighted_homog_eq_of_mvpoly_poly_lem_6 {a p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (complexAnalyticDef_128 a j : ℤ)) e) :
    (mvpolyPolyDef_518 K h).IsWeightedHomogeneous (fun v => (mvpolyPolyDef_388 a p v : ℤ)) e :=
  weighted_homog_prop_of_mvpoly_poly_lem_30 (f := fun j : Fin 3 => (j, (0 : Fin 2))) (by
    convert hh using 2 with j
    simp [mvpolyPolyDef_388])

theorem mvpoly_poly_deriv_eq_lem_238 (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (mvpolyPolyDef_518 K h) = mvpolyPolyDef_518 K (MvPolynomial.pderiv i h) :=
  MvPolynomial.pderiv_rename mvpoly_poly_eq_of_inj_lem i h

theorem mvpoly_poly_deriv_eq_zero_lem_34 (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (mvpolyPolyDef_518 K h) = 0 := by
  refine MvPolynomial.induction_on (motive := fun h => MvPolynomial.pderiv (i, (1 : Fin 2)) (mvpolyPolyDef_518 K h) = 0) h
    ?_ ?_ ?_
  · intro c
    simp [mvpolyPolyDef_518]
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, add_zero]
  · intro f j hf
    rw [map_mul, Derivation.leibniz, hf]
    simp [mvpolyPolyDef_518, MvPolynomial.pderiv_X]

theorem mvpoly_poly_deriv_eq_zero_lem_6 (p : ℕ) [CharP K p] (v : Fin 3 × Fin 2) (u : CoreArithmeticNs626 K) :
    MvPolynomial.pderiv v (u ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem mvpoly_poly_deriv_eq_lem_118 (p : ℕ) (h : MvPolynomial (Fin 3) K) : mvpolyPolyDerivDef_46 p K (mvpolyPolyDef_518 K h) = mvpolyPolyDef_518 K (MvPolynomial.pderiv 1 h) := by
  rw [mvpoly_poly_deriv_eq_lem_64, mvpoly_poly_deriv_eq_lem_238, mvpoly_poly_deriv_eq_zero_lem_34, mul_zero, sub_zero]

theorem mvpoly_poly_deriv_eq_lem_2 (p : ℕ) [CharP K p] (f C0 : MvPolynomial (Fin 3) K)
    (h_mvpoly_poly_hyp_58 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1) -
      f ^ (p - 1) * MvPolynomial.pderiv j f) :
    mvpolyPolyDerivDef_46 p K (∑ j, mvpolyPolyDef_518 K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) + mvpolyPolyDef_518 K C0) =
      -(mvpolyPolyDef_518 K f ^ (p - 1) * mvpolyPolyDerivDef_46 p K (mvpolyPolyDef_518 K f)) := by
  rw [mvpoly_poly_deriv_eq_lem_118, mvpoly_poly_deriv_eq_lem_64]
  simp only [map_add, Derivation.leibniz, mvpoly_poly_deriv_eq_lem_238, mvpoly_poly_deriv_eq_zero_lem_34, h_mvpoly_poly_hyp_58, map_pow,
    MvPolynomial.pderiv_X, Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, mvpoly_poly_deriv_eq_zero_lem_6]
  simp [mvpolyPolyDef_518]
  ring
end Level

section Point
variable {K : Type} [Field K]

theorem deriv_coeff_prop_lem {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have h := hG.hom (i + 1) hi
    have he : a * (N - (i + 1)) = a * (N - 1) - a * i := by
      rw [show N - (i + 1) = N - 1 - i by omega, Nat.mul_sub]
    rw [he] at h
    have hc : ((i : ArtinGaloisNs1316 K) + 1) = MvPolynomial.C ((i : K) + 1) := by
      rw [map_add, map_one, map_natCast]
    rw [hc]
    simpa using h.mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem deriv_coeff_eq_zero_lem_22 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) (i : ℕ)
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt, zero_mul]
  rw [hG.deg]
  by_contra h
  exact absurd hi (not_lt.2 (Nat.mul_le_mul_left a (by omega)))

theorem mvpoly_poly_eq_lem_548 {φ : MvPolynomial (Fin 2) K} {n : ℕ} (hφ : φ.IsHomogeneous n) {x0 : K}
    (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n := (polynomial_rings_eq_zero_lem_390 d).symm.trans (hφ (MvPolynomial.mem_support_iff.1 hd))
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

theorem mvpoly_poly_eq_of_coeff_lem {H : (ArtinGaloisNs1316 K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w) {x0 : K} (hx : x0 ≠ 0)
    (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (Polynomial.mem_support_iff.1 hi)
  have hw : x0 ^ w = x0 ^ (w - a * i) * x0 ^ (a * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [mvpoly_poly_eq_lem_548 hh hx, hw, mul_pow, ← pow_mul]
  ring

theorem mvpoly_poly_eq_lem_1526 (t0 : K) :
    (Polynomial.evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] := by
  refine MvPolynomial.ringHom_ext (fun c => by simp) fun i => ?_
  fin_cases i <;> simp

theorem mvpoly_poly_eq_lem_940 (Δ : ArtinGaloisNs1316 K) (t0 : K) : (mvpolyPolyDef_1364 Δ).eval t0 = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (mvpoly_poly_eq_lem_1526 t0) Δ

theorem mvpoly_poly_eq_lem_1040 (H : (ArtinGaloisNs1316 K)[X]) (t0 s0 : K) :
    linearRecurrenceDef_156 (mvpolyPolyCoeffDef_20 H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [linearRecurrenceDef_156, mvpolyPolyCoeffDef_20, Polynomial.eval_map, ← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂,
    mvpoly_poly_eq_lem_1526, Polynomial.coe_evalRingHom, Polynomial.eval_C]

theorem mvpoly_poly_eq_lem_218 (ξ : Fin 3 × Fin 2 → K) (H : (ArtinGaloisNs1316 K)[X]) :
    MvPolynomial.eval ξ (mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 H)) = H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [mvpolyPolyDef_518, MvPolynomial.eval_rename, mvpolyPolyMvpolyDef_416, Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.eval_rename]
    rw [show ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = ![ξ (0, 0), ξ (2, 0)] from by
      funext i; fin_cases i <;> rfl]
  · simp

theorem mvpoly_poly_deriv_eq_zero_lem_30 (c : ArtinGaloisNs1316 K) : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  refine MvPolynomial.induction_on (motive := fun c => MvPolynomial.pderiv (1 : Fin 3)
    (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0) c ?_ ?_ ?_
  · intro c
    simp
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, add_zero]
  · intro f j hf
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply]

theorem mvpoly_poly_deriv_eq_lem_266 (H : (ArtinGaloisNs1316 K)[X]) : MvPolynomial.pderiv (1 : Fin 3) (mvpolyPolyMvpolyDef_416 H) = mvpolyPolyMvpolyDef_416 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [mvpolyPolyMvpolyDef_416, Polynomial.eval₂_add, map_add, derivative_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [mvpolyPolyMvpolyDef_416, mvpolyPolyMvpolyDef_416, Polynomial.eval₂_monomial, derivative_monomial, Polynomial.eval₂_monomial, Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvpoly_poly_deriv_eq_zero_lem_30, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring
end Point

theorem witt_subspace_eq_lem_3194 : WittSubspaceNs190 := by
  intro p _ K _ _ a N IsNormExistsPred56 C0 b ξ h_step_hyp_58680 hhom h_step_hyp_49488 h_eq_hyp_5818
  obtain ⟨α, β, lam, hD⟩ := h_step_hyp_58680.data
  have hN : 1 ≤ N := by have := hD.N2; omega
  have log_height_abs_le_lem := mvpoly_poly_eq_lem_2126 (wittPrimeDef_28 (p := p) (K := K)) IsNormExistsPred56
  have hf : (MvPolynomial.map wittPrimeDef_28 (mvpolyPolyMvpolyDef_416 IsNormExistsPred56)).IsWeightedHomogeneous (fun j => (complexAnalyticDef_128 a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (weighted_homog_iff_of_mvpoly_poly_lem_8 _ _ _).2 fun d hd => hhom ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have h_step_hyp_52438 : wittMvpolyDef_14 p K IsNormExistsPred56 1 = ∑ j, mvpolyPolyDef_518 K (MvPolynomial.pderiv j (MvPolynomial.map wittPrimeDef_28 (mvpolyPolyMvpolyDef_416 IsNormExistsPred56)) ^ p) *
      MvPolynomial.X (j, 1) + mvpolyPolyDef_518 K C0 := h_step_hyp_58680.abelianHeightsDef_260
  have h1 : (complexAnalyticDef_128 a 1 : ℤ) = a := by simp [complexAnalyticDef_128]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← log_height_abs_le_lem, h_step_hyp_52438]
    exact mvpoly_poly_deriv_eq_lem_2 p _ C0 h_step_hyp_58680.discrDef_14
  · rw [← log_height_abs_le_lem, mvpoly_poly_deriv_eq_lem_118, ← weighted_homog_iff_of_mvpoly_poly_lem_8]
    have h := weighted_homog_eq_of_mvpoly_poly_lem_6 (p := p) (weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem hf 1)
    convert h using 1
    rw [h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN]
    ring
  · rw [← log_height_abs_le_lem, ← weighted_homog_iff_of_mvpoly_poly_lem_8]
    exact weighted_homog_eq_of_mvpoly_poly_lem_6 hf
  · rw [h_step_hyp_52438, ← weighted_homog_iff_of_mvpoly_poly_lem_8]
    refine MvPolynomial.IsWeightedHomogeneous.add (weighted_homog_sum_mem_of_mvpoly_poly_lem_4 _ _ fun j _ => ?_) ?_
    · have h := (weighted_homog_eq_of_mvpoly_poly_lem_6 (p := p) ((weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem hf j).pow p)).mul
        (MvPolynomial.isWeightedHomogeneous_X K (fun v => (mvpolyPolyDef_388 a p v : ℤ)) (j, 1))
      convert h using 1
      simp [mvpolyPolyDef_388]
      ring
    · exact weighted_homog_eq_of_mvpoly_poly_lem_6 ((weighted_homog_iff_of_mvpoly_poly_lem_8 _ _ _).2 h_step_hyp_58680.hom)
  · intro h0 hx hΔ
    have hG := hD.form
    have hxa : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ hx
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have polyCoeffSumDef_2 : ∀ i, (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)).coeff i ≠ 0 →
        ((IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)).coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have convexMeasureDef_912 : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      refine ⟨?_, Nat.mul_le_mul_left a convexMeasureDef_912⟩
      rw [← Nat.mul_sub]
      exact hG.hom i convexMeasureDef_912
    have h_step_hyp_41072 : ∀ i, (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))).coeff i ≠ 0 →
        ((derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧
          a * i ≤ a * (N - 1) :=
      fun i hi => ⟨deriv_coeff_prop_lem hG i, not_lt.1 fun h => hi (deriv_coeff_eq_zero_lem_22 hG i h)⟩
    have hat : linearRecurrenceDef_156 (mvpolyPolyCoeffDef_20 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [mvpoly_poly_eq_lem_218, hy, mvpoly_poly_eq_of_coeff_lem polyCoeffSumDef_2 hx] at h0
      rw [mvpoly_poly_eq_lem_1040]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (mvpolyPolyDef_1364 (tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [mvpoly_poly_eq_lem_940]
      rw [mvpoly_poly_eq_lem_548 h_eq_hyp_5818 hx] at hΔ
      exact right_ne_zero_of_mul hΔ
    refine ⟨hat, hd, ?_⟩
    rw [mvpoly_poly_deriv_eq_lem_118, mvpoly_poly_deriv_eq_lem_266, mvpoly_poly_eq_lem_218, hy, mvpoly_poly_eq_of_coeff_lem h_step_hyp_41072 hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← mvpoly_poly_eq_lem_1040, mvpolyPolyCoeffDef_20, ← Polynomial.derivative_map, ← mvpolyPolyCoeffDef_20]
    obtain ⟨q, hq⟩ := h_step_hyp_49488.hb
    have hE := congrArg (fun u : K[X][X] => linearRecurrenceDef_156 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [linearRecurrenceDef_156, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end Arithmetic2.D
