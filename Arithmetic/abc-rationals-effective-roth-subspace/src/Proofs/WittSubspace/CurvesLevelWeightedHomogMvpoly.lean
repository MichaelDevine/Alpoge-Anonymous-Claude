import Proofs.WittSubspace.CurvesMatrixLinearEq
import Proofs.WittSubspace.CurvesMvpolyPolyDeriv
import Proofs.WittSubspace.CurvesDerivCoeffEq
import Proofs.MatrixLinear.ExplicitBoundsPolynomialRingsEq

noncomputable section
namespace ExplicitBounds.Curves
open Polynomial

section Level
variable {K : Type} [Field K]

private theorem weighted_homog_prop_of_mvpoly_poly_lem_30 {σ τ R M : Type} [CommRing R] [AddCommMonoid M]
    {w : τ → M} {f : σ → τ} {φ : MvPolynomial σ R} {m : M}
    (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra coeff_ne_zero_of_val_lem
  refine hd (MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => ?_)
  by_contra hu0
  exact coeff_ne_zero_of_val_lem (by rw [← hu, matrix_linear_eq_lem_7436]; exact h hu0)

private theorem weighted_homog_eq_of_mvpoly_poly_lem_10 {a p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (wittSubspaceDef_870 a j : ℤ)) e) :
    (IsWittSubspaceLtPred K h).IsWeightedHomogeneous (fun v => (mvpolyPolyDef_1180 a p v : ℤ)) e := by
  have hw : (fun v => (mvpolyPolyDef_1180 a p v : ℤ)) ∘ (fun j : Fin 3 => (j, (0 : Fin 2))) =
      fun j => (wittSubspaceDef_870 a j : ℤ) := by
    funext j
    simp [mvpolyPolyDef_1180]
  exact weighted_homog_prop_of_mvpoly_poly_lem_30 (hw ▸ hh)

private theorem mvpoly_poly_deriv_eq_lem_254 (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (IsWittSubspaceLtPred K h) =
      IsWittSubspaceLtPred K (MvPolynomial.pderiv i h) := by
  unfold IsWittSubspaceLtPred
  exact MvPolynomial.pderiv_rename (f := fun j : Fin 3 => (j, (0 : Fin 2)))
    (fun _ _ e => congrArg Prod.fst e) i h

private theorem mvpoly_poly_deriv_eq_zero_lem_24 (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (IsWittSubspaceLtPred K h) = 0 := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [IsWittSubspaceLtPred]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf => simp [IsWittSubspaceLtPred, Derivation.leibniz, hf, MvPolynomial.pderiv_X] at hf ⊢

private theorem mvpoly_poly_deriv_eq_lem_236 (p : ℕ) (h : MvPolynomial (Fin 3) K) :
    wittMvpolyPolyDef_28 p K (IsWittSubspaceLtPred K h) = IsWittSubspaceLtPred K (MvPolynomial.pderiv 1 h) := by
  rw [mvpoly_poly_deriv_eq_lem_46, mvpoly_poly_deriv_eq_lem_254, mvpoly_poly_deriv_eq_zero_lem_24, mul_zero, sub_zero]

private theorem mvpoly_poly_deriv_eq_lem_18 (p : ℕ) [CharP K p] (f C0 : MvPolynomial (Fin 3) K)
    (h_mvpoly_poly_hyp_58 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1)
      - f ^ (p - 1) * MvPolynomial.pderiv j f) :
    wittMvpolyPolyDef_28 p K (∑ j, IsWittSubspaceLtPred K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) +
      IsWittSubspaceLtPred K C0) = -(IsWittSubspaceLtPred K f ^ (p - 1) * wittMvpolyPolyDef_28 p K (IsWittSubspaceLtPred K f)) := by
  have deriv_coeff_nat_deg_le_lem_6 (u : wittMvpolyDef_18 K) (v) : MvPolynomial.pderiv v (u ^ p) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [mvpoly_poly_deriv_eq_lem_236, mvpoly_poly_deriv_eq_lem_46]
  simp only [map_add, Derivation.leibniz, mvpoly_poly_deriv_eq_lem_254, mvpoly_poly_deriv_eq_zero_lem_24, h_mvpoly_poly_hyp_58,
    map_pow, MvPolynomial.pderiv_X, Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, deriv_coeff_nat_deg_le_lem_6]
  simp [IsWittSubspaceLtPred]
  ring

end Level

section Point
variable {K : Type} [Field K]

theorem deriv_coeff_eq_zero_lem_12 {a N : ℕ} {G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]}
    (hG : Arithmetic2.D.PolynomialRingsNs232 a N G) (i : ℕ)
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 :=
  deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 hG hi

private theorem mvpoly_poly_eq_lem_148 {φ : Arithmetic2.D.ArtinGaloisNs1316 K} {n : ℕ} (hφ : φ.IsHomogeneous n)
    {x0 : K} (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n :=
    (polynomial_rings_eq_zero_lem_390 d).symm.trans <| hφ <| MvPolynomial.mem_support_iff.1 hd
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

private theorem mvpoly_poly_eq_of_coeff_lem_2 {H : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w) {x0 : K}
    (hx : x0 ≠ 0) (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [eval₂_eq_sum, eval₂_eq_sum, sum_def, sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (mem_support_iff.1 hi)
  rw [mvpoly_poly_eq_lem_148 hh hx, ← Nat.sub_add_cancel hle, pow_add, mul_pow, ← pow_mul,
    Nat.add_sub_cancel]
  ring

private theorem mvpoly_poly_eq_lem_1638 (t0 : K) :
    (evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] :=
  MvPolynomial.ringHom_ext (fun c => by simp) fun i => by fin_cases i <;> simp

theorem mvpoly_poly_eq_lem_2486 (Δ : Arithmetic2.D.ArtinGaloisNs1316 K) (t0 : K) : (mvpolyPolyDef_348 Δ).eval t0
    = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (mvpoly_poly_eq_lem_1638 t0) Δ

private theorem mvpoly_poly_eq_lem_1144 (H : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]) (t0 s0 : K) :
    polynomialRingsDef_830 (mvpolyPolyDef_462 H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [polynomialRingsDef_830, mvpolyPolyDef_462, eval_map, ← coe_evalRingHom, hom_eval₂, mvpoly_poly_eq_lem_1638,
    coe_evalRingHom, eval_C]

private theorem mvpoly_poly_eq_lem_992 (ξ : Fin 3 × Fin 2 → K) (H : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]) :
    MvPolynomial.eval ξ (IsWittSubspaceLtPred K (mvpolyPolyMvpolyDef_146 H)) =
      H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [IsWittSubspaceLtPred, MvPolynomial.eval_rename, mvpolyPolyMvpolyDef_146, hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.eval_rename]
    rw [show (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2] = ![ξ (0, 0), ξ (2, 0)]
      from funext fun i => by fin_cases i <;> rfl]
  · simp

private theorem mvpoly_poly_deriv_eq_zero_lem_2 (c : Arithmetic2.D.ArtinGaloisNs1316 K) :
    MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf =>
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X]

private theorem mvpoly_poly_deriv_eq_lem_258 (H : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (mvpolyPolyMvpolyDef_146 H) = mvpolyPolyMvpolyDef_146 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [mvpolyPolyMvpolyDef_146, eval₂_add, map_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [mvpolyPolyMvpolyDef_146, mvpolyPolyMvpolyDef_146, eval₂_monomial, derivative_monomial, eval₂_monomial,
      Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvpoly_poly_deriv_eq_zero_lem_2, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring

end Point

theorem witt_subspace_prop_of_witt_mvpoly_lem_56 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {a N : ℕ}
    {IsNormExistsPred56 : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K} {b : K[X][X]}
    (hL : CoreArithmeticNs3270 p K a N IsNormExistsPred56 C0)
    (hw : (mvpolyPolyMvpolyDef_146 IsNormExistsPred56).IsWeightedHomogeneous (wittSubspaceDef_870 a) (a * N))
    (hA : DerivDerivIrredStruct p a N (mvpolyPolyDef_462 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))) b
      (mvpolyPolyMvpolyDef_50 C0)
      (mvpolyPolyDef_348 (Arithmetic2.D.tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8)) (derivative
        (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))))))
    (hΔ : (Arithmetic2.D.tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8)) (derivative (IsNormExistsPred56.map
      (MvPolynomial.map wittPrimeDef_8)))).IsHomogeneous (a * N * (N - 1)))
    (ξ : Fin 3 × Fin 2 → K) :
    wittMvpolyPolyDef_28 p K (wittMvpolyDef_42 p K IsNormExistsPred56 1) = -(IsWittSubspaceLtPred K (mvpolyPolyMvpolyDef_146 (IsNormExistsPred56.map
      (MvPolynomial.map wittPrimeDef_8))) ^ (p - 1) *
      wittMvpolyPolyDef_28 p K (IsWittSubspaceLtPred K (mvpolyPolyMvpolyDef_146 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))))) ∧
    (wittMvpolyPolyDef_28 p K (IsWittSubspaceLtPred K (mvpolyPolyMvpolyDef_146 (IsNormExistsPred56.map
      (MvPolynomial.map wittPrimeDef_8))))).IsWeightedHomogeneous
      (mvpolyPolyDef_1180 a p) (a * (N - 1)) ∧
    (IsWittSubspaceLtPred K (mvpolyPolyMvpolyDef_146 (IsNormExistsPred56.map
      (MvPolynomial.map wittPrimeDef_8)))).IsWeightedHomogeneous (mvpolyPolyDef_1180 a p) (a * N) ∧
    (wittMvpolyDef_42 p K IsNormExistsPred56 1).IsWeightedHomogeneous (mvpolyPolyDef_1180 a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (IsWittSubspaceLtPred K (mvpolyPolyMvpolyDef_146 (IsNormExistsPred56.map
      (MvPolynomial.map wittPrimeDef_8)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (Arithmetic2.D.tensor_liouville_le_lem_2 (IsNormExistsPred56.map
        (MvPolynomial.map wittPrimeDef_8)) (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))))
          ≠ 0 →
      polynomialRingsDef_830 (mvpolyPolyDef_462 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))) (ξ (2, 0) / ξ (0, 0)) (ξ
        (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (mvpolyPolyDef_348 (Arithmetic2.D.tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8)) (derivative
        (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))))).eval (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (wittMvpolyPolyDef_28 p K (IsWittSubspaceLtPred K (mvpolyPolyMvpolyDef_146 (IsNormExistsPred56.map
        (MvPolynomial.map wittPrimeDef_8))))) ≠ 0) := by
  set G := IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8)
  obtain ⟨_, _, _, hD⟩ := hL.prop_fld_1484
  have hN : 1 ≤ N := by have := hD.two_le; omega
  have hG := hD.val_fld_6656
  have log_height_abs_le_lem := mvpoly_poly_eq_lem_452 (wittPrimeDef_8 (p := p) (K := K)) IsNormExistsPred56
  have hf : (MvPolynomial.map wittPrimeDef_8 (mvpolyPolyMvpolyDef_146 IsNormExistsPred56)).IsWeightedHomogeneous
      (fun j => (wittSubspaceDef_870 a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (weighted_homog_iff_of_mvpoly_poly_lem_8 _ _ _).2 fun d hd => hw ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have val_fld_3716 : wittMvpolyDef_42 p K IsNormExistsPred56 1 = ∑ j, IsWittSubspaceLtPred K (MvPolynomial.pderiv j
      (MvPolynomial.map wittPrimeDef_8 (mvpolyPolyMvpolyDef_146 IsNormExistsPred56)) ^ p) * MvPolynomial.X (j, 1) +
      IsWittSubspaceLtPred K C0 := hL.val_fld_1032
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← log_height_abs_le_lem, val_fld_3716]
    exact mvpoly_poly_deriv_eq_lem_18 p _ C0 hL.mvpoly_poly_fld_8
  · rw [← log_height_abs_le_lem, mvpoly_poly_deriv_eq_lem_236, ← weighted_homog_iff_of_mvpoly_poly_lem_8]
    convert weighted_homog_eq_of_mvpoly_poly_lem_10 (p := p) (weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem hf 1) using 1
    simp [wittSubspaceDef_870, Nat.cast_sub hN]
    ring
  · rw [← log_height_abs_le_lem, ← weighted_homog_iff_of_mvpoly_poly_lem_8]
    exact weighted_homog_eq_of_mvpoly_poly_lem_10 hf
  · rw [val_fld_3716, ← weighted_homog_iff_of_mvpoly_poly_lem_8]
    refine (weighted_homog_sum_mem_of_mvpoly_poly_lem_4 _ _ fun j _ => ?_).add
      (weighted_homog_eq_of_mvpoly_poly_lem_10 ((weighted_homog_iff_of_mvpoly_poly_lem_8 _ _ _).2
        hL.weighted_homog_eq_lem_32))
    convert (weighted_homog_eq_of_mvpoly_poly_lem_10 (p := p)
      ((weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem hf j).pow p)).mul
      (MvPolynomial.isWeightedHomogeneous_X K (fun v => (mvpolyPolyDef_1180 a p v : ℤ)) (j, 1))
      using 1
    simp [mvpolyPolyDef_1180]
    ring
  · intro h0 hx h_step_hyp_15696
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have polyCoeffSumDef_2 : ∀ i, G.coeff i ≠ 0 → (G.coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have convexMeasureDef_912 : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      exact ⟨Nat.mul_sub a N i ▸ hG.hom i convexMeasureDef_912, Nat.mul_le_mul_left a convexMeasureDef_912⟩
    have h_step_hyp_41072 : ∀ i, (derivative G).coeff i ≠ 0 →
        ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧ a * i ≤ a * (N - 1) :=
      fun i hi => ⟨deriv_coeff_prop_of_mvpoly_poly_lem_2 hG i,
        not_lt.1 fun h => hi (deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 hG h)⟩
    have hat : polynomialRingsDef_830 (mvpolyPolyDef_462 G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [mvpoly_poly_eq_lem_992, hy, mvpoly_poly_eq_of_coeff_lem_2 polyCoeffSumDef_2 hx] at h0
      rw [mvpoly_poly_eq_lem_1144]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (mvpolyPolyDef_348 (Arithmetic2.D.tensor_liouville_le_lem_2 G (derivative G))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [mvpoly_poly_eq_lem_2486]
      rw [mvpoly_poly_eq_lem_148 hΔ hx] at h_step_hyp_15696
      exact right_ne_zero_of_mul h_step_hyp_15696
    refine ⟨hat, hd, ?_⟩
    rw [mvpoly_poly_deriv_eq_lem_236, mvpoly_poly_deriv_eq_lem_258, mvpoly_poly_eq_lem_992, hy,
      mvpoly_poly_eq_of_coeff_lem_2 h_step_hyp_41072 hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← mvpoly_poly_eq_lem_1144, mvpolyPolyDef_462, ← derivative_map, ← mvpolyPolyDef_462]
    obtain ⟨q, hq⟩ := hA.deriv_dvd_fld
    have hE := congrArg (fun u : K[X][X] => polynomialRingsDef_830 u (ξ (2, 0) / ξ (0, 0))
      (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [polynomialRingsDef_830, eval_sub, eval_mul, eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end ExplicitBounds.Curves
