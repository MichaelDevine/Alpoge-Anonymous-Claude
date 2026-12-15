import Proofs.LinearRecurrence.WittSubspaceNs1172PrimeSpectrumIdeal

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.ArtinGaloisNs896.WittSubspaceNs1172
open Matrix PureShimura.L PureShimura.LT PureShimura.LT.A.K PureShimura.PolynomialRingsNs606.R PureShimura.CoreArithmeticNs2568 Polynomial
open Algebra (adjoin)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open PolynomialRingsNs606.MatrixLinearNs1606 (ArtinGaloisNs42)
variable {D : PolynomialRingsNs280} {x : IsPolynomialRingsEqPred490 D.n ℝ} {η : CoreArithmeticNs1920 D.n ℚ} {V : MatrixLinearNs1520 D.n}

theorem matrix_det_separable_exists_lem {n : ℕ} (N : ℕ) (A : CoreArithmeticNs1920 n ℚ) : polynomial_rings_eq_of_matrix_lem_166 ((N : ℚ) • A) = (N : ℂ) • polynomial_rings_eq_of_matrix_lem_166 A := Matrix.ext fun _ _ => by simp [polynomial_rings_eq_of_matrix_lem_166]
theorem coeffAbsSumDef (hx : x ∈ D.X) (h : MatrixLinearNs2814 D.L η) (c : Commute (submoduleMatrixMatrixDef_2 η) (ad D.L ℝ x)) (u : η.det ≠ 0) : PolynomialRingsNs64 (polynomial_rings_eq_of_matrix_lem_166 η) ∧ ∀ N : ℕ,
    IsIntegral ℤ ((N : ℚ) • η) → ∃ f : ℤ[X], f.Monic ∧ f.natDegree ≤ D.n ∧ aeval ((N : ℚ) • η) f = 0 ∧
      (f.map (algebraMap ℤ ℂ)).Separable ∧ ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ N := by
  obtain ⟨d, s⟩ : PolynomialRingsNs64 (polynomial_rings_eq_of_matrix_lem_166 η) ∧ ∀ μ ∈ spectrum ℂ (polynomial_rings_eq_of_matrix_lem_166 η), ‖μ‖ = 1 := PolynomialRingsNs606.MatrixLinearNs1606.matrix_exists_lem_20 η ▸ prime_spectrum_ideal_norm_ideal_le_lem_2 (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 hx)) (by
    have := congrArg submoduleMatrixMatrixDef_2 (h.matrix_linear_mem_lem_2370 (mul_nonsing_inv η u.isUnit))
    rw [matrix_eq_lem_2850, matrix_eq_lem_2850, show submoduleMatrixMatrixDef_2 (matrix_linear_mem_lem_2370 D.L ℚ) = matrix_linear_mem_lem_2370 D.L ℝ from Matrix.ext fun _ _ => Rat.cast_intCast _] at this
    rw [matrixMatrixDef_250, mul_neg, neg_mul, mul_assoc, mul_assoc, matrixDef_210, ← ((Commute.one_right _).add_right ((c.pow_right 2).smul_right (2 : ℝ))).eq,
      ← mul_assoc, ← mul_assoc]
    exact congrArg (fun M => -(M * _)) this)
  refine ⟨d, fun N i => ((separable_nat_deg_exists_lem (matrix_det_separable_exists_lem N η ▸ d.convexMeasureDef_16 (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _))).2 i).imp
    fun f a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, fun z t => ?_⟩⟩
  obtain ⟨w, polynomial_rings_lt_lem_158, p, χ, q⟩ := matrix_linear_eq_of_submodule_lem_138 ((Commute.refl (polynomial_rings_eq_of_matrix_lem_166 η)).smul_left (N : ℂ)) (matrix_det_separable_exists_lem N η ▸ a.2.2.2.2 z t)
  rw [smul_mulVec, q, smul_smul] at p
  rw [← smul_left_injective ℂ polynomial_rings_lt_lem_158 p, norm_mul, s χ (combinatorics_graph_iff_lem_154.2 ⟨w, polynomial_rings_lt_lem_158, q⟩), mul_one, Complex.norm_natCast]

theorem ideal_mem_of_mvpoly_poly_lem_26 (prod_eq_of_matrix_sum_lem : IsSubmoduleSumIffPred4) : IsSeparableExistsPred12 := by
  classical
  intro D
  obtain ⟨-, E, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := prod_eq_of_matrix_sum_lem D
  choose y sumDef_200 hy using fun p : E × Fin D.n × Fin D.n =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 ((matrix_linear_eq_lem_662 _ p.1.2).1 p.2.1 p.2.2)).exists_integral_multiple
  obtain ⟨c, hc⟩ := ArtinGaloisNs42.le (f := fun T => (∏ p, y p).natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n))
    (by repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply ArtinGaloisNs42.add | apply ArtinGaloisNs42.mul | apply ArtinGaloisNs42.pow)
  replace hc : ∀ T, (∏ p, y p).natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n) ≤ (T + 2) ^ c := fun T => by
    exact_mod_cast hc T T (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)
  refine ⟨c, fun x hx η N N' q h k cm ⟨p, u, A, _, a, _⟩ p' i => ?_⟩
  obtain ⟨dg, z⟩ := coeffAbsSumDef hx h k u
  obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360⟩ := z N' i
  obtain ⟨d, d0, d1, d2⟩ := artin_galois_exists_lem_598 f1 f2 linear_recurrence_eq_lem_836 linear_recurrence_eq_lem_360
  refine ⟨(separable_nat_deg_exists_lem dg).1, (∏ p, y p).natAbs * (N ^ D.n * d), mul_pos (Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => sumDef_200 p))
    (mul_pos (pow_pos (Nat.pos_of_mul_pos_right p) _) d0), le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left
      le_self_add _) (d1.trans (by have := Nat.le_add_left N' N; gcongr)))) (hc (N + N')), fun v o π m id a' b' => ?_⟩
  rw [← mul_one π, ← e2, Finset.mul_sum, Finset.smul_sum, Matrix.sum_apply]
  refine sum_le_lem_10 _ zero_le_one fun ε r => ?_
  obtain ⟨ψ, g⟩ : ∃ ψ : ℂ → ℂ, ∀ μ w, polynomial_rings_eq_of_matrix_lem_166 η *ᵥ w = μ • w → π *ᵥ ε *ᵥ w = ψ μ • ε *ᵥ w := by
    clear id
    induction m using Algebra.adjoin_induction with
    | mem X m =>
      obtain rfl | m := m
      · exact ⟨fun μ => μ, fun μ w t => by
          rw [val_mem_lem_58 (show Commute (polynomial_rings_eq_of_matrix_lem_166 η) ε from (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft ℂ (polynomial_rings_eq_of_matrix_lem_166 η))
            (LinearMap.mulRight ℂ (polynomial_rings_eq_of_matrix_lem_166 η)))).2 (Set.image_subset_iff.2 fun ω k => (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans
              ((congrArg polynomial_rings_eq_of_matrix_lem_166 (cm ω k)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))) (matrix_linear_eq_lem_9940.le (Submodule.subset_span r))), t, mulVec_smul]⟩
      · obtain ⟨s, t : _ = X * ε⟩ := Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap
          (LinearMap.mulRight ℂ ε))).2 (fun ε' r' => show ε' * ε ∈ Submodule.span ℂ {ε} by
            obtain rfl | k := eq_or_ne ε' ε
            · exact ((e1 _).1 r).1.symm ▸ Submodule.mem_span_singleton_self _
            · exact ((matrix_linear_eq_lem_662 _ r').2 ε r k).symm ▸ zero_mem _) (matrix_linear_eq_lem_9940.ge (Submodule.subset_span m)))
        exact ⟨fun _ => s, fun μ w _ => by rw [mulVec_mulVec, ← t, smul_mulVec]⟩
    | algebraMap s => exact ⟨fun _ => s, fun μ w _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨ψ + χ, fun μ w t => by
        rw [add_mulVec, a μ w t, b μ w t, Pi.add_apply, add_smul]⟩
    | mul X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨χ * ψ, fun μ w t => by
        rw [← mulVec_mulVec, b μ w t, mulVec_smul, a μ w t, Pi.mul_apply, mul_smul]⟩
  obtain ⟨M, -, l⟩ := linear_recurrence_exists_lem_100 ((N' : ℂ) • polynomial_rings_eq_of_matrix_lem_166 η) fun μ => (if ψ (μ / N') = 1 then 1 else 0 : ℤ)
  rw [show π * ε = ε * M from dg.ext fun μ w t => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, l (N' * μ) w (by rw [smul_mulVec, t, smul_smul]), mulVec_smul]
    simp only [mul_div_cancel_left₀ μ (Nat.cast_ne_zero.2 p'.ne')]
    split_ifs with s
    · rw [g μ w t, s, Int.cast_one]
    · rw [Int.cast_zero, zero_smul]
      refine (smul_eq_zero.1 (?_ : (ψ μ - 1) • π *ᵥ ε *ᵥ w = 0)).resolve_left (sub_ne_zero.2 s)
      rw [sub_smul, one_smul, ← mulVec_smul, ← g μ w t, mulVec_mulVec _ π π, id, sub_self], Nat.cast_mul, ← smul_mul_smul_comm,
    Nat.cast_mul, Nat.cast_pow]
  refine artinGaloisDef_58 (fun i j => ?_) (linear_recurrence_prop_of_ideal_deriv_lem (dg.convexMeasureDef_16 (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _)) f1 f2 linear_recurrence_eq_lem_836 (by
    rw [← matrix_det_separable_exists_lem]
    exact (aeval_algHom_apply (Rat.castHom ℂ).mapMatrix.toIntAlgHom ((N' : ℚ) • η) f).trans
      ((congrArg _ linear_recurrence_eq_lem_228).trans (map_zero _))) d2 (fun i j => ?_) l) a' b'
  · obtain ⟨t, s⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem y (Finset.mem_univ (⟨ε, r⟩, i, j)))
    rw [Matrix.smul_apply, ← Int.cast_natCast, s, Int.cast_smul_eq_zsmul, mul_comm, mul_smul]
    exact combinatorics_graph_le_of_fin_place_lem_2 ((hy (⟨ε, r⟩, i, j)).zsmul t)
  · have e : (q : ℂ) * ((N : ℂ) • (N' : ℂ) • polynomial_rings_eq_of_matrix_lem_166 η) i j = ((N' * A i j : ℤ) : ℂ) := by
      have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ a i j)
      simp only [PolynomialRingsNs1684.matrixMatrixDef_106, map_apply, Matrix.smul_apply, smul_eq_mul, polynomial_rings_eq_of_matrix_lem_166] at this ⊢
      push_cast at this ⊢
      linear_combination -(N' : ℂ) * this
    have := core_arithmetic_eq_of_matrix_lem_184 (v := v) (N' * A i j)
    rwa [← e, map_mul, o, one_mul] at this

end PureShimura.ArtinGaloisNs896.WittSubspaceNs1172
