import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLePart2
import Proofs.LinearRecurrence.WittSubspaceNs1172MatrixDetSeparable
import Proofs.MatrixLinear.WittSubspaceNs1172SumEqMatrix
import Proofs.LinearRecurrence.MatrixLinearNs462FinrankExistsCard
import Proofs.CombinatoricsGraph.ArtinGaloisNs896CoeffExists94

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.WittSubspaceNs1172
open Matrix PureShimura.L PureShimura.LT PureShimura.LT.A.K PureShimura.PolynomialRingsNs606.R PureShimura.CoreArithmeticNs2568 Polynomial
open Algebra (adjoin)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open PolynomialRingsNs606.MatrixLinearNs1606 (ArtinGaloisNs42)
theorem matrix_linear_exists_of_det_lem_4 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (prod_eq_of_matrix_sum_lem : IsSubmoduleSumIffPred4) (D : PolynomialRingsNs280) (hn : D.n ≤ submoduleAbsDef_18) (hk : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ≤ submoduleAbsDef_18) : ∃ c ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_2230 D c := by
  classical
  obtain ⟨-, E, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := prod_eq_of_matrix_sum_lem D
  have hc : ∀ T, (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n) ≤ (T + 2) ^ ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + (D.n + 2 * D.n * D.n)) := fun T => by
    rw [pow_add, pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by nlinarith) _) _))
  refine ⟨(matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + (D.n + 2 * D.n * D.n), by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun x hx η N N' q h k cm ⟨p, u, A, _, a, _⟩ p' i => ?_⟩
  obtain ⟨dg, z⟩ := coeffAbsSumDef hx h k u
  obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360⟩ := z N' i
  obtain ⟨d, d0, d1, d2⟩ := artin_galois_exists_lem_598 f1 f2 linear_recurrence_eq_lem_836 linear_recurrence_eq_lem_360
  refine ⟨(separable_nat_deg_exists_lem dg).1, (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs * (N ^ D.n * d), mul_pos (PureShimuraBounds.ArtinGaloisNs2270.det_lt_lem_6 D)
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
  · exact combinatorics_graph_le_of_fin_place_lem_2 (PureShimuraBounds.ArtinGaloisNs2270.det_eq_lem_100 ((e1 ε).1 r) i j)
  · have e : (q : ℂ) * ((N : ℂ) • (N' : ℂ) • polynomial_rings_eq_of_matrix_lem_166 η) i j = ((N' * A i j : ℤ) : ℂ) := by
      have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ a i j)
      simp only [PolynomialRingsNs1684.matrixMatrixDef_106, map_apply, Matrix.smul_apply, smul_eq_mul, polynomial_rings_eq_of_matrix_lem_166] at this ⊢
      push_cast at this ⊢
      linear_combination -(N' : ℂ) * this
    have := core_arithmetic_eq_of_matrix_lem_184 (v := v) (N' * A i j)
    rwa [← e, map_mul, o, one_mul] at this
end PureShimura.ArtinGaloisNs896.WittSubspaceNs1172
namespace PureShimura.ArtinGaloisNs896.WittSubspaceNs1172
open Matrix PureShimura.L PureShimura.LT PureShimura.LT.A.K PureShimura.PolynomialRingsNs606.R PureShimura.CoreArithmeticNs2568
open Algebra (adjoin commute_of_mem_adjoin_self)
open PolynomialRingsNs606 (CoreArithmeticNs2466 coreArithmeticDef_62)
theorem matrix_linear_exists_lem_1108 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (val_fld_3346 : F.PolynomialRingsNs1912) (D : PolynomialRingsNs280) (hn : D.n ≤ submoduleAbsDef_18) (hk : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ≤ submoduleAbsDef_18) : ∃ c ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_526 D c := by
  refine ⟨(D.n.factorial * (D.n * (D.n * D.n) + 1) ^ D.n).factorial * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, mul_pos (Nat.factorial_pos _)
    (Int.natAbs_pos.2 fun z => det_ne_zero_lem_14 (R := ℚ) D.mem ((Int.cast_det (matrix_linear_mem_lem_2370 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))),
    fun U y a v d N P convexMeasureDef_126 artin_galois_iff_lem_86 polynomial_rings_eq_lem_3886 id p => ?_⟩
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := linear_recurrence_eq_lem_148 val_fld_3346 D U y a convexMeasureDef_126 artin_galois_iff_lem_86 polynomial_rings_eq_lem_3886
  have σ := artin_galois_eq_of_separable_lem convexMeasureDef_126.1 ((val_fld_3346 D _ y).2 convexMeasureDef_126).2.1.ge
  obtain ⟨e, combinatorics_graph_eq_lem_5482 : MatrixLinearNs342 D.L e _⟩ := proj (M := core_arithmetic_le_lem (coreArithmeticDef_62 D U)) fun w => σ.matrix_linear_eq_zero_lem_434
  obtain ⟨T, t1, t2⟩ := artin_galois_exists_of_prod_lem D.mem (linear_recurrence_exists_of_separable_lem polynomial_rings_eq_lem_3886.2.1)
  obtain ⟨R⟩ := inj_exists_lem_44 _ D.L ℂ T ⟨_, D.mem⟩ (fun s m => (t1 s m).2) t2
  have k := finrank_exists_lem_38 R σ combinatorics_graph_eq_lem_5482 (fun b h => sup_le_sup inf_le_left linear_recurrence_iff_lem_44.le (matrix_linear_ne_zero_lem_38 b fun s m => h s ⟨m.1, t2 (submodule_iff_lem_76.2 fun t q =>
    Set.mem_of_eq_of_mem (matrix_linear_mem_lem_1776 t (t1 t q).1 s m) T.zero_mem)⟩)) fun t m π q => id π (Algebra.adjoin_le
      (Set.singleton_subset_iff.2 (polynomial_rings_eq_lem_3886.2.2 t m.1 (t1 t m.2).1)) q)
  have q : ∀ a b, matrixLinearDef_2 D.L (matrixLinearDef_828 _ a) (matrixLinearDef_828 _ b) = (a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ b : ℚ) := fun a b => by simp [matrixLinearDef_828, matrix_linear_mem_lem_2370, mulVec, dotProduct]
  have : P.map (Int.cast : ℤ → ℂ) = (N : ℂ) • e := Matrix.ext fun i j => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single j 1)
    have := σ.matrix_linear_eq_zero_lem_434 (sub_mem (Submodule.smul_mem _ (N : ℂ) (combinatorics_graph_eq_lem_5482.le (matrixLinearDef_828 _ (submoduleDef_248 (Pi.single j 1))))) (submodule_le_lem_132 p1))
      ((submodule_le_lem_38 (S := LinearMap.ker (absSumDef_12 D.L _))).2 fun x m => show matrixLinearDef_2 D.L _ _ = 0 by
        rw [← combinatorics_graph_eq_lem_5482.convex_measure_mem_lem_12.1 (submodule_le_lem_132 p1), ← mulVec_smul, ← mulVec_sub, combinatorics_graph_eq_lem_5482.2.1, combinatorics_graph_eq_lem_5482.convex_measure_mem_lem_12.1 (submodule_le_lem_132 m), Nat.cast_smul_eq_nsmul, ← map_nsmul,
          ← map_sub, q, ← Nat.cast_smul_eq_nsmul ℚ, p2 x m, Rat.cast_zero])
    simpa [matrixLinearDef_828, submoduleDef_248, mulVec, dotProduct, Pi.single_apply] using congrFun (sub_eq_zero.1 this).symm i
  rw [this, smul_comm]
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_of_le_one_right (v.ν.nonneg _) (k i j))
end PureShimura.ArtinGaloisNs896.WittSubspaceNs1172
namespace PureShimura.ArtinGaloisNs896.MatrixLinearNs462
open Matrix Polynomial PureShimura.L
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open CoreArithmeticNs2568 (Val MatrixLinearNs2280)
theorem matrix_linear_exists_lem_1204 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (D : PolynomialRingsNs280) (sz : PureShimuraBounds.ArtinGaloisNs2270.MatrixLinearNs466 D submoduleAbsDef_18) (R : ∃ C ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.IsAbsExistsPred48 D C) : ∃ c ≤ PureShimuraBounds.A 12 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_1724 D c := by
  obtain ⟨C, _, R⟩ := R
  obtain ⟨_, hK⟩ := sz
  obtain ⟨K, _, hK⟩ : ∃ K ≤ submoduleAbsDef_18, ∀ i j k, (D.L.c i j k).natAbs ≤ K := ⟨_, le_rfl, hK⟩
  generalize hm : (D.n + 1) * (D.n + 1) = m
  generalize IsConvexMeasureExistsPred82 : 2 * (D.n ^ 7 * K * C + 1) = Z
  refine ⟨(Z + 4 * m) * m, by subst hm IsConvexMeasureExistsPred82; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun 𝔱 x δ N o ce h deriv_norm_integral_le_lem_2 fx => ?_⟩
  obtain ⟨d₁, b₁, mvpoly_poly_det_exists_lem_2⟩ := den o h deriv_norm_integral_le_lem_2 fx
  obtain ⟨γ, hγ, r⟩ := R x o.1
  have artinGaloisDef_260 := ((card_abs_eq_lem_4 D 3).1 γ).1 hγ |>.1
  have norm_sum_eq_lem_28 := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 card_abs_eq_lem_4 matrix_linear_eq_lem_10740 artinGaloisDef_260 (abelian_heights_eq_lem_404 o)).1
  obtain ⟨v, pj, bv⟩ := r _ _ norm_sum_eq_lem_28 (WittSubspaceNs26.matrix_linear_eq_lem_7278 artinGaloisDef_260 mvpoly_poly_det_exists_lem_2)
  have matrixLinearDef_184 : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => matrix_linear_iff_lem_1120.1 (ce.ge q) a p
  have gi : ∀ y, submoduleDef_162 γ⁻¹ *ᵥ submoduleDef_162 γ *ᵥ y = y := fun y => by rw [mulVec_mulVec]; exact (congrArg (· *ᵥ y) (matrix_linear_eq_lem_8980 γ).2).trans (one_mulVec y)
  have tm : ∀ w, submoduleDef_248 (γ⁻¹.1 *ᵥ v *ᵥ w) ∈ 𝔱 := fun w => by
    obtain ⟨y, p, e⟩ := (pj.2 w).1
    rw [WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974, ← e]
    exact (congrArg (· ∈ 𝔱) (gi y)).mpr p
  have I : ∀ s : Finset (Fin D.n), ∃ w : IsPolynomialRingsEqPred490 D.n ℤ, (∀ i, |((v *ᵥ w) i : ℝ)| ≤ s.card * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ))) ∧ ∀ j ∈ s,
      ad D.L ℚ (submoduleDef_248 (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1)) ∈ Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 (γ⁻¹.1 *ᵥ v *ᵥ w))} := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert j s IsAbsExistsPred342 ih =>
      obtain ⟨w, logFinPlaceDef, matrix_linear_iff_lem_906⟩ := ih
      obtain ⟨k, matrixLinearDef_962, abelian_heights_le_lem_112⟩ := deriv_val_exists_of_mvpoly_poly_lem (sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, matrixLinearDef_184 _ (tm w) _ (tm (Pi.single j 1)), sum_eq_zero_lem_176])) (matrixLinearDef_1370 o ce (tm w))
        (matrixLinearDef_1370 o ce (tm (Pi.single j 1)))
      refine ⟨w + (k : ℤ) • Pi.single j 1, fun i => ?_, ?_⟩
      · rw [mulVec_add, mulVec_smul, Finset.card_insert_of_notMem IsAbsExistsPred342, mulVec_single_one, Pi.add_apply, Int.cast_add, Nat.cast_succ,
          add_one_mul]
        refine (abs_add_le _ _).trans (add_le_add (logFinPlaceDef i) ?_)
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast matrixLinearDef_962) (bv i j) (abs_nonneg _) (by positivity)
      · rw [show submoduleDef_248 (γ⁻¹.1 *ᵥ v *ᵥ (w + (k : ℤ) • Pi.single j 1)) = submoduleDef_248 (γ⁻¹.1 *ᵥ v *ᵥ w) + (k : ℚ) • submoduleDef_248 (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1) by
          rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]; ext i; simp only [submoduleDef_248, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl,
          matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314]
        refine Finset.forall_mem_insert _ _ _ |>.2 ⟨abelian_heights_le_lem_112, fun i p => Algebra.adjoin_singleton_le ?_ (matrix_linear_iff_lem_906 i p)⟩
        exact (add_mem_cancel_right (Subalgebra.smul_mem _ abelian_heights_le_lem_112 (k : ℚ))).1 (Algebra.self_mem_adjoin_singleton ℚ _)
  obtain ⟨w, logFinPlaceDef, matrix_linear_iff_lem_906⟩ := I Finset.univ
  have ta := tm w
  have ga : γ.1 *ᵥ γ⁻¹.1 *ᵥ v *ᵥ w = v *ᵥ w := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  generalize γ⁻¹.1 *ᵥ v *ᵥ w = a at ta ga matrix_linear_iff_lem_906
  have al : ∀ b ∈ 𝔱, ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 a)} := fun b p => gi b ▸ MatrixLinearNs806.MatrixLinearNs160.computable_le_lem_16 pj norm_sum_eq_lem_28
    (W := (Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 a)}).toSubmodule.comap (matrixDef_478 D.L ℚ ∘ₗ (submoduleDef_162 γ⁻¹).mulVecLin))
    (fun j => by have := matrix_linear_iff_lem_906 j (Finset.mem_univ j); rwa [WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974] at this) ⟨b, p, rfl⟩
  have zc : matrixDef_634 (ad D.L ℤ a) = ad D.L ℚ (submoduleDef_248 a) := by
    ext i j; change ((ad D.L ℤ a i j : ℤ) : ℚ) = _; simp [ad, submoduleDef_248, Matrix.sum_apply, -zsmul_eq_mul]
  obtain ⟨g, G, e⟩ := linear_recurrence_exists_of_separable_norm_lem (R := D.n ^ 7 * K * (C * d₁ ^ 2) + 1) (zc ▸ (Matrix.isIntegral _).map matrixDef_634) (matrixLinearDef_1370 o ce ta) fun z u ne e => by
    rw [show polynomial_rings_eq_of_matrix_lem_166 (ad D.L ℚ (submoduleDef_248 a)) = ad D.L ℂ fun i => a i by ext i j; simp [polynomial_rings_eq_of_matrix_lem_166, ad, submoduleDef_248, Matrix.sum_apply]] at e
    have e' : artinGaloisDef_1108 ℂ γ *ᵥ _ = artinGaloisDef_1108 ℂ γ *ᵥ _ := congrArg (artinGaloisDef_1108 ℂ γ *ᵥ ·) e
    rw [mulVec_mulVec, matrix_linear_eq_lem_11240 artinGaloisDef_260, ← mulVec_mulVec, mulVec_smul, show artinGaloisDef_1108 ℂ γ *ᵥ (fun i => (a i : ℂ)) = fun i => ((v *ᵥ w) i : ℂ) by
      rw [← ga]; ext i; simp [mulVec, dotProduct]] at e'
    refine (linear_recurrence_le_lem_74 (Y := D.n * (D.n * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ)) * K)) (by positivity) (fun i j => ?_) (fun z => ne ?_) e').trans ?_
    · rw [ad, Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (D.n * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ)) * K : ℝ) fun k _ => ?_).trans_eq
        (by simp))
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.map_apply, Complex.norm_intCast, Complex.norm_intCast]
      refine mul_le_mul (by simpa using logFinPlaceDef k) ?_ (abs_nonneg _) (by positivity)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hK k i j
    · rw [← one_mulVec u, ← (matrix_linear_eq_lem_8980 γ).2, ← mulVec_mulVec, z, mulVec_zero]
    · push_cast; linarith
  obtain ⟨k, F, s, e'⟩ := G.matrix_linear_exists_of_poly_lem 0 (by rw [Int.cast_zero, norm_zero]; positivity)
  obtain ⟨d, d0, d1, u, u', e1⟩ := F.matrix_linear_eq_lem_10600 (Nat.succ_pos _)
  have B : 2 * (D.n ^ 7 * K * (C * d₁ ^ 2) + 1) ≤ (N + 2) ^ (Z + 4 * m) := by
    have a1 : d₁ ^ 2 ≤ (N + 2) ^ (4 * m) := (Nat.pow_le_pow_left (b₁.trans (Nat.pow_le_pow_left
      (show 2 * N ≤ (N + 2) ^ 2 by nlinarith) _)) 2).trans_eq (by rw [hm, ← pow_mul, ← pow_mul]; congr 1; omega)
    have a2 : Z ≤ (N + 2) ^ Z := (Nat.lt_pow_self (by omega)).le
    have a3 := Nat.mul_le_mul_left (D.n ^ 7 * K) (Nat.mul_le_mul_right (d₁ ^ 2) (le_refl C))
    have polynomial_rings_le_lem_1128 := Nat.pow_pos (n := 2) mvpoly_poly_det_exists_lem_2.1
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul a2 a1)
    rw [← IsConvexMeasureExistsPred82]; nlinarith
  refine ⟨a, _, d, fun b => ⟨⟨matrixLinearDef_184 _ ta b, fun z => ce.le (matrix_linear_iff_lem_1120.2 fun y p => ?_)⟩, al b⟩, ⟨F.mvpolyPolyDef_182, F.dg, by simp, ?_, fun z p => ?_⟩,
    d0, d1.trans ?_, Ideal.mem_span_pair.2 ⟨u, u', e1⟩⟩
  · obtain ⟨q, e⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ _).le (al y p)
    have e : aeval (ad D.L ℚ (submoduleDef_248 a)) q = ad D.L ℚ y := e
    have a1 := ev ((matrixLinearDef_184 _ ta y p).trans (zero_smul ℚ y).symm) q
    have a2 := ev (z.trans (zero_smul ℚ b).symm) q
    rw [e] at a1 a2
    obtain h0 | rfl := smul_eq_zero.1 (a1.symm.trans (matrix_linear_eq_zero_lem_986 y))
    · rw [a2, h0, zero_smul]
    · rw [sum_eq_zero_lem_176, zero_mulVec]
  · refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ((aeval_algHom_apply matrixDef_634 _ _).symm.trans (Eq.trans ?_ (map_zero matrixDef_634).symm))
    rw [zc, e', map_mul, e, zero_mul]
  · refine (F.IsMvpolyPolyCoeffNeZeroPred z (aeval_eq_zero_of_mem_rootSet p)).trans (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ two_pos).trans (B.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by rw [← hm]; positivity))))))
  · rw [hm, pow_mul]; exact Nat.pow_le_pow_left B m
end PureShimura.ArtinGaloisNs896.MatrixLinearNs462
namespace PureShimura.ArtinGaloisNs896
open Matrix
open Polynomial PolynomialRingsNs606.MatrixLinearNs1606 PureShimura.L
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878)
theorem matrix_linear_exists_lem_716 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (D : PolynomialRingsNs280) (hn : D.n ≤ submoduleAbsDef_18) (h_exists_hyp_226 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_2108 (1 + D.n + D.n) c) : ∃ c ≤ PureShimuraBounds.A 12 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_1428 D c := by
  obtain ⟨c, _, h_exists_hyp_226⟩ := h_exists_hyp_226
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, matrix_linear_eq_lem_6442⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨c + e1 + e2 * D.n, by subst matrix_linear_eq_lem_6442 he1; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun 𝔱 x B a f d combinatoricsGraphDef_90 hT => ?_⟩
  set ι := Int.castRingHom ℂ
  set h_matrix_eq_hyp_28 := ad D.L ℤ a
  set MatrixLinearNs2194 := h_matrix_eq_hyp_28.map ι
  have witt_subspace_eq_lem_336 : ad D.L ℚ (submoduleDef_248 a) = matrixMatrixDef_106 h_matrix_eq_hyp_28 := (MatrixLinearNs826.ArtinGaloisNs2478.matrix_sum_eq_lem_132 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (submoduleDef_248 a)).map (Rat.cast : ℚ → ℂ) = MatrixLinearNs2194 := witt_subspace_eq_lem_336 ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := combinatoricsGraphDef_90.1
  have H : MatrixLinearNs806.CoreArithmeticNs3214 D x (submoduleDef_248 a) := by
    show ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = 0) ?_ ?_ ?_ ?_ combinatoricsGraphDef_90.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [matrix_eq_lem_1910, matrix_eq_lem_2154, matrix_eq_lem_1592, show ad D.L ℚ (submoduleDef_248 a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [matrix_linear_prop_of_prime_lem_26]
    · rw [sum_eq_zero_lem_176, zero_mulVec]
    · intro y z _ _ hy hz; rw [matrix_linear_eq_lem_7480, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, hy, smul_zero]
  have matrix_linear_prop_of_matrix_abs_lem_10 := @ex D x hx (submoduleDef_248 a) H MatrixLinearNs2194 hA
  have ex' : ∀ MatrixLinearNs328 M2 : CoreArithmeticNs1920 D.n ℂ, (∀ μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194, ∀ v, MatrixLinearNs2194 *ᵥ v = μ • v → MatrixLinearNs328 *ᵥ v = M2 *ᵥ v) → MatrixLinearNs328 = M2 :=
    fun MatrixLinearNs328 M2 hh => matrix_linear_prop_of_matrix_abs_lem_10 fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := coreArithmeticDef_62 h_matrix_eq_hyp_28
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → MatrixLinearNs2194 *ᵥ v = μ • v → ‖μ‖ ≤ B := fun μ v z e => by
    have t := matrix_linear_eq_lem_5474 e (f.map ι)
    rw [← polynomial_rings_prop_lem_392, hT.matrix_linear_eq_of_mvpoly_poly_lem_274.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.matrix_linear_eq_of_mvpoly_poly_lem_274.2.2.2.2 μ (mem_rootSet.2 ⟨hT.matrix_linear_eq_of_mvpoly_poly_lem_274.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have h_nat_deg_hyp_62 : ∀ μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194, ‖μ‖ ≤ B := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨P, q, m, z₀, u⟩ := h_exists_hyp_226 (IsMultiplicativeSpectrumPoint MatrixLinearNs2194) B s1 s2 fun μ hμ => ⟨(witt_subspace_eq_lem_2272 μ hμ).1, h_nat_deg_hyp_62 μ hμ, (witt_subspace_eq_lem_2272 μ hμ).2⟩
  obtain ⟨h_eq_hyp_4996, hPc, hqs, hm0, hz₀, polynomial_rings_eq_lem_1442, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [combinatorics_graph_eq_lem_2010, Int.cast_natCast, ← u.zero (.inl rfl), sub_eq_zero]
    exact ⟨fun t => u.inj hμ (.inl rfl) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, h_lt_hyp_894, h_le_hyp_6800, h_mem_hyp_2498, h_step_hyp_53074⟩ := norm_le_lem_1202 h_matrix_eq_hyp_28 (IsMultiplicativeSpectrumPoint MatrixLinearNs2194) s1 ex' _ hy0
  obtain ⟨C1, h_step_hyp_22398⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := h_step_hyp_22398 ▸ abs_le_of_coeff_nat_deg_lem hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => h_step_hyp_22398 ▸ abs_le_of_coeff_nat_deg_lem (hPc k).1 (hPc k).2 hz₀
  have h_step_hyp_37684 : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans h_eq_hyp_4996) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨AbelianHeightsNs314, h_step_hyp_41696⟩ : ∃ AbelianHeightsNs314 : ℕ, AbelianHeightsNs314 = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have h_lt_hyp_590 : 0 < C1 := by rw [h_step_hyp_22398]; positivity
  have h_lt_hyp_706 : 0 < AbelianHeightsNs314 := by rw [h_step_hyp_41696]; positivity
  have h_norm_hyp_176 : ρ.natAbs ≤ AbelianHeightsNs314 ^ D.n := by
    have t := h_step_hyp_53074 AbelianHeightsNs314 (by exact_mod_cast h_lt_hyp_706) fun μ hμ => (norm_le_of_coeff_nat_deg_lem h_step_hyp_37684 hyc (h_nat_deg_hyp_62 μ hμ)).trans_eq (by rw [h_step_hyp_41696]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (AbelianHeightsNs314 : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero polynomial_rings_eq_lem_1442 hqz) h_lt_hyp_894), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have polynomial_rings_eq_lem_4406 : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have val_fld_5610 : C1 ≤ (B + 2) ^ e1 := by
      rw [h_step_hyp_22398, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (coeff_nat_deg_abs_le_lem_8 _ _) le_rfl) (Nat.pow_le_pow_left (coeff_nat_deg_abs_le_lem_8 _ _) _)
    have h_step_hyp_16512 : AbelianHeightsNs314 ≤ (B + 2) ^ e2 := by
      calc AbelianHeightsNs314 = (c + 1) * (2 * C1) * (B + 1) ^ c := h_step_hyp_41696
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (coeff_nat_deg_abs_le_lem_8 _ _) (Nat.mul_le_mul (by rw [pow_one]; exact polynomial_rings_eq_lem_4406) val_fld_5610)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [matrix_linear_eq_lem_6442, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans val_fld_5610)) (h_norm_hyp_176.trans (Nat.pow_le_pow_left h_step_hyp_16512 _))
      _ = _ := by rw [pow_add, pow_add, pow_mul]
  · intro l _ N hl hN h_eq_hyp_2344
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have h_zmod_ne_zero_hyp_12 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have h_zmod_ne_zero_hyp_4 : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have val_fld_3768 : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have h_dvd_hyp_84 : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 h_eq_hyp_2344)
    have fN : (N : ZMod l) ≠ 0 := fun h => h_dvd_hyp_84 ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have h_step_hyp_15874 : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ h_zmod_ne_zero_hyp_4
    have h_step_hyp_12316 : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => h_step_hyp_15874 (by rw [h, map_zero])
    obtain ⟨IsCoreArithmeticLePred110, h_le_hyp_916⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have h_eq_hyp_3954 : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * IsCoreArithmeticLePred110) := by linear_combination h_le_hyp_916
    have hu0 : (1 + N * w * IsCoreArithmeticLePred110 : ℤ) ≠ 0 := fun h => h_step_hyp_12316 (by rw [h_eq_hyp_3954, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [coeff_exists_lem_6]; exact Int.cast_ne_zero.2 h_step_hyp_12316
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have linear_recurrence_eq_lem_476 : aeval (0 : ℂ) (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(polynomial_rings_eq_lem_6110 P q _ 0).1, u.zero (.inl rfl), ← (polynomial_rings_eq_lem_6110 P q _ 0).2, inv_mul_cancel₀ n']
    obtain ⟨Is, inv, fix⟩ := prime_spectrum_ideal_norm_ideal_le_lem_2 hx H hA linear_recurrence_eq_lem_476 fun μ m ν m' polynomial_rings_mem_of_mvpoly_poly_lem_170 => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' polynomial_rings_mem_of_mvpoly_poly_lem_170)
      rw [eval_mul, eval_mul, ← (polynomial_rings_eq_lem_6110 P q _ 0).2] at this
      rw [(polynomial_rings_eq_lem_6110 P q _ _).1, (polynomial_rings_eq_lem_6110 P q _ _).1, (polynomial_rings_eq_lem_6110 P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    set s := aeval (ad D.L ℚ (submoduleDef_248 a)) (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have matrix_eq_zero_lem_168 : ∀ (A' : CoreArithmeticNs1920 D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, MatrixLinearNs2194 *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194, -μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194 → sg μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg h_step_hyp_50370 h_finrank_eq_hyp_16 i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (matrix_linear_prop_of_matrix_abs_lem_10 (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : CoreArithmeticNs1920 D.n ℤ)).map ι) fun μ m m' v k => (coeff_eq_lem_556 P 0 (h_step_hyp_50370 μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.mvpoly_poly_ideal_eq_zero_lem_10 _ (h_finrank_eq_hyp_16 μ m m')).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have CoreArithmeticNs3954 := matrix_eq_zero_lem_168 h_matrix_eq_hyp_28 id (fun μ v k => k) fun μ m _ => m
    have G2 := matrix_eq_zero_lem_168 (-h_matrix_eq_hyp_28) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, h_le_hyp_1782⟩ := combinatorics_graph_eq_of_coeff_lem_2 _ _ CoreArithmeticNs3954 N w q _ h_eq_hyp_3954 hu0 polynomial_rings_eq_lem_1442
    obtain ⟨H2, h_step_hyp_49376⟩ := combinatorics_graph_eq_of_coeff_lem_2 _ _ G2 N w q _ h_eq_hyp_3954 hu0 polynomial_rings_eq_lem_1442
    have hs : s = ((1 + N * w * IsCoreArithmeticLePred110 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • matrixMatrixDef_106 H1) := by
      rw [← h_le_hyp_1782, ← coeff_exists_lem_6, ← linearRecurrenceDef_156, ← witt_subspace_eq_lem_336]
    have hs' : aeval (-ad D.L ℚ (submoduleDef_248 a)) (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * IsCoreArithmeticLePred110 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • matrixMatrixDef_106 H2) := by
      rw [← h_step_hyp_49376, ← coeff_exists_lem_6, ← linearRecurrenceDef_156, witt_subspace_eq_lem_336, matrixMatrixDef_106, matrixMatrixDef_106, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (h_matrix_eq_hyp_28.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (submoduleDef_248 a)) _ = _
      rw [witt_subspace_eq_lem_336]; exact linearRecurrenceDef_156 P q _ h_matrix_eq_hyp_28
    generalize hu : (1 + N * w * IsCoreArithmeticLePred110 : ℤ) = u at hs hs' h_eq_hyp_3954 hu0
    obtain ⟨ε, prop_fld_734, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have h_step_hyp_22564 : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, prop_fld_734, Int.cast_mul]
    have cont_eq_zero_lem : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (submoduleDef_248 a)) (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - IsCoreArithmeticLePred110 • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => h_step_hyp_15874 ?_)
        rw [h_eq_hyp_3954, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) IsCoreArithmeticLePred110)
          rwa [show u - ↑N * w * IsCoreArithmeticLePred110 = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [matrixMatrixDef_106, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_step_hyp_22564]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [matrixMatrixDef_106, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_step_hyp_22564]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [matrixMatrixDef_106, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, h_step_hyp_22564]
      have hu' : (u : ℚ) = 1 + N * w * IsCoreArithmeticLePred110 := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro convexMeasureDef_152 _
      set CoreArithmeticNs3124 := aeval h_matrix_eq_hyp_28 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set IsArtinGaloisMemPred14 := aeval h_matrix_eq_hyp_28 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set PolynomialRingsNs782 : CoreArithmeticNs1920 D.n ℚ := 1 - (ρ : ℚ)⁻¹ • matrixMatrixDef_106 (V * CoreArithmeticNs3124)
      have h_step_hyp_28750 : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 h_lt_hyp_894
      have h_step_hyp_43242 : ∀ A X : CoreArithmeticNs1920 D.n ℤ, matrixMatrixDef_106 A * matrixMatrixDef_106 X = matrixMatrixDef_106 (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have h_eq_hyp_2550 : matrixMatrixDef_106 h_matrix_eq_hyp_28 * PolynomialRingsNs782 = 0 := by
        have e : PolynomialRingsNs782 = (ρ : ℚ)⁻¹ • matrixMatrixDef_106 (ρ • 1 - V * CoreArithmeticNs3124) := Matrix.ext fun i j => by
          simp only [PolynomialRingsNs782, matrixMatrixDef_106, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, h_step_hyp_43242, h_mem_hyp_2498]
        ext i j; simp [matrixMatrixDef_106]
      have hcol : ∀ j, ad D.L ℚ (submoduleDef_248 a) *ᵥ (fun k => PolynomialRingsNs782 k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun h_eq_hyp_2550 i) j
        rw [witt_subspace_eq_lem_336]; simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hsP : s * PolynomialRingsNs782 = PolynomialRingsNs782 := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hmem : (E.core_arithmetic_eq_lem_218 PolynomialRingsNs782 : CoreArithmeticNs1920 D.n ℚ_[l]) *ᵥ convexMeasureDef_152 ∈ sumDef_80 l 𝔱 := by
        have e : (E.core_arithmetic_eq_lem_218 PolynomialRingsNs782 : CoreArithmeticNs1920 D.n ℚ_[l]) *ᵥ convexMeasureDef_152 = ∑ j, convexMeasureDef_152 j • PolynomialRingsNs606.matrix_linear_eq_lem_11738 (fun k => PolynomialRingsNs782 k j) := funext fun i => by
          simp [mulVec, dotProduct, E.core_arithmetic_eq_lem_218, PolynomialRingsNs606.matrix_linear_eq_lem_11738, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have h_eq_hyp_2662 : matrixMatrixDef_106 IsArtinGaloisMemPred14 = (aeval (h_matrix_eq_hyp_28.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have h_step_hyp_50370 := polynomial_rings_prop_lem_392 (evalRingHom (q.eval 0 * N * w)) (h_matrix_eq_hyp_28.map C) P
        rw [show (h_matrix_eq_hyp_28.map C).map (evalRingHom (q.eval 0 * N * w)) = h_matrix_eq_hyp_28 from Matrix.ext fun i j => by simp] at h_step_hyp_50370
        ext i j
        simp only [IsArtinGaloisMemPred14, map_sub, aeval_C, ← h_step_hyp_50370, Algebra.algebraMap_eq_smul_one, matrixMatrixDef_106, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, coeff_exists_lem_6, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have h_ideal_hyp_96 : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s - 1) = matrixMatrixDef_106 IsArtinGaloisMemPred14 := by
        rw [h_eq_hyp_2662, hs0, coeff_exists_lem_6, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 h_step_hyp_12316), one_smul]
      have hS := combinatorics_graph_eq_of_prime_lem_30 (l := l) h_ideal_hyp_96
      rw [matrix_eq_of_prime_lem_20] at hS
      have h_eq_hyp_1520 : ((ρ : ℤ) : ℚ) • (1 - PolynomialRingsNs782) = matrixMatrixDef_106 (V * CoreArithmeticNs3124) := by
        simp only [PolynomialRingsNs782, sub_sub_cancel, smul_smul, mul_inv_cancel₀ h_step_hyp_28750, one_smul]
      have hP := combinatorics_graph_eq_of_prime_lem_30 (l := l) h_eq_hyp_1520
      rw [matrix_eq_of_prime_lem_20] at hP
      have hK : V * IsArtinGaloisMemPred14 * (V * CoreArithmeticNs3124) = (ρ • 1 + V * (IsArtinGaloisMemPred14 - CoreArithmeticNs3124)) * (V * CoreArithmeticNs3124) := by
        calc V * IsArtinGaloisMemPred14 * (V * CoreArithmeticNs3124) = V * CoreArithmeticNs3124 * (V * CoreArithmeticNs3124) + V * (IsArtinGaloisMemPred14 - CoreArithmeticNs3124) * (V * CoreArithmeticNs3124) := by noncomm_ring
          _ = _ := by rw [h_le_hyp_6800, add_mul, smul_mul, one_mul]
      have h_exists_hyp_214 : IsArtinGaloisMemPred14.map φ = CoreArithmeticNs3124.map φ := by
        simp only [IsArtinGaloisMemPred14, CoreArithmeticNs3124]
        rw [polynomial_rings_prop_lem_392, polynomial_rings_prop_lem_392, combinatorics_graph_eq_lem_5018, combinatorics_graph_eq_lem_5018, hφt]
      have h_le_hyp_10896 : φ.mapMatrix (ρ • 1 + V * (IsArtinGaloisMemPred14 - CoreArithmeticNs3124)) = φ ρ • (1 : CoreArithmeticNs1920 D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ IsArtinGaloisMemPred14, RingHom.mapMatrix_apply φ CoreArithmeticNs3124, h_exists_hyp_214, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have diff_det_eq_of_matrix_lem_6 : ¬ (l : ℤ) ∣ (ρ • 1 + V * (IsArtinGaloisMemPred14 - CoreArithmeticNs3124)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, h_le_hyp_10896, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ val_fld_3768 e
      have hSP : (E.core_arithmetic_eq_lem_218 s : CoreArithmeticNs1920 D.n ℚ_[l]) * E.core_arithmetic_eq_lem_218 PolynomialRingsNs782 = E.core_arithmetic_eq_lem_218 PolynomialRingsNs782 :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.core_arithmetic_eq_lem_218 PolynomialRingsNs782 *ᵥ convexMeasureDef_152, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact norm_le_of_det_prime_lem _ _ _ V IsArtinGaloisMemPred14 (V * CoreArithmeticNs3124) _ ρ h_step_hyp_12316 h_lt_hyp_894 hS hP hK diff_det_eq_of_matrix_lem_6 hSP convexMeasureDef_152
end PureShimura.ArtinGaloisNs896
