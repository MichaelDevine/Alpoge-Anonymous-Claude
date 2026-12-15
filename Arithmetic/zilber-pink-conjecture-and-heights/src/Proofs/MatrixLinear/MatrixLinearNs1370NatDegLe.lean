import Proofs.MatrixLinear.MatrixLinearNs1370CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs310ArtinGaloisStruct252

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs1370
open Matrix NormedSpace CoreArithmeticNs170 PureShimura.L PureShimura.MatrixLinearNs826.MatrixLinearNs1796 Module
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred CoreArithmeticNs4008 Pair IsMatrixPrimeNormExistsPred4 WittSubspaceNs304)
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 ArtinGaloisNs2300)
open CoreArithmeticNs3740.A
open MatrixLinearNs150 (tensorKronecker abs_sum_iff_lem_2 finrank_eq_lem_188 mvpolyPolyDef_42 absDef_436 matrix_linear_mem_lem_556 matrix_linear_mem_lem_2152)

variable {D₀ : PolynomialRingsNs280} {m₀ : ℕ} (ρ₀ : Fin D₀.n → CoreArithmeticNs1920 m₀ ℚ) (h_eq_hyp_6376 a₀ : CoreArithmeticNs1920 m₀ ℚ) (z₀ : CoreArithmeticNs1920 m₀ ℝ) (y₀ : IsPolynomialRingsEqPred490 D₀.n ℝ) (t₀ : Fin 2 → CoreArithmeticNs1920 D₀.n ℚ)
  (e₀ : Fin 2 → CoreArithmeticNs1920 m₀ ℚ)
def IsNatDegLePred24 (η : ℝ) : Prop := ∀ D ι X t m ρ ψ a z e q, IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → CoreArithmeticNs3162 (m := m) ρ ψ a z (coreArithmeticDef_224 ι y₀) t e X q →
  PolynomialRingsNs1332 ρ ψ a z ι ρ₀ h_eq_hyp_6376 a₀ z₀ e₀ e X → ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x,
    (∀ i, CoreArithmeticNs3740.MatrixLinearNs974 D B (α i) ∧ l i * α i = α i * t i ∧ SchemesCurvesNs116 ρ ψ a (artin_galois_iff_lem_86 (α i)) (e i) (e' i)) →
      CoreArithmeticNs3740.IsMatrixLinearExistsPred494 D (coreArithmeticDef_224 ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
theorem matrix_linear_exists_lem_84 : IsMatrixLinearExistsPred8 = ∀ D₀ m₀ ρ₀ h_eq_hyp_6376 a₀ z₀ y₀ t₀ e₀, ArtinGaloisNs2300 (D := D₀) (m := m₀) ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀ → ∃ η > 0, IsNatDegLePred24 ρ₀ h_eq_hyp_6376 a₀ z₀ y₀ t₀ e₀ η := rfl
theorem matrix_linear_lt_lem_316 (pos : MatrixStruct18) {F : ℕ → ℕ} (matrixLinearDef_1292 : PureShimuraBounds.PolynomialRingsNs712 F) (eta : PureShimuraBounds.MatrixLinearNs310.IsPolyEqPred8 F) {R : ℕ} (b : PureShimuraBounds.ContainsSpecialLinear R) (sl : PureShimuraBounds.MatrixLinearNs310.PolynomialRingsNs1906 R D₀) (submodule_iff_lem_122 : m₀ ≤ R)
    (ay : PureShimuraBounds.IsArtinGaloisEqPred1018 ℝ R y₀) (al : PureShimuraBounds.IsArtinGaloisEqPred1018 ℝ R (fun i => artin_galois_iff_lem_86 (ρ₀ i), artin_galois_iff_lem_86 h_eq_hyp_6376, artin_galois_iff_lem_86 a₀, fun i => artin_galois_iff_lem_86 (t₀ i), fun i => artin_galois_iff_lem_86 (e₀ i)))
    (d : ArtinGaloisNs2300 ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀) : 0 < F R ∧ IsNatDegLePred24 ρ₀ h_eq_hyp_6376 a₀ z₀ y₀ t₀ e₀ (F R : ℝ)⁻¹ := by
  have artinGaloisDef_144 : 0 < F R := ((ack_pos 6 _).trans_eq (Function.iterate_succ_apply' (ack 6) 8 R).symm).trans_le (matrixLinearDef_1292.le R)
  obtain ⟨p, mp, p0, pp, hη⟩ := eta D₀ m₀ ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀ R b sl submodule_iff_lem_122 ay al d
  have PolynomialRingsNs1186 : (0 : ℝ) < F R := Nat.cast_pos.2 artinGaloisDef_144
  simp only [← le_inv_mul_iff₀ PolynomialRingsNs1186] at hη
  have val_fld_3528 := inv_pos.2 PolynomialRingsNs1186
  refine ⟨artinGaloisDef_144, ?_⟩
  generalize (F R : ℝ)⁻¹ = η at hη val_fld_3528
  clear eta matrixLinearDef_1292 b sl ay al
  rintro D ι X t m ρ ψ a z e q complexAnalyticDef_134 ex r ⟨κ, abs_exists_lem_148, -⟩ B T α l e' x hα ⟨-, -, h, log_height_discr_finrank_exists_lem, combinatoricsGraphDef_234⟩
  have q₀ := d.pair.1
  have q₁ := r.pair.1
  have k₀ := pos _ _ _ _ _ _ _ _ _ d
  have gc := fun {x y} => matrix_linear_prop_lem_1166 (κ := κ) (x := x) (y := y) (fun b => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (a := a₀) b.2 (by
    rintro _ (rfl | ⟨j, rfl⟩); exacts [rfl, (q₀.lie j j).2.2])).symm) fun b => (abs_exists_lem_148 b).1
  have on : ∀ x, Commute (artin_galois_iff_lem_86 a₀) x → ∃ y, (x, y) ∈ PolynomialRingsNs712 κ := fun x c => by
    obtain ⟨w, u, rfl⟩ := Algebra.adjoin_le (S := (PolynomialRingsNs712 κ).map (AlgHom.fst ℝ _ _)) (by
      rintro _ ⟨b, u, rfl⟩; exact ⟨_, matrix_linear_exists_lem_544 κ ⟨b, Algebra.subset_adjoin u⟩, rfl⟩) (matrix_linear_mem_lem_388 q₀ k₀ d.convex_measure_eq_lem_564 c.symm)
    exact ⟨_, u⟩
  have core_arithmetic_eq_lem_3926 : ∀ c ∈ Algebra.adjoin ℝ {artin_galois_iff_lem_86 a₀}, ∃ c' ∈ Algebra.adjoin ℝ {artin_galois_iff_lem_86 a}, (c, c') ∈ PolynomialRingsNs712 κ := fun c u => by
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ _).le u
    exact ⟨_, Algebra.adjoin_le (Set.singleton_subset_iff.2 (MatrixLinearNs150.matrix_linear_mem_lem_538 ((abs_exists_lem_148 ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩).2.2.2.2.2 rfl).1))
      (Polynomial.aeval_mem_adjoin_singleton ℝ _), matrix_linear_mem_lem_2152 (matrix_linear_exists_lem_544 κ ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩) Q⟩
  have ge : ∀ i, (artin_galois_iff_lem_86 (e₀ i), artin_galois_iff_lem_86 (e i)) ∈ PolynomialRingsNs712 κ := fun i => by
    obtain ⟨w, u⟩ := on _ (matrix_linear_eq_lem_13958 q₀ i).symm
    obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨b, v, -⟩ := submodule_mem_lem_270 u φ
    have : b.1 = e₀ i := v.trans (Matrix.ext fun j k => LinearMap.congr_fun hφ (e₀ i j k))
    exact this ▸ (abs_exists_lem_148 b).2.2.2.1 i this ▸ matrix_linear_exists_lem_544 κ b
  have h_step_hyp_31308 : ∀ u, (combinatoricsGraphDef_26 ρ₀ u, combinatoricsGraphDef_26 ρ (submoduleMatrixMatrixDef_2 ι *ᵥ u)) ∈ PolynomialRingsNs712 κ := fun u => by
    rw [show combinatoricsGraphDef_26 ρ (submoduleMatrixMatrixDef_2 ι *ᵥ u) = _ from MatrixLinearNs150.matrix_sum_eq_lem_82 ρ (submoduleMatrixMatrixDef_2 ι) u, combinatoricsGraphDef_26, prod_mk_sum]
    exact sum_mem fun j _ => (PolynomialRingsNs712 κ).smul_mem (x := (_, _)) (by
      have := matrix_linear_exists_lem_544 κ ⟨ρ₀ j, Algebra.subset_adjoin (.inr ⟨j, rfl⟩)⟩
      rwa [(abs_exists_lem_148 _).2.2.1 j rfl, sum_eq_lem_2360] at this) _
  obtain ⟨p', h_step_hyp_43708, gp⟩ := core_arithmetic_eq_lem_3926 p mp
  have h_step_hyp_18796 : p' * p' = p' := sub_eq_zero.1 (matrix_eq_zero_lem_292 (by simpa only [Prod.mk_mul_mk, Prod.mk_sub_mk, pp, sub_self] using sub_mem (mul_mem gp gp) gp))
  obtain ⟨ε, Y, pm, sumDef_106, hY, P0⟩ : ∃ ε Y, MatrixLinearNs16 D ε ∧ Y ∈ Algebra.adjoin ℝ {artin_galois_iff_lem_86 a} ∧ (∀ u, combinatoricsGraphDef_26 ρ (ε *ᵥ u) = Y * combinatoricsGraphDef_26 ρ u) ∧ p' * Y ≠ 0 := by
    obtain ⟨n, ε, pm, s1, -⟩ := sum_exists_lem_242 D
    obtain ⟨-, -, -, ht⟩ := MatrixLinearNs150.hat (R := ℝ) q₁
    choose Y sumDef_106 hY using fun j => ht (ε j) (E.MatrixLinearNs1048.mvpoly_poly_eq_lem_914.2 fun x => ((pm j).1 x).symm)
    by_contra! z
    obtain ⟨B, hB⟩ := MatrixLinearNs150.poly_deriv_ne_zero_of_inf_place_finrank_lem q₁ r.pair.2.2 r.convex_measure_eq_lem_564 r.cut.1.1
    obtain rfl : p' = 0 := MatrixLinearNs150.matrix_linear_eq_lem_11058 hB fun u => by
      rw [← one_mulVec u, ← s1, sum_mulVec, map_sum, Finset.mul_sum, zero_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [hY j u, ← mul_assoc, z _ _ (pm j) (MatrixLinearNs150.det_eq_of_matrix_lem_74 (sumDef_106 j)) (hY j), zero_mul]
    refine p0 (core_arithmetic_eq_zero_lem_70 fun φ => by_contra fun n => ?_)
    obtain ⟨b, u, v⟩ := submodule_mem_lem_270 gp φ
    refine r.pair.2.1 ?_
    obtain ⟨b', i⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft ℚ b)).1 (fun _ _ h => Subtype.ext
      ((u ▸ polynomialRingsDef_528 q₀.cm.2.2.2.1 (MatrixLinearNs150.matrix_linear_mem_lem_90 φ mp) n).mul_left_cancel (congrArg Subtype.val h))) 1
    rw [← one_mul a, ← map_one κ, ← i, LinearMap.mulLeft_apply, map_mul, v, Matrix.map_zero _ φ.map_zero, zero_mul, zero_mul]
  obtain ⟨s, S⟩ := SchemesCurvesStruct118 complexAnalyticDef_134 pm
  have matrix_linear_mem_lem_2048 := mul_mem h_step_hyp_43708 sumDef_106
  let 𝓡 := MatrixLinearNs556 κ (p' * Y) fun w u => (linear_recurrence_eq_of_matrix_lem_16 (gc u).2.symm matrix_linear_mem_lem_2048).symm
  have le : ∀ {w}, w ∈ PolynomialRingsNs712 κ → w ∈ 𝓡 := fun u => ⟨_, u, rfl⟩
  have r1 : (p, 1) ∈ 𝓡 := ⟨p', gp, by rw [mul_one, mul_assoc, ← linear_recurrence_eq_of_matrix_lem_16 (linear_recurrence_eq_of_matrix_lem_16 rfl h_step_hyp_43708).symm sumDef_106, ← mul_assoc, h_step_hyp_18796]⟩
  have r2 : ∀ x, (combinatoricsGraphDef_26 ρ₀ (s *ᵥ x), combinatoricsGraphDef_26 ρ x) ∈ 𝓡 := fun x => ⟨_, h_step_hyp_31308 _, by
    rw [mul_assoc, mul_assoc, ← hY, ← hY, mulVec_mulVec, mulVec_mulVec, S.mvpolyPolyIdealDef_138]⟩
  have all := propIndicator (D := D) (P := fun g => ∃ g₀ ∈ CoreArithmeticNs4008 D₀, ∃ A₀ A, Lift ρ₀ h_eq_hyp_6376 a₀ g₀ A₀ ∧ Lift ρ ψ a g A ∧ s * g = g₀ * s ∧
      g₀ * (1 - s * (ε * submoduleMatrixMatrixDef_2 ι)) = 1 - s * (ε * submoduleMatrixMatrixDef_2 ι) ∧ (A₀, A) ∈ 𝓡 ∧ (A₀⁻¹, A⁻¹) ∈ 𝓡)
    ⟨1, matrix_linear_mem_lem_1212, 1, 1, core_arithmetic_eq_lem_198, core_arithmetic_eq_lem_198, by simp, one_mul _, one_mem _, by rw [inv_one, inv_one]; exact one_mem _⟩
    fun g x ⟨g₀, m₀, A₀, A, u₀, u, a1, a2, a3, polynomial_rings_le_lem_1128⟩ => ⟨_, matrix_linear_mem_lem_2124 (matrix_linear_mem_lem_1518 _) m₀, _, _, matrix_linear_eq_lem_102 (matrix_linear_eq_lem_616 q₀ (s *ᵥ x)) u₀, matrix_linear_eq_lem_102 (matrix_linear_eq_lem_616 q₁ x) u,
      mul_mem (matrix_linear_mem_lem_556 (S := absDef_436 s) (matrix_eq_lem_1350 pm S x)) (show (g₀, g) ∈ absDef_436 s from a1), by
      have := matrix_linear_mem_lem_556 (S := absDef_436 (1 - s * (ε * submoduleMatrixMatrixDef_2 ι))) (x := ad D₀.L ℝ (s *ᵥ x)) (y := 0) (show _ = _ by rw [mul_zero, mul_sub, matrix_linear_eq_lem_6134 S, mul_one, sub_self])
      rw [mul_assoc, a2, ← show _ = exp _ * _ from this, exp_zero, mul_one], mul_mem (matrix_linear_mem_lem_556 (r2 x)) a3, by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.exp_neg, ← Matrix.exp_neg]; exact mul_mem polynomial_rings_le_lem_1128 (matrix_linear_mem_lem_556 (neg_mem (r2 x)))⟩
  obtain ⟨H, uH⟩ := artin_galois_exists_lem_154 q₁ h log_height_discr_finrank_exists_lem
  have coreArithmeticDef_2634 := fun i => matrix_linear_mem_lem_2124 (matrix_eventually_lem log_height_discr_finrank_exists_lem) (hα i).1.2.1
  choose g₀ m₀ A₀ A u₀ u a1 a2 a3 polynomial_rings_le_lem_1128 using fun i => all _ (coreArithmeticDef_2634 i)
  have rk := hη g₀ A₀ fun i => ⟨m₀ i, u₀ i, fun v => by
    have ce : ∀ {D : PolynomialRingsNs280} {ω} {t : CoreArithmeticNs1920 D.n ℚ}, LinearRecurrenceNs142 D ω → (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * t = t * ω) → artin_galois_iff_lem_86 t * ω = ω * artin_galois_iff_lem_86 t := fun c k =>
      (Submodule.span_le (p := (Subalgebra.centralizer ℝ {artin_galois_iff_lem_86 _}).toSubmodule)).2 (by
        rintro _ ⟨ω, u, rfl⟩ _ rfl; exact Commute.map (k ω u).symm matrixDef_730) (submodule_mem_lem_362 c) _ rfl
    rw [mvpoly_poly_exists_of_ideal_prime_lem S.mvpolyPolyIdealDef_138 S.polynomial_rings_eq_lem_2330 (ce pm.1 (ex i).2) (by
      rw [← Matrix.mul_assoc, ce pm.1 (ex i).2, Matrix.mul_assoc, Matrix.mul_assoc]
      exact congrArg (HMul.hMul ε) ((matrix_eq_lem_2850 (t i) ι).symm.trans ((congrArg submoduleMatrixMatrixDef_2 (ex i).1).trans (matrix_eq_lem_2850 ι _)))) (ce S.pm.1 (q₀.inv i).2.2.1) (a1 i) (a2 i)
      (cont_eq_lem_10 (coreArithmeticDef_2634 i)).1 (cont_eq_lem_10 (m₀ i)).2]
    refine tensor_liouville_eventually_of_tendsto_lem_6 pm S d.cut.matrix_linear_eq_lem_14106.2.2.2 r.cut.2.1 val_fld_3528.le (fun v => ?_) v
    rw [← matrix_eq_lem_2226 log_height_discr_finrank_exists_lem, mulVec_mulVec, mul_sub, mul_assoc h⁻¹, ← show artin_galois_iff_lem_86 (l i) * artin_galois_iff_lem_86 (α i) = artin_galois_iff_lem_86 (α i) * artin_galois_iff_lem_86 (t i) from
      (map_mul matrixDef_730 _ _).symm.trans ((congrArg matrixDef_730 (hα i).2.1).trans (map_mul matrixDef_730 _ _)), Matrix.mul_inv_rev,
      nonsing_inv_nonsing_inv _ (closed_abs_eq_lem_4 log_height_discr_finrank_exists_lem).1.1]
    simpa only [← mul_assoc, (cont_eq_lem_10 log_height_discr_finrank_exists_lem).1, one_mul, mul_assoc _ (artin_galois_iff_lem_86 (α i)), (cont_eq_lem_10 (hα i).1.2.1).1, mul_one] using combinatoricsGraphDef_234 i v⟩
  clear hη combinatoricsGraphDef_234 all ex complexAnalyticDef_134 abs_exists_lem_148
  have IsSumEqPred54 := fun i => (((show Commute _ _ from (u₀ i).2.1).mul_left (matrix_linear_eq_lem_13958 q₀ i)).mul_left (artin_galois_le_lem_3720 q₀ (m₀ i) (u₀ i)).2.1).symm
  have prod_eq_lem_152 := fun i => mul_mem (mul_mem (a3 i) (le (ge i))) (polynomial_rings_le_lem_1128 i)
  have coreArithmeticDef_776 : ∀ i, A i * artin_galois_iff_lem_86 (e i) * (A i)⁻¹ * H⁻¹ = H⁻¹ * artin_galois_iff_lem_86 (e' i) := fun i => by
    obtain ⟨C, coreArithmeticDef_854, c⟩ := (hα i).2.2
    have v := matrix_linear_eq_lem_102 (artin_galois_le_lem_3720 q₁ (coreArithmeticDef_2634 i) (u i)) (matrix_linear_eq_lem_102 (artin_galois_le_lem_3720 q₁ log_height_discr_finrank_exists_lem uH) coreArithmeticDef_854)
    rw [(cont_eq_lem_10 (coreArithmeticDef_2634 i)).2] at v
    have := linear_recurrence_eq_of_matrix_lem_16 (matrix_linear_eq_lem_13958 q₁ i) (matrix_linear_mem_lem_1220 r.convex_measure_eq_lem_564 v.2.1 fun x => by rw [v.2.2, one_mulVec])
    refine (IsUnit.of_mul_eq_one _ (det_abs_eq_lem_8 q₁ coreArithmeticDef_854).2.1).mul_right_cancel ?_
    simp only [mul_assoc] at this ⊢
    rw [this, c, ← mul_assoc, (det_abs_eq_lem_8 q₁ (u i)).2.1, one_mul]
  obtain ⟨y₁, y₂, f, c₁, c₂, c₃, e₁, k⟩ := artin_galois_eq_zero_lem_568 (Q := artin_galois_iff_lem_86 h_eq_hyp_6376 * wittSubspaceDef_1018 ρ₀ z₀ y₀) (a := artin_galois_iff_lem_86 a₀) k₀ (by
      rw [← mul_assoc, matrix_linear_eq_lem_2466 q₀, neg_mul, mul_assoc, (matrix_linear_mem_lem_486 q₀ (.refl _) (matrix_linear_eq_lem_3282 q₀ y₀).symm).eq, mul_assoc])
    ((polynomialRingsDef_528 q₀.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) d.pair.2).map matrixDef_730) (IsSumEqPred54 1) ((IsSumEqPred54 0).mul_right (linear_recurrence_eq_of_matrix_lem_16 rfl mp)) (by
      rw [mul_assoc, ← mul_assoc p, ← linear_recurrence_eq_of_matrix_lem_16 (IsSumEqPred54 0).symm mp, mul_assoc _ p, pp, ← mul_assoc, matrix_linear_exists_lem_1232 q₀ (u₀ 0)]) rk
  obtain ⟨w₁, g₁⟩ := on _ c₁
  obtain ⟨w₂, g₂⟩ := on _ c₂
  obtain ⟨f', g₃⟩ := on _ c₃
  have e₂ := matrix_linear_iff_lem_1024 (y' := 1) (e₁ ▸ add_mem (add_mem (mul_mem (le g₁) (prod_eq_lem_152 1)) (mul_mem (le g₂) (sub_mem (one_mem _) (mul_mem (prod_eq_lem_152 0) r1)))) (le g₃) :
    (1, w₁ * (A 1 * artin_galois_iff_lem_86 (e 1) * (A 1)⁻¹) + w₂ * (1 - A 0 * artin_galois_iff_lem_86 (e 0) * (A 0)⁻¹ * 1) + f') ∈ 𝓡) (one_mem 𝓡)
  have h_eq_hyp_4734 := det_abs_eq_lem_8 q₁ uH
  clear prod_eq_lem_152 IsSumEqPred54 rk a1 a2 a3 polynomial_rings_le_lem_1128 u₀ m₀ ge h_step_hyp_31308 hα on S pos d k₀ e₁ g₁ g₂ c₁ c₂ c₃ hY r1 gp pm coreArithmeticDef_2634
  rw [finrank_eq_lem_188 (e' 1) (e' 0)]
  refine Nat.add_le_add_left (linear_recurrence_le_lem r matrix_linear_mem_lem_2048 P0 (gc g₃).2 uH.2.1 h_eq_hyp_4734.1 (fun b IsCoreArithmeticLtPred24 => ?_) fun v mv => ?_) _
  · let 𝓜 : Submonoid (CoreArithmeticNs1920 m ℝ) := ⟨⟨{b | ∃ c ∈ Algebra.adjoin ℝ {artin_galois_iff_lem_86 a}, ∃ x y, (x, y) ∈ 𝓡 ∧ Commute y (artin_galois_iff_lem_86 a) ∧ b = c * y},
      fun ⟨c, u, x, y, v, w, e⟩ ⟨c', u', x', y', v', w', e'⟩ => ⟨_, mul_mem u u', _, _, mul_mem v v', w.mul_left w', by
        rw [e, e', mul_assoc, ← mul_assoc y, linear_recurrence_eq_of_matrix_lem_16 w u', mul_assoc, mul_assoc]; rfl⟩⟩, 1, one_mem _, 1, 1, one_mem _, .one_left _, (one_mul 1).symm⟩
    have : b ∈ (Algebra.adjoin ℝ _).toSubmodule := matrix_linear_mem_lem_388 q₁ r.pair.2.2 r.convex_measure_eq_lem_564 IsCoreArithmeticLtPred24.symm
    rw [Algebra.adjoin_eq_span] at this
    refine (Submodule.span_le (p := ((Algebra.adjoin ℝ {artin_galois_iff_lem_86 a}).toSubmodule.map (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f')).comap
      (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f' ∘ₗ LinearMap.mulLeft ℝ f'))).2 (fun b u => ?_) this |>.imp fun _ h => ⟨h.1, h.2.symm⟩
    obtain ⟨c, polynomial_rings_eq_of_matrix_lem_166, x, y, v, -, rfl⟩ := (Submonoid.closure_le (S := 𝓜)).2 (by
      rintro _ ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
      exacts [⟨_, Algebra.self_mem_adjoin_singleton _ _, 1, 1, one_mem _, .one_left _, (mul_one _).symm⟩,
        ⟨1, one_mem _, _, _, r2 _, matrix_linear_eq_lem_3282 q₁ _, ((one_mul _).trans (submodule_mem_lem_64 j)).symm⟩]) u
    obtain ⟨c₀, m₀, e₃⟩ := k x (let ⟨_, w, _⟩ := v; (gc w).1)
    obtain ⟨c', m', w⟩ := core_arithmetic_eq_lem_3926 c₀ m₀
    have := matrix_linear_iff_lem_1024 (y' := c' * f') (e₃ ▸ mul_mem (mul_mem (le g₃) v) (le g₃) : (c₀ * f, f' * y * f') ∈ 𝓡) (mul_mem (le w) (le g₃))
    have mvpoly_poly_eq_lem_1628 := linear_recurrence_eq_of_matrix_lem_16 (linear_recurrence_eq_of_matrix_lem_16 rfl matrix_linear_mem_lem_2048).symm polynomial_rings_eq_of_matrix_lem_166
    refine ⟨c * c', Subalgebra.mul_mem _ polynomial_rings_eq_of_matrix_lem_166 m', show _ * (c * c' * f') = _ * (f' * (c * y) * f') from ?_⟩
    rw [← mul_assoc f', linear_recurrence_eq_of_matrix_lem_16 (gc g₃).2.symm polynomial_rings_eq_of_matrix_lem_166, mul_assoc c, mul_assoc c, mul_assoc c, ← mul_assoc _ c, ← mul_assoc _ c, mvpoly_poly_eq_lem_1628, mul_assoc c,
      mul_assoc c, this]
  obtain ⟨v0, v1⟩ := (abs_sum_iff_lem_2 (matrix_inj_eq_lem_40 ((map_mul matrixDef_730 _ _).trans ((IsUnit.of_mul_eq_one _ h_eq_hyp_4734.1).mul_left_cancel (by
    rw [← mul_assoc, ← sum_eq_lem_954, ← coreArithmeticDef_776, mul_assoc, ← coreArithmeticDef_776, ← mul_assoc, matrix_linear_exists_lem_1232 q₁ (u 0)]))))).1 mv
  have ev : ∀ i, (A i * artin_galois_iff_lem_86 (e i) * (A i)⁻¹) *ᵥ H⁻¹ *ᵥ matrix_linear_prop_of_prime_lem_26 v = H⁻¹ *ᵥ matrix_linear_prop_of_prime_lem_26 (e' i *ᵥ v) := fun i => by
    rw [mulVec_mulVec, coreArithmeticDef_776, ← mulVec_mulVec, ← matrix_eq_lem_1592]; rfl
  have := congrArg (· *ᵥ H⁻¹ *ᵥ matrix_linear_prop_of_prime_lem_26 v) e₂
  simp only [mul_one, ← mulVec_mulVec _ (p' * Y), add_mulVec, ← mulVec_mulVec _ w₁, ← mulVec_mulVec _ w₂, sub_mulVec, one_mulVec, ev, v0, v1,
    sub_self, show matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 m ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero, zero_add] at this
  exact (mulVec_mulVec _ _ f').symm.trans this

end PureShimura.MatrixLinearNs1676.MatrixLinearNs1370
