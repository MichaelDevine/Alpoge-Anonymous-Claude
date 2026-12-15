import Proofs.ComplexAnalytic.CoreArithmeticNs2522SumExists310
import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspaceEqPart3
import Proofs.AbelianHeights.CoreArithmeticNs2522MatrixLinearIff
import Proofs.ArtinGalois.CoreArithmeticNs2522AbsExistsPred238
import Proofs.PolynomialRings.CoreArithmeticNs2522DerivEqMvpoly
import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspaceEqPart4

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K MvPolynomial Filter Topology Height Module

private theorem sum_prod_ne_zero_of_mvpoly_poly_lem {ι : Type} {d : ℕ} {ρ : (Fin d → Option (Option (Fin 1))) → ℂ}
    (alg : ∀ m, IsAlgebraic ℚ (ρ m)) (b : ι) (f : Option (Fin 1) → ι)
    (ne : (∑ m, C (ρ m) * ∏ j, X ((m j).elim b f) : MvPolynomial ι ℂ) ≠ 0) : ∃ S : Set ℂ, S.Finite ∧ ∀ v : ι → ℂ,
      v (f none) ≠ 0 → v (f (some 0)) / v (f none) ∉ S → IsAlgebraic ℚ (v (f (some 0)) / v (f none)) →
        eval v (∑ m, C (ρ m) * ∏ j, X ((m j).elim b f)) = 0 → IsAlgebraic ℚ (v b / v (f none)) := by
  let A := algebraicClosure ℚ ℂ
  let p : Polynomial (Polynomial A) := ∑ m, .C (.C ⟨ρ m, mem_algebraicClosure_iff.2 (alg m)⟩) *
    ∏ j, (m j).elim .X (·.elim 1 fun _ => .C .X)
  have val : ∀ v : ι → ℂ, v (f none) ≠ 0 → eval v (∑ m, C (ρ m) * ∏ j, X ((m j).elim b f)) = v (f none) ^ d *
      p.eval₂ (Polynomial.eval₂RingHom (algebraMap A ℂ) (v (f (some 0)) / v (f none))) (v b / v (f none)) := by
    intro v v₀
    rw [← Polynomial.coe_eval₂RingHom, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_mul, map_prod, map_prod, mul_left_comm, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine congrArg₂ _ (by simp) (Finset.prod_congr rfl fun j _ => ?_)
    rcases m j with _ | _ | i <;> simp [mul_div_cancel₀ _ v₀, Fin.fin_one_eq_zero]
  have p₀ : p ≠ 0 := fun z => mul_ne_zero ne (X_ne_zero (f none)) (MvPolynomial.funext fun v => by
    rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
    exact fun v₀ => by rw [val v v₀, z, Polynomial.eval₂_zero, mul_zero])
  refine ⟨_, (Polynomial.finite_setOfPred_isRoot (Polynomial.leadingCoeff_ne_zero.2 p₀)).image (↑),
    fun v v₀ out a zero => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : A, algebraMap A ℂ u = v (f (some 0)) / v (f none) :=
    ⟨⟨_, mem_algebraicClosure_iff.2 a⟩, rfl⟩
  refine IsAlgebraic.restrictScalars (S := A) ℚ ⟨p.map (Polynomial.evalRingHom u), fun z => out ⟨u, ?_, hu⟩, ?_⟩
  · simpa using congrArg (·.coeff p.natDegree) z
  · rw [val v v₀, ← hu] at zero
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← (mul_eq_zero.1 zero).resolve_left (pow_ne_zero _ v₀)]
    congr 1
    ext <;> simp

private theorem abs_exists_of_matrix_lem_2 {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) {s t : MatrixLinearNs1568 (Fin g) N}
    (free : ∀ c d : ℂ, (∀ a, c * core_arithmetic_nonempty_lem N Ω a s = d * core_arithmetic_nonempty_lem N Ω a t) → c = 0 ∧ d = 0) :
    ∃ r, {u | ∃ a, core_arithmetic_nonempty_lem N Ω a s ≠ 0 ∧ core_arithmetic_nonempty_lem N Ω a t / core_arithmetic_nonempty_lem N Ω a s = u} ∈ 𝓝 r := by
  obtain ⟨φ, d, e⟩ := complex_analytic_ne_zero_of_diff_lem (N := N) h
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  have matrix_linear_eq_lem_6810 (b) := analytic_prop_of_diff_on_diff_lem_2 isOpen_univ (d b).differentiableOn
  obtain ⟨w, hw⟩ : ∃ w, φ s w ≠ 0 := by
    by_contra! z
    exact one_ne_zero (free 1 0 fun a => by obtain ⟨c, -, k⟩ := e a; simp [k, z]).1
  have sum_ne_zero_of_abs_lem := (d s).continuous.continuousAt.eventually_ne hw
  rcases ((matrix_linear_eq_lem_6810 t w trivial).fun_div (matrix_linear_eq_lem_6810 s w trivial) hw).eventually_constant_or_nhds_le_map_nhds with k | k
  · have := (matrix_linear_eq_lem_6810 t).eq_of_eventuallyEq ((analyticOnNhd_const (v := φ t w / φ s w)).mul (matrix_linear_eq_lem_6810 s))
      ((sum_ne_zero_of_abs_lem.and k).mono fun z q => (div_eq_iff q.1).1 q.2)
    refine absurd (free (φ t w / φ s w) 1 fun a => ?_).2 one_ne_zero
    obtain ⟨c, -, q⟩ := e a
    simp only [q, Pi.smul_apply, smul_eq_mul, congrFun this (convex_measure_exists_lem_240 Ω a)]
    ring
  · refine ⟨_, k (sum_ne_zero_of_abs_lem.mono fun z q => ⟨P.symm z, ?_⟩)⟩
    obtain ⟨c, c₀, r⟩ := e (P.symm z)
    rw [← hP, P.apply_symm_apply] at r
    simp [r, c₀, q, mul_div_mul_left]

theorem AbelianHeightsStruct42 {N : ℕ} (N₀ : N ≠ 0) (hN : 8 ∣ N) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (ArtinGaloisNs2794 1 N L) := by
  classical
  have even : 2 ∣ N := dvd_trans ⟨4, rfl⟩ hN
  have M₀ := mul_ne_zero N₀ (computableDef_38 1 N).factorial_ne_zero
  obtain ⟨L, _, _, ⟨z⟩⟩ := (artin_galois_eq_lem_2828 1 _ M₀ (even.mul_right _)).1
  obtain ⟨f, d, ρ, -, free, -, rel⟩ := witt_subspace_prop_lem_376 witt_subspace_ne_zero_lem_184 abelian_heights_eq_lem_2260 witt_subspace_exists_lem_28 1 N _ L z
    (even_iff_two_dvd.2 even) (witt_subspace_eq_lem_2262 N₀ (even_iff_two_dvd.2 even)) M₀ dvd_rfl
  obtain ⟨y, hy, -⟩ := abelian_heights_eq_lem_2260 1 N _ L z M₀ (dvd_mul_right _ _) 0
  rw [show core_arithmetic_eq_lem_118 _ 0 = 0 by ext <;> simp [core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem]] at hy
  choose S fin alg using fun b : {b // b ∉ Set.range f} => sum_prod_ne_zero_of_mvpoly_poly_lem (ρ := fun m => z.i (ρ b m))
    (fun m => (Algebra.IsAlgebraic.isAlgebraic (ρ b m)).algHom z.i.toRatAlgHom) b.1 f fun e => by
      obtain ⟨a, ha⟩ := (rel b b.2).2
      exact ha (by rw [e, map_zero, map_zero])
  obtain ⟨r, hr⟩ := abs_exists_of_matrix_lem_2 z.absDef_314 (s := f none) (t := f (some 0)) fun c d k => by
    have := free (C c * X none - C d * X (some 0)) 1 ((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _))
      fun a => by simp [k a]
    exact ⟨by simpa using congrArg (eval (Pi.single none 1)) this,
      by simpa using congrArg (eval (Pi.single (some 0) 1)) this⟩
  obtain ⟨u, hu, sum_ne_zero_of_abs_lem⟩ := abs_eq_lem_1194.inter_nhds_nonempty (eventually_mem_nhds_iff.2 hr)
  obtain ⟨F, _, _, i, -, -, v, -, -, core_arithmetic_eq_lem_15176⟩ := artin_galois_mem_lem_324 z.i z.i (x := fun _ : Unit => u) fun _ => hu
  have inj : Function.Injective fun m : ℕ => v () + (m : F)⁻¹ := fun m n e =>
    Nat.cast_injective (inv_injective (add_left_cancel e))
  have lim : Tendsto (fun m : ℕ => i (v () + (m : F)⁻¹)) cofinite (𝓝 u) := by
    simpa [core_arithmetic_eq_lem_15176, Nat.cofinite_eq_atTop] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).const_add u
  obtain ⟨m, ⟨a, a₀, ha⟩, out, high⟩ := ((lim.eventually sum_ne_zero_of_abs_lem).and (((i.injective.comp inj).tendsto_cofinite.eventually
    (Set.finite_iUnion fin).compl_mem_cofinite).and (inj.tendsto_cofinite.eventually (Northcott.finite_le
      (h := logHeight₁) ((logHeight y / finrank ℚ L + 5) * finrank ℚ F)).compl_mem_cofinite))).exists
  have out' : core_arithmetic_nonempty_lem N z.Ω a (f (some 0)) / core_arithmetic_nonempty_lem N z.Ω a (f none) ∉ ⋃ b, S b := by rwa [ha]
  generalize v () + (m : F)⁻¹ = q at ha high
  have ratio : IsAlgebraic ℚ (core_arithmetic_nonempty_lem N z.Ω a (f (some 0)) / core_arithmetic_nonempty_lem N z.Ω a (f none)) :=
    ha ▸ (Algebra.IsAlgebraic.isAlgebraic q).algHom i.toRatAlgHom
  obtain ⟨K, _, _, j, e, e', x, he, matrix_linear_eq_zero_lem_1192, hx⟩ := artin_galois_mem_lem_324 z.i i
    (x := fun b => core_arithmetic_nonempty_lem N z.Ω a b / core_arithmetic_nonempty_lem N z.Ω a (f none)) fun b => by
      by_cases k : b ∈ Set.range f
      · obtain ⟨_ | k, rfl⟩ := k
        · exact div_self a₀ ▸ isAlgebraic_one
        · exact Subsingleton.elim 0 k ▸ ratio
      · exact alg ⟨b, k⟩ _ a₀ (fun o => out' (Set.mem_iUnion.2 ⟨_, o⟩)) ratio ((rel b k).1 a)
  have convexMeasureDef_866 : PolynomialRingsRepresentsNs j x (core_arithmetic_nonempty_lem N z.Ω a) := ⟨_, a₀, funext fun b => by simp [hx, mul_div_cancel₀ _ a₀]⟩
  have ry : PolynomialRingsRepresentsNs j (fun b => e (y b)) (core_arithmetic_nonempty_lem N z.Ω 0) := hy.imp fun κ k => ⟨k.1, by simp [k.2, funext_iff, he]⟩
  obtain ⟨K', _, _, j', k⟩ := witt_subspace_exists_of_inf_place_fin_place_lem_2 z.absDef_314 N₀ (dvd_trans ⟨2, rfl⟩ hN) convexMeasureDef_866 ry
  choose w hw using k
  refine ⟨K', _, ‹_›, ⟨z.Ω, a, j', w, z.absDef_314, hw, fun Q n => complex_analytic_eq_zero_of_mvpoly_poly_lem_16 z.absDef_314 N₀ fun rat => high ?_⟩⟩
  have le := log_height_finrank_le_lem_12 z.absDef_314 N₀ hN rat convexMeasureDef_866 (y := fun b => e (y b)) (by
    rwa [show matrixMatrixDef_44 N z.Ω = core_arithmetic_nonempty_lem N z.Ω 0 from funext fun b => by simp [witt_subspace_ne_zero_lem_248 z.absDef_314, matrixMatrixDef_44, mvpoly_poly_eq_lem_4, sym, ex]])
  have two : (fun k => e' (![q, 1] k)) = x ∘ ![f (some 0), f none] := funext fun k => j.injective (by
    fin_cases k <;> simp [matrix_linear_eq_zero_lem_1192, hx, ha, a₀])
  have d₀ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  change logHeight₁ q ≤ _
  rw [← div_le_iff₀ (Nat.cast_pos.2 finrank_pos), ← div_one q, logHeight₁_div_eq_logHeight, ← LinearRecurrenceNs142.AbelianHeightsNs252.log_height_finrank_eq_lem_24 e',
    ← LinearRecurrenceNs142.AbelianHeightsNs252.log_height_finrank_eq_lem_24 e, div_le_iff₀ d₀, add_mul, div_mul_cancel₀ _ d₀.ne']
  exact (two ▸ logHeight_comp_le _ x).trans (le.trans_eq (by norm_num))

end CoreArithmeticNs2522
