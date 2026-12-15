import Proofs.CombinatoricsGraph.WTotDegAbs
import Proofs.WittSubspace.FMatrixMatrix106
import Proofs.ArtinGalois.FArtinGaloisMvpoly
import Proofs.CombinatoricsGraph.YSumProdLe
import Proofs.ArtinGalois.YMatrixLinearEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.H.F
open MvPolynomial W W.PolynomialRingsNs1122 A V K
open LinearRecurrenceNs124 (MvpolyPolyStruct30)
open MatrixLinearNs2372.F (AlgebraicNumbers)
theorem matrix_linear_eq_lem_2888 (e c : ℕ) (rel : PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : MvpolyPolyStruct108 => h e) c) : PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun _ : True => matrix_linear_prop_of_matrix_lem e) c := by
  intro κ Λ _ _ ω j Y k k' a p h b l linear_recurrence_eq_lem_476 kY hi hr hd polynomialRingsDef_692 artin_galois_le_lem_2234 matrix_linear_eq_lem_4104 p0 hx H
  obtain ⟨M, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := abelian_heights_eq_zero_lem_6 (Δ := matrixDef_2 e (Fintype.card κ) Y) hi hd (by
    simpa only [witt_subspace_exists_lem_62, matrixDef_2, Nat.cast_id] using matrix_linear_le_lem_12 _ ω hr (wt := 1) (p := fun o => IsAbsPropPred2 (b o)) fun o => supp_tot_deg_le_lem_8 ((artin_galois_le_lem_2234 o).1.trans (mul_one Y).ge)) matrix_linear_eq_lem_4104 p0 hx H
  have hM : ∀ t, ∑ i, |(M t i : ℝ)| ≤ Real.exp (mvpoly_poly_eq_lem_1986 e (Fintype.card κ) Y : ℕ) := fun t => by
    have := m1 t
    rw [mvpoly_poly_eq_lem_1986]
    simp only [Nat.cast_id]
    generalize (e + 1) * (matrixDef_2 e (Fintype.card κ) Y * (e + 1) ^ e * 1) = δ at this ⊢
    rw [Nat.cast_mul, Real.exp_nat_mul]
    refine (show _ ≤ ((2 * (δ + 1) : ℕ) : ℝ) ^ Fintype.card (Option Λ) by exact_mod_cast this).trans ((pow_le_pow_right₀ (by
      exact_mod_cast (by omega : 1 ≤ 2 * (δ + 1))) l).trans ?_)
    gcongr
    linarith [Real.add_one_le_exp (2 * (δ + 1) : ℕ)]
  let q : Option (Fin (e + 1)) → MvPolynomial κ ℂ := fun o => o.elim (IsAbsPropPred2 a) (mvpoly_poly_le_of_submodule_lem M fun i => IsAbsPropPred2 (b i))
  have hq : (fun v o => eval v (q o)) = fun v (o : Option _) => o.elim (complexAnalyticDef_58 v a) (mvpoly_poly_le_of_submodule_lem M fun i => complexAnalyticDef_58 v (b i)) := by
    funext v o; cases o <;> simp only [q, Option.elim, artin_galois_prop_of_mvpoly_poly_lem_394, witt_subspace_exists_lem_62]
  have mvpolyPolyIdealDef_142 : ∀ o, (q o).totalDegree ≤ Y * core_arithmetic_eq_lem_20546 k o := fun o => by
    cases o
    exacts [supp_tot_deg_le_lem_8 (polynomialRingsDef_692.1.trans (Nat.le_mul_of_pos_right Y linear_recurrence_eq_lem_476)), tot_deg_le_of_mvpoly_poly_lem_222 M (fun i => supp_tot_deg_le_lem_8 ((artin_galois_le_lem_2234 i).1.trans (mul_one Y).ge)) _]
  have core_arithmetic_le_lem_4728 := complex_analytic_eq_zero_of_mvpoly_poly_lem_12 ω (core_arithmetic_eq_lem_20546 k) q
  have core_arithmetic_le_lem_2850 := matrix_linear_le_lem_12 _ ω hr mvpolyPolyIdealDef_142
  rw [hq] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
  obtain ⟨d, d0, d1, core_arithmetic_le_lem_3474⟩ := rel _ _ (PolynomialRingsNs2010 ω) (complexAnalyticDef_58 · a) (fun v => mvpoly_poly_le_of_submodule_lem M fun i => complexAnalyticDef_58 v (b i)) k (matrixDef_2 e (Fintype.card κ) Y)
    ((mvpoly_poly_eq_lem_1986 e (Fintype.card κ) Y : ℕ) + (Y + Y * (Y + Y * (matrixLinearDef_1292 e (Fintype.card κ) c Y : ℕ) + 1))) (by positivity)
    ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, {v ∈ PolynomialRingsNs2010 ω | ∃ n : Fin e → ℕ, (∀ i, n i ≤ matrixLinearDef_1292 e (Fintype.card κ) c Y) ∧ v ∘ j = fun i => (n i : ℂ)},
      fun _ m => m.1, fun v ⟨m, n, n1, polynomial_rings_not_lem_24⟩ => ⟨1, one_ne_zero, fun o => by
        rw [one_pow, one_mul]
        cases o
        exacts [MatrixLinearNs852.mono (witt_subspace_prop_lem_538 hd Y.cast_nonneg m n1 polynomial_rings_not_lem_24 polynomialRingsDef_692) (le_add_of_nonneg_left (Nat.cast_nonneg _)),
          MatrixLinearNs852.matrix_linear_prop_of_mvpoly_poly_lem_16 _ _ _ (fun i _ => witt_subspace_prop_lem_538 hd Y.cast_nonneg m n1 polynomial_rings_not_lem_24 (artin_galois_le_lem_2234 i)) (hM _)]⟩, fun J h_log_hyp_242 P hP z => by
        simp only [← congrFun hq, ← sum_exists_of_mvpoly_poly_lem_4] at z ⊢
        exact core_arithmetic_eq_lem_9302 (combinatorics_graph_eq_lem_462 hi hd) (linear_recurrence_eq_lem_476.trans_le kY) hr (tot_deg_le_of_mvpoly_poly_lem_108 mvpolyPolyIdealDef_142 hP) fun v m n n1 polynomial_rings_not_lem_24 => z v ⟨m, n, fun i => (n1 i).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h_log_hyp_242.trans (by gcongr)))), polynomial_rings_not_lem_24⟩⟩ ⟨id, log_sum_prod_exists_lem⟩ abelian_heights_eq_lem_2914
  obtain ⟨d2, d3⟩ := polynomial_rings_prop_lem_1936 core_arithmetic_le_lem_3474 (witt_subspace_mem_lem_512 ω)
  clear core_arithmetic_le_lem_3474 rel core_arithmetic_le_lem_2850 m1
  rw [IsMvpolyPolyCardExistsPred10]
  generalize mvpoly_poly_eq_lem_1986 e (Fintype.card κ) Y = WittSubspaceNs1172 at *
  generalize matrixLinearDef_1292 e (Fintype.card κ) c Y = G at *
  generalize matrixDef_2 e (Fintype.card κ) Y = Δ at *
  rw [Fintype.card_fin] at d1 d3
  push_cast at d1 d3 ⊢
  refine ⟨d, d0, MatrixLinearNs852.mono d1 (le_add_of_le_of_nonneg (by gcongr) (by positivity)), fun O ρ r => d2 O ρ fun t => ?_, fun φ => (d3 φ).trans ?_⟩
  · rw [mvpoly_poly_le_of_submodule_lem, Finset.mul_sum]
    exact sum_mem fun i _ => mul_left_comm ρ _ _ ▸ mul_mem (intCast_mem O _) (r i)
  have : ‖φ ∘ mvpoly_poly_le_of_submodule_lem M fun i => complexAnalyticDef_58 ω (b i)‖ ≤ Real.exp WittSubspaceNs1172 * ‖φ ∘ fun i => complexAnalyticDef_58 ω (b i)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => by
    rw [Function.comp_apply, artin_galois_prop_of_mvpoly_poly_lem_394]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))))
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (φ ∘ fun i => complexAnalyticDef_58 ω (b i)) i) (abs_nonneg _)
  rw [Real.exp_add, mul_assoc, Real.exp_nat_mul]
  refine mul_le_mul (by gcongr) ((pow_le_pow_left₀ (norm_nonneg _) this k).trans ?_) (by positivity) (by positivity)
  rw [mul_pow]
  gcongr
  exact Real.one_le_exp WittSubspaceNs1172.cast_nonneg
theorem matrix_linear_eq_lem_2498 {e n c c' : ℕ} (core : PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun _ : True => matrix_linear_prop_of_matrix_lem e) c) (hc : ∀ r ≤ n, PureShimuraBounds.MatrixLinearNs1368.PolynomialRingsNs1260 c' fun x => x * IsMvpolyPolyCardExistsPred10 e r c (x * (x * x + x * x))) :
    PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : IsMvpolyPolyFinrankIffPred2 => h e n) (2 * c') := by
  classical
  intro κ Λ _ _ ω j Q k k' B a a' p h b b' ln h_log_hyp_48 h_eq_hyp_6208 _ constantZero hi hr polynomialRingsDef_692 sa' a0 p0 artin_galois_le_lem_2234 hx H
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ : ∃ Y : ℕ, Q + 1 ≤ Y ∧ B ≤ Y ∧ (Y : ℝ) + 2 ≤ (Q + B + 2) ^ 2 := ⟨Q + 1 + ⌊B⌋₊, by omega, by
    push_cast; linarith [Nat.lt_floor_add_one B, Q.cast_nonneg (α := ℝ)], by
    push_cast; nlinarith [Nat.floor_le constantZero, Q.cast_nonneg (α := ℝ)]⟩
  have val_fld_2586 : Fintype.card (Option Λ) ≤ Y := by rw [Fintype.card_option]; omega
  let m : Option Λ → MvPolynomial κ MvpolyPolyStruct30 := fun o => o.elim a' b'
  let E (f : MvPolynomial κ MvpolyPolyStruct30) (o : Option Λ) := ∏ i, Function.update m o f i
  let ν : Option Λ → MvPolynomial κ MvpolyPolyStruct30 := fun o => o.elim a' b
  let β (v : κ → ℂ) (o : Option Λ) := o.elim 1 fun l => complexAnalyticDef_58 v (b l) / complexAnalyticDef_58 v (b' l)
  have artinGaloisDef_678 : ∀ f o, MatrixLinearNs466 B Q f → MatrixLinearNs466 (Y * Y : ℕ) (Y * Y) (E f o) := fun f o s => MatrixLinearNs466.mono (MatrixLinearNs466.sum_prod_mem_of_mvpoly_poly_lem (B := B) (Q := Q) fun i => by
    rcases eq_or_ne i o with rfl | q
    · rwa [Function.update_self]
    · rw [Function.update_of_ne q]; cases i; exacts [sa', (artin_galois_le_lem_2234 _).2.1]) (by push_cast; gcongr; exact val_fld_2586) (by gcongr; exacts [val_fld_2586, by omega])
  have h_step_hyp_24422 : ∀ o, MatrixLinearNs466 B Q (ν o) := fun o => by cases o; exacts [sa', (artin_galois_le_lem_2234 _).1]
  have e0 : E a' none = ∏ i, m i := congrArg Finset.univ.prod (Function.update_eq_self none m)
  have coreArithmeticDef_222 : ∀ v f o, complexAnalyticDef_58 v (m o) ≠ 0 → complexAnalyticDef_58 v (E f o) = complexAnalyticDef_58 v (E a' none) * (complexAnalyticDef_58 v f / complexAnalyticDef_58 v (m o)) := fun v f o q => by
    rw [e0, ← Finset.mul_prod_erase _ m (Finset.mem_univ o), show E f o = _ from Finset.prod_update_of_mem (Finset.mem_univ o) m f,
      Finset.sdiff_singleton_eq_erase, map_mul, map_mul]
    field_simp
  have nz : ∀ v, complexAnalyticDef_58 v (E a' none * E a' none) ≠ 0 ↔ ∀ o, complexAnalyticDef_58 v (m o) ≠ 0 := fun v => by
    rw [map_mul, mul_self_ne_zero, e0, map_prod, Finset.prod_ne_zero_iff]; simp only [Finset.mem_univ, true_imp_iff]
  have artin_galois_le_lem_2990 : ∀ v, (∀ o, complexAnalyticDef_58 v (m o) ≠ 0) → ∀ o, complexAnalyticDef_58 v (E (ν o) o * E a' none) = complexAnalyticDef_58 v (E a' none * E a' none) * β v o ∧
      complexAnalyticDef_58 v (E a none * E (ν o) o * (E a' none * E a' none) ^ k) = complexAnalyticDef_58 v (E a' none * E a' none) ^ (k + 1) * (complexAnalyticDef_58 v a / complexAnalyticDef_58 v a' * β v o) :=
    fun v q o => by
      have : complexAnalyticDef_58 v (ν o) / complexAnalyticDef_58 v (m o) = β v o := by cases o; exacts [div_self (q none), rfl]
      simp only [map_mul, map_pow, coreArithmeticDef_222 v (ν o) o (q o), coreArithmeticDef_222 v a none (q none), this]
      exact ⟨by ring, by simp only [m, Option.elim]; ring⟩
  have mω : ∀ o, complexAnalyticDef_58 ω (m o) ≠ 0 := fun o => by cases o; exacts [a0, (artin_galois_le_lem_2234 _).2.2]
  have le : Y * Y + Y * Y ≤ Y * (Y * Y + Y * Y) := Nat.le_mul_of_pos_left _ (by omega)
  have convexMeasureDef_642 : Y ≤ Y * (Y * Y + Y * Y) := ((Nat.le_mul_self Y).trans (Nat.le_add_left _ _)).trans le
  have l1 : Y * Y + Y * Y + k * (Y * Y + Y * Y) ≤ Y * (Y * Y + Y * Y) := by rw [← one_add_mul]; gcongr; omega
  choose d d0 d1 d2 using fun o => core κ Λ ω j _ (k + 1) k' (E a none * E (ν o) o * (E a' none * E a' none) ^ k) p h
    (fun o => E (ν o) o * E a' none) (val_fld_2586.trans convexMeasureDef_642) k.succ_pos (by omega) hi
    (fun o => let ⟨R, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := (hr o).1; ⟨R, r1, by omega, fun m => ⟨(matrix_linear_le_lem_238 m).1.trans (by omega), (matrix_linear_le_lem_238 m).2⟩, matrix_linear_le_lem_1950⟩)
    (fun o => let ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := (hr o).2; ⟨P, p1, p2, fun σ v t q => (core_arithmetic_ne_zero_lem_70 σ v t q).trans (by
      gcongr; exacts [y2.trans (Nat.cast_le.2 convexMeasureDef_642), le_add_of_nonneg_right (norm_nonneg _), by omega])⟩)
    (MatrixLinearNs466.mono (MatrixLinearNs466.mul (MatrixLinearNs466.mul (artinGaloisDef_678 _ _ polynomialRingsDef_692) (artinGaloisDef_678 _ _ (h_step_hyp_24422 o))) (by
      simpa only [Finset.prod_const, Finset.card_range] using MatrixLinearNs466.sum_prod_mem_of_mvpoly_poly_lem (s := .range k) fun _ => MatrixLinearNs466.mul (artinGaloisDef_678 _ none sa') (artinGaloisDef_678 _ none sa')))
      (by exact_mod_cast l1) l1) (fun o => MatrixLinearNs466.mono (MatrixLinearNs466.mul (artinGaloisDef_678 _ _ (h_step_hyp_24422 o)) (artinGaloisDef_678 _ _ sa')) (by exact_mod_cast le) le)
    ((nz ω).2 mω) p0 (fun i => by
      obtain ⟨l, l', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := hx i
      refine ⟨some l, some l', ?_⟩
      rw [map_sub, map_mul _ _ (X _), map_sub, eval₂Hom_X', (artin_galois_le_lem_2990 ω mω _).1, (artin_galois_le_lem_2990 ω mω _).1]
      exact ⟨mul_ne_zero ((nz ω).2 mω) (div_ne_zero witt_subspace_eq_lem_336 (mω (some l'))), by rw [← mul_sub, mul_assoc, sub_eq_zero]; exact congrArg _ core_arithmetic_exists_lem_182⟩)
    fun N₀ => by
      obtain ⟨N, n, K, K0, H⟩ := H N₀
      refine ⟨N, n, K, K0, fun v mv q q' ρ r => ?_⟩
      replace q : complexAnalyticDef_58 v (E a' none * E a' none) ≠ 0 := q
      have witt_subspace_eq_lem_336 := (nz v).1 q
      replace r : ∀ l, ‖β v l‖ ≤ ρ := fun l => mul_div_cancel_left₀ (β v l) q ▸ (artin_galois_le_lem_2990 v witt_subspace_eq_lem_336 l).1 ▸ r l
      have := H v mv (witt_subspace_eq_lem_336 none) q' ρ (norm_one.ge.trans (r none)) fun l => ⟨witt_subspace_eq_lem_336 (some l), r (some l)⟩
      simp only [show ν none = a' from rfl]
      rw [(artin_galois_le_lem_2990 v witt_subspace_eq_lem_336 o).2, mul_div_cancel_left₀ _ (pow_ne_zero _ q), norm_mul, mul_pow, mul_right_comm]
      exact (mul_le_mul this (pow_le_pow_left₀ (norm_nonneg _) (r o) N) (by positivity) ((by positivity : _ ≤ _).trans this)).trans_eq (by ring)
  simp only [(artin_galois_le_lem_2990 ω mω _).1, (artin_galois_le_lem_2990 ω mω _).2] at d2
  have : (Fintype.card (Option Λ) : ℝ) * (IsMvpolyPolyCardExistsPred10 e (Fintype.card κ) c (Y * (Y * Y + Y * Y)) : ℕ) ≤ (Q + B + 2) ^ (2 * c') := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 val_fld_2586) (Nat.cast_nonneg _)).trans (Eq.trans_le (by simp [IsMvpolyPolyCardExistsPred10, matrixLinearDef_1292, mvpoly_poly_eq_lem_1986, matrixDef_2])
      ((le_abs_self _).trans ((hc _ ln Y Y.cast_nonneg).trans ?_)))
    rw [pow_mul]; gcongr
  exact ⟨∏ o, d o, Finset.prod_ne_zero_iff.2 fun o _ => d0 o, MatrixLinearNs852.mono (MatrixLinearNs852.sum_prod_mem_of_mvpoly_poly_lem _ d _ fun o _ => d1 o) (by simpa using this),
    Le.mono (ideal_prime_eq_zero_lem ((nz ω).2 mω) rfl d1 d2) this⟩
theorem abs_eq_lem_1088 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {e r c : ℕ} (_ : e ≤ submoduleAbsDef_18) (_ : r ≤ submoduleAbsDef_18) (_ : c ≤ PureShimuraBounds.A 5 submoduleAbsDef_18) : PureShimuraBounds.MatrixLinearNs1368.PolynomialRingsNs1260 (PureShimuraBounds.A 40 submoduleAbsDef_18) fun x => x * IsMvpolyPolyCardExistsPred10 e r c (x * (x * x + x * x)) := by
  simp only [IsMvpolyPolyCardExistsPred10, matrixLinearDef_1292, mvpoly_poly_eq_lem_1986, matrixDef_2]
  repeat' first | (with_reducible first | apply PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_60 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.pm abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.tensorPower abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.matrixLinearDef_1376 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.submoduleAbsDef_2 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_192 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.suppCoeffSumDef_2 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418) | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_›
theorem matrix_linear_exists_lem_244 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {e n : ℕ} (a : e ≤ submoduleAbsDef_18) (b : n ≤ submoduleAbsDef_18) : ∃ c ≤ PureShimuraBounds.A 41 submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : IsMvpolyPolyFinrankIffPred2 => h e n) c :=
  let ⟨c, l, h⟩ := combinatorics_graph_eq_lem_3470 abs_lt_lem_418 a
  ⟨_, PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)) le_rfl, matrix_linear_eq_lem_2498 (matrix_linear_eq_lem_2888 e c h) fun _ t => abs_eq_lem_1088 abs_lt_lem_418 a (t.trans b) l⟩
end PureShimura.PolynomialRingsNs1568.H.F
namespace PureShimura.PolynomialRingsNs1568.H.F
open MvPolynomial W W.PolynomialRingsNs1122 A V K
open MatrixLinearNs2372.F (AlgebraicNumbers)
theorem abs_exists_lem_330 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (polynomial_rings_prop_lem_342 : IsMvpolyPolyValIffPred2) {n : ℕ} (_ : n ≤ submoduleAbsDef_18) : ∃ c ≤ PureShimuraBounds.A 5 submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : IsPolynomialRingsNeZeroPred46 => h n) c := ⟨1 + n ^ 2 + n + n * n + 1, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun D r M w z Δ hn hM E A M' k a y artin_galois_mem_lem_526 M0 d f v => by
  obtain ⟨β, hβ⟩ := (polynomial_rings_prop_lem_342 D).1
  obtain ⟨cd, c⟩ := ex polynomial_rings_prop_lem_342 hβ
  have S : PolynomialRingsNs2078 M' w z (core_arithmetic_eq_lem_20546 k) (fun y (o : Option _) => o.elim (a y) (z y)) some := ⟨fun o => by
    cases o; exacts [f, (mul_one w).symm ▸ witt_subspace_eq_lem_1516 (E.polynomial_rings_iff_lem_218 _) d], fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨m, l, H, h1, -, h2, -⟩ := c.witt_subspace_eq_lem_6 E S (deg_ne_lem E M0 E.pos.2.2.2.1 S.polynomial_rings_iff_lem_218 le_rfl) (witt_subspace_mem_lem_432 E M0 S artin_galois_mem_lem_526) (k := k) (isWeightedHomogeneous_X ℂ _ none)
  refine artin_galois_ne_zero_of_mvpoly_poly_lem_36 h1 (by simpa only [eval_X, Option.elim_none] using h2) v ((Nat.mul_le_mul_right _ l).trans ?_)
  have h1 : deriv_eq_zero_lem D ≤ n := (Nat.div_le_self _ _).trans ((Matrix.rank_le_width _).trans hn)
  have h2 := E.pos.2.2.2.2
  generalize deriv_eq_zero_lem D = e at h1 ⊢
  have p : ∀ {a i j}, a ≤ Δ + M' + k + 2 → i ≤ j → a ^ i ≤ (Δ + M' + k + 2) ^ j := fun a b =>
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  simp only [pow_add, pow_one, pow_mul]
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (p (by omega) (by gcongr))) (p (by omega) h1))
    ((Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans_le (p (by omega) h1)) _))) (by omega)⟩
end PureShimura.PolynomialRingsNs1568.H.F
namespace PureShimura.PolynomialRingsNs1568.H
open MvPolynomial W V K Filter
open Sum (inl inr)
open LinearRecurrenceNs124 (MvpolyPolyStruct30)
open MatrixLinearNs2372.F (AlgebraicNumbers)
variable {e Q : ℕ} {κ : Type} [Fintype κ]
theorem matrix_linear_eq_lem_3386 (e n c : ℕ) (fr : PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : IsMvpolyPolyFinrankIffPred2 => h e (n + e)) c) : PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : IsMvpolyPolyFinrankIffPred2 => combinatorics_graph_eq_of_card_prod_lem h e n) c := by
  intro κ _ ω j o o' q Q w B hn h f r Y hX
  obtain ⟨m, m', matrix_linear_eq_lem_6810⟩ := h.sum_eq_of_diff_lem
  obtain ⟨CoreArithmeticNs3418, h_step_hyp_29826, constantZero⟩ := h.num
  let ι : Fin e → κ ⊕ Fin e := fun i => inl (j i)
  let a : MvPolynomial (κ ⊕ Fin e) MvpolyPolyStruct30 := X (inl o) * (∏ i, rename ι (q i)) ^ w
  let a' : MvPolynomial (κ ⊕ Fin e) MvpolyPolyStruct30 := X (inl o') * (∏ i, X (inr i)) ^ w
  let b := fun l : Fin e × (Fin Q ⊕ Fin 2) => rename ι (l.2.elim (fun i : Fin Q => (mvpolyPolyDef_12 l.1 (q l.1)).coeff (Q - i) * q l.1 ^ (Q - i - 1))
    fun _ => q l.1)
  let b' := fun l : Fin e × (Fin Q ⊕ Fin 2) => l.2.elim (fun i : Fin Q => (X (inr l.1) : MvPolynomial (κ ⊕ Fin e) MvpolyPolyStruct30) ^ (Q - i))
    fun c : Fin 2 => X (inr l.1) * (X (ι l.1) - ((c : ℕ) : MvPolynomial (κ ⊕ Fin e) MvpolyPolyStruct30))
  have e1 : ∀ v : κ ⊕ Fin e → ℂ, complexAnalyticDef_58 v a / complexAnalyticDef_58 v a' = v (inl o) / v (inl o') * (∏ i, complexAnalyticDef_58 (v ∘ ι) (q i) / v (inr i)) ^ w := fun v => by
    simp only [a, a', map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_rename, Finset.prod_div_distrib, div_pow, mul_div_mul_comm]
  have e2 : ∀ v : κ ⊕ Fin e → ℂ, (∀ i, complexAnalyticDef_58 (v ∘ ι) (q i) ≠ 0) → ∀ l, complexAnalyticDef_58 v (b l) / complexAnalyticDef_58 v (b' l) =
      linear_recurrence_eq_zero_of_submodule_matrix_lem_4 q Q (v ∘ ι) (fun i => complexAnalyticDef_58 (v ∘ ι) (q i) / v (inr i)) l := fun v u ⟨i, l⟩ => by
    obtain l | l := l <;> simp only [b, b', linear_recurrence_eq_zero_of_submodule_matrix_lem_4, Sum.elim_inl, Sum.elim_inr, eval₂Hom_rename, poly_coeff_nat_deg_le_lem_32]
    · rw [Polynomial.coeff_map, map_mul, map_pow, map_pow, eval₂Hom_X', pow_sub₀ _ (u i) (by omega : 1 ≤ Q - l), div_pow]
      ring
    · simp [div_div]
  have linear_recurrence_eq_lem_96 : ∀ i, f i ≠ 0 := fun i => coeff_nat_deg_sum_ne_zero_lem ((poly_coeff_nat_deg_le_lem_32 (j := i) _ _).trans_ne (h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).2.1) ((coeff_lt_lem_54 _ _ _).trans (r i))
  have u0 : ∀ i, complexAnalyticDef_58 (ω ∘ j) (q i) / f i ≠ 0 := fun i => div_ne_zero (h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).2.1 (linear_recurrence_eq_lem_96 i)
  have x0 : ∀ i (c : Fin 2), ω (j i) - (c : ℕ) ≠ 0 := fun i c z => (h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).2.1 ((h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).2.2 _ c (sub_eq_zero.1 z))
  have matrix_linear_eq_lem_9940 : (fun i => complexAnalyticDef_58 (ω ∘ j) (q i) / (complexAnalyticDef_58 (ω ∘ j) (q i) / f i)) = f := funext fun i => div_div_cancel₀ (h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).2.1
  have matrix_linear_eq_lem_4104 : 0 ≤ B + Q := by positivity
  have s0 : ∀ {g : MvPolynomial (κ ⊕ Fin e) MvpolyPolyStruct30} {B' Q'}, MatrixLinearNs466 B' Q' g → B' ≤ B + Q → Q' ≤ Q → CombinatoricsGraphNs172 (B + Q) Q 1 g := fun u v v' =>
    u.le (by simpa using v) (by simpa using v')
  have s1 : ∀ i : κ ⊕ Fin e, CombinatoricsGraphNs172 (B + Q) Q 1 (X i) := fun i => s0 (by simpa using mvpoly_poly_tot_deg_le_lem_158 i 0) matrix_linear_eq_lem_4104 CoreArithmeticNs3418
  have s2 : ∀ i, CombinatoricsGraphNs172 (B + Q) Q 1 (rename ι (q i)) := fun i => s0 ((h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).1.core_arithmetic_eq_lem_22754 ι) (by simp) le_rfl
  have n1 : 1 + e * w ≤ (e + 1) * (Q + 2) ∧ Q + 2 ≤ (e + 1) * (Q + 2) := ⟨by nlinarith, by nlinarith⟩
  have polynomial_rings_not_lem_24 : e * (Q + 2) ≤ (e + 1) * (Q + 2) := by nlinarith
  generalize (e + 1) * (Q + 2) = n₀ at n1 polynomial_rings_not_lem_24 hX
  have convexMeasureDef_106 : n₀ ≤ n₀ * Q ∧ Q * Q ≤ n₀ * Q := ⟨Nat.le_mul_of_pos_right _ CoreArithmeticNs3418, Nat.mul_le_mul_right _ (by omega)⟩
  have polynomial_rings_le_lem_1608 : B + Q + Q ≤ n₀ * (B + Q) := by
    have : (2 : ℝ) ≤ n₀ := by exact_mod_cast le_add_self.trans n1.2
    nlinarith
  have polynomial_rings_le_lem_1756 := (Nat.le_mul_self Q).trans convexMeasureDef_106.2
  have witt_subspace_eq_lem_2272 : ∀ l, CombinatoricsGraphNs172 (B + Q) Q n₀ (b l) ∧ CombinatoricsGraphNs172 (B + Q) Q n₀ (b' l) ∧ complexAnalyticDef_58 (Sum.elim ω fun i => complexAnalyticDef_58 (ω ∘ j) (q i) / f i) (b' l) ≠ 0 := by
    rintro ⟨i, l | l⟩ <;> simp only [b, b', Sum.elim_inl, Sum.elim_inr, map_mul, map_pow, map_sub, map_natCast, eval₂Hom_X']
    exacts [⟨((s0 (((h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).1.mvpolyPolyDef_12 _).core_arithmetic_eq_lem_22754 ι) le_rfl le_rfl).mul ((s2 i).pow _)).le matrix_linear_eq_lem_4104 (by omega), ((s1 _).pow _).le matrix_linear_eq_lem_4104 (by omega),
      pow_ne_zero _ (u0 i)⟩, ⟨(s2 i).le matrix_linear_eq_lem_4104 (by omega), ((s1 _).mul (s0 (mvpoly_poly_tot_deg_le_lem_158 _ l) matrix_linear_eq_lem_4104 CoreArithmeticNs3418)).le matrix_linear_eq_lem_4104 (by omega), mul_ne_zero (u0 i) (x0 i l)⟩]
  have matrix_linear_eq_lem_662 := e2 (Sum.elim ω fun i => complexAnalyticDef_58 (ω ∘ j) (q i) / f i) fun i => (h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).2.1
  have matrix_linear_eq_lem_8308 := e1 (Sum.elim ω fun i => complexAnalyticDef_58 (ω ∘ j) (q i) / f i)
  replace matrix_linear_eq_lem_662 := fun l => (matrix_linear_eq_lem_662 l).trans (congrArg (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 q Q (ω ∘ j) · l) matrix_linear_eq_lem_9940)
  replace matrix_linear_eq_lem_8308 := matrix_linear_eq_lem_8308.trans (congrArg (fun g : Fin e → ℂ => ω o / ω o' * (∏ i, g i) ^ w) matrix_linear_eq_lem_9940)
  rw [hX, ← matrix_linear_eq_lem_8308, ← funext matrix_linear_eq_lem_662]
  refine fr _ _ _ ι _ _ (e * m) _ a a' ((∏ i, rename ι (q i)) ^ (m + 1)) (X (inl o') ^ m' * (∏ i, X (inr i)) ^ m * ∏ i, rename ι (q i))
    b b' (by simpa using hn) (by simpa using polynomial_rings_not_lem_24.trans convexMeasureDef_106.1) (by omega) (Nat.succ_pos _) (by positivity) h.ind.1 (Sum.rec (fun o => ⟨convex_measure_le_lem_1734 (h.alg o).1 polynomial_rings_le_lem_1756,
      (h.alg o).2.le (by linarith [Q.cast_nonneg (α := ℝ)]) polynomial_rings_le_lem_1756⟩) fun i => (poly_submodule_ne_zero_of_card_prod_lem (h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).1 (h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).2.1 (r i)).imp (convex_measure_le_lem_1734 · convexMeasureDef_106.2)
        (·.le polynomial_rings_le_lem_1608 polynomial_rings_le_lem_1756)) (((s1 _).mul ((card_abs_mem_of_mvpoly_poly_lem _ s2).pow w)).le matrix_linear_eq_lem_4104 (by simpa using n1.1))
    (((s1 _).mul ((card_abs_mem_of_mvpoly_poly_lem _ fun i => s1 _).pow w)).le matrix_linear_eq_lem_4104 (by simpa using n1.1)) ?_ ?_ witt_subspace_eq_lem_2272 (fun i => ⟨(i, inr 0), (i, inr 1), ?_, ?_⟩)
    fun N₀ => (matrix_linear_eq_lem_6810 N₀).imp fun N ⟨u, K, K0, matrix_linear_eq_lem_6810⟩ => ⟨u, K * (Q + 1) ^ (e * w * N + e * m), by positivity, fun v core_arithmetic_eq_lem_15176 v1 v2 ρ r1 r2 => ?_⟩
  · simp only [a', map_mul, map_pow, map_prod, eval₂Hom_X']
    exact mul_ne_zero h.ind.2 (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => u0 i))
  · simp only [map_pow, map_prod, eval₂Hom_rename]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).2.1)
  · exact (eval₂Hom_rename _ _ _ _).trans_ne (h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).2.1
  · have := x0 i 0
    have := x0 i 1
    simp only [matrix_linear_eq_lem_662, linear_recurrence_eq_zero_of_submodule_matrix_lem_4, ι, Sum.elim_inl, Sum.elim_inr, Function.comp]
    field_simp
    simp
  · rw [e1]
    simp only [a', map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_rename] at v1 v2 ⊢
    have t0 := fun i => Finset.prod_ne_zero_iff.1 (ne_zero_pow m.succ_ne_zero v2) i (Finset.mem_univ i)
    obtain ⟨g, g1, g2⟩ := matrix_linear_eq_lem_6810 (v ∘ inl) (mvpoly_poly_ideal_eq_zero_lem_4.2 fun R z => (aeval_rename _ _ R).symm.trans (mvpoly_poly_ideal_eq_zero_lem_4.1 core_arithmetic_eq_lem_15176 _
      ((aeval_rename _ _ R).trans z))) (left_ne_zero_of_mul v1) t0
    have coreArithmeticDef_2204 : ‖∏ i, complexAnalyticDef_58 (v ∘ ι) (q i) / v (inr i)‖ ≤ ((Q + 1) * ρ) ^ e * ‖∏ i, g i‖ := by
      rw [norm_prod, norm_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      have c0 := (poly_coeff_nat_deg_le_lem_32 (j := i) _ _).trans_ne (t0 i)
      have c1 := (coeff_lt_lem_54 _ _ _).trans (g1 i)
      have := ArtinGaloisNs3004.matrix_linear_exists_of_poly_lem _ _ _ Q ρ _ (zero_le_one.trans r1) (fun l _ => l.2) (fun l _ => ((congrArg norm (e2 v t0 (i, inl l))).ge.trans
        (r2 (i, inl l)).2).trans (le_self_pow₀ r1 (Nat.sub_ne_zero_of_lt l.2))) (matrixLinearDef_60 c0 (Polynomial.natDegree_map_le.trans
          (witt_subspace_mem_lem_628.1.trans (h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).1.1)) c1 (complexAnalyticDef_58 (v ∘ ι) (q i) / v (inr i)))
      rwa [norm_div _ (g i), div_le_iff₀ (norm_pos_iff.2 (coeff_nat_deg_sum_ne_zero_lem c0 c1)), Finset.card_fin] at this
    have artin_galois_eq_lem_10278 : ∏ i, complexAnalyticDef_58 (v ∘ ι) (q i) = (∏ i, complexAnalyticDef_58 (v ∘ ι) (q i) / v (inr i)) * ∏ i, v (inr i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (div_mul_cancel₀ _ (left_ne_zero_of_mul (by simpa [b'] using (r2 (i, inr 0)).1 :
        v (inr i) * v (ι i) ≠ 0))).symm
    exact artin_galois_lt_lem_568 r1 K0 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278
end PureShimura.PolynomialRingsNs1568.H
namespace PureShimura.PolynomialRingsNs1568.H.Y
open MvPolynomial W K Filter
open LinearRecurrenceNs124 (MvpolyPolyStruct30)
theorem matrix_linear_eq_lem_5390 {e n c c' : ℕ} (h1 : PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : IsMvpolyPolyFinrankIffPred2 => combinatorics_graph_eq_of_card_prod_lem h e n) c) (h2 : PureShimuraBounds.MatrixLinearNs1368.PolynomialRingsNs1260 c' fun x => x ^ e * ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c +
      ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c + (e * x + 1) * x) :
    PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : LogStruct6 => h e n) c' := by
  intro κ _ ω j o o' q Q w B hn h
  obtain ⟨CoreArithmeticNs3418, h_step_hyp_29826, constantZero⟩ := h.num
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = _ := ⟨_, rfl⟩
  choose! d d0 hd le using fun f r => h1 κ ω j o o' q Q w B hn h f r X hX
  have MatrixLinearNs766 : 0 ≤ X := hX ▸ by positivity
  have IsMvpolyPolyCardExistsPred10 : (Q ^ e : ℕ) * X + X + (e * w + 1 : ℕ) * (Q : ℝ) ≤ (Q + B + 2) ^ c' := by
    refine le_trans ?_ ((le_abs_self _).trans (h2 _ (by positivity)))
    have a : (Q : ℝ) ≤ Q + B := le_add_of_nonneg_right constantZero
    have a' : (w : ℝ) ≤ Q + B := (Nat.cast_le.2 h_step_hyp_29826).trans a
    rw [hX, add_comm B]
    push_cast
    gcongr
  have n0 := fun i => (h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).2.1
  have n1 := fun i => (h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).1.1
  have polynomial_rings_not_lem_24 := fun i => (h.matrix_linear_eq_of_mvpoly_poly_lem_274 i).2.2
  clear h h1 hX
  generalize ω ∘ j = x at *
  have convexMeasureDef_106 : ∀ i (c : Fin 2), (c : ℕ) - x i ∈ (submoduleDef_184 q x i).roots := fun i c => (submodule_mem_lem_158 (n0 i)).2 (polynomial_rings_not_lem_24 i _ c (by simp))
  let F := Fintype.piFinset fun i => (submoduleDef_184 q x i).roots.toFinset
  have mF : ∀ f, f ∈ F ↔ IsPolynomialRingsEqZeroPred q x f := fun f => Fintype.mem_piFinset.trans (forall_congr' fun i => Multiset.mem_toFinset.trans (submodule_mem_lem_158 (n0 i)))
  have hz : ∀ s ⊆ F, CombinatoricsGraphNs186 ((Q ^ e : ℕ) * X) (∏ f ∈ s, d f) := fun s l => (sum_prod_le_lem_48 s fun f m => hd f ((mF f).1 (l m))).imp_right fun u σ =>
    (u σ).trans (by
      gcongr
      exact (Finset.card_le_card l).trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ =>
        (poly_card_tot_deg_le_lem i).trans (n1 i)).trans_eq (by simp))))
  have sp : ∀ f ∈ F, (∏ f ∈ F, d f) * (ω o / ω o') * (∏ i, f i) ^ w = (∏ f ∈ F.erase f, d f) * (d f * (ω o / ω o' * (∏ i, f i) ^ w)) :=
    fun f m => by rw [← F.prod_erase_mul d m]; ring
  have matrix_linear_eq_lem_8260 : ∀ (a : ℂ) i (c : Fin 2), a / (x i - (c : ℕ)) = -(a / ((c : ℕ) - x i)) := fun a i c => by rw [← neg_sub, div_neg]
  refine ⟨∏ f ∈ F, d f, Finset.prod_ne_zero_iff.2 fun f m => d0 f ((mF f).1 m), (hz F le_rfl).imp_right fun u σ => (u σ).trans
    (Real.exp_le_exp.2 (le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) IsMvpolyPolyCardExistsPred10)), fun O => ?_, fun φ => ?_⟩
  · choose f m k using fun i => (submoduleDef_184 q x i).roots.toFinset.exists_min_image O.valuation ⟨_, Multiset.mem_toFinset.2 (convexMeasureDef_106 i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (submoduleDef_184 q x i).roots, f i / r ∈ O := fun i r u => (O.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) zero_le)
    refine ⟨f, (mF f).1 m, sp f m ▸ mul_mem (combinatorics_graph_mem_lem_296 (hz _ (F.erase_subset f)) O) ?_⟩
    refine (by simpa only [one_pow, one_mul] using ·) ((le f ((mF f).1 m)).1 O 1 ?_)
    rintro (_ | ⟨i, l | l⟩) <;> rw [one_mul]
    exacts [one_mem O, coeff_mem_lem_64 (O := O.toSubring) (artin_galois_eq_lem_3042 (n0 i)) (k i) _, (congrArg (· ∈ O) (matrix_linear_eq_lem_8260 _ i l)).mpr (neg_mem (k i _ (convexMeasureDef_106 i l)))]
  · choose f m k using fun i => (submoduleDef_184 q x i).roots.toFinset.exists_min_image (‖φ ·‖) ⟨_, Multiset.mem_toFinset.2 (convexMeasureDef_106 i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (submoduleDef_184 q x i).roots, ‖φ (f i / r)‖ ≤ 1 := fun i r u => by
      rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) (norm_nonneg _)
    refine ⟨f, (mF f).1 m, le_trans ?_ (Real.exp_le_exp.2 IsMvpolyPolyCardExistsPred10)⟩
    have t : (2 : ℝ) ^ Q ≤ Real.exp Q := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) Q
    have t' : 1 ≤ Real.exp Q := Real.one_le_exp (by positivity)
    rw [sp f m, map_mul, norm_mul, add_assoc, Real.exp_add, Real.exp_add, Real.exp_nat_mul (Q : ℝ)]
    refine mul_le_mul ((hz _ (F.erase_subset f)).2 φ) (((le f ((mF f).1 m)).2 φ).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    rintro (_ | ⟨i, l | l⟩)
    exacts [by simpa using t', (abs_le_lem_698 (artin_galois_eq_lem_3042 (n0 i)) ((poly_card_nat_deg_le_lem_2 i).trans (n1 i)) φ (k i) _).trans t,
      (congrArg (‖φ ·‖) (matrix_linear_eq_lem_8260 _ i l)).trans_le (by rw [map_neg, norm_neg]; exact (k i _ (convexMeasureDef_106 i l)).trans t')]
theorem matrix_linear_eq_lem_6352 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {e c : ℕ} (_ : e ≤ submoduleAbsDef_18) (_ : c ≤ PureShimuraBounds.A 42 submoduleAbsDef_18) : PureShimuraBounds.MatrixLinearNs1368.PolynomialRingsNs1260 (PureShimuraBounds.A 60 submoduleAbsDef_18) fun x => x ^ e * ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c +
      ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c + (e * x + 1) * x := by
  repeat' first | (with_reducible first | apply PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_60 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.pm abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.tensorPower abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.matrixLinearDef_1376 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.submoduleAbsDef_2 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_192 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.suppCoeffSumDef_2 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418) | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_›
theorem matrix_linear_exists_lem_654 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {e n : ℕ} (a : e ≤ submoduleAbsDef_18) (b : n ≤ submoduleAbsDef_18) : ∃ c ≤ PureShimuraBounds.A 60 submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : LogStruct6 => h e n) c :=
  let ⟨c, l, h⟩ := F.matrix_linear_exists_lem_244 (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 1) abs_lt_lem_418) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred a) (PureShimuraBounds.ArtinGaloisNs2270.ad (j := 0) abs_lt_lem_418 b a)
  ⟨_, le_rfl, matrix_linear_eq_lem_5390 (matrix_linear_eq_lem_3386 e n c h) (matrix_linear_eq_lem_6352 abs_lt_lem_418 a (l.trans_eq PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_2860))⟩
end PureShimura.PolynomialRingsNs1568.H.Y
namespace PureShimura.PolynomialRingsNs1568.H.Y
open MvPolynomial W K MeasureTheory IntermediateField
open LinearRecurrenceNs124 (MvpolyPolyStruct30)
open MatrixLinearNs2372.F (AlgebraicNumbers)
theorem matrix_linear_prop_lem_934 {e c c₁ c₂ : ℕ} (ar : PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : IsFinrankExistsPred80 => h e) c₁) (rk : PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : IsArtinGaloisExistsPred258 => h e) c₂) (hc : PureShimuraBounds.MatrixLinearNs1368.PolynomialRingsNs1260 c fun x => e.factorial * (((x + 2) ^ c₂ + 2 * (e * (e * x)) + 2) ^ c₁) ^ e) :
    MatrixLinearNs2362 e c := by
  classical
  intro n Q Q₁ w ν B t x δ b F E₀ q g d hF hb fd convexMeasureDef_662 val_iff_lem_160 h₀ matrixLinearDef_900
  obtain ⟨E, _, m, l⟩ := matrix_linear_le_lem_224 d E₀ hF hb fd convexMeasureDef_662 val_iff_lem_160
  have h := fun j => And.intro (h₀ j).2.2.2.1 (And.intro (h₀ j).2.2.1 (h₀ j).2.2.2.2)
  have z : ∀ j, (mvpolyPolyDef_12 j (q j)).map (complexAnalyticDef_58 x) ≠ 0 := fun j y => (h j).2.1 ((poly_coeff_nat_deg_le_lem_32 _ x).symm.trans (by rw [y, Polynomial.coeff_zero]))
  have IsMvpolyPolyCoeffNeZeroPred : ∀ j f, ((mvpolyPolyDef_12 j (q j)).map (complexAnalyticDef_58 x)).eval f = 0 → ArtinGaloisNs2632 Q x f := fun j f =>
    polynomial_rings_eq_lem_2100 (z j) (witt_subspace_mem_lem_628.1.trans (h j).1) fun n => (witt_subspace_mem_lem_628.2 n).trans (h j).1
  refine ⟨fun O o => ?_, fun σ => ?_⟩
  · obtain ⟨f, r, a⟩ := matrixLinearDef_900.1 O
    obtain ⟨ε, -, y⟩ := det_eq_lem_342 (δ := δ) (fun j => (h j).2) r
    have : (((Q.factorial ^ n * ν * Q.factorial : ℕ) : ℂ) • Matrix.of fun i j => δ i (f j) / f j).det ∈ O := by
      rw [Matrix.det_apply']
      exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => (matrix_linear_eq_lem_192 d E l (fun j => m _ (h₀ j).1)
        (IsMvpolyPolyCoeffNeZeroPred j _ ((coeff_lt_lem_54 _ _ _).trans (r j)))).2 O o _ (mem_adjoin_simple_self E _) _)
    rw [Matrix.det_smul, Fintype.card_fin] at this
    convert mul_mem (mul_mem a (pow_mem this w)) (pow_mem (intCast_mem O ε) w) using 1
    rw [y, matrixDef_2]
    push_cast
    ring
  let R := Finset.univ.biUnion fun j => ((mvpolyPolyDef_12 j (q j)).map (complexAnalyticDef_58 x)).roots.toFinset
  refine (convexMeasureDef_102 (Finset.univ ×ˢ R) (a := fun i => δ i.1 i.2 / i.2) (N := e * (e * Q)) (by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Finset.card_biUnion_le_card_mul _ _ Q fun j _ => (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (witt_subspace_mem_lem_628.1.trans (h j).1)))).trans (by simp)))
    (fun i v => ar t δ _ _ _ _ d (rk _ t x (Q + Q₁) _ (fun j => convex_measure_le_lem_1734 (h₀ j).2.1 le_add_self) ((Finset.mem_biUnion.1 (Finset.mem_product.1 v).2).elim fun j y =>
      convex_measure_le_lem_1734 (IsMvpolyPolyCoeffNeZeroPred j _ (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 y.2))) le_self_add))) σ).imp fun S s => ⟨s.1, fun φ u v w' => ?_⟩
  obtain ⟨f, r, a⟩ := matrixLinearDef_900.2 φ
  obtain ⟨ε, e1, y⟩ := det_eq_lem_342 (δ := δ) (fun j => (h j).2) r
  have := Matrix.det_le (A := φ.toRingHom.mapMatrix (Matrix.of fun i j => δ i (f j) / f j)) (abv := NormedField.toAbsoluteValue ℂ)
    fun i j => s.2 φ u v w' (i, f j) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (z j)).2 ((coeff_lt_lem_54 _ _ _).trans (r j)))⟩⟩)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at this
  rw [y, show g * (ε * ((∏ j, f j) * matrixDef_2 δ f)) ^ w = g * (∏ j, f j) ^ w * (ε * matrixDef_2 δ f) ^ w by ring, map_mul, norm_mul, map_pow φ (_ * _),
    norm_pow, map_mul φ (ε : ℂ), norm_mul, map_intCast, Complex.norm_intCast, pow_mul]
  refine mul_le_mul a (pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast e1)).trans
    (this.trans (le_trans ?_ ((le_abs_self _).trans (hc (Q + Q₁) (by positivity)))))) w) (by positivity) (by positivity)
  have witt_subspace_eq_lem_336 : (Q : ℝ) ≤ Q + Q₁ := le_add_of_nonneg_right Q₁.cast_nonneg
  push_cast
  gcongr
theorem abs_eq_lem_436 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {e c₁ c₂ : ℕ} (_ : e ≤ submoduleAbsDef_18) (_ : c₁ ≤ PureShimuraBounds.A 3 submoduleAbsDef_18) (_ : c₂ ≤ PureShimuraBounds.A 3 submoduleAbsDef_18) : PureShimuraBounds.MatrixLinearNs1368.PolynomialRingsNs1260 (PureShimuraBounds.A 20 submoduleAbsDef_18) fun x => e.factorial * (((x + 2) ^ c₂ + 2 * (e * (e * x)) + 2) ^ c₁) ^ e := by
  repeat' first | (with_reducible first | apply PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_60 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.pm abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.tensorPower abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.matrixLinearDef_1376 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.submoduleAbsDef_2 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_192 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.suppCoeffSumDef_2 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418) | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_›
theorem matrix_linear_exists_lem_736 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (tb : IsMvpolyPolyTotDegExistsPred18) {e : ℕ} (a : e ≤ submoduleAbsDef_18) : ∃ c ≤ PureShimuraBounds.A 20 submoduleAbsDef_18, MatrixLinearNs2362 e c :=
  let ⟨_, l, h⟩ := PolynomialRingsNs132.abs_exists_lem_74 abs_lt_lem_418 tb a
  let ⟨_, l', h'⟩ := MatrixLinearNs1874.mvpoly_poly_abs_exists_lem_16 abs_lt_lem_418 a
  ⟨_, le_rfl, matrix_linear_prop_lem_934 h h' (abs_eq_lem_436 abs_lt_lem_418 a l l')⟩
end PureShimura.PolynomialRingsNs1568.H.Y
