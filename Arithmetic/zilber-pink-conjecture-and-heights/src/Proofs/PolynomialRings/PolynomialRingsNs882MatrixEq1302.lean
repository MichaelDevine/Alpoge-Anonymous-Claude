import Proofs.PolynomialRings.PolynomialRingsNs882CombinatoricsGraphNs6
import Proofs.MatrixLinear.MatrixLinearNs1220CoreArithmeticLe

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs882
open PureShimura PureShimuraBounds.K Matrix MvPolynomial
open CoreArithmeticNs3740.J (matrix_linear_lt_lem_86 polynomial_rings_prop_lem_952)
variable {D : PolynomialRingsNs280} {κ : Type} [Fintype κ] {F : ℕ → ℕ} {M w r j k R B Z : ℕ} (lv : PureShimura.F.CanonicalHeights) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (it : AbelianHeightsNs16.CoreArithmeticNs1416) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred)
open MatrixLinearNs826.MatrixLinearNs1220 (core_arithmetic_le_lem_6248 core_arithmetic_exists_lem_526 matrix_linear_eq_lem_336)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)
open PolynomialRingsNs274 K.P

omit [Fintype κ] in
theorem matrix_eq_lem_1302 {x : κ → ℂ} {c : ℂ} (h : PolynomialRingsNs402 Z x) (n : c ≠ 0) : PolynomialRingsNs402 Z fun i => c * x i :=
  let ⟨s, a, b⟩ := h.2
  ⟨fun e => h.1 (funext fun i => (mul_eq_zero.1 (congrFun e i)).resolve_left n), s * c⁻¹, mul_ne_zero a (inv_ne_zero n), fun i => by
    rw [mul_assoc, inv_mul_cancel_left₀ n]; exact b i⟩
theorem matrix_linear_eq_lem_120 {G : Matrix (Fin r) (Fin r) ℝ} {y : Fin r → ℝ} (z : ContainsSpecialLinear Z) (l : r ≤ Z) (a : IsArtinGaloisEqPred1018 ℝ Z G) (b : IsArtinGaloisEqPred1018 ℝ Z y) :
    IsArtinGaloisEqPred1018 ℝ (A 1 Z) (G *ᵥ y) :=
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) r 0 := ⟨l⟩
  have : LinearRecurrenceNs138 ℝ (witt_subspace_le_lem_560 z) G 0 := ⟨a⟩
  have : LinearRecurrenceNs138 ℝ (witt_subspace_le_lem_560 z) y 0 := ⟨b⟩
  core_arithmetic_le_lem_6262 (K.core_arithmetic_le_lem (witt_subspace_le_lem_560 z) 99) (polynomial_rings_le_lem_248 z 99)
variable (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : PureShimura.F.PolynomialRingsNs2336) (abs_subset_lem : PureShimura.F.IsAbsMemPred16)
include lv core_arithmetic_le_lem_6338 complex_analytic_eq_lem_634 abs_subset_lem
theorem polynomial_rings_prop_of_abs_lem_42 {γ : matrixLinearDef_768 D.n} {y} (z : ContainsSpecialLinear Z) (n : D.n ≤ Z) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (s : ∀ i j, |γ.1 i j| ≤ Z) (c : CoreArithmeticNs782 D Z y) :
    CoreArithmeticNs782 D (A 1 Z) (arithmeticAction γ y) := by
  obtain ⟨-, -, a, b, -⟩ := complex_analytic_eq_lem_634 D D _ _ y ((lv D 3).2 γ (combinatorics_graph_le_lem_676 h))
    (L.abelian_heights_eq_lem_404 (core_arithmetic_le_lem_6338 D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩).2.2.2.2.1)
  rw [show submoduleMatrixMatrixDef_2 (submoduleDef_162 γ) = L.artinGaloisDef_1108 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at a b
  exact ⟨((abs_subset_lem D).2.1 _ (AbelianHeightsNs16.polynomial_rings_mem_lem_578 lv h c.1.1)).2 ((congrArg (D.finrankDef_12 · _) b).trans (a.trans (((abs_subset_lem D).2.1 y c.1.1).1 c.1))),
    matrix_linear_eq_lem_120 z n (fun x => polynomial_rings_le_of_abs_lem_8 (s x.1 x.2.1) (le_trans (by decide) z)) c.2⟩
include poly_prop_of_coeff_lem_4 it ho
theorem core_arithmetic_eq_lem_24658 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (polynomialRingsDef_692 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (g : PolynomialRingsNs712 F) : IsPolynomialRingsExistsPred286 F := fun D R q B b M w r η m l u v γ h => by
  have z : ContainsSpecialLinear B := le_trans q.sd.1 b
  have a1 := abs_eq_lem_1510 g B
  have a2 := abs_eq_lem_1510 g (F B)
  have a3 := abs_eq_lem_1510 g (F (F B))
  have polynomial_rings_le_lem_1128 := abs_eq_lem_1510 g (F (F (F B)))
  have val_fld_2348 : ∀ i, D.ArtinGaloisNs1316 M w (η · i) := fun i => by
    have := (u.2.2 1 (η · i)).2 ⟨X i, isHomogeneous_X _ i, by simp⟩
    rwa [mul_one] at this
  have core_arithmetic_eq_lem_11026 : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 3 := core_arithmetic_le_lem_6248 m.2.1
  obtain ⟨δ, t1, t2, matrix_linear_le_lem_2088⟩ : ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, γ * δ⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M ∧ ∀ i j, |δ.1 i j| ≤ F B :=
    let ⟨t, a, _, c⟩ := (q.gen B b M m).2 γ⁻¹ (core_arithmetic_le_lem_6248 (one_dvd 3) (inv_mem h))
    ⟨t⁻¹, inv_mul_cancel_right t⁻¹ γ ▸ mul_mem (core_arithmetic_eq_lem_11026 c) h, inv_mem_iff.1 (by rwa [_root_.mul_inv_rev, inv_inv]), fun i j => (a i j).2⟩
  have coreArithmeticDef_570 : ∀ β y, (fun i => CombinatoricsGraphNs1064.idealIdealDef D β w (η · i) y) = fun i => (D.detDef_26 (CombinatoricsGraphNs1064.IsAbsPropPred2 D β) y ^ w)⁻¹ * η (arithmeticAction β y) i := fun β y =>
    funext fun i => div_eq_inv_mul _ _
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) w 0 := ⟨le_trans (by omega) l⟩
  have z' : 65536 ≤ B := z
  obtain ⟨τ, P, -, hP⟩ := polynomial_rings_prop_of_card_lem_26 lv poly_prop_of_coeff_lem_4 it ho (Z := F (F (F (F B)))) (j := 1) (f := fun y i => CombinatoricsGraphNs1064.idealIdealDef D γ w (η · i) y) m.1
    (le_trans z (by omega)) (by rw [Fintype.card_fin]; omega) u.2 
    (fun i => by rw [mul_one]; exact ((polynomialRingsDef_692 D).2.2 _ _ _ (combinatorics_graph_le_lem_676 h)).2.1 _ (val_fld_2348 i))
    ⟨by simpa using u.2.1, fun j φ a => by
      rw [mul_one] at a
      obtain ⟨P, p1, p2⟩ := (u.2.2 j φ).1 ⟨a.1, fun β e => a.2 β (core_arithmetic_eq_lem_11026 e)⟩
      refine (hb p1).imp fun C c y e => le_of_eq_of_le (congrArg _ ?_) (c _)
      simp only [coreArithmeticDef_570]
      rw [hom p1, ← p2 _ (AbelianHeightsNs16.polynomial_rings_mem_lem_578 lv h e), ← core_arithmetic_exists_lem_526 cn a h e, CombinatoricsGraphNs1064.idealIdealDef, inv_pow, ← pow_mul, div_eq_inv_mul]⟩
    (fun k e _ => core_arithmetic_eq_lem_9302 lv g q b m (e.trans (CombinatoricsGraphNs6 g (polynomial_rings_le_of_abs_lem_2 z _)))) fun y c => ⟨c.1.1, (v _ (by omega) y c).mono polynomial_rings_le_lem_1128, by
      rw [← funext fun i => matrix_linear_eq_lem_336 cn (val_fld_2348 i) t1 t2 c.1.1, coreArithmeticDef_570]
      exact matrix_eq_lem_1302 (v _ (by omega) _ ((polynomial_rings_prop_of_abs_lem_42 lv core_arithmetic_le_lem_6338 complex_analytic_eq_lem_634 abs_subset_lem (le_trans z (by omega)) (q.sd.2.1.1.trans (by omega)) t1
        (fun i j => (matrix_linear_le_lem_2088 i j).trans (Nat.cast_le.2 a2)) c).mono (CombinatoricsGraphNs6 g le_rfl)))
          (inv_ne_zero (pow_ne_zero _ (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 t1) c.1.1).1))⟩
  obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ : ∃ N : Matrix (Fin r) (Fin r) ℂ, (∀ i a, PolynomialRingsNs410 (A 4 (F (F (F (F B))))) (N i a)) ∧
      ∀ y ∈ D.X, ∀ i, CombinatoricsGraphNs1064.idealIdealDef D γ w (η · i) y = ((τ • N) *ᵥ η y) i :=
    ⟨fun i a => (P i).coeff (.single a 1), fun i a => (hP i).2.1 _, fun y e i => ((hP i).2.2 y e).trans (by
      rw [mvpolyPolyDef_42 (hP i).1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)⟩
  have tensorPower : ∀ n, ∀ y ∈ D.X, ∀ i, CombinatoricsGraphNs1064.idealIdealDef D (γ ^ n) w (η · i) y = ((τ • N) ^ n *ᵥ η y) i := fun n => by
    induction n with
    | zero => exact fun y e i => by rw [pow_zero, pow_zero, one_mulVec]; exact core_arithmetic_exists_lem_526 cn (val_fld_2348 i) (one_mem _) e
    | succ n ih =>
      intro y e i
      rw [pow_succ, ← MatrixLinearNs826.K.core_arithmetic_eq_lem_1752 cn _ h e, CombinatoricsGraphNs1064.idealIdealDef, ih _ (AbelianHeightsNs16.polynomial_rings_mem_lem_578 lv h e), pow_succ, ← mulVec_mulVec, ← funext (polynomial_rings_not_lem_24 y e)]
      simp only [CombinatoricsGraphNs1064.idealIdealDef, mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
  obtain ⟨n, n0, matrixLinearDef_216, nm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (polynomial_rings_prop_lem_952 lv m.1).2.1.ne' h
  have dt := congrArg det (show (τ • N) ^ n = 1 from Matrix.ext fun i a => sub_eq_zero.1
    (Fintype.linearIndependent_iff.1 u.1 (((τ • N) ^ n - 1) i) (funext fun y => (Finset.sum_apply _ _ _).trans
      ((congrFun (sub_mulVec _ _ (η y)) i).trans (sub_eq_zero.2 ((tensorPower n y y.2 i).symm.trans
        ((core_arithmetic_exists_lem_526 cn (val_fld_2348 i) nm.1.1 y.2).trans (congrFun (one_mulVec _) i).symm))))) a))
  rw [det_pow, det_smul, det_one, Fintype.card_fin] at dt
  replace matrixLinearDef_216 := matrixLinearDef_216.trans ((polynomial_rings_prop_lem_952 lv m.1).2.2.trans (primeDef_258 g (matrix_linear_eq_lem_12628 q.sd b) m))
  have polynomial_rings_le_lem_1056 := PolynomialRingsNs1402.matrix_linear_le_lem_576 4 (F (F (F (F B))))
  have e : A 5 (A 4 (F (F (F (F B))))) ≤ F^[9] B := (mono_eq_lem_66 _ _ _).trans_le ((g.le _).trans (polynomial_rings_le_lem_860 g (j := 5) (k := 9) (by omega) B))
  generalize A 4 _ = Y at n1 polynomial_rings_le_lem_1056 e
  have y : ContainsSpecialLinear Y := le_trans z (by omega)
  refine ⟨τ • N, fun i a => ?_, polynomial_rings_not_lem_24⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 y) r 0 := ⟨show r ≤ Y by omega⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 y) n 0 := ⟨show n ≤ Y by omega⟩
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 y) N 0 := ⟨fun x => n1 x.1 x.2.1⟩
  have core_arithmetic_eq_lem_16174 : MatrixLinearNs2040 ℂ ((witt_subspace_le_lem_560 y).convex_measure_le_lem_54 99) fun p : Unit × ℂ => (p.2 ^ r * N.det) ^ n - 1 := mvpoly_poly_coeff_ne_zero_lem _ 99
  have : LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 y) τ 2 := ⟨core_arithmetic_le_lem_6262 (CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 Unit ℂ _ ((witt_subspace_le_lem_560 y).abs_lt_lem_418 99) (Nat.zero_le _) (absDef _ _ 99) () τ (·.elim)
    (polynomial_rings_eq_lem_2100 core_arithmetic_eq_lem_16174 (sub_eq_zero.2 dt) ⟨0, by simp [i.pos.ne', n0.ne']⟩)) ((mono_le_lem_88 1 (polynomial_rings_le_lem_248 y 99)).trans_eq (mono_eq_lem_66 1 1 Y))⟩
  have : LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 y) (N i a) 0 := ⟨fun _ => n1 i a⟩
  have := K.core_arithmetic_le_lem (K := ℂ) (coreArithmeticDef_2880 y) 5 (b := τ * N i a)
  exact matrix_linear_le_lem_554 (this ()) e

end PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs882
