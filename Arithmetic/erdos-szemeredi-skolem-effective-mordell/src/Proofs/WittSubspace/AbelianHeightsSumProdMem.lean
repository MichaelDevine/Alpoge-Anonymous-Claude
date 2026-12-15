module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear674
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart21

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g : ℕ}

private theorem sum_prod_mem_lem_92 : WittSubspaceNs1122 0 (1 : combinatoricsGraphDef_64 g) :=
  ⟨fun _ => 1, fun x => by rw [pow_zero, one_mul]; rfl⟩

private theorem WittSubspaceNs1122.sum_prod_mem_of_mvpoly_poly_lem {ι : Type*} (t : Finset ι) (deg : ι → ℕ) (F : ι → combinatoricsGraphDef_64 g)
    (hF : ∀ i ∈ t, WittSubspaceNs1122 (deg i) (F i)) : WittSubspaceNs1122 (∑ i ∈ t, deg i) (∏ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact sum_prod_mem_lem_92
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem WittSubspaceNs1122.core_arithmetic_prop_lem_8 {ι : Type*} (t : Finset ι) {d : ℕ} (F : ι → combinatoricsGraphDef_64 g)
    (hF : ∀ i ∈ t, WittSubspaceNs1122 d (F i)) : WittSubspaceNs1122 d (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact matrix_linear_eq_lem_8462 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem witt_subspace_eq_lem_2404 (M : ℕ) (f : Frame g M) : WittSubspaceNs1122 (abelianHeightsDef_282 g) (combinatoricsGraphDef_520 M f) :=
  ⟨fun τ => matrixDetMatrixDef_8 M τ f, combinatorics_graph_eq_lem_4014 M f⟩

private theorem WittSubspaceNs1122.witt_subspace_prop_lem {d : ℕ} (n : ℤ) {F : combinatoricsGraphDef_64 g} (hF : WittSubspaceNs1122 d F) :
    WittSubspaceNs1122 d ((n : combinatoricsGraphDef_64 g) * F) := by
  have h := (matrix_linear_eq_lem_11614 (g := g) (n : ℂ)).mul hF
  rwa [map_intCast, zero_add] at h

theorem witt_subspace_prop_lem_554 (M : ℕ) (n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ) :
    WittSubspaceNs1122 (4 ^ g) (sumDef_478 M n) := by
  refine WittSubspaceNs1122.core_arithmetic_prop_lem_8 _ _ fun σ _ => WittSubspaceNs1122.witt_subspace_prop_lem _ ?_
  have hσ : (IsProdIffPred4 M σ).1 = ∏ s, matrixSumMatrixDef_10 M (σ s) := by
    rw [IsProdIffPred4]
    exact SubmonoidClass.coe_finsetProd _ _
  have hc : (∑ _s : CoreArithmeticNs3768 g 2, (1 : ℕ)) = 4 ^ g := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [hσ, ← hc]
  exact WittSubspaceNs1122.sum_prod_mem_of_mvpoly_poly_lem _ _ _ fun s _ => matrix_linear_eq_lem_3666 M (σ s)

private theorem witt_subspace_eq_zero_of_sum_lem_12 {s : Finset ℕ} (E : ℕ) {F : ℕ → combinatoricsGraphDef_64 g}
    (hF : ∀ d ∈ s, WittSubspaceNs1122 (d + E) (F d)) (h : ∑ d ∈ s, F d = 0) : ∀ d ∈ s, F d = 0 := by
  classical
  choose! f hf using hF
  intro d hd
  refine Subtype.ext (funext fun x => ?_)
  have hτ : Siegel (matrixDef_182 x.1) := x.2
  have hp : (∑ d ∈ s, Polynomial.C (f d (matrixDef_182 x.1)) * Polynomial.X ^ (d + E)) = 0 := by
    refine Polynomial.funext fun κ => ?_
    obtain ⟨y, hy, h_step_hyp_2652⟩ := combinatorics_graph_eq_of_matrix_lem_146 hτ κ
    have h2 := map_sum (Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 y) F s
    rw [h, map_zero] at h2
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum]
    refine Eq.trans ?_ h2.symm
    refine Finset.sum_congr rfl fun d' hd' => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    change _ = (F d').1 y
    rw [hf d' hd' y, hy, h_step_hyp_2652, mul_comm]
  have hc := congrArg (fun p => Polynomial.coeff p (d + E)) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single d (fun d' _ coeff_ne_zero_of_val_lem => ite_eq_right (by omega)) (fun hn => absurd hd hn), ite_eq_left rfl] at hc
  change (F d).1 x = 0
  rw [hf d hd x, hc, mul_zero]

theorem WittSubspaceNs1122.witt_subspace_eq_zero_of_sum_lem {s : Finset ℕ} {F : ℕ → combinatoricsGraphDef_64 g}
    (hF : ∀ d ∈ s, WittSubspaceNs1122 d (F d)) (h : ∑ d ∈ s, F d = 0) : ∀ d ∈ s, F d = 0 :=
  witt_subspace_eq_zero_of_sum_lem_12 0 hF h

theorem witt_subspace_prop_lem_36 {d : ℕ} {F : combinatoricsGraphDef_64 g} (hF : WittSubspaceNs1122 d F) :
    WittSubspaceNs854 d (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F) :=
  ⟨0, F, 1, one_ne_zero, hF, sum_prod_mem_lem_92, by rw [map_one, mul_one]⟩

private theorem witt_subspace_eq_lem_698 (d : ℕ) : WittSubspaceNs854 d (0 : WittSubspaceStruct322 g) :=
  ⟨0, 0, 1, one_ne_zero, matrix_linear_eq_lem_8462 _, sum_prod_mem_lem_92, by rw [zero_mul, map_zero]⟩

private theorem witt_subspace_eq_lem_418 : WittSubspaceNs854 0 (1 : WittSubspaceStruct322 g) := by
  have h := witt_subspace_prop_lem_36 (g := g) sum_prod_mem_lem_92
  rwa [map_one] at h

theorem WittSubspaceNs854.mul {d e : ℕ} {x y : WittSubspaceStruct322 g} (hx : WittSubspaceNs854 d x)
    (hy : WittSubspaceNs854 e y) : WittSubspaceNs854 (d + e) (x * y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', h_step_hyp_33260, h_step_hyp_28484⟩ := hy
  refine ⟨e₁ + e₂, P * P', Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul h_step_hyp_33260, ?_⟩
  · convert hP.mul hP' using 1
    omega
  · rw [map_mul, map_mul, ← hxe, ← h_step_hyp_28484]
    ring

theorem WittSubspaceNs854.add {d : ℕ} {x y : WittSubspaceStruct322 g} (hx : WittSubspaceNs854 d x)
    (hy : WittSubspaceNs854 d y) : WittSubspaceNs854 d (x + y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', h_step_hyp_33260, h_step_hyp_28484⟩ := hy
  refine ⟨e₁ + e₂, P * Q' + P' * Q, Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul h_step_hyp_33260, ?_⟩
  · refine WittSubspaceNs1122.add ?_ ?_
    · convert hP.mul h_step_hyp_33260 using 1
      omega
    · convert hP'.mul hQf using 1
      omega
  · rw [map_add, map_mul, map_mul, map_mul, ← hxe, ← h_step_hyp_28484]
    ring

theorem WittSubspaceNs854.witt_subspace_prop_lem {d : ℕ} (n : ℤ) {x : WittSubspaceStruct322 g} (hx : WittSubspaceNs854 d x) :
    WittSubspaceNs854 d ((n : WittSubspaceStruct322 g) * x) := by
  obtain ⟨e, P, Q, hQ, hP, hQf, hxe⟩ := hx
  exact ⟨e, (n : combinatoricsGraphDef_64 g) * P, Q, hQ, hP.witt_subspace_prop_lem n, hQf, by rw [map_mul, map_intCast, mul_assoc, hxe]⟩

private theorem WittSubspaceNs854.sum_prod_mem_of_mvpoly_poly_lem {ι : Type*} (t : Finset ι) (deg : ι → ℕ) (x : ι → WittSubspaceStruct322 g)
    (hx : ∀ i ∈ t, WittSubspaceNs854 (deg i) (x i)) :
    WittSubspaceNs854 (∑ i ∈ t, deg i) (∏ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact witt_subspace_eq_lem_418
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).mul (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem WittSubspaceNs854.core_arithmetic_prop_lem_8 {ι : Type*} (t : Finset ι) {d : ℕ} (x : ι → WittSubspaceStruct322 g)
    (hx : ∀ i ∈ t, WittSubspaceNs854 d (x i)) : WittSubspaceNs854 d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact witt_subspace_eq_lem_698 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem WittSubspaceNs854.pow {w : ℕ} {x : WittSubspaceStruct322 g} (hx : WittSubspaceNs854 w x) (n : ℕ) :
    WittSubspaceNs854 (n * w) (x ^ n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    exact witt_subspace_eq_lem_418
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hx

theorem witt_subspace_prop_of_mvpoly_poly_lem_148 {σ : Type*} {w : σ → ℕ} {x : σ → WittSubspaceStruct322 g}
    (hx : ∀ s, WittSubspaceNs854 (w s) (x s)) {G : MvPolynomial σ ℤ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous w d) : WittSubspaceNs854 d (aeval x G) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine WittSubspaceNs854.core_arithmetic_prop_lem_8 _ _ fun m hm => ?_
  rw [eq_intCast]
  refine WittSubspaceNs854.witt_subspace_prop_lem _ ?_
  rw [← hG (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  exact WittSubspaceNs854.sum_prod_mem_of_mvpoly_poly_lem _ (fun i => m i • w i) (fun i => x i ^ m i) fun i _ => by
    rw [smul_eq_mul]
    exact (hx i).pow (m i)

theorem WittSubspaceNs854.witt_subspace_eq_zero_of_sum_lem {s : Finset ℕ} {x : ℕ → WittSubspaceStruct322 g}
    (hx : ∀ d ∈ s, WittSubspaceNs854 d (x d)) (h : ∑ d ∈ s, x d = 0) : ∀ d ∈ s, x d = 0 := by
  classical
  choose! e P Q hQ hP hQf hxq using hx
  have hR : ∀ d ∈ s, WittSubspaceNs1122 (d + ∑ d' ∈ s, e d') (P d * ∏ d' ∈ s.erase d, Q d') := by
    intro d hd
    convert (hP d hd).mul (WittSubspaceNs1122.sum_prod_mem_of_mvpoly_poly_lem (s.erase d) e Q fun d' hd' =>
      hQf d' (Finset.mem_of_mem_erase hd')) using 1
    rw [← Finset.add_sum_erase s e hd]
    omega
  have hxR : ∀ d ∈ s, x d * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (∏ d' ∈ s, Q d') =
      algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (P d * ∏ d' ∈ s.erase d, Q d') := by
    intro d hd
    rw [← Finset.mul_prod_erase s Q hd, map_mul, map_mul, ← mul_assoc, hxq d hd]
  have hsum : ∑ d ∈ s, P d * ∏ d' ∈ s.erase d, Q d' = 0 := by
    apply IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
    rw [map_sum, map_zero, ← Finset.sum_congr rfl hxR, ← Finset.sum_mul, h, zero_mul]
  have h_ne_zero_hyp_604 : algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (∏ d' ∈ s, Q d') ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g))]
    exact Finset.prod_ne_zero_iff.mpr hQ
  intro d hd
  have hd' := hxR d hd
  rw [witt_subspace_eq_zero_of_sum_lem_12 _ hR hsum d hd, map_zero] at hd'
  exact (mul_eq_zero.mp hd').resolve_right h_ne_zero_hyp_604

theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_34 {σ : Type*} {w : σ → ℕ} {x : σ → WittSubspaceStruct322 g}
    (hx : ∀ s, WittSubspaceNs854 (w s) (x s)) {G : MvPolynomial σ ℤ} (hG : aeval x G = 0) (m : ℕ) :
    aeval x (weightedHomogeneousComponent w m G) = 0 := by
  classical
  have hsub : (Function.support fun n => weightedHomogeneousComponent w n G) ⊆
      ((G.support.image (Finsupp.weight w) : Finset ℕ) : Set ℕ) := by
    intro n hn
    by_contra hnt
    exact hn (weightedHomogeneousComponent_eq_zero' n G fun d hd hdn =>
      hnt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdn⟩)))
  have hG' := sum_weightedHomogeneousComponent w G
  rw [finsum_eq_sum_of_support_subset _ hsub] at hG'
  have hsum : ∑ n ∈ G.support.image (Finsupp.weight w), aeval x (weightedHomogeneousComponent w n G) = 0 := by
    rw [← map_sum, hG', hG]
  by_cases hm : m ∈ G.support.image (Finsupp.weight w)
  · exact WittSubspaceNs854.witt_subspace_eq_zero_of_sum_lem
      (fun n _ => witt_subspace_prop_of_mvpoly_poly_lem_148 hx (weightedHomogeneousComponent_isWeightedHomogeneous n G)) hsum m hm
  · rw [weightedHomogeneousComponent_eq_zero' m G fun d hd hdm => hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

end Arithmetic2.AbelianHeights
