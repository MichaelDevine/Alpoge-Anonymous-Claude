import Proofs.WittSubspace.CurvesWittMvpoly18
import Proofs.WittSubspace.CurvesPolynomialRings362

noncomputable section

namespace ExplicitBounds.Curves

open Polynomial PlacedTensorLiouville Arithmetic2 Arithmetic2.D PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section
variable {K : Type} [Field K]

theorem witt_subspace_eq_of_mvpoly_poly_lem_198 [Infinite K] {σ : Type} {F F' : MvPolynomial σ K} (i : σ)
    (h : ∀ ξ : σ → K, ξ i ≠ 0 → MvPolynomial.eval ξ F = MvPolynomial.eval ξ F') :
    F = F' := by
  refine mul_left_cancel₀ (MvPolynomial.X_ne_zero i) (MvPolynomial.funext fun ξ => ?_)
  by_cases hξ : ξ i = 0
  · simp [hξ]
  · simp [h ξ hξ]

private theorem mvpoly_poly_eq_lem_1886 {σ : Type} {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w n) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ n := by
    rw [← hF (MvPolynomial.mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.prod,
      Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

theorem mvpoly_poly_eq_lem_156 {a e : ℕ} {u : K[X][X]} (hu : CombinatoricsGraphNs552 a e u) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (mvpolyPolySumDef_48 a e u) =
      ξ (0, 0) ^ e * polynomialRingsDef_830 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [polynomialRingsDef_830, eval_eq_sum (p := u), sum_def, eval_finsetSum, mvpolyPolySumDef_48, sum_def, map_sum,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_def, map_sum, eval_mul, eval_pow, eval_C, eval_eq_sum (p := u.coeff i), sum_def,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  obtain ⟨m, rfl⟩ : ∃ m, e = m + j + a * i := ⟨e - j - a * i, by omega⟩
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show m + j + a * i - j - a * i = m by omega]
  rw [div_pow, div_pow, ← pow_mul, pow_add, pow_add]
  have := pow_ne_zero j h0
  have := pow_ne_zero (a * i) h0
  field_simp

theorem weighted_homog_prop_lem_34 {a e : ℕ} (p : ℕ) {u : K[X][X]} (hu : CombinatoricsGraphNs552 a e u) :
    (mvpolyPolySumDef_48 a e u).IsWeightedHomogeneous (mvpolyPolyDef_1180 a p) e := by
  rw [mvpolyPolySumDef_48, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  have hX (v : Fin 3 × Fin 2) (k : ℕ) :=
    (MvPolynomial.isWeightedHomogeneous_X K (mvpolyPolyDef_1180 a p) v).pow k
  convert (((MvPolynomial.isWeightedHomogeneous_C (mvpolyPolyDef_1180 a p) ((u.coeff i).coeff j)).mul
    (hX (0, 0) (e - j - a * i))).mul (hX (2, 0) j)).mul (hX (1, 0) i) using 1
  simp only [mvpolyPolyDef_1180, wittSubspaceDef_870]
  simp
  have := Nat.mul_comm i a
  omega

theorem mvpoly_poly_dvd_lem_14 {a e : ℕ} {n : ℤ} {u : K[X][X]} (hu : CombinatoricsGraphNs552 a n u) (m : ℕ) (hm : n + m ≤ e) :
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) : wittMvpolyDef_18 K) ^ m ∣ mvpolyPolySumDef_48 a e u := by
  rw [mvpolyPolySumDef_48, sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  exact ((Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _).mul_right _).mul_right _

private theorem mvpoly_poly_eq_lem_848 (F : MvPolynomial (Fin 3) K) (t0 s0 : K) :
    polynomialRingsDef_830 (mvpolyPolyMvpolyDef_50 F) t0 s0 = MvPolynomial.eval ![1, s0, t0] F := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyMvpolyDef_50, polynomialRingsDef_830]
  | add f g hf hg => simp only [mvpolyPolyMvpolyDef_50, map_add, polynomialRingsDef_830, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvpolyPolyMvpolyDef_50, map_mul, polynomialRingsDef_830, eval_mul, MvPolynomial.aeval_X,
        MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem mvpoly_poly_eq_lem_940 (c : ArtinGaloisNs1316 K) (t0 : K) :
    (mvpolyPolyDef_348 c).eval t0 = MvPolynomial.eval ![1, t0] c := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyDef_348]
  | add f g hf hg => simp only [mvpolyPolyDef_348, map_add, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvpolyPolyDef_348, map_mul, eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem mvpoly_poly_deriv_lt_lem_16 (c : ArtinGaloisNs1316 K) : mvpolyPolyDef_348 (MvPolynomial.pderiv 1 c) = derivative
    (mvpolyPolyDef_348 c) := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyDef_348]
  | add f g hf hg => simp only [mvpolyPolyDef_348, map_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvpolyPolyDef_348, map_mul, Derivation.leibniz, MvPolynomial.aeval_X, derivative_mul,
      smul_eq_mul, map_add] at *
    rw [hf]
    fin_cases i
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]
      ring

private theorem mvpoly_poly_deriv_eq_lem_120 (u : K[X][X]) (n : ℕ) : (derivDef_132 u).coeff n = derivative (u.coeff n) := by
  rw [derivDef_132, sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem mvpoly_poly_deriv_eq_lem_114 (i : Fin 2) (G : (ArtinGaloisNs1316 K)[X]) (n : ℕ) :
    (val_iff_lem_160 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [Arithmetic2.D.val_iff_lem_160, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem poly_deriv_coeff_eq_lem_4 (G : (ArtinGaloisNs1316 K)[X]) : Curves.mvpolyPolyDef_462 (val_iff_lem_160 1 G) = derivDef_132 (Curves.mvpolyPolyDef_462 G) := by
  ext1 n
  rw [mvpoly_poly_deriv_eq_lem_120, Curves.mvpolyPolyDef_462, Curves.mvpolyPolyDef_462, coeff_map, coeff_map,
      mvpoly_poly_deriv_eq_lem_114]
  exact mvpoly_poly_deriv_lt_lem_16 _

theorem mvpoly_poly_weighted_homog_eq_lem_24 (G : (ArtinGaloisNs1316 K)[X]) : Curves.mvpolyPolyDef_462 (derivative G) = derivative
    (Curves.mvpolyPolyDef_462 G) :=
  (derivative_map G _).symm

private theorem weighted_homog_prop_of_mvpoly_poly_lem_30 {a d : ℕ} {c : ArtinGaloisNs1316 K} (hc : c.IsHomogeneous d) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] c).IsWeightedHomogeneous (wittSubspaceDef_870 a) d := by
  conv_lhs => rw [c.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hc (MvPolynomial.mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun (i : Fin 3) (k : ℕ) => k • wittSubspaceDef_870 a i)
      (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  fin_cases j <;> simp [wittSubspaceDef_870]

def WittSubspaceNs396 (a w : ℕ) (H : (ArtinGaloisNs1316 K)[X]) : Prop :=
  (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) ∧ ∀ i, w < a * i → H.coeff i = 0

private theorem WittSubspaceNs396.polynomial_rings_le_of_mvpoly_poly_lem_96 {a w : ℕ} {H : (ArtinGaloisNs1316 K)[X]} (hH : WittSubspaceNs396 a w H)
    {i : ℕ} (hi : i ∈ H.support) : a * i ≤ w :=
  not_lt.mp fun h => mem_support_iff.mp hi (hH.2 i h)

theorem weighted_homog_prop_lem {a w : ℕ} {H : (ArtinGaloisNs1316 K)[X]} (hH : WittSubspaceNs396 a w H) :
    (mvpolyPolyMvpolyDef_146 H).IsWeightedHomogeneous (wittSubspaceDef_870 a) w := by
  rw [mvpolyPolyMvpolyDef_146, eval₂_eq_sum, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hle := hH.polynomial_rings_le_of_mvpoly_poly_lem_96 hi
  convert (weighted_homog_prop_of_mvpoly_poly_lem_30 (a := a) (hH.1 i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (wittSubspaceDef_870 a) (1 : Fin 3)).pow i) using 1
  simp [wittSubspaceDef_870]
  have := Nat.mul_comm i a
  omega

theorem mvpoly_poly_eq_lem_1402 {a w : ℕ} {H : (ArtinGaloisNs1316 K)[X]} (hH : WittSubspaceNs396 a w H)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (IsWittSubspaceLtPred K (mvpolyPolyMvpolyDef_146 H)) =
      ξ (0, 0) ^ w * polynomialRingsDef_830 (Curves.mvpolyPolyDef_462 H) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^
          a) := by
  rw [IsWittSubspaceLtPred, MvPolynomial.eval_rename, mvpolyPolyMvpolyDef_146, hom_eval₂, eval₂_eq_sum, sum_def,
      polynomialRingsDef_830, Curves.mvpolyPolyDef_462,
    eval_map, eval₂_eq_sum, sum_def, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle := hH.polynomial_rings_le_of_mvpoly_poly_lem_96 hi
  have matrix_linear_exists_lem_288 : (fun j : Fin 2 => ξ (0, 0) ^ (1 : Fin 2 → ℕ) j * ![1, ξ (2, 0) / ξ (0, 0)] j) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  have mvpoly_poly_supp_mem_lem_114 := mvpoly_poly_eq_lem_1886 (hH.1 i) (ξ (0, 0)) ![1, ξ (2, 0) / ξ (0, 0)]
  rw [matrix_linear_exists_lem_288] at mvpoly_poly_supp_mem_lem_114
  have hcomp : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> rfl
  have hd := mvpoly_poly_eq_lem_940 (H.coeff i) (ξ (2, 0) / ξ (0, 0))
  rw [mvpolyPolyDef_348] at hd
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.eval_rename, MvPolynomial.eval_X, eval_mul, eval_pow, eval_C] at *
  rw [hcomp, mvpoly_poly_supp_mem_lem_114, hd]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + a * i := ⟨w - a * i, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, ← pow_mul, pow_add]
  have := pow_ne_zero (a * i) h0
  field_simp

theorem WittSubspaceNs396.mvpoly_poly_deriv_mem_lem {a w : ℕ} {H : (ArtinGaloisNs1316 K)[X]} (hH : WittSubspaceNs396 a w H) :
    WittSubspaceNs396 a (w - a) (derivative H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_derivative]
    have h1 := (hH.1 (i + 1)).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
    rw [add_zero, show w - a * (i + 1) = w - a - a * i by rw [Nat.mul_succ]; omega] at h1
    simpa using h1
  · rw [coeff_derivative, hH.2 (i + 1) (by rw [Nat.mul_succ]; omega), zero_mul]

theorem WittSubspaceNs396.witt_subspace_prop_lem_834 {a w : ℕ} {H : (ArtinGaloisNs1316 K)[X]} (hH : WittSubspaceNs396 a w H) :
    WittSubspaceNs396 a (w - 1) (val_iff_lem_160 1 H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [mvpoly_poly_deriv_eq_lem_114, show w - 1 - a * i = w - a * i - 1 by omega]
    exact (hH.1 i).pderiv
  · rw [mvpoly_poly_deriv_eq_lem_114]
    rcases Nat.lt_or_ge w (a * i) with h | h
    · rw [hH.2 i h, map_zero]
    · have h0 : (H.coeff i).IsHomogeneous 0 := by simpa [show w - a * i = 0 by omega] using hH.1 i
      by_cases hc : H.coeff i = 0
      · rw [hc, map_zero]
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (h0.totalDegree hc),
          MvPolynomial.pderiv_C]

private theorem mvpoly_poly_deriv_eq_lem_4 (G H : (ArtinGaloisNs1316 K)[X]) : mvpolyPolyMvpolyDef_146 (G + H) = mvpolyPolyMvpolyDef_146 G +
    mvpolyPolyMvpolyDef_146 H :=
  eval₂_add _ _

theorem mvpoly_poly_deriv_eq_lem_198 (H : (ArtinGaloisNs1316 K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (mvpolyPolyMvpolyDef_146 H) = mvpolyPolyMvpolyDef_146 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add, mvpoly_poly_deriv_eq_lem_4, mvpoly_poly_deriv_eq_lem_4, map_add, hp, hq]
  | monomial n c =>
    have hr : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
      induction c using MvPolynomial.induction_on with
      | C k => simp
      | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
      | mul_X f j hf =>
        rw [map_mul, Derivation.leibniz, hf, MvPolynomial.rename_X]
        fin_cases j <;> simp [MvPolynomial.pderiv_X]
    simp only [mvpolyPolyMvpolyDef_146, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hr, MvPolynomial.pderiv_X_self, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul]
    ring

theorem mvpoly_poly_deriv_eq_lem_176 (H : (ArtinGaloisNs1316 K)[X]) :
    MvPolynomial.pderiv (2 : Fin 3) (mvpolyPolyMvpolyDef_146 H) = mvpolyPolyMvpolyDef_146 (val_iff_lem_160 1 H) := by
  have hinj : Function.Injective ![(0 : Fin 3), 2] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    have matrix_linear_le_lem_250 : val_iff_lem_160 1 (p + q) = val_iff_lem_160 1 p + val_iff_lem_160 1 q := by
      ext1 n
      simp only [mvpoly_poly_deriv_eq_lem_114, coeff_add, map_add]
    rw [matrix_linear_le_lem_250, mvpoly_poly_deriv_eq_lem_4, mvpoly_poly_deriv_eq_lem_4, map_add, hp, hq]
  | monomial n c =>
    have h_step_hyp_18768 : val_iff_lem_160 1 (monomial n c) = monomial n (MvPolynomial.pderiv 1 c) := by
      ext1 m
      rw [mvpoly_poly_deriv_eq_lem_114, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hr := MvPolynomial.pderiv_rename hinj (1 : Fin 2) c
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hr
    rw [h_step_hyp_18768]
    simp only [mvpolyPolyMvpolyDef_146, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, MvPolynomial.pderiv_X, smul_eq_mul]
    simp
    ring

theorem mvpoly_poly_eq_lem_2566 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvpolyPolyMvpolyDef_146 G) = mvpolyPolyMvpolyDef_146 (G.map (MvPolynomial.map f)) := by
  rw [mvpolyPolyMvpolyDef_146, mvpolyPolyMvpolyDef_146, hom_eval₂, eval₂_map, MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun c => by simp [MvPolynomial.map_rename]

theorem mvpoly_poly_deriv_eq_lem_132 {p : ℕ} [Fact p.Prime] [CharP K p] {a e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (wittSubspaceDef_870 a) e) :
    MvPolynomial.X (0, 0) ^ p *
        (∑ j, IsWittSubspaceLtPred K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + IsWittSubspaceLtPred K C0) -
      IsWittSubspaceLtPred K (MvPolynomial.pderiv 1 W) ^ p * mvpolyPolyDef_1082 p a - IsWittSubspaceLtPred K (MvPolynomial.pderiv 2
          W) ^ p * mvpolyPolyDef_1328 p -
      MvPolynomial.X (0, 0) ^ p * IsWittSubspaceLtPred K C0 = (e : wittMvpolyDef_18 K) * MvPolynomial.X (0, 1) *
          IsWittSubspaceLtPred K W ^ p := by
  have log_height_abs_le_lem (n : ℕ) : (n : wittMvpolyDef_18 K) ^ p = n := by rw [← frobenius_def, map_natCast]
  have hE := congrArg (IsWittSubspaceLtPred K) hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, wittSubspaceDef_870, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, nsmul_eq_mul, map_add,
    map_mul, map_natCast, IsWittSubspaceLtPred, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, log_height_abs_le_lem] at hP
  simp only [map_pow, Fin.sum_univ_three, mvpolyPolyDef_1082, mvpolyPolyDef_1328, IsWittSubspaceLtPred]
  linear_combination MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * hP

theorem polynomial_rings_eq_of_norm_lem_16 (u v : K[X][X]) (t0 s0 : K) :
    polynomialRingsDef_830 (u - v) t0 s0 = polynomialRingsDef_830 u t0 s0 - polynomialRingsDef_830 v t0 s0 := by
  simp [polynomialRingsDef_830]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_234 (u v : K[X][X]) (t0 s0 : K) :
    polynomialRingsDef_830 (u * v) t0 s0 = polynomialRingsDef_830 u t0 s0 * polynomialRingsDef_830 v t0 s0 := by
  simp [polynomialRingsDef_830]

theorem polynomial_rings_eq_of_norm_lem_2 (u : K[X][X]) (n : ℕ) (t0 s0 : K) : polynomialRingsDef_830 (u ^ n) t0 s0 = polynomialRingsDef_830 u t0 s0 ^
    n := by
  simp [polynomialRingsDef_830]

theorem poly_eq_of_mvpoly_lem_74 (h : K[X]) (t0 s0 : K) : polynomialRingsDef_830 (C h) t0 s0 = h.eval t0 := by
  simp [polynomialRingsDef_830]

theorem mvpoly_poly_eq_lem_1738 {a e : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsWeightedHomogeneous (wittSubspaceDef_870 a) e) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (IsWittSubspaceLtPred K F) =
      ξ (0, 0) ^ e * polynomialRingsDef_830 (mvpolyPolyMvpolyDef_50 F) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^
          a) := by
  have ha : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ h0
  have matrix_linear_exists_lem_288 : (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) = fun i =>
      ξ (0, 0) ^ wittSubspaceDef_870 a i * ![1, ξ (1, 0) / ξ (0, 0) ^ a, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [wittSubspaceDef_870, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ ha]
  rw [mvpoly_poly_eq_lem_848, IsWittSubspaceLtPred, MvPolynomial.eval_rename, matrix_linear_exists_lem_288, mvpoly_poly_eq_lem_1886 hF]

theorem mvpoly_poly_eq_lem_1892 {d : ℕ} {r : ArtinGaloisNs1316 K} (hr : r.IsHomogeneous d)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (IsWittSubspaceLtPred K (MvPolynomial.rename ![(0 : Fin 3), 2] r)) =
      ξ (0, 0) ^ d * (mvpolyPolyDef_348 r).eval (ξ (2, 0) / ξ (0, 0)) := by
  have matrix_linear_exists_lem_288 : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = fun i =>
      ξ (0, 0) ^ (1 : Fin 2 → ℕ) i * ![1, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  rw [IsWittSubspaceLtPred, MvPolynomial.eval_rename, MvPolynomial.eval_rename, mvpoly_poly_eq_lem_940, matrix_linear_exists_lem_288,
      mvpoly_poly_eq_lem_1886 hr]

end

end ExplicitBounds.Curves
