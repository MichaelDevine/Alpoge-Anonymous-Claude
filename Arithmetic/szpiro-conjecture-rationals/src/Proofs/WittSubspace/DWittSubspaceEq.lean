import Proofs.WittSubspace.DCoreArithmeticNs626

noncomputable section
namespace Arithmetic2.D
open Polynomial

section
variable {K : Type} [Field K]

theorem witt_subspace_eq_of_mvpoly_poly_lem_198 [Infinite K] {σ : Type} {F F' : MvPolynomial σ K} (i : σ)
    (h : ∀ ξ : σ → K, ξ i ≠ 0 → MvPolynomial.eval ξ F = MvPolynomial.eval ξ F') : F = F' := by
  have hX : (MvPolynomial.X i : MvPolynomial σ K) * F = MvPolynomial.X i * F' := by
    apply MvPolynomial.funext
    intro ξ
    by_cases hξ : ξ i = 0
    · simp [hξ]
    · simp [h ξ hξ]
  exact mul_left_cancel₀ (MvPolynomial.X_ne_zero i) hX

theorem mvpoly_poly_eq_lem_1886 {σ : Type} {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w n) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = n := hF (MvPolynomial.mem_support_iff.mp hm)
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hw] at hc
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

theorem mvpoly_poly_eq_lem_156 {a e : ℕ} {u : K[X][X]} (hu : ConvexMeasureNs1494 a e u) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (mvpolyPolyDef_988 a e u) =
      ξ (0, 0) ^ e * linearRecurrenceDef_156 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [linearRecurrenceDef_156, Polynomial.eval_eq_sum (p := u), Polynomial.sum_def, Polynomial.eval_finset_sum, mvpolyPolyDef_988, Polynomial.sum_def,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_eq_sum (p := u.coeff i), Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j + a * i ≤ e := by
    have h1 := hu i (Polynomial.mem_support_iff.mp hi)
    have h2 := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  obtain ⟨m, rfl⟩ : ∃ m, e = m + j + a * i := ⟨e - j - a * i, by omega⟩
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show m + j + a * i - j - a * i = m by omega]
  rw [div_pow, div_pow, ← pow_mul, pow_add, pow_add]
  have hj' : ξ (0, 0) ^ j ≠ 0 := pow_ne_zero _ h0
  have hi' : ξ (0, 0) ^ (a * i) ≠ 0 := pow_ne_zero _ h0
  field_simp

theorem weighted_homog_prop_lem_34 {a e : ℕ} (p : ℕ) {u : K[X][X]} (hu : ConvexMeasureNs1494 a e u) :
    (mvpolyPolyDef_988 a e u).IsWeightedHomogeneous (mvpolyPolyDef_388 a p) e := by
  rw [mvpolyPolyDef_988, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle : j + a * i ≤ e := by
    have h1 := hu i (Polynomial.mem_support_iff.mp hi)
    have h2 := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  have hx : ∀ (v : Fin 3 × Fin 2) (k : ℕ), ((MvPolynomial.X v : CoreArithmeticNs626 K) ^ k).IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (k * mvpolyPolyDef_388 a p v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K (mvpolyPolyDef_388 a p) v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (mvpolyPolyDef_388 a p) (((u.coeff i).coeff j) : K)).mul
    (hx (0, 0) (e - j - a * i))).mul (hx (2, 0) j)).mul (hx (1, 0) i)
  convert this using 1
  simp [mvpolyPolyDef_388, complexAnalyticDef_128]
  have := Nat.mul_comm i a
  omega

theorem mvpoly_poly_dvd_lem_14 {a e : ℕ} {n : ℤ} {u : K[X][X]} (hu : ConvexMeasureNs1494 a n u) (m : ℕ) (hm : n + m ≤ e) :
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) : CoreArithmeticNs626 K) ^ m ∣ mvpolyPolyDef_988 a e u := by
  rw [mvpolyPolyDef_988, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Polynomial.sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have h1 := hu i (Polynomial.mem_support_iff.mp hi)
  have h2 := Polynomial.le_natDegree_of_mem_supp j hj
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _) _) _

theorem mvpoly_poly_eq_lem_1920 (F : MvPolynomial (Fin 3) K) (t0 s0 : K) :
    linearRecurrenceDef_156 (mvpolyPolyMvpolyDef_374 F) t0 s0 = MvPolynomial.eval ![1, s0, t0] F := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyMvpolyDef_374, linearRecurrenceDef_156]
  | add f g hf hg => simp only [mvpolyPolyMvpolyDef_374, map_add, linearRecurrenceDef_156, Polynomial.eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvpolyPolyMvpolyDef_374, map_mul, linearRecurrenceDef_156, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem mvpoly_poly_eq_lem_940 (c : ArtinGaloisNs1316 K) (t0 : K) : (mvpolyPolyDef_1364 c).eval t0 = MvPolynomial.eval ![1, t0] c := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyDef_1364]
  | add f g hf hg => simp only [mvpolyPolyDef_1364, map_add, Polynomial.eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvpolyPolyDef_1364, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

theorem mvpoly_poly_deriv_lt_lem_16 (c : ArtinGaloisNs1316 K) : mvpolyPolyDef_1364 (MvPolynomial.pderiv 1 c) = derivative (mvpolyPolyDef_1364 c) := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyDef_1364]
  | add f g hf hg => simp only [mvpolyPolyDef_1364, map_add, derivative_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [mvpolyPolyDef_1364, map_mul, Derivation.leibniz, MvPolynomial.aeval_X, derivative_mul, smul_eq_mul, map_add] at *
    rw [hf]
    fin_cases i <;> simp [MvPolynomial.pderiv_X] <;> ring

private theorem mvpoly_poly_deriv_eq_lem_120 (u : K[X][X]) (n : ℕ) : (matrix_det_sum_eq_lem u).coeff n = derivative (u.coeff n) := by
  rw [matrix_det_sum_eq_lem, Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, derivative_zero]

private theorem mvpoly_poly_deriv_eq_lem_104 (i : Fin 2) (G : (ArtinGaloisNs1316 K)[X]) (n : ℕ) : (val_iff_lem_160 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [val_iff_lem_160, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

theorem poly_deriv_coeff_eq_lem_4 (G : (ArtinGaloisNs1316 K)[X]) : mvpolyPolyCoeffDef_20 (val_iff_lem_160 1 G) = matrix_det_sum_eq_lem (mvpolyPolyCoeffDef_20 G) := by
  ext1 n
  rw [mvpoly_poly_deriv_eq_lem_120, mvpolyPolyCoeffDef_20, mvpolyPolyCoeffDef_20, Polynomial.coeff_map, Polynomial.coeff_map, mvpoly_poly_deriv_eq_lem_104]
  exact mvpoly_poly_deriv_lt_lem_16 _

theorem mvpoly_poly_weighted_homog_eq_lem_24 (G : (ArtinGaloisNs1316 K)[X]) : mvpolyPolyCoeffDef_20 (derivative G) = derivative (mvpolyPolyCoeffDef_20 G) :=
  (Polynomial.derivative_map G _).symm

private theorem mvpoly_poly_weighted_homog_prop_lem_2 {a d : ℕ} {c : ArtinGaloisNs1316 K} (hc : c.IsHomogeneous d) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] c).IsWeightedHomogeneous (complexAnalyticDef_128 a) d := by
  conv_lhs => rw [c.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  have hd : Finsupp.weight 1 s = d := hc (MvPolynomial.mem_support_iff.mp hs)
  rw [← hd, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index
    (h := fun (i : Fin 3) (k : ℕ) => k • complexAnalyticDef_128 a i) (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  fin_cases j <;> simp [complexAnalyticDef_128]

def WittSubspaceNs396 (a w : ℕ) (H : (ArtinGaloisNs1316 K)[X]) : Prop :=
  (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) ∧ ∀ i, w < a * i → H.coeff i = 0

theorem weighted_homog_prop_lem {a w : ℕ} {H : (ArtinGaloisNs1316 K)[X]} (hH : WittSubspaceNs396 a w H) :
    (mvpolyPolyMvpolyDef_416 H).IsWeightedHomogeneous (complexAnalyticDef_128 a) w := by
  rw [mvpolyPolyMvpolyDef_416, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hle : a * i ≤ w := by
    by_contra h
    exact Polynomial.mem_support_iff.mp hi (hH.2 i (by omega))
  have := (mvpoly_poly_weighted_homog_prop_lem_2 (a := a) (hH.1 i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (complexAnalyticDef_128 a) (1 : Fin 3)).pow i)
  convert this using 1
  simp [complexAnalyticDef_128]
  have := Nat.mul_comm i a
  omega

theorem mvpoly_poly_eq_lem_1778 {a w : ℕ} {H : (ArtinGaloisNs1316 K)[X]} (hH : WittSubspaceNs396 a w H) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 H)) =
      ξ (0, 0) ^ w * linearRecurrenceDef_156 (mvpolyPolyCoeffDef_20 H) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [mvpolyPolyDef_518, MvPolynomial.eval_rename, mvpolyPolyMvpolyDef_416, Polynomial.hom_eval₂, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    linearRecurrenceDef_156, mvpolyPolyCoeffDef_20, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.eval_finset_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : a * i ≤ w := by
    by_contra h
    exact Polynomial.mem_support_iff.mp hi (hH.2 i (by omega))
  have matrix_linear_exists_lem_288 : (fun j : Fin 2 => ξ (0, 0) ^ (1 : Fin 2 → ℕ) j * ![1, ξ (2, 0) / ξ (0, 0)] j) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  have mvpoly_poly_supp_mem_lem_114 := mvpoly_poly_eq_lem_1886 (hH.1 i) (ξ (0, 0)) ![1, ξ (2, 0) / ξ (0, 0)]
  rw [matrix_linear_exists_lem_288] at mvpoly_poly_supp_mem_lem_114
  have hcomp : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> rfl
  have hd := mvpoly_poly_eq_lem_940 (H.coeff i) (ξ (2, 0) / ξ (0, 0))
  rw [mvpolyPolyDef_1364] at hd
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_rename, MvPolynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, map_mul, map_pow] at *
  rw [hcomp, mvpoly_poly_supp_mem_lem_114, hd]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + a * i := ⟨w - a * i, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, ← pow_mul, pow_add]
  have hi' : ξ (0, 0) ^ (a * i) ≠ 0 := pow_ne_zero _ h0
  field_simp

theorem WittSubspaceNs396.mvpoly_poly_deriv_mem_lem {a w : ℕ} {H : (ArtinGaloisNs1316 K)[X]} (hH : WittSubspaceNs396 a w H) :
    WittSubspaceNs396 a (w - a) (derivative H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [Polynomial.coeff_derivative]
    have h1 := (hH.1 (i + 1)).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
    rw [add_zero, show w - a * (i + 1) = w - a - a * i by rw [Nat.mul_succ]; omega] at h1
    simpa using h1
  · rw [Polynomial.coeff_derivative, hH.2 (i + 1) (by rw [Nat.mul_succ]; omega), zero_mul]

theorem WittSubspaceNs396.val_iff_lem_160 {a w : ℕ} {H : (ArtinGaloisNs1316 K)[X]} (hH : WittSubspaceNs396 a w H) : WittSubspaceNs396 a (w - 1) (val_iff_lem_160 1 H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [mvpoly_poly_deriv_eq_lem_104]
    have h1 := (hH.1 i).pderiv (i := (1 : Fin 2))
    rwa [show w - a * i - 1 = w - 1 - a * i by omega] at h1
  · rw [mvpoly_poly_deriv_eq_lem_104]
    rcases Nat.lt_or_ge w (a * i) with h | h
    · rw [hH.2 i h, map_zero]
    · have h0 : (H.coeff i).IsHomogeneous 0 := by
        have h1 := hH.1 i
        rwa [show w - a * i = 0 by omega] at h1
      by_cases hc : H.coeff i = 0
      · rw [hc, map_zero]
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (h0.totalDegree hc), MvPolynomial.pderiv_C]

theorem mvpoly_poly_deriv_eq_lem_4 (G H : (ArtinGaloisNs1316 K)[X]) : mvpolyPolyMvpolyDef_416 (G + H) = mvpolyPolyMvpolyDef_416 G + mvpolyPolyMvpolyDef_416 H := Polynomial.eval₂_add _ _

theorem mvpoly_poly_deriv_eq_lem_198 (H : (ArtinGaloisNs1316 K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (mvpolyPolyMvpolyDef_416 H) = mvpolyPolyMvpolyDef_416 (derivative H) := by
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
    simp only [mvpolyPolyMvpolyDef_416, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hr, MvPolynomial.pderiv_X_self, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, smul_zero, add_zero]
    ring

theorem mvpoly_poly_deriv_eq_lem_176 (H : (ArtinGaloisNs1316 K)[X]) :
    MvPolynomial.pderiv (2 : Fin 3) (mvpolyPolyMvpolyDef_416 H) = mvpolyPolyMvpolyDef_416 (val_iff_lem_160 1 H) := by
  have matrix_linear_le_lem_250 : ∀ p q : (ArtinGaloisNs1316 K)[X], val_iff_lem_160 1 (p + q) = val_iff_lem_160 1 p + val_iff_lem_160 1 q := fun p q => by
    ext1 n
    simp only [mvpoly_poly_deriv_eq_lem_104, Polynomial.coeff_add, map_add]
  have h_step_hyp_18768 : ∀ (n : ℕ) (c : ArtinGaloisNs1316 K), val_iff_lem_160 1 (monomial n c) = monomial n (MvPolynomial.pderiv 1 c) := fun n c => by
    ext1 m
    rw [mvpoly_poly_deriv_eq_lem_104, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs <;> simp
  have hinj : Function.Injective ![(0 : Fin 3), 2] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [matrix_linear_le_lem_250, mvpoly_poly_deriv_eq_lem_4, mvpoly_poly_deriv_eq_lem_4, map_add, hp, hq]
  | monomial n c =>
    have hr := MvPolynomial.pderiv_rename hinj (1 : Fin 2) c
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] at hr
    rw [h_step_hyp_18768]
    simp only [mvpolyPolyMvpolyDef_416, Polynomial.eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, MvPolynomial.pderiv_X, smul_eq_mul]
    simp [Pi.single_apply]
    ring

theorem mvpoly_poly_eq_lem_2566 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvpolyPolyMvpolyDef_416 G) = mvpolyPolyMvpolyDef_416 (G.map (MvPolynomial.map f)) := by
  rw [mvpolyPolyMvpolyDef_416, mvpolyPolyMvpolyDef_416, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun c => by simp [MvPolynomial.map_rename]

theorem mvpoly_poly_deriv_eq_lem_132 {p : ℕ} [Fact p.Prime] [CharP K p] {a e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (complexAnalyticDef_128 a) e) :
    MvPolynomial.X (0, 0) ^ p *
        (∑ j, mvpolyPolyDef_518 K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + mvpolyPolyDef_518 K C0) -
      mvpolyPolyDef_518 K (MvPolynomial.pderiv 1 W) ^ p * mvpolyPolyDef_1242 p a - mvpolyPolyDef_518 K (MvPolynomial.pderiv 2 W) ^ p * PolynomialRingsNs120 p -
      MvPolynomial.X (0, 0) ^ p * mvpolyPolyDef_518 K C0 = (e : CoreArithmeticNs626 K) * MvPolynomial.X (0, 1) * mvpolyPolyDef_518 K W ^ p := by
  have log_height_abs_le_lem : ∀ n : ℕ, ((n : CoreArithmeticNs626 K)) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have h_step_hyp_4904 := hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, complexAnalyticDef_128, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, one_smul, nsmul_eq_mul] at h_step_hyp_4904
  have hE := congrArg (mvpolyPolyDef_518 K) h_step_hyp_4904
  simp only [map_add, map_mul, map_natCast, mvpolyPolyDef_518, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, log_height_abs_le_lem] at hP
  simp only [map_pow, Fin.sum_univ_three, mvpolyPolyDef_1242, PolynomialRingsNs120, mvpolyPolyDef_518]
  linear_combination MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * hP

theorem witt_subspace_eq_lem_256 (u v : K[X][X]) (t0 s0 : K) : linearRecurrenceDef_156 (u - v) t0 s0 = linearRecurrenceDef_156 u t0 s0 - linearRecurrenceDef_156 v t0 s0 := by simp [linearRecurrenceDef_156]

theorem witt_subspace_eq_lem_2720 (u v : K[X][X]) (t0 s0 : K) : linearRecurrenceDef_156 (u * v) t0 s0 = linearRecurrenceDef_156 u t0 s0 * linearRecurrenceDef_156 v t0 s0 := by simp [linearRecurrenceDef_156]

theorem witt_subspace_eq_lem_2192 (u : K[X][X]) (n : ℕ) (t0 s0 : K) : linearRecurrenceDef_156 (u ^ n) t0 s0 = linearRecurrenceDef_156 u t0 s0 ^ n := by simp [linearRecurrenceDef_156]

theorem mvpoly_poly_weighted_homog_ne_zero_lem (h : K[X]) (t0 s0 : K) : linearRecurrenceDef_156 (C h) t0 s0 = h.eval t0 := by simp [linearRecurrenceDef_156]

theorem mvpoly_poly_eq_lem_438 {a e : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsWeightedHomogeneous (complexAnalyticDef_128 a) e) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (mvpolyPolyDef_518 K F) =
      ξ (0, 0) ^ e * linearRecurrenceDef_156 (mvpolyPolyMvpolyDef_374 F) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  have ha : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ h0
  have matrix_linear_exists_lem_288 : (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) = fun i =>
      ξ (0, 0) ^ complexAnalyticDef_128 a i * ![1, ξ (1, 0) / ξ (0, 0) ^ a, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [complexAnalyticDef_128, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ ha]
  rw [mvpoly_poly_eq_lem_1920, mvpolyPolyDef_518, MvPolynomial.eval_rename, matrix_linear_exists_lem_288, mvpoly_poly_eq_lem_1886 hF]

theorem mvpoly_poly_eq_lem_1546 {d : ℕ} {r : ArtinGaloisNs1316 K} (hr : r.IsHomogeneous d) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (mvpolyPolyDef_518 K (MvPolynomial.rename ![(0 : Fin 3), 2] r)) =
      ξ (0, 0) ^ d * (mvpolyPolyDef_1364 r).eval (ξ (2, 0) / ξ (0, 0)) := by
  have matrix_linear_exists_lem_288 : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = fun i =>
      ξ (0, 0) ^ (1 : Fin 2 → ℕ) i * ![1, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  rw [mvpolyPolyDef_518, MvPolynomial.eval_rename, MvPolynomial.eval_rename, mvpoly_poly_eq_lem_940, matrix_linear_exists_lem_288, mvpoly_poly_eq_lem_1886 hr]

end

end Arithmetic2.D
