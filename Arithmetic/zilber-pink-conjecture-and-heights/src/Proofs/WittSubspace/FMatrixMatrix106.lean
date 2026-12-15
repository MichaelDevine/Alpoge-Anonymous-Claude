import Proofs.PolynomialRings.HComplexAnalytic58

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.H.F
open MvPolynomial W W.PolynomialRingsNs1122 A V K
open LinearRecurrenceNs124 (MvpolyPolyStruct30)
open MatrixLinearNs2372.F (AlgebraicNumbers)

variable {κ Λ : Type} [Fintype κ] {e : ℕ} {ω v : κ → ℂ} {j : Fin e → κ} {B B' : ℝ} {Q Q' : ℕ} {f g : MvPolynomial κ MvpolyPolyStruct30}
theorem matrixMatrixDef_106 : MvpolyPolyStruct30 ≤ AlgebraicNumbers.toSubring := fun _ h => mem_algebraicClosure_iff.2 (IsIntegral.tower_top h).isAlgebraic
theorem artin_galois_eq_lem_88 (h : complexAnalyticDef_58 ω f = 0) (m : v ∈ PolynomialRingsNs2010 ω) : complexAnalyticDef_58 v f = 0 := by
  have a : ∀ v : κ → ℂ, aeval v (map (show MvpolyPolyStruct30 →+* AlgebraicNumbers from Subring.inclusion matrixMatrixDef_106) f) = complexAnalyticDef_58 v f := fun v => by
    rw [aeval_def, eval₂_map]; rfl
  exact (a v).symm.trans (mvpoly_poly_ideal_eq_zero_lem_4.1 m _ ((a ω).trans h))
theorem witt_subspace_eq_of_mvpoly_poly_lem_484 {R : Type} [CommRing R] (φ : MvPolynomial κ MvpolyPolyStruct30 →+* R) (P : Polynomial (MvPolynomial (Fin e) MvpolyPolyStruct30)) (o : κ) :
    φ (P.eval₂ (rename j).toRingHom (X o)) = P.eval₂ (eval₂Hom (φ.comp C) fun i => φ (X (j i))) (φ (X o)) :=
  (Polynomial.hom_eval₂ _ _ _ _).trans (congrArg (P.eval₂ · _) (ringHom_ext (by simp) (by simp)))
theorem artin_galois_mem_of_mvpoly_poly_lem_22 (P : Polynomial (MvPolynomial (Fin e) MvpolyPolyStruct30)) (o : κ) :
    complexAnalyticDef_58 v (P.eval₂ (rename j).toRingHom (X o)) = P.eval₂ (complexAnalyticDef_58 (v ∘ j)) (v o) := by
  rw [witt_subspace_eq_of_mvpoly_poly_lem_484, eval₂Hom_comp_C]; simp only [eval₂Hom_X']; rfl
abbrev IsAbsPropPred2 : MvPolynomial κ MvpolyPolyStruct30 →+* MvPolynomial κ ℂ := map MvpolyPolyStruct30.subtype
theorem witt_subspace_exists_lem_62 : eval v (IsAbsPropPred2 f) = complexAnalyticDef_58 v f := eval_map _ _ _
theorem combinatorics_graph_eq_lem_462 (hi : AlgebraicIndependent AlgebraicNumbers (ω ∘ j)) (h : ∀ o, CombinatoricsGraphNs884 B Q (ω o) (ω ∘ j)) : ∀ x, ∃ v ∈ PolynomialRingsNs2010 ω, v ∘ j = x := polynomial_rings_exists_of_mvpoly_poly_lem hi fun o =>
  let ⟨P, a, b, _⟩ := h o
  ⟨_, a.map IsAbsPropPred2, fun v m => (Polynomial.eval₂_map _ _ _).trans ((congrArg (P.eval₂ · _) (RingHom.ext fun _ => witt_subspace_exists_lem_62)).trans
    ((artin_galois_mem_of_mvpoly_poly_lem_22 P o).symm.trans (artin_galois_eq_lem_88 ((artin_galois_mem_of_mvpoly_poly_lem_22 P o).trans b) m)))⟩

theorem MatrixLinearNs466.mono (h : MatrixLinearNs466 B Q f) (a : B ≤ B') (b : Q ≤ Q') : MatrixLinearNs466 B' Q' f := ⟨h.1.trans b, fun σ v => (h.2 σ v).trans (by
  gcongr; exact le_add_of_nonneg_right (norm_nonneg _))⟩
theorem MatrixLinearNs466.mul (h : MatrixLinearNs466 B Q f) (h' : MatrixLinearNs466 B' Q' g) : MatrixLinearNs466 (B + B') (Q + Q') (f * g) := ⟨(totalDegree_mul _ _).trans (add_le_add h.1 h'.1),
  fun σ v => by
    rw [map_mul, norm_mul, Real.exp_add, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h.2 σ v) (h'.2 σ v) (norm_nonneg _) (by positivity)⟩
theorem MatrixLinearNs466.sum_prod_mem_of_mvpoly_poly_lem {s : Finset Λ} {f : Λ → MvPolynomial κ MvpolyPolyStruct30} (h : ∀ i, MatrixLinearNs466 B Q (f i)) : MatrixLinearNs466 (s.card * B) (s.card * Q) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s n ih => simpa only [Finset.prod_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add_one_mul, add_comm] using MatrixLinearNs466.mul (h a) ih
instance : Algebra.IsIntegral ℤ MvpolyPolyStruct30 := ⟨fun x => (isIntegral_algHom_iff MvpolyPolyStruct30.subtype.toIntAlgHom Subtype.val_injective).1 x.2⟩
theorem witt_subspace_prop_lem_538 (h : ∀ o, CombinatoricsGraphNs884 B Q (ω o) (ω ∘ j)) (constantZero : 0 ≤ B) (m : v ∈ PolynomialRingsNs2010 ω) {n : Fin e → ℕ} {G : ℕ} (l : ∀ i, n i ≤ G)
    (a : v ∘ j = fun i => (n i : ℂ)) (s : MatrixLinearNs466 B' Q' f) : CombinatoricsGraphNs186 (B' + Q' * (B + Q * G + 1)) (complexAnalyticDef_58 v f) := by
  have z : ∀ {τ : Type} [Fintype τ] (u : τ → MvpolyPolyStruct30), complexAnalyticDef_58 (fun i => (u i : ℂ)) = MvpolyPolyStruct30.subtype.comp (eval u) := fun u =>
    ringHom_ext (by simp) fun i => (eval₂Hom_X' _ _ i).trans (congrArg MvpolyPolyStruct30.subtype (eval_X i)).symm
  have y : ∀ {τ : Type} [Fintype τ] (σ : ℂ ≃+* ℂ) (u : τ → ℂ), σ.toRingHom.comp (complexAnalyticDef_58 u) = sum_eq_lem_1098 σ (σ ∘ u) := fun σ u => comp_eval₂Hom _ _ _
  choose P p1 p2 core_arithmetic_ne_zero_lem_70 using h
  replace p2 := fun o => (artin_galois_mem_of_mvpoly_poly_lem_22 (P o) o).symm.trans (artin_galois_eq_lem_88 ((artin_galois_mem_of_mvpoly_poly_lem_22 (P o) o).trans (p2 o)) m)
  rw [a] at p2
  have i : ∀ o, v o ∈ MvpolyPolyStruct30 := fun o => isIntegral_trans (A := MvpolyPolyStruct30) _ ⟨_, (p1 o).map (eval fun i => (n i : MvpolyPolyStruct30)),
    (Polynomial.eval₂_map _ _ _).trans ((congrArg (Polynomial.eval₂ · _ _) (z _).symm).trans (p2 o))⟩
  refine ⟨(DFunLike.congr_fun (z fun o => ⟨_, i o⟩) f).symm ▸ (eval _ f).2, fun σ => (congrArg norm (DFunLike.congr_fun (y σ v) f)).trans_le
    ((s.2 σ _).trans ?_)⟩
  have : ‖σ ∘ v‖ ≤ Real.exp (B + Q * G) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun o => (core_arithmetic_ne_zero_lem_70 o σ _ _ (by
    rw [← y]; exact (Polynomial.hom_eval₂ _ _ σ.toRingHom _).symm.trans (by rw [p2, map_zero]))).trans (by
      rw [Real.exp_add, Real.exp_nat_mul]
      gcongr
      linarith [Real.add_one_le_exp G, (pi_norm_le_iff_of_nonneg (x := σ ∘ fun i => (n i : ℂ)) G.cast_nonneg).2 fun i => by simpa using l i])
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_add _ 1]
  gcongr
  nlinarith [Real.add_one_le_exp 1, Real.one_le_exp (show 0 ≤ B + Q * G by positivity)]

abbrev polynomial_rings_lt_lem_158 : Option κ → ℕ := fun o => o.elim 1 fun _ => 0
abbrev submoduleDef_8 (v : κ → ℂ) : Option κ → ℂ := fun o => o.elim 1 v
def artinGaloisDef_58 (k : ℕ) (f : MvPolynomial κ MvpolyPolyStruct30) : MvPolynomial (Option κ) ℂ := X none ^ k * eval₂Hom (C.comp MvpolyPolyStruct30.subtype) (X ∘ some) f
theorem weighted_homog_eq_of_mvpoly_poly_lem_18 (k : ℕ) (f : MvPolynomial κ MvpolyPolyStruct30) : IsWeightedHomogeneous polynomial_rings_lt_lem_158 (artinGaloisDef_58 k f) k := by
  have : IsWeightedHomogeneous polynomial_rings_lt_lem_158 (eval₂Hom (C.comp MvpolyPolyStruct30.subtype) (X ∘ some) f) 0 := by
    induction f using MvPolynomial.induction_on with
    | C a => rw [eval₂Hom_C]; exact isWeightedHomogeneous_C _ _
    | add p q a b => rw [map_add]; exact a.add b
    | mul_X p o a => rw [map_mul, eval₂Hom_X']; exact a.mul (isWeightedHomogeneous_X ℂ polynomial_rings_lt_lem_158 (some o))
  simpa [artinGaloisDef_58] using ((isWeightedHomogeneous_X ℂ polynomial_rings_lt_lem_158 none).pow k).mul this
theorem witt_subspace_eq_of_mvpoly_poly_lem_112 (χ : MvPolynomial (Option κ) ℂ →ₐ[ℂ] ℂ) (k : ℕ) (f : MvPolynomial κ MvpolyPolyStruct30) :
    χ (artinGaloisDef_58 k f) = χ (X none) ^ k * complexAnalyticDef_58 (fun o => χ (X (some o))) f := by
  rw [artinGaloisDef_58, map_mul, map_pow]
  exact congrArg _ (DFunLike.congr_fun (ringHom_ext (f := χ.toRingHom.comp _) (by simp) (by simp)) f)
theorem witt_subspace_iff_of_mvpoly_poly_lem_4 (k : ℕ) (f : MvPolynomial κ MvpolyPolyStruct30) : eval (submoduleDef_8 v) (artinGaloisDef_58 k f) = complexAnalyticDef_58 v f := by simpa using witt_subspace_eq_of_mvpoly_poly_lem_112 (aeval (submoduleDef_8 v)) k f
theorem val_le_of_submodule_lem_8 {k : ℕ} : ConvexMeasureNs736 (PolynomialRingsNs2010 ω) polynomial_rings_lt_lem_158 submoduleDef_8 (artinGaloisDef_58 k f) = 0 ↔ complexAnalyticDef_58 ω f = 0 := by
  simp only [mvpoly_poly_weighted_homog_iff_lem_2 (weighted_homog_eq_of_mvpoly_poly_lem_18 k f), witt_subspace_iff_of_mvpoly_poly_lem_4]
  exact ⟨fun h => h _ (witt_subspace_mem_lem_512 ω), fun h _ => artin_galois_eq_lem_88 h⟩
theorem tot_deg_le_of_mvpoly_poly_lem_222 [Fintype Λ] {τ : Type} (M : τ → Λ → ℤ) {b : Λ → MvPolynomial κ ℂ} (h : ∀ i, (b i).totalDegree ≤ Q) (t : τ) :
    (mvpoly_poly_le_of_submodule_lem M b t).totalDegree ≤ Q := totalDegree_finsetSum_le fun i _ => zsmul_eq_mul (b i) _ ▸ (totalDegree_smul_le _ _).trans (h i)
theorem supp_tot_deg_le_lem_8 (h : f.totalDegree ≤ Q) : (IsAbsPropPred2 f).totalDegree ≤ Q := (Finset.sup_mono (support_map_subset _ _)).trans h

abbrev Φ (ω : κ → ℂ) := ConvexMeasureNs736 (PolynomialRingsNs2010 ω) polynomial_rings_lt_lem_158 submoduleDef_8
theorem IsAbsExistsPred10 {𝔄 : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] {φ : MvPolynomial (Option κ) ℂ →ₐ[ℂ] 𝔄} (z : ∀ {k f}, φ (artinGaloisDef_58 k f) = 0 ↔ complexAnalyticDef_58 ω f = 0)
    (hd : ∀ o, CombinatoricsGraphNs884 B Q (ω o) (ω ∘ j)) {b : Option Λ → MvPolynomial κ MvpolyPolyStruct30} (matrix_linear_eq_lem_4104 : complexAnalyticDef_58 ω (b none) ≠ 0)
    (hx : ∀ i, ∃ l l', complexAnalyticDef_58 ω (b l') ≠ 0 ∧ complexAnalyticDef_58 ω ((b l' - b l) * X (j i) - b l') = 0) (T : Subalgebra ℂ 𝔄) (c : PolynomialRingsNs1122.ConvexMeasureGenNs T)
    (t : ∀ x, ∀ y ∈ T, y ≠ 0 → y * x ∈ T → x ∈ T) (r : ∀ i, φ (artinGaloisDef_58 1 (b i)) ∈ T) (o : Option κ) : φ (X o) ∈ T := by
  obtain ⟨ψ, l, c', x'⟩ : ∃ ψ : MvPolynomial κ MvpolyPolyStruct30 →+* 𝔄, (∀ k f, φ (artinGaloisDef_58 k f) = φ (X none) ^ k * ψ f) ∧
      (∀ a, ψ (C a) = algebraMap ℂ 𝔄 a) ∧ ∀ o, ψ (X o) = φ (X (some o)) := ⟨φ.toRingHom.comp (eval₂Hom (C.comp MvpolyPolyStruct30.subtype) (X ∘ some)),
    fun k f => by rw [artinGaloisDef_58, map_mul, map_pow]; rfl, fun a => (congrArg φ (eval₂Hom_C _ _ a)).trans (φ.commutes _),
    fun o => congrArg φ (eval₂Hom_X' _ _ o)⟩
  have x : ∀ i, ψ (X (j i)) ∈ T := fun i => by
    obtain ⟨l₁, l₂, n, q⟩ := hx i
    replace q : (φ (artinGaloisDef_58 1 (b l₂)) - φ (artinGaloisDef_58 1 (b l₁))) * ψ (X (j i)) = φ (artinGaloisDef_58 1 (b l₂)) := by
      have := (z (k := 1)).2 q
      simp only [l, map_sub, map_mul] at this ⊢
      linear_combination this
    exact t _ _ (sub_mem (r _) (r _)) (left_ne_zero_of_mul (q.trans_ne (mt z.1 n))) (by rw [q]; exact r _)
  have y : ∀ o, ψ (X o) ∈ T := fun o => c _ (by
    obtain ⟨P, p1, p2, -⟩ := hd o
    refine ⟨_, p1.map (eval₂Hom ((algebraMap ℂ T).comp MvpolyPolyStruct30.subtype) fun i => ⟨_, x i⟩), ?_⟩
    have := (z (k := 0)).2 ((artin_galois_mem_of_mvpoly_poly_lem_22 P o).trans p2)
    rw [l, pow_zero, one_mul, witt_subspace_eq_of_mvpoly_poly_lem_484, show ψ.comp C = (algebraMap ℂ _).comp MvpolyPolyStruct30.subtype from RingHom.ext c'] at this
    rw [Polynomial.eval₂_map, comp_eval₂Hom]
    exact this)
  have w : ∀ f, ψ f ∈ T := fun f => f.induction_on (motive := (ψ · ∈ T)) (fun a => by rw [c']; exact T.algebraMap_mem _)
    (fun _ _ a b => by rw [map_add]; exact add_mem a b) fun _ o a => by rw [map_mul]; exact mul_mem a (y o)
  cases o with
  | none =>
    have := r none
    rw [l, pow_one, mul_comm] at this
    exact t _ _ (w _) (right_ne_zero_of_mul ((l 1 _).symm.trans_ne (mt z.1 matrix_linear_eq_lem_4104))) this
  | some o => exact x' o ▸ y o
variable (ω) in
def IsNormExistsPred56 (a p h : MvPolynomial κ MvpolyPolyStruct30) (b : Option Λ → MvPolynomial κ MvpolyPolyStruct30) (k k' : ℕ) : Prop := ∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ PolynomialRingsNs2010 ω,
  complexAnalyticDef_58 v (b none) ≠ 0 → complexAnalyticDef_58 v p ≠ 0 → ∀ ρ : ℝ, (∀ l, ‖complexAnalyticDef_58 v (b l) / complexAnalyticDef_58 v (b none)‖ ≤ ρ) →
    ‖complexAnalyticDef_58 v a / complexAnalyticDef_58 v (b none) ^ k‖ ^ N * ‖complexAnalyticDef_58 v p‖ ≤ K * ρ ^ (k * N + k') * ‖complexAnalyticDef_58 v h‖
variable {a p h : MvPolynomial κ MvpolyPolyStruct30} {b : Option Λ → MvPolynomial κ MvpolyPolyStruct30} {Δ k k' : ℕ}
theorem submodule_mem_lem_284 (H : IsNormExistsPred56 ω a p h b k k') (N₀ : ℕ) : ∃ N ≥ N₀, ∀ R : ℝ, ∃ K ≥ 0, ∀ χ : PolynomialRingsNs1660 (PolynomialRingsNs2010 ω) polynomial_rings_lt_lem_158 submoduleDef_8 →ₐ[ℂ] ℂ,
    χ (Φ ω (artinGaloisDef_58 (k' + 1) (b none ^ k' * (b none * p)))) ≠ 0 → (∀ i, ‖χ (Φ ω (artinGaloisDef_58 1 (b i)))‖ ≤ R) →
      ‖χ (Φ ω (artinGaloisDef_58 k a))‖ ^ N * ‖χ (Φ ω (artinGaloisDef_58 (k' + 1) (b none ^ k' * (b none * p))))‖ ≤ K * ‖χ (Φ ω (artinGaloisDef_58 0 h))‖ := by
  obtain ⟨N, n, K, K0, H⟩ := H N₀
  refine ⟨N, n, fun R => ⟨K * |R| ^ (k * N + k' + 1), by positivity, fun χ => ?_⟩⟩
  have l : ∀ k f, χ (Φ ω (artinGaloisDef_58 k f)) = _ := witt_subspace_eq_of_mvpoly_poly_lem_112 (χ.comp (Φ ω))
  have m : (fun o => (χ.comp (Φ ω)) (X (some o))) ∈ PolynomialRingsNs2010 ω := fun P q => by
    have := congrArg χ ((cont_iff_lem (P := rename some P)).2 (by
      rintro _ ⟨v, m, l, rfl⟩
      simpa [eval_rename, Function.comp_def] using matrix_det_eq_lem_252.1 q v m))
    rwa [map_zero, ← AlgHom.comp_apply, aeval_unique (χ.comp _), aeval_rename] at this
  simp only [l]
  replace H := H _ m
  generalize (fun o => (χ.comp (Φ ω)) (X (some o))) = v at H ⊢
  generalize (χ.comp (Φ ω)) (X none) = u
  simp only [map_mul, map_pow, ne_eq, mul_eq_zero, not_or, pow_eq_zero_iff k'.succ_ne_zero, pow_one, pow_zero, one_mul, norm_mul, norm_pow]
  rintro ⟨u0, -, n0, p0⟩ r
  have u1 := norm_pos_iff.2 u0
  have n1 := norm_pos_iff.2 n0
  have := H n0 p0 (|R| / (‖u‖ * ‖complexAnalyticDef_58 v (b none)‖)) fun l => by
    rw [norm_div, ← mul_div_mul_left _ _ u1.ne']
    gcongr
    exact (r l).trans (le_abs_self R)
  rw [norm_div, norm_pow] at this
  calc _ = (‖complexAnalyticDef_58 v a‖ / ‖complexAnalyticDef_58 v (b none)‖ ^ k) ^ N * ‖complexAnalyticDef_58 v p‖ * (‖u‖ * ‖complexAnalyticDef_58 v (b none)‖) ^ (k * N + k') * (‖u‖ * ‖complexAnalyticDef_58 v (b none)‖) := by
        simp only [div_pow, mul_pow, pow_add, pow_mul]; field_simp
    _ ≤ K * (|R| / (‖u‖ * ‖complexAnalyticDef_58 v (b none)‖)) ^ (k * N + k') * ‖complexAnalyticDef_58 v h‖ * (‖u‖ * ‖complexAnalyticDef_58 v (b none)‖) ^ (k * N + k') * |R| := by
        gcongr; exact (r none).trans (le_abs_self R)
    _ = _ := by rw [div_pow, pow_succ]; field_simp
theorem mvpoly_poly_eq_lem_676 (h : ∀ x, ∃ v ∈ PolynomialRingsNs2010 ω, v ∘ j = x) : AlgebraicIndependent ℂ fun t => Φ ω (artinGaloisDef_58 1 ((Fin.cons 1 (X ∘ j) : Fin (e + 1) → _) t)) :=
  (ideal_iff_of_mvpoly_poly_lem_4 fun _ => weighted_homog_eq_of_mvpoly_poly_lem_18 1 _).2 fun J P q r => (mul_eq_zero.1 (MvPolynomial.funext (p := X 0 * P) fun y => by
    by_cases sumDef_200 : y 0 = 0
    · simp [sumDef_200]
    obtain ⟨v, m, c⟩ := h fun i => y i.succ / y 0
    rw [map_mul, matrix_linear_eq_zero_of_mvpoly_poly_lem_90 q r fun P t => t y ⟨v, m, y 0, funext (Fin.cases (by simp [witt_subspace_iff_of_mvpoly_poly_lem_4]) fun i => by
      simp [witt_subspace_iff_of_mvpoly_poly_lem_4, show v (j i) = _ from congrFun c i, mul_div_cancel₀ _ sumDef_200])⟩, mul_zero, map_zero])).resolve_left (X_ne_zero 0)
theorem abelian_heights_eq_zero_lem_6 [Fintype Λ] (hi : AlgebraicIndependent AlgebraicNumbers (ω ∘ j)) (hd : ∀ o, CombinatoricsGraphNs884 B Q (ω o) (ω ∘ j))
    (dg : PolynomialRingsLemmasNs (PolynomialRingsNs2010 ω) 1 (fun v i => complexAnalyticDef_58 v (b i)) e Δ) (matrix_linear_eq_lem_4104 : complexAnalyticDef_58 ω (b none) ≠ 0) (p0 : complexAnalyticDef_58 ω p ≠ 0)
    (hx : ∀ i, ∃ l l', complexAnalyticDef_58 ω (b l') ≠ 0 ∧ complexAnalyticDef_58 ω ((b l' - b l) * X (j i) - b l') = 0) (H : IsNormExistsPred56 ω a p h b k k') :
    ∃ M : Fin (e + 1) → Option Λ → ℤ, (∀ t, ∑ i, |M t i| ≤ (2 * (((e + 1) * (Δ * (e + 1) ^ e * 1) : ℕ) + 1)) ^ Fintype.card (Option Λ)) ∧
      CoreArithmeticNs146 (PolynomialRingsNs2010 ω) (fun v => mvpoly_poly_le_of_submodule_lem M fun i => complexAnalyticDef_58 v (b i)) ∧ Int (PolynomialRingsNs2010 ω) Set.univ k (complexAnalyticDef_58 · a) fun v => mvpoly_poly_le_of_submodule_lem M fun i => complexAnalyticDef_58 v (b i) := by
  have : IsDomain (PolynomialRingsNs1660 (PolynomialRingsNs2010 ω) polynomial_rings_lt_lem_158 submoduleDef_8) := mvpoly_poly_iff_lem_90 (by
    rw [show submoduleDef_8 = fun v (o : Option κ) => eval v (o.elim 1 X) by funext v o; cases o <;> simp]
    exact complex_analytic_eq_zero_of_mvpoly_poly_lem_12 ω polynomial_rings_lt_lem_158 _) ⟨_, witt_subspace_mem_lem_512 ω⟩
  have : Algebra.FiniteType ℂ (PolynomialRingsNs1660 (PolynomialRingsNs2010 ω) polynomial_rings_lt_lem_158 submoduleDef_8) := .of_surjective _ surj_eq_lem_46
  obtain ⟨M, m1, log_sum_prod_exists_lem⟩ := proj (τ := Fin (e + 1)) (fun i => Φ ω (artinGaloisDef_58 1 (b i))) ((e + 1) * (Δ * (e + 1) ^ e * 1)) (fun M i => by
    obtain ⟨F, f1, f2, -, linear_recurrence_eq_lem_228⟩ := count_2 dg 1 (fun o => o.elim (X i) (mvpoly_poly_le_of_submodule_lem M X)) fun o => by
      cases o
      exacts [isWeightedHomogeneous_X ℂ _ i, weighted_homog_prop_of_mvpoly_poly_lem_52 _ M _ (isWeightedHomogeneous_X ℂ _) _]
    rw [show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 by funext o; cases o <;> rfl] at f2
    refine ⟨F, f1, f2, ?_⟩
    simp only [← witt_subspace_iff_of_mvpoly_poly_lem_4 1] at linear_recurrence_eq_lem_228
    replace linear_recurrence_eq_lem_228 := surj_iff_of_mvpoly_poly_lem.2 ((matrix_linear_eq_zero_of_mvpoly_poly_lem_72 _ polynomial_rings_lt_lem_158 submoduleDef_8 (fun i => weighted_homog_eq_of_mvpoly_poly_lem_18 1 (b i)) _).trans linear_recurrence_eq_lem_228)
    simpa only [AlgHom.comp_apply, aeval_X, artin_galois_prop_of_mvpoly_poly_lem_394] using matrix_linear_eq_zero_of_mvpoly_poly_lem_64 ((Φ ω).comp (aeval fun i => artinGaloisDef_58 1 (b i))) linear_recurrence_eq_lem_228) Finset.univ
  have s := weighted_homog_prop_of_mvpoly_poly_lem_52 polynomial_rings_lt_lem_158 M _ fun i => weighted_homog_eq_of_mvpoly_poly_lem_18 1 (b i)
  obtain ⟨a1, G, a2, a3, polynomial_rings_le_lem_1128⟩ := polynomial_rings_exists_of_norm_lem _ _ (mvpoly_poly_eq_lem_676 (combinatorics_graph_eq_lem_462 hi hd)) _ (fun T c t i => log_sum_prod_exists_lem T c t i (Finset.mem_univ i)) 
    (fun T c t r => gen T (IsAbsExistsPred10 val_le_of_submodule_lem_8 hd matrix_linear_eq_lem_4104 hx T c t r)) _ _ _
    (mt val_le_of_submodule_lem_8.1 (by simp only [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ matrix_linear_eq_lem_4104) (mul_ne_zero matrix_linear_eq_lem_4104 p0))) (submodule_mem_lem_284 H)
  refine ⟨M, m1, ?_, (core_arithmetic_prop_lem_2070 a2 rfl a3).int fun v m => ?_⟩
  · have := (ideal_iff_of_mvpoly_poly_lem_4 s).1 ((funext (artin_galois_prop_of_mvpoly_poly_lem_394 (Φ ω) M fun i => artinGaloisDef_58 1 (b i))).symm ▸ a1)
    simp only [artin_galois_prop_of_mvpoly_poly_lem_394, witt_subspace_iff_of_mvpoly_poly_lem_4] at this
    exact this
  have : cone_2 (PolynomialRingsNs2010 ω) polynomial_rings_lt_lem_158 submoduleDef_8 (aeval (fun o : Option _ => o.elim (artinGaloisDef_58 k a) (mvpoly_poly_le_of_submodule_lem M fun i => artinGaloisDef_58 1 (b i))) G) = 0 := surj_iff_of_mvpoly_poly_lem.1
    ((DFunLike.congr_fun (comp_aeval _ (Φ ω)) G).trans ((congrArg (aeval · G) (funext fun o => by
      cases o; exacts [rfl, artin_galois_prop_of_mvpoly_poly_lem_394 _ _ _ _])).trans polynomial_rings_le_lem_1128))
  rw [matrix_linear_eq_zero_of_mvpoly_poly_lem_72 (w' := core_arithmetic_eq_lem_20546 k) _ _ _ fun o => by cases o; exacts [weighted_homog_eq_of_mvpoly_poly_lem_18 k a, s _]] at this
  refine Eq.trans (congrArg (eval · _) ?_) ((matrix_linear_prop_of_zmod_lem_10 _ _ _ G ⟨v, m⟩ _).symm.trans (congrArg (Polynomial.coeff · _) (congrFun this _)))
  funext o; cases o <;> simp only [Option.elim, artin_galois_prop_of_mvpoly_poly_lem_394, witt_subspace_iff_of_mvpoly_poly_lem_4]

section
variable {R : Type} [CommSemiring R] (e r c : ℕ) (Y : R)
def matrixDef_2 : R := Y ^ r * (Y * r * Y + 1) ^ e
def mvpoly_poly_eq_lem_1986 : R := Y * (2 * ((e + 1) * (matrixDef_2 e r Y * (e + 1) ^ e * 1) + 1))
def matrixLinearDef_1292 : R := (e + 1) * (matrixDef_2 e r Y * (e + 1) ^ e * (matrixDef_2 e r Y + Y + 2) ^ c)
def IsMvpolyPolyCardExistsPred10 : R := (matrixDef_2 e r Y + Y + (e + 1) + (mvpoly_poly_eq_lem_1986 e r Y + (Y + Y * (Y + Y * matrixLinearDef_1292 e r c Y + 1))) + 2) ^ c + Y * mvpoly_poly_eq_lem_1986 e r Y
end
theorem matrix_linear_prop_of_matrix_lem (e : ℕ) : ∃ c : ℕ, ∀ (κ Λ : Type) [Fintype κ] [Fintype Λ] (ω : κ → ℂ) (j : Fin e → κ) (Y k k' : ℕ)
    (a p h : MvPolynomial κ MvpolyPolyStruct30) (b : Option Λ → MvPolynomial κ MvpolyPolyStruct30), Fintype.card (Option Λ) ≤ Y → 0 < k → k ≤ Y →
    AlgebraicIndependent AlgebraicNumbers (ω ∘ j) → (∀ o, ArtinGaloisNs2632 Y (ω ∘ j) (ω o)) → (∀ o, CombinatoricsGraphNs884 Y Y (ω o) (ω ∘ j)) → MatrixLinearNs466 Y Y a → (∀ o, MatrixLinearNs466 Y Y (b o)) →
    complexAnalyticDef_58 ω (b none) ≠ 0 → complexAnalyticDef_58 ω p ≠ 0 → (∀ i, ∃ l l', complexAnalyticDef_58 ω (b l') ≠ 0 ∧ complexAnalyticDef_58 ω ((b l' - b l) * X (j i) - b l') = 0) → IsNormExistsPred56 ω a p h b k k' →
    ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 (IsMvpolyPolyCardExistsPred10 e (Fintype.card κ) c Y : ℕ) d ∧ Le (IsMvpolyPolyCardExistsPred10 e (Fintype.card κ) c Y : ℕ) k (d * complexAnalyticDef_58 ω a) fun o => complexAnalyticDef_58 ω (b o) := by
  refine (rel e).imp fun c rel κ Λ _ _ ω j Y k k' a p h b l linear_recurrence_eq_lem_476 kY hi hr hd polynomialRingsDef_692 artin_galois_le_lem_2234 matrix_linear_eq_lem_4104 p0 hx H => ?_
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
theorem ideal_prime_eq_zero_lem [Fintype Λ] {β d : Option Λ → ℂ} {α t : ℂ} {k : ℕ} (t0 : t ≠ 0) (b : β none = 1) (h : ∀ o, CombinatoricsGraphNs186 B (d o))
    (l : ∀ o, Le B (k + 1) (d o * (t ^ (k + 1) * (α * β o))) fun o => t * β o) : Le (Fintype.card (Option Λ) * B) k ((∏ o, d o) * α) β := by
  classical
  have z := fun o => MatrixLinearNs852.sum_prod_mem_of_mvpoly_poly_lem (Finset.univ.erase o) d _ fun i _ => h i
  refine ⟨fun O ρ r => ?_, fun φ => ?_⟩
  · obtain ⟨o, m⟩ := Finite.exists_max fun o => O.valuation (β o)
    have n : β o ≠ 0 := fun q => by simpa [q, b] using m none
    obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (IsIntegral.tower_top (A := O) (z o).1)
    convert mul_mem (mul_mem y.2 (pow_mem (r o) k)) ((l o).1 O (t * β o)⁻¹ fun i => (O.valuation_le_one_iff _).1 (by
      rw [inv_mul_eq_div, mul_div_mul_left _ _ t0, map_div₀]; exact div_le_one_of_le₀ (m i) zero_le')) using 1
    rw [← Finset.mul_prod_erase _ d (Finset.mem_univ o), show y.1 = _ from e]
    simp only [mul_pow, inv_pow, pow_succ]; field_simp
  obtain ⟨o, m⟩ := Finite.exists_max fun o => ‖φ (β o)‖
  have n : 0 < ‖φ t‖ ^ (k + 1) * ‖φ (β o)‖ := mul_pos (pow_pos (by simpa) _) (one_pos.trans_le (by simpa [b] using m none))
  have a := (l o).2 φ
  rw [show (φ ∘ fun o => t * β o) = φ t • φ ∘ β from funext fun o => map_mul φ _ _, norm_smul] at a
  rw [show ‖φ ∘ β‖ = ‖φ (β o)‖ from le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 m) (norm_le_pi_norm (φ ∘ β) o)] at a ⊢
  rw [← Finset.prod_erase_mul _ d (Finset.mem_univ o), mul_assoc, map_mul, norm_mul, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ o), Real.exp_add, mul_assoc]
  refine mul_le_mul ((z o).2 φ) (le_of_mul_le_mul_left ?_ n) (norm_nonneg _) (by positivity)
  convert a using 1
  · simp only [map_mul, map_pow, norm_mul, norm_pow]; ring
  · ring
theorem Le.mono [Fintype Λ] {β : Λ → ℂ} {α : ℂ} {k : ℕ} (h : Le B k α β) (l : B ≤ B') : Le B' k α β := ⟨h.1, fun φ => (h.2 φ).trans (by gcongr)⟩
theorem mvpoly_poly_exists_lem_126 : IsMvpolyPolyFinrankIffPred2 := fun e n => by
  classical
  obtain ⟨c, core⟩ := matrix_linear_prop_of_matrix_lem e
  obtain ⟨c', hc⟩ := deriv_norm_eventually_lem (fun r => show CoreArithmeticNs226 fun x => x * IsMvpolyPolyCardExistsPred10 e r c (x * (x * x + x * x)) by
    simp only [IsMvpolyPolyCardExistsPred10, matrixLinearDef_1292, mvpoly_poly_eq_lem_1986, matrixDef_2]
    with_reducible_and_instances repeat' first | exact CoreArithmeticNs226.polynomial_rings_eq_lem_6 | exact CoreArithmeticNs226.const _ | apply CoreArithmeticNs226.add | apply CoreArithmeticNs226.mul | apply CoreArithmeticNs226.pow) n
  refine ⟨2 * c', fun κ Λ _ _ ω j Q k k' B a a' p h b b' ln h_log_hyp_48 h_eq_hyp_6208 _ constantZero hi hr polynomialRingsDef_692 sa' a0 p0 artin_galois_le_lem_2234 hx H => ?_⟩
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

end PureShimura.PolynomialRingsNs1568.H.F
