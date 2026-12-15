import Proofs.ArtinGalois.HMatrixLinearNs2362
import Proofs.ArtinGalois.ArtinGaloisNs2218ArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.H.X
open MvPolynomial W V K
open LinearRecurrenceNs124 (MvpolyPolyStruct30)
open MatrixLinearNs2372.F (AlgebraicNumbers)

section
variable {a b : ℝ} {n m : ℕ}
def MatrixLinearNs612 (a : ℝ) (n : ℕ) : Prop := 0 ≤ a ∧ (n : ℝ) ≤ Real.exp a
theorem MatrixLinearNs612.convexMeasureDef_16 (h : (n : ℝ) ≤ a) : MatrixLinearNs612 a n := ⟨n.cast_nonneg.trans h, by linarith [Real.add_one_le_exp a]⟩
theorem MatrixLinearNs612.le (h : MatrixLinearNs612 a n) (l : m ≤ n) : MatrixLinearNs612 a m := ⟨h.1, (Nat.cast_le.2 l).trans h.2⟩
theorem MatrixLinearNs612.mul (h : MatrixLinearNs612 a n) (h' : MatrixLinearNs612 b m) : MatrixLinearNs612 (a + b) (n * m) :=
  ⟨add_nonneg h.1 h'.1, by rw [Nat.cast_mul, Real.exp_add]; exact mul_le_mul h.2 h'.2 m.cast_nonneg (Real.exp_pos _).le⟩
theorem MatrixLinearNs612.pow (h : MatrixLinearNs612 a n) (u : (m : ℝ) ≤ b) : MatrixLinearNs612 (b * a) (n ^ m) := ⟨mul_nonneg (m.cast_nonneg.trans u) h.1, by
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ n.cast_nonneg h.2 m).trans ((Real.exp_nat_mul a m).ge.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right u h.1)))⟩
theorem MatrixLinearNs612.add (h : MatrixLinearNs612 a n) (h' : MatrixLinearNs612 b m) : MatrixLinearNs612 (a + b + 1) (n + m) := ⟨by linarith [h.1, h'.1], by
  have u := Real.exp_le_exp.2 (le_add_of_nonneg_right h'.1 : a ≤ a + b)
  have v := Real.exp_le_exp.2 (le_add_of_nonneg_left h.1 : b ≤ a + b)
  rw [Nat.cast_add, Real.exp_add]
  nlinarith [Real.add_one_le_exp 1, Real.exp_pos (a + b), h.2, h'.2]⟩
theorem MatrixLinearNs612.IsCoreArithmeticEqPred2 (h : MatrixLinearNs612 a n) : MatrixLinearNs612 (a + 2 + 1) (n + 2) := h.add (.convexMeasureDef_16 (by simp))
theorem MatrixLinearNs612.computable_abs_exists_lem (h : (n : ℝ) ≤ a) : MatrixLinearNs612 (a * a) n.factorial := ((MatrixLinearNs612.convexMeasureDef_16 h).pow h).le n.factorial_le_pow
theorem MatrixLinearNs612.IsAbsMvpolyPolyEqZeroPred (h : MatrixLinearNs612 a n) : CombinatoricsGraphNs186 a n := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := n), fun σ => by simpa using h.2⟩
end
section
variable {A A' κ : Type} {Y : Set A} {ω : A → κ → ℂ} {y : A} {B B' : ℝ} {k e e' Q Q' : ℕ} {a : A → ℂ} {t : Fin e → ℂ} {f : ℂ} {x : κ → ℂ}
theorem matrix_linear_prop_lem_1514 {Y' : Set A'} {π : A' → A} {y : A'} (m : Set.MapsTo π Y' Y ∧ Set.SurjOn π Y' Y) (h : MatrixLinearNs838 Y' (fun x => ω (π x)) y) :
    MatrixLinearNs838 Y ω (π y) := ⟨m.1 h.1, fun R z _ u => let ⟨x, v, w⟩ := m.2 u; w ▸ h.2 R z x v⟩
theorem matrix_linear_subset_lem_18 (h : MatrixLinearNs838 Y ω y) : Y ⊆ MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 Y ω AlgebraicNumbers y := fun x u => ⟨u, by
  rintro _ ⟨k, P, -, c, rfl⟩ z
  obtain ⟨q, rfl⟩ := PolynomialRingsNs2178.lift AlgebraicNumbers.toSubring P c
  exact (eval_map _ _ q).trans (h.2 q ((eval_map _ _ q).symm.trans z) x u)⟩
theorem matrixMatrixDef_106 {c : ℂ} (h : IsIntegral ℤ c) : c ∈ AlgebraicNumbers := mem_algebraicClosure_iff'.2 h.tower_top
theorem convex_measure_le_lem_1734 (h : ArtinGaloisNs2632 Q x f) (l : Q ≤ Q') : ArtinGaloisNs2632 Q' x f :=
  let ⟨R, a, b, c, d⟩ := h; ⟨R, a, b.trans l, fun m => ⟨(c m).1.trans l, (c m).2⟩, d⟩
theorem poly_nat_deg_eq_lem_22 (i j : κ) (n : x j ≠ 0) (h : x j * f = x i) (l : 0 < Q) : ArtinGaloisNs2632 Q x f := by
  refine (MatrixLinearNs1874.artin_galois_iff_lem_52 _ _ _).2 ⟨.C (x j) * .X + .C (-x i), fun z => n ?_, le_trans (Polynomial.natDegree_linear_le (a := x j) (b := -x i)) l,
    fun m => MatrixLinearNs1874.tensorPower (a := 1) (MatrixLinearNs1874.matrix_zmod_mem_lem _) l ?_, by simp [h]⟩
  · simpa using congrArg (Polynomial.coeff · 1) z
  rw [pow_one, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  refine Submodule.add_mem _ ?_ ?_ <;> split_ifs
  exacts [MatrixLinearNs1874.artin_galois_mem_lem_612 x j, Submodule.zero_mem _, Submodule.neg_mem _ (MatrixLinearNs1874.artin_galois_mem_lem_612 x i), Submodule.zero_mem _]
def MatrixLinearNs730 (t : Fin e → ℂ) : Subfield ℂ := (algebraicClosure (mvpolyPolyDef_32 t) ℂ).toSubfield
theorem matrix_linear_iff_lem_276 : f ∈ MatrixLinearNs730 t ↔ IsIntegral (mvpolyPolyDef_32 t) f := mem_algebraicClosure_iff'
theorem matrix_linear_le_lem_1998 : mvpolyPolyDef_32 t ≤ MatrixLinearNs730 t := fun f h => matrix_linear_iff_lem_276.2 (isIntegral_algebraMap (x := (⟨f, h⟩ : mvpolyPolyDef_32 t)))
theorem matrix_linear_mem_lem_1182 (j) : t j ∈ mvpolyPolyDef_32 t := le_sup_right (a := AlgebraicNumbers) (Subfield.subset_closure ⟨j, rfl⟩)
theorem matrix_linear_le_lem_2246 (h : f ∈ AlgebraicNumbers) : f ∈ MatrixLinearNs730 t := matrix_linear_le_lem_1998 (le_sup_left (a := AlgebraicNumbers) h)
theorem matrix_linear_mem_lem_310 {F : Subfield ℂ} (l : F ≤ MatrixLinearNs730 t) (h : IsIntegral F f) : f ∈ MatrixLinearNs730 t :=
  matrix_linear_iff_lem_276.2 (isIntegral_trans (A := algebraicClosure (mvpolyPolyDef_32 t) ℂ) f (h.map_of_comp_eq (Subfield.inclusion l) (.id _) rfl))
theorem matrix_linear_mem_of_mvpoly_poly_lem_150 {R : Polynomial (MvPolynomial κ ℂ)} (n : R.map (eval x) ≠ 0) (c : ∀ m μ, (R.coeff m).coeff μ ∈ AlgebraicNumbers) (h : ∀ j, x j ∈ MatrixLinearNs730 t)
    (z : R.eval₂ (eval x) f = 0) : f ∈ MatrixLinearNs730 t := by
  obtain ⟨P, p⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap (MatrixLinearNs730 t) ℂ) (R.map (eval x))).2 fun m =>
    ⟨⟨_, eval_mem (fun μ _ => matrix_linear_le_lem_2246 (c m μ)) h⟩, (Polynomial.coeff_map (eval x) m).symm⟩)
  exact matrix_linear_mem_lem_310 le_rfl (IsAlgebraic.isIntegral ⟨P, fun o => n (by rw [← p, o, Polynomial.map_zero]), by
    rw [← Polynomial.eval_map_algebraMap, p, Polynomial.eval_map, z]⟩)
theorem sum_ne_zero_lem_96 {s : Fin (e + 1) → ℂ} (n : s 0 ≠ 0) (j) : (Fin.cons 1 (artinGaloisDef_1592 s) : Fin (e + 1) → ℂ) j = s j / s 0 :=
  j.cases (div_self n).symm fun _ => rfl
theorem convex_measure_eq_of_zmod_lem_38 {r : ℕ} {A : Fin (e + 1) → Fin r → ℂ} (h : ∀ j i, A j i ∈ AlgebraicNumbers) (z : Fin r → ℂ) {s : Fin (e + 1) → ℂ}
    (u : ∀ j, s j = ∑ i, A j i * z i) (n : s 0 ≠ 0) : (∀ i, z i / s 0 ∈ matrix_linear_exists_lem z) ∧ (∀ j, artinGaloisDef_1592 s j ∈ matrix_linear_exists_lem z) ∧
      matrix_linear_exists_lem z = mvpolyPolyDef_32 (artinGaloisDef_1592 s) ⊔ .closure (.range (z · / s 0)) := by
  have v : ∀ j c, (∀ i, z i / c ∈ matrix_linear_exists_lem z) → s j / c ∈ matrix_linear_exists_lem z := fun j c k => by
    rw [u, Finset.sum_div]
    exact sum_mem fun i _ => (mul_div_assoc (A j i) _ c).symm ▸ mul_mem (le_sup_left (a := AlgebraicNumbers) (h j i)) (k i)
  have a : ∀ i, z i / s 0 ∈ matrix_linear_exists_lem z := fun i => inv_div (s 0) (z i) ▸ inv_mem (v 0 _ fun k =>
    le_sup_right (a := AlgebraicNumbers) (Subfield.subset_closure ⟨(k, i), rfl⟩))
  refine ⟨a, fun j => v _ _ a, le_antisymm (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans' (Subfield.closure_le.2 ?_)))
    (sup_le (sup_le le_sup_left (Subfield.closure_le.2 ?_)) (Subfield.closure_le.2 ?_))⟩ <;> rintro _ ⟨p, rfl⟩
  exacts [show z p.1 / z p.2 ∈ _ from div_div_div_cancel_right₀ n (z p.1) (z p.2) ▸
    div_mem (Subfield.subset_closure ⟨p.1, rfl⟩) (Subfield.subset_closure ⟨p.2, rfl⟩), v _ _ a, a p]
theorem matrix_linear_eq_lem_128 (d : Fin e → Derivation ℚ ℂ ℂ) {s : Fin (e + 1) → ℂ} (n : s 0 ≠ 0) :
    (Matrix.of fun i j => d i (artinGaloisDef_1592 s j)).det = absDef_16 s (fun j a => d a (s j)) / s 0 ^ (e + 1) := by
  have := witt_subspace_eq_lem_2634 (s 0)⁻¹ (fun a => d a (s 0)⁻¹) s fun j a => d a (s j)
  simp only [← smul_eq_mul, ← Derivation.leibniz] at this
  rw [matrix_linear_eq_lem_582 _ _ fun a => by simp [n], ← Matrix.det_transpose] at this
  simpa [n, div_eq_inv_mul, artinGaloisDef_1592, Matrix.transpose] using this
theorem det_sum_exists_lem (h : e' = e) (d : Fin e' → Derivation ℚ ℂ ℂ) {s : Fin (e + 1) → ℂ} {s' : Fin (e' + 1) → ℂ} (n : s 0 ≠ 0) (n' : s' 0 ≠ 0)
    {J W W' l l' : ℂ} {w w' : ℕ} (u : absDef_16 (fun j => s (j.cast (congrArg (· + 1) h))) (fun j a => d a (s (j.cast (congrArg (· + 1) h)))) = J * W)
    (u' : absDef_16 s' (fun j a => d a (s' j)) = W') (v : l * W ^ w ≠ 0) (v' : W' ≠ 0) : ∃ δ, Dual (artinGaloisDef_1592 s') δ ∧
      l' ^ w / l ^ w' * (J ^ w * s 0) ^ w' / s' 0 ^ w = ((Matrix.of fun i j => δ i (artinGaloisDef_1592 s (Fin.cast h j))).det ^ w /
        (l * W ^ w / s 0 ^ (w * (e + 1) + 1))) ^ w' * (l' * W' ^ w' / s' 0 ^ (w' * (e' + 1) + 1)) ^ w := by
  subst h
  have p := (matrix_linear_eq_lem_128 d n).trans (congrArg (· / _) u)
  have p' := (matrix_linear_eq_lem_128 d n').trans (congrArg (· / _) u')
  generalize hT : (Matrix.of fun i j => d i (artinGaloisDef_1592 s' j)) = T at p'
  have q : ∀ x : Fin e' → ℂ, (Matrix.of fun a j => (∑ i, T⁻¹ a i • d i) (x j)) = T⁻¹ * Matrix.of fun i j => d i (x j) := fun x =>
    Matrix.ext fun a j => (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i => T⁻¹ a i • d i) _) _).trans (by simp [Matrix.mul_apply])
  refine ⟨fun a => ∑ i, T⁻¹ a i • d i, fun a j => (congrFun₂ (q _) a j).trans ?_, ?_⟩
  · rw [hT, Matrix.nonsing_inv_mul _ (p'.trans_ne (div_ne_zero v' (pow_ne_zero _ n'))).isUnit, Matrix.one_apply]
  · have := left_ne_zero_of_mul v
    have := right_ne_zero_of_mul v
    simp only [Fin.cast_eq_self]
    rw [q, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', p, p', pow_succ (s 0) (_ * _), pow_succ (s' 0) (_ * _), pow_mul', pow_mul' (s' 0)]
    have := pow_ne_zero (e' + 1) n
    have := pow_ne_zero (e' + 1) n'
    generalize s 0 ^ (e' + 1) = a at *
    generalize s' 0 ^ (e' + 1) = a' at *
    simp only [mul_pow, div_pow, inv_pow]
    rw [pow_right_comm W' w', pow_right_comm a' w']
    generalize W ^ w = b at *
    field_simp
variable [Fintype κ]
theorem artin_galois_eq_lem_3634 (h : CombinatoricsGraphNs12 Y B k a ω) (l : B ≤ B') : CombinatoricsGraphNs12 Y B' k a ω :=
  let ⟨P, p, q, r, s⟩ := h; ⟨P, p, q, r, fun σ x t z => (s σ x t z).trans (by gcongr)⟩
theorem matrix_linear_eq_lem_8410 (h : CombinatoricsGraphNs12 Y B k a ω) (m : y ∈ Y) (ρ : ℂ) (u : f = ρ ^ k * a y) (v : ∀ j, x j = ρ * ω y j) :
    CombinatoricsGraphNs12 (Set.univ : Set Unit) B k (fun _ => f) fun _ => x := by
  obtain ⟨P, p, q, r, s⟩ := h
  rw [u, funext v]
  exact (LinearRecurrenceNs124.exp_norm_le_lem_38 _ _ _ _ B 0 k 1 (fun _ => a y) (fun _ => ω y) (fun _ => x) one_pos ⟨P, p, q, fun _ _ => r y m, s⟩).2.2.2.2 fun _ => ρ
theorem matrix_linear_prop_lem_1886 (v : MatrixLinearNs838 Y (fun x (o : Option κ) => o.elim (a x) (ω x)) y) (h : CombinatoricsGraphNs12 (Set.univ : Set Unit) B k (fun _ => a y) fun _ => ω y) :
    CombinatoricsGraphNs12 Y B k a ω := by
  obtain ⟨P, p, q, r, s⟩ := h
  obtain ⟨F, rfl⟩ := (optionEquivLeft ℂ κ).surjective P
  obtain ⟨R, u⟩ := PolynomialRingsNs2178.lift AlgebraicNumbers.toSubring F fun μ => matrixMatrixDef_106 (optionEquivLeft_coeff_some_coeff_none ℂ κ μ F ▸ (q _).2 _)
  have w : ∀ x, (optionEquivLeft ℂ κ F).eval₂ (eval (ω x)) (a x) = aeval (R := AlgebraicNumbers) (fun o : Option κ => o.elim (a x) (ω x)) R := fun x =>
    (Polynomial.eval_map _ _).symm.trans ((optionEquivLeft_elim_eval ℂ κ _ _ F).symm.trans (u ▸ eval_map _ _ R))
  exact ⟨_, p, q, fun x m => (w x).trans (v.2 R ((w y).symm.trans (r () trivial)) x m), s⟩
theorem matrix_linear_mem_lem_414 {d : ℂ} (h : CombinatoricsGraphNs12 Y B k (fun _ => d * f) ω) (m : y ∈ Y) (n : d ≠ 0 ∧ CombinatoricsGraphNs186 B' d) (u : ∀ j, ω y j ∈ MatrixLinearNs730 t) : f ∈ MatrixLinearNs730 t :=
  let ⟨_, p, q, r, _⟩ := h
  inv_mul_cancel_left₀ n.1 f ▸ mul_mem (inv_mem (matrix_linear_le_lem_2246 (matrixMatrixDef_106 n.2.1))) (matrix_linear_mem_of_mvpoly_poly_lem_150 (p.map _).ne_zero (fun m μ => matrixMatrixDef_106 ((q m).2 μ)) u (r y m))
end
variable {D : PolynomialRingsNs280} {P P' : IsPolynomialRingsEqPred490 D.n ℝ → Prop} {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} {cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ} {σ : Type} {U : IsPolynomialRingsEqPred490 D.n ℝ → σ → ℂ}
def ArtinGaloisNs3068 (D : PolynomialRingsNs280) (P : IsPolynomialRingsEqPred490 D.n ℝ → Prop) : Prop := ∃ (ι : Type) (_ : Countable ι) (F : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ i, D.ComplexAnalyticNs154 (F i)) ∧
  ∀ y ∈ D.X, (∀ i, F i y = 0 → ∀ x ∈ D.X, F i x = 0) → P y
theorem ArtinGaloisNs3068.core_arithmetic_eq_lem_264 (h : ArtinGaloisNs3068 D P) (h' : ArtinGaloisNs3068 D P') : ArtinGaloisNs3068 D fun y => P y ∧ P' y :=
  let ⟨_, _, F, a, b⟩ := h; let ⟨_, _, F', a', b'⟩ := h'
  ⟨_, inferInstance, Sum.elim F F', Sum.rec a a', fun y m u => ⟨b y m fun i => u (.inl i), b' y m fun i => u (.inr i)⟩⟩
theorem matrix_linear_eq_lem_5472 {ι : Type} [Countable ι] [Countable σ] {U : ι → IsPolynomialRingsEqPred490 D.n ℝ → σ → ℂ} (h : ∀ i o, D.ComplexAnalyticNs154 (U i · o)) :
    ArtinGaloisNs3068 D fun y => ∀ i, MatrixLinearNs838 D.X (U i) y :=
  have := PolynomialRingsNs2178.IsZmodLePred10; have := PolynomialRingsNs2178.matrixDef_390 σ AlgebraicNumbers
  ⟨ι × MvPolynomial σ AlgebraicNumbers, inferInstance, fun p x => aeval (U p.1 x) p.2, fun p => mvpoly_poly_tot_deg_exists_lem_30 _ (h p.1) p.2,
    fun _ m u i => ⟨m, fun R => u (i, R)⟩⟩
theorem matrix_linear_eq_lem_6178 [Countable σ] (h : ∀ o, D.ComplexAnalyticNs154 (U · o)) : ArtinGaloisNs3068 D (MatrixLinearNs838 D.X U) :=
  let ⟨ι, c, F, a, b⟩ := matrix_linear_eq_lem_5472 (U := fun _ : Unit => U) fun _ => h; ⟨ι, c, F, a, fun y m u => b y m u ()⟩
theorem ArtinGaloisNs3068.ex (c : MatrixLinearNs1998 D β cd) (h : ArtinGaloisNs3068 D P) : ∃ y, P y := let ⟨_, _, F, a, b⟩ := h; let ⟨y, m, u⟩ := c.polynomial_rings_eq_of_inj_prod_lem F a; ⟨y, b y m u⟩
theorem deriv_sum_eq_of_coeff_lem [Fintype σ] (derivDef_58 : PolynomialRingsStruct108) (c : MatrixLinearNs1998 D β cd) (h : ∀ o, D.ComplexAnalyticNs154 (U · o)) {y} (v : MatrixLinearNs838 D.X U y) (i) :
    ∃ d : Derivation ℚ ℂ ℂ, ∀ o, d (U y o) = matrix_eq_lem_36 D (β i) (U · o) y := by
  classical
  let φ : MvPolynomial σ AlgebraicNumbers →+* ℂ := eval₂Hom AlgebraicNumbers.subtype (U y)
  let d : MvPolynomial σ AlgebraicNumbers →+ ℂ := .mk' (fun P => ∑ o, φ (pderiv o P) * matrix_eq_lem_36 D (β i) (U · o) y) fun P Q => by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  have k : φ.rangeRestrict.toAddMonoidHom.ker ≤ d.ker := fun P z => by
    have := c.tendsto_deriv_eq_lem (f := fun x => eval (U x) (map AlgebraicNumbers.subtype P)) (g := fun x => eval (U x) 0) (fun x m =>
      (eval_map _ _ P).trans ((v.2 P (congrArg Subtype.val z) x m).trans (map_zero _).symm)) v.1 i
    rw [c.deriv_sum_eq_of_mvpoly_poly_lem_112 h _ v.1, c.deriv_sum_eq_of_mvpoly_poly_lem_112 h _ v.1] at this
    simp only [pderiv_map, eval_map, map_zero, zero_mul, Finset.sum_const_zero] at this
    exact this
  obtain ⟨d', e⟩ : ∃ d' : φ.range →+ ℂ, ∀ P, d' (φ.rangeRestrict P) = d P :=
    ⟨φ.rangeRestrict.toAddMonoidHom.liftOfSurjective φ.rangeRestrict_surjective ⟨d, k⟩,
      φ.rangeRestrict.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ ⟨d, k⟩⟩
  obtain ⟨δ, u⟩ := derivDef_58 _ φ.range.subtype d' Subtype.val_injective (φ.rangeRestrict_surjective.forall₂.2 fun P Q => by
    rw [← map_mul, e, e, e]
    show ∑ _, _ = φ P * ∑ _, _ + φ Q * ∑ _, _
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])
  refine ⟨δ, fun o => (congrArg δ (eval₂Hom_X' _ _ o).symm).trans ((u (φ.rangeRestrict (X o))).trans ((e _).trans ?_))⟩
  show ∑ _, _ = _
  simp [pderiv_X, Pi.single_apply, apply_ite φ]

end PureShimura.PolynomialRingsNs1568.H.X
