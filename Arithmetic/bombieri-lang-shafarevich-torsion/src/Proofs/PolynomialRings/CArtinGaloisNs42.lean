import Proofs.PolynomialRings.CPolynomialRingsNs1928
import Proofs.ArtinGalois.CAlgClosureLoc6
import Proofs.AbelianHeights.AbelianHeightsNs372Const
set_option autoImplicit false

namespace ArtinGaloisNs2890.C
open PolynomialRingsNs MvPolynomial MatrixLinearNs184
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def ArtinGaloisNs42 (K : Type) [Field K] (de B : ℕ) : Prop :=
  ∀ (f : AbelianHeightsNs180 K de) (T : Finset (Option K)), (∀ x ∈ T, IsCoreArithmeticExistsPred306 f x) → T.card ≤ B
omit [NumberField K] in
theorem MvpolyPolyStruct26 {de B : ℕ} (pp : ArtinGaloisNs42 K de B) (f : AbelianHeightsNs180 K de) {A : Set (Option K)} (hA : A.Finite)
    (h : ∀ x ∈ A, ∃ x' ∈ A, ∃ c : K, f.arithmeticAction (mvpolyPolyMatrixDef_112 x) = c • mvpolyPolyMatrixDef_112 x') (V : Finset (AlgClosureLoc6 K))
    (hV : ∀ c ∈ V, ∃ a, some a ∈ A ∧ algebraMap K _ a = c) : V.card ≤ B := by
  classical
  choose! g g1 c g2 using h
  have c0 : ∀ x ∈ A, c x ≠ 0 := fun x hx e => by
    have h1 := g2 x hx
    rw [e, zero_smul] at h1
    have h2 : ∀ F, eval (mvpolyPolyMatrixDef_112 x) F = 0 → aeval (up (mvpolyPolyMatrixDef_112 x)) F = 0 := fun F s =>
      (polynomial_rings_eq_of_mvpoly_poly_lem_640 (Algebra.ofId K (AlgClosureLoc6 K)) _ F).symm.trans ((map_eq_zero _).2 s)
    refine (f.matrix_linear_eq_zero_lem_812 (up (mvpolyPolyMatrixDef_112 x)) fun s => ?_).elim (· (h2 _ (congrFun h1 0))) (· (h2 _ (congrFun h1 1)))
    rcases x with _ | x
    exacts [one_ne_zero ((map_eq_zero _).1 (congrFun s 0)), one_ne_zero ((map_eq_zero _).1 (congrFun s 1))]
  have it : ∀ x ∈ A, ∀ n, g^[n] x ∈ A ∧ ∃ s : K, s ≠ 0 ∧ f.arithmeticAction^[n] (mvpolyPolyMatrixDef_112 x) = s • mvpolyPolyMatrixDef_112 (g^[n] x) := by
    intro x hx n
    induction n with
    | zero => exact ⟨hx, 1, one_ne_zero, (one_smul _ _).symm⟩
    | succ n ih =>
      obtain ⟨a, s, s0, e⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
      refine ⟨g1 _ a, s ^ de * c _, mul_ne_zero (pow_ne_zero _ s0) (c0 _ a), ?_⟩
      rw [mul_smul, ← g2 _ a]
      exact _root_.funext (Fin.forall_fin_two.2 ⟨matrix_linear_eq_lem_5798 f.val_fld_2882 s _, matrix_linear_eq_lem_5798 f.val_fld_970 s _⟩)
  choose! a a1 a2 using hV
  rw [← Finset.card_image_of_injOn (f := fun c => some (a c)) (s := V) fun c hc c' hc' e => by
    rw [← a2 c hc, Option.some.inj e, a2 c' hc']]
  refine pp f _ fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨m, n, lt, e⟩ := hA.exists_lt_map_eq_of_forall_mem fun n => (it _ (a1 b hb) n).1
  obtain ⟨s, s0, e1⟩ := (it _ (a1 b hb) m).2
  obtain ⟨t, t0, e2⟩ := (it _ (a1 b hb) n).2
  exact ⟨m, n, lt, t * s⁻¹, mul_ne_zero t0 (inv_ne_zero s0), by rw [e1, e2, e, mul_smul, inv_smul_smul₀ s0]⟩

section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
theorem polynomial_rings_exists_lem_790 (P : ArtinGaloisNs1088 k 2) (O : Place k P.Φ) : ∃ x, ArtinGaloisNs144 O x :=
  let ⟨_, h⟩ := polynomial_rings_exists_lem_64 {O}
  (artin_galois_exists_lem_16 P (Finset.notMem_singleton.1 h)).imp fun _ e => e.1
theorem polynomial_rings_exists_lem_546 (P : ArtinGaloisNs1088 k 2) (O : Place k P.Φ) (l : ℕ) (h : 1 - (l : ℤ) < polynomial_rings_prop_of_mvpoly_poly_lem_412 k P.Φ) : ∃ a, MatrixLinearNs2330 O a ∧ O.nat_deg_exists_lem a = -l :=
  let ⟨_, hx⟩ := polynomial_rings_exists_lem_790 P O
  by_contra fun n => (abelian_heights_eq_lem_3072 hx fun a _ r e => n ⟨a, r, e⟩).not_gt h
def IsSqrtPrimeLePred (P : ArtinGaloisNs1088 k 2) : Prop := ∀ (O : Place k P.Φ) a, MatrixLinearNs2330 O a → O.nat_deg_exists_lem a ≠ -1
theorem complex_analytic_eq_lem_908 {P : ArtinGaloisNs1088 k 2} (h : ¬ IsSqrtPrimeLePred P) : polynomial_rings_prop_of_mvpoly_poly_lem_412 k P.Φ = 2 := by
  by_contra n
  exact h fun O a r e => n (artin_galois_eq_lem_10402 ⟨r, by omega, fun _ _ _ => by omega⟩ e)
theorem polynomial_rings_exists_lem_446 {P : ArtinGaloisNs1088 k 2} (h : ¬ IsSqrtPrimeLePred P) (O : Place k P.Φ) : ∃ x, ArtinGaloisNs144 O x ∧ O.nat_deg_exists_lem x = -1 :=
  let ⟨a, r, e⟩ := polynomial_rings_exists_lem_546 P O 1 (by rw [complex_analytic_eq_lem_908 h]; norm_num)
  ⟨a, ⟨r, by omega, fun _ _ _ => by omega⟩, e⟩
theorem polynomial_rings_exists_lem_630 {P : ArtinGaloisNs1088 k 2} (h : ¬ IsSqrtPrimeLePred P) {v₀ v₁ : Place k P.Φ} (ne : v₀ ≠ v₁) : ∃ u, ArtinGaloisNs144 v₁ u ∧ v₁.nat_deg_exists_lem u = -1 ∧
    v₀.nat_deg_exists_lem u = 1 ∧ ∀ v, v ≠ v₀ → v ≠ v₁ → v.nat_deg_exists_lem u = 0 := by
  classical
  obtain ⟨x, h1, h2⟩ := polynomial_rings_exists_lem_446 h v₁
  obtain ⟨c, hc⟩ := v₀.abelian_heights_prop_of_mvpoly_poly_lem_34 (h1.reg _ ne)
  obtain ⟨a1, a2, a0⟩ := h1.core_arithmetic_prop_lem_12 c
  obtain ⟨T, t1, t2⟩ := sum_iff_lem_92 (k := k) (x - algebraMap k _ c)
  rw [v₀.artin_galois_iff_lem_16 a0] at hc
  rw [a1.reg.convex_measure_eq_lem_3452, a2, h2] at t2
  have := Finset.single_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v₀).2 hc)
  refine ⟨_, a1, a2.trans h2, by omega, fun v b b' => ((artin_galois_iff_lem_36 v le_rfl).1 (a1.reg v b')).eq_or_lt.elim Eq.symm fun l => ?_⟩
  have := Finset.add_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v).2 l) ((t1 v₀).2 hc) b
  omega
theorem polynomial_rings_prop_of_prime_lem_38 {P : ArtinGaloisNs1088 k 2} (n : IsSqrtPrimeLePred P) {O : Place k P.Φ} {x y : P.Φ} {p q r : k} (hx : ArtinGaloisNs144 O x) (h2 : O.nat_deg_exists_lem x = -2)
    (h3 : O.nat_deg_exists_lem y = -3) (e : y ^ 2 = x ^ 3 + algebraMap _ _ p * x ^ 2 + algebraMap _ _ q * x + algebraMap _ _ r) (a : k)
    (matrix_linear_mem_lem_1776 : a ^ 3 + p * a ^ 2 + q * a + r = 0) : 3 * a ^ 2 + 2 * p * a + q ≠ 0 := fun matrix_linear_ne_zero_lem_38 => by
  have sumDef_200 : y ≠ 0 := fun e => by simp [e] at h3
  have MatrixLinearSysNs := congrArg (algebraMap k P.Φ) matrix_linear_mem_lem_1776
  have ArtinGaloisNs2428 := congrArg (algebraMap k P.Φ) matrix_linear_ne_zero_lem_38
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at MatrixLinearSysNs ArtinGaloisNs2428
  obtain ⟨-, PolynomialRingsNs1210, MatrixLinearNs766⟩ := hx.core_arithmetic_prop_lem_12 a
  have id : (y / (x - algebraMap k P.Φ a)) ^ 2 = x - algebraMap k P.Φ (-p - 2 * a) := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 MatrixLinearNs766)]
    simp only [map_sub, map_mul, map_neg, map_ofNat]
    linear_combination e + MatrixLinearSysNs + (x - algebraMap k P.Φ a) * ArtinGaloisNs2428
  refine n O (y / (x - algebraMap k P.Φ a)) (fun u hu => (artin_galois_iff_lem_36 u le_rfl).2 ?_) (by rw [O.sum_prod_ne_zero_lem_10 sumDef_200 MatrixLinearNs766]; omega)
  have := (artin_galois_iff_lem_36 u le_rfl).1 ((hx.core_arithmetic_prop_lem_12 (-p - 2 * a)).1.reg u hu)
  rw [← id, u.artin_galois_eq_lem_18] at this
  omega
theorem sum_mem_lem_1602 {Φ : Type} [Field Φ] [Algebra k Φ] [MatrixLinearNs232 k Φ] {a b : Φ} (O : Place k Φ) (a0 : a ≠ 0) (matrix_linear_eq_lem_4104 : b ≠ 0)
    (h : ∀ v, v ≠ O → v.nat_deg_exists_lem a = v.nat_deg_exists_lem b) : ∃ c : k, c ≠ 0 ∧ a = algebraMap k Φ c * b := by
  have h1 : MatrixLinearNs2330 O (a / b) := fun v core_arithmetic_eq_lem_15176 => (artin_galois_iff_lem_36 v le_rfl).2 (by rw [v.sum_prod_ne_zero_lem_10 a0 matrix_linear_eq_lem_4104, h v core_arithmetic_eq_lem_15176, sub_self])
  have h2 := MatrixLinearNs2330.le (O := O) (a := b / a) fun v core_arithmetic_eq_lem_15176 => (artin_galois_iff_lem_36 v le_rfl).2 (by rw [v.sum_prod_ne_zero_lem_10 matrix_linear_eq_lem_4104 a0, h v core_arithmetic_eq_lem_15176, sub_self])
  obtain ⟨c, e⟩ := h1.const (by rw [O.sum_prod_ne_zero_lem_10 matrix_linear_eq_lem_4104 a0] at h2; rw [O.sum_prod_ne_zero_lem_10 a0 matrix_linear_eq_lem_4104]; omega)
  exact ⟨c, fun s => div_ne_zero a0 matrix_linear_eq_lem_4104 (by rw [e, s, map_zero]), by rw [← e, div_mul_cancel₀ _ matrix_linear_eq_lem_4104]⟩
end

variable {P P' : ArtinGaloisNs1088 (AlgClosureLoc6 K) 2} {f : PolynomialRingsNs.ArtinGaloisNs82 (AlgClosureLoc6 K) 2}
theorem ConvexMeasureConeNs2.matrixDef_8 {O : Place (AlgClosureLoc6 K) P.Φ} (hO : ConvexMeasureConeNs2 P O) {σ : AlgClosureLoc6 K ≃ₐ[K] AlgClosureLoc6 K} {τ : P.Φ →+* P.Φ} (t : CombinatoricsGraphNs618 P σ τ) {y : P.Φ}
    (h : MatrixLinearNs2330 O y) : MatrixLinearNs2330 O (τ y) := fun v core_arithmetic_eq_lem_15176 => h (t.mvpoly_poly_coeff_ne_zero_lem v) fun e => core_arithmetic_eq_lem_15176 (Place.abs_le_lem_12 fun u hu => by
  obtain ⟨u, rfl⟩ := t.surj_eq_lem u
  rw [hO.suppSumProdDef t, ← e]
  exact hu)

theorem polynomial_rings_eq_zero_lem_148 (d : CoreArithmeticNs2824 P') (n' : IsSqrtPrimeLePred P') {O : Place (AlgClosureLoc6 K) P'.Φ} {x y : P'.Φ} {p q r : AlgClosureLoc6 K} (mvpolyPolyInjDef_2 : ConvexMeasureConeNs2 P' O)
    (hx : MatrixLinearNs44 P' O x) (h2 : O.nat_deg_exists_lem x = -2) (hy : MatrixLinearNs2330 O y) (h3 : O.nat_deg_exists_lem y = -3)
    (e : y ^ 2 = x ^ 3 + algebraMap _ _ p * x ^ 2 + algebraMap _ _ q * x + algebraMap _ _ r) (σ : AlgClosureLoc6 K ≃ₐ[K] AlgClosureLoc6 K) :
    σ p - p = 0 ∧ σ q - q = 0 ∧ σ r - r = 0 := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h2
  have sumDef_200 : y ≠ 0 := fun e => by simp [e] at h3
  obtain ⟨τ, t⟩ := d σ
  have e' := congrArg τ e
  simp only [map_add, map_mul, map_pow, t.1, hx.2 σ τ t] at e'
  have linear_recurrence_eq_lem_486 : (τ y - y) * (τ y + y) = algebraMap _ _ (σ p - p) * x ^ 2 + ((σ q - q) • x + algebraMap _ _ (σ r - r)) := by
    simp only [Algebra.smul_def, map_sub]
    linear_combination e' - e
  generalize σ p - p = p', σ q - q = q', σ r - r = r' at linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_500 : O.ArtinGaloisNs3068 (q' • x + algebraMap _ _ r') (-2) := ((h2 ▸ O.artin_galois_iff_lem_220 x).smul q').add ((O.artin_galois_eq_lem_1500 r').mono (by omega))
  have linear_recurrence_eq_lem_320 : p' ≠ 0 → O.nat_deg_exists_lem ((τ y - y) * (τ y + y)) = -4 := fun s => by
    have s1 := O.artin_galois_ne_zero_lem_4 ((map_ne_zero (algebraMap _ P'.Φ)).2 s) (pow_ne_zero 2 x0)
    rw [O.artin_galois_ne_zero_lem_566, O.artin_galois_eq_lem_18, h2] at s1
    rw [linear_recurrence_eq_lem_486, (polynomial_rings_ne_zero_lem_344 (mul_ne_zero ((map_ne_zero _).2 s) (pow_ne_zero 2 x0)) (linear_recurrence_eq_lem_500.mono (by omega))).2]
    omega
  have linear_recurrence_eq_lem_844 : (τ y - y) * (τ y + y) = 0 := by_contra fun s => by
    have r1 : MatrixLinearNs2330 O (τ y - y) := fun v core_arithmetic_eq_lem_15176 => (mvpolyPolyInjDef_2.matrixDef_8 t hy v core_arithmetic_eq_lem_15176).core_arithmetic_prop_lem_12 (hy v core_arithmetic_eq_lem_15176)
    have r2 : MatrixLinearNs2330 O (τ y + y) := fun v core_arithmetic_eq_lem_15176 => (mvpolyPolyInjDef_2.matrixDef_8 t hy v core_arithmetic_eq_lem_15176).add (hy v core_arithmetic_eq_lem_15176)
    have matrixLinearDef_936 : O.ArtinGaloisNs3068 y (-3) := h3 ▸ O.artin_galois_iff_lem_220 y
    have g1 := (artin_galois_iff_lem_36 O (by omega)).1 (((mvpolyPolyInjDef_2.suppSumProdDef t _ _).2 matrixLinearDef_936).core_arithmetic_prop_lem_12 matrixLinearDef_936)
    have g2 := (artin_galois_iff_lem_36 O (by omega)).1 (((mvpolyPolyInjDef_2.suppSumProdDef t _ _).2 matrixLinearDef_936).add matrixLinearDef_936)
    have coreArithmeticDef_2204 : ¬ (O.ArtinGaloisNs3068 (τ y - y) (-2) ∧ O.ArtinGaloisNs3068 (τ y + y) (-2)) := fun z => by
      have matrix_linear_mem_lem_1776 := (z.2.core_arithmetic_prop_lem_12 z.1).smul (2 : AlgClosureLoc6 K)⁻¹
      rw [add_sub_sub_cancel, ← two_smul (AlgClosureLoc6 K), inv_smul_smul₀ two_ne_zero, O.artin_galois_iff_lem_16 sumDef_200] at matrix_linear_mem_lem_1776
      omega
    rw [artin_galois_iff_lem_36 O (by omega), artin_galois_iff_lem_36 O (by omega)] at coreArithmeticDef_2204
    have artin_galois_eq_lem_10278 := O.artin_galois_ne_zero_lem_4 (left_ne_zero_of_mul s) (right_ne_zero_of_mul s)
    have := n' O _ r1
    have := n' O _ r2
    have := r1.le
    have := r2.le
    by_cases z : p' = 0
    · rw [z, map_zero, zero_mul, zero_add] at linear_recurrence_eq_lem_486
      rw [← linear_recurrence_eq_lem_486, O.artin_galois_iff_lem_16 s] at linear_recurrence_eq_lem_500
      omega
    · have := linear_recurrence_eq_lem_320 z
      omega
  have linear_recurrence_eq_lem_372 : p' = 0 := by_contra fun s => by simpa [linear_recurrence_eq_lem_844] using linear_recurrence_eq_lem_320 s
  rw [linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, map_zero, zero_mul, zero_add] at linear_recurrence_eq_lem_486
  have core_arithmetic_le_of_matrix_zmod_lem : q' = 0 := by_contra fun s => by simpa [← linear_recurrence_eq_lem_486] using (hx.1.mvpolyPolyIdealDef_66 s r').1.neg
  exact ⟨linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem, by simpa [core_arithmetic_le_of_matrix_zmod_lem] using linear_recurrence_eq_lem_486.symm⟩

theorem matrix_linear_eq_lem_4352 (p q r : K) (h : ∀ a : AlgClosureLoc6 K, a ^ 3 + algebraMap K _ p * a ^ 2 + algebraMap K _ q * a + algebraMap K _ r = 0 →
    3 * a ^ 2 + 2 * algebraMap K _ p * a + algebraMap K _ q ≠ 0) : ∃ ψ : AbelianHeightsNs180 K 4, ψ.arithmeticAction ![1, 0] = ![1, 0] ∧
      ∀ a, ψ.arithmeticAction ![a, 1] = ![(3 * a ^ 2 + 2 * p * a + q) ^ 2 - 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (p + 2 * a),
        4 * (a ^ 3 + p * a ^ 2 + q * a + r)] := by
  have hm := fun (c : K) (i j : ℕ) => ((isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow 1 j)).C_mul c
  refine ⟨⟨_, _, (((hm 1 4 0).add (hm (-2 * q) 2 2)).add (hm (-8 * r) 1 3)).add (hm (q ^ 2 - 4 * p * r) 0 4),
    (((hm 4 3 1).add (hm (4 * p) 2 2)).add (hm (4 * q) 1 3)).add (hm (4 * r) 0 4), fun v v0 => ?_⟩,
    by simp [AbelianHeightsNs180.arithmeticAction], fun a => ?_⟩
  · by_contra z
    simp only [not_or, not_not, map_add, map_mul, aeval_C, map_pow, aeval_X, map_ofNat, map_neg, map_sub, map_one] at z
    have v1 : v 1 ≠ 0 := fun s => v0 (_root_.funext (Fin.forall_fin_two.2 ⟨by simpa [s] using z.1, s⟩))
    obtain ⟨a, ha⟩ : ∃ a, v 0 = a * v 1 := ⟨_, (div_mul_cancel₀ _ v1).symm⟩
    rw [ha] at z
    exact h a (mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : AlgClosureLoc6 K) ≠ 0) (pow_ne_zero 4 v1)) (by linear_combination z.2))
      ((pow_eq_zero_iff two_ne_zero).1 (mul_left_cancel₀ (pow_ne_zero 4 v1)
        (by linear_combination z.1 + (algebraMap K (AlgClosureLoc6 K) p + 2 * a) * z.2)))
  · simp only [AbelianHeightsNs180.arithmeticAction, map_add, map_mul (eval _), eval_C, map_pow (eval _), eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    congr 1
    · ring
    · congr 1
      ring

theorem card_le_lem_274 {B : ℕ} (pp : ArtinGaloisNs42 K 4 B) (o : Over f P' P) (d : CoreArithmeticNs2824 P') (n' : IsSqrtPrimeLePred P') (n : IsSqrtPrimeLePred P)
    (hχ : 0 ≤ polynomial_rings_prop_of_mvpoly_poly_lem_412 (AlgClosureLoc6 K) P'.Φ) (w : Place (AlgClosureLoc6 K) P.Φ) (S : Finset (Place (AlgClosureLoc6 K) P'.Φ))
    (hS : ∀ v ∈ S, ConvexMeasureConeNs2 P' v ∧ tensor_liouville_le_lem_2 o.φ v = w) : S.card ≤ 2 * (B + 1) + 1 := by
  classical
  by_contra matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨O, hO⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  obtain ⟨mvpolyPolyInjDef_2, rfl⟩ := hS O hO
  have c1 := Finset.pred_card_le_card_erase (s := S) (a := O)
  obtain ⟨x₀, x1, core_arithmetic_le_lem_5742⟩ := polynomial_rings_exists_lem_546 P' O 2 (by omega)
  obtain ⟨y₀, core_arithmetic_le_lem_1694, y2⟩ := polynomial_rings_exists_lem_546 P' O 3 (by omega)
  obtain ⟨x, hx, core_arithmetic_le_lem_5916⟩ := artin_galois_exists_of_card_lem mvpolyPolyInjDef_2 ⟨x1, by omega, fun a s s' => by have := n' O a s; omega⟩ core_arithmetic_le_lem_5742.ge (S.erase O)
    (Finset.notMem_erase _ _) (by omega) fun v core_arithmetic_eq_lem_15176 => (hS v (Finset.mem_of_mem_erase core_arithmetic_eq_lem_15176)).1
  have h2 : O.nat_deg_exists_lem x = -2 := by have := n' O x hx.1.reg; have := hx.1.neg; omega
  obtain ⟨y, p, q, r, hy, h3, e⟩ := ArtinGaloisNs1444 hx.1 h2 core_arithmetic_le_lem_1694 y2
  have fx := polynomial_rings_eq_zero_lem_148 d n' mvpolyPolyInjDef_2 hx h2 hy h3 e
  obtain ⟨p, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) p).2 fun σ => sub_eq_zero.1 (fx σ).1
  obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) q).2 fun σ => sub_eq_zero.1 (fx σ).2.1
  obtain ⟨r, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) r).2 fun σ => sub_eq_zero.1 (fx σ).2.2
  obtain ⟨ψ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := matrix_linear_eq_lem_4352 p q r (polynomial_rings_prop_of_prime_lem_38 n' hx.1 h2 h3 e)
  obtain ⟨z, hz⟩ := polynomial_rings_exists_lem_790 P (tensor_liouville_le_lem_2 o.φ O)
  obtain ⟨V, PolynomialRingsNs1990, MatrixLinearNs1474⟩ := hx.1.ideal_mem_of_mvpoly_poly_lem core_arithmetic_le_lem_5916 (S.erase O) (Finset.notMem_erase _ _)
    (n := B) (by omega)
  obtain ⟨A, hA, coreArithmeticDef_1330⟩ : ∃ A : Set K, (∀ a, a ∈ A ↔ ∃ v, tensor_liouville_le_lem_2 o.φ v = tensor_liouville_le_lem_2 o.φ O ∧ PolynomialRingsNs1928 v x (algebraMap K _ a)) ∧ A.Finite :=
    ⟨{a | ∃ v, tensor_liouville_le_lem_2 o.φ v = tensor_liouville_le_lem_2 o.φ O ∧ PolynomialRingsNs1928 v x (algebraMap K _ a)}, fun _ => Iff.rfl,
      ((abs_eq_lem_320 o.φ (tensor_liouville_le_lem_2 o.φ O)).biUnion fun v _ => Set.Subsingleton.finite
        (s := {a : K | PolynomialRingsNs1928 v x (algebraMap K _ a)}) fun c a c' b => (algebraMap K (AlgClosureLoc6 K)).injective
          (PolynomialRingsNs1928.eq (v := v) (a := x) a b)).subset fun a ⟨v, s, t⟩ => Set.mem_iUnion₂.2 ⟨v, s, t⟩⟩
  refine PolynomialRingsNs1990.not_ge (MvpolyPolyStruct26 pp ψ ((coreArithmeticDef_1330.image some).insert none) ?_ V fun c hc => ?_)
  · rintro _ (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨none, .inl rfl, 1, witt_subspace_eq_lem_336.trans (one_smul _ _).symm⟩
    by_cases c0 : a ^ 3 + p * a ^ 2 + q * a + r = 0
    · exact ⟨none, .inl rfl, (3 * a ^ 2 + 2 * p * a + q) ^ 2, (core_arithmetic_exists_lem_182 a).trans (by simp [c0, mvpolyPolyMatrixDef_112])⟩
    have combinatoricsGraphDef_634 := mul_ne_zero (by norm_num : (4 : K) ≠ 0) c0
    obtain ⟨v, hv', ha'⟩ := (hA a).1 ha
    obtain ⟨h, Q, a', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := convex_measure_eventually_lem_2 n' hx.1 h2 hy h3 e ha' fun s => c0
      ((algebraMap K (AlgClosureLoc6 K)).injective (by simpa only [map_add, map_mul, map_pow, map_zero] using s))
    have core_arithmetic_eq_lem_21820 := polynomial_rings_eq_lem_6230 o.φ linear_recurrence_eq_lem_486 (z := z) (by rw [hv']; exact hz)
      (by have := n _ z hz.reg; have := hz.neg; rw [hv']; omega) hv'.symm linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
    obtain ⟨b, hb⟩ : ∃ b, 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (b + p + 2 * a) = (3 * a ^ 2 + 2 * p * a + q) ^ 2 :=
      ⟨(3 * a ^ 2 + 2 * p * a + q) ^ 2 / (4 * (a ^ 3 + p * a ^ 2 + q * a + r)) - 2 * a - p, by
        rw [sub_add_cancel, sub_add_cancel, mul_div_cancel₀ _ combinatoricsGraphDef_634]⟩
    obtain rfl : a' = algebraMap K _ b := by
      have s := congrArg (algebraMap K (AlgClosureLoc6 K)) hb
      have s0 := (map_ne_zero (algebraMap K (AlgClosureLoc6 K))).2 combinatoricsGraphDef_634
      simp only [map_add, map_mul, map_pow, map_ofNat] at s s0
      exact add_right_cancel (add_right_cancel (mul_left_cancel₀ s0 (core_arithmetic_le_of_matrix_zmod_lem.trans s.symm)))
    refine ⟨some b, .inr ⟨b, (hA b).2 ⟨Q, core_arithmetic_eq_lem_21820.trans hv', linear_recurrence_eq_lem_372⟩, rfl⟩,
      4 * (a ^ 3 + p * a ^ 2 + q * a + r), (core_arithmetic_exists_lem_182 a).trans ?_⟩
    rw [← hb]
    simp [mvpolyPolyMatrixDef_112]
    ring
  · obtain ⟨v, core_arithmetic_eq_lem_15176, s⟩ := MatrixLinearNs1474 c hc
    obtain ⟨a, b⟩ := hS v (Finset.mem_of_mem_erase core_arithmetic_eq_lem_15176)
    obtain ⟨c, rfl⟩ := hx.val d a s
    exact ⟨c, .inr ⟨c, (hA c).2 ⟨v, b, s⟩, rfl⟩, rfl⟩

theorem card_le_lem_586 {B : ℕ} (pp : ArtinGaloisNs42 K 2 B) (hf : ∀ i, ∃ F, f.F i = map (algebraMap K (AlgClosureLoc6 K)) F) (o : Over f P' P)
    (d' : CoreArithmeticNs2824 P') (d : CoreArithmeticNs2824 P) (n' : ¬ IsSqrtPrimeLePred P') (n : ¬ IsSqrtPrimeLePred P) {v₀ v₁ : Place (AlgClosureLoc6 K) P'.Φ} (ne : v₀ ≠ v₁)
    (h₀ : ∀ v, tensor_liouville_le_lem_2 o.φ v = tensor_liouville_le_lem_2 o.φ v₀ → v = v₀) (h₁ : ∀ v, tensor_liouville_le_lem_2 o.φ v = tensor_liouville_le_lem_2 o.φ v₁ → v = v₁) (w : Place (AlgClosureLoc6 K) P.Φ)
    (S : Finset (Place (AlgClosureLoc6 K) P'.Φ)) (hS : ∀ v ∈ S, ConvexMeasureConeNs2 P' v ∧ tensor_liouville_le_lem_2 o.φ v = w) :
    S.card ≤ 2 * B + 1 := by
  classical
  by_contra matrix_linear_mem_of_mvpoly_poly_lem_134
  have off : ∀ {s}, (∀ v, tensor_liouville_le_lem_2 o.φ v = tensor_liouville_le_lem_2 o.φ s → v = s) → s ∉ S ∧ IsArtinGaloisLtPred2 o.φ s = artinGaloisDef_56 o.φ := fun {s} h =>
    ⟨fun hs => matrix_linear_mem_of_mvpoly_poly_lem_134 ((Finset.card_le_one.2 fun a ha b hb => (h a ((hS a ha).2.trans (hS s hs).2.symm)).trans
      (h b ((hS b hb).2.trans (hS s hs).2.symm)).symm).trans (by omega)), by
      rw [← sum_mem_lem_272 o.φ (tensor_liouville_le_lem_2 o.φ s), Finset.sum_eq_single_of_mem s (sum_iff_lem_32.2 rfl)
        fun v core_arithmetic_eq_lem_15176 e => absurd (h v (sum_iff_lem_32.1 core_arithmetic_eq_lem_15176)) e]⟩
  have e2 : 2 ≤ artinGaloisDef_56 o.φ := by
    have a := Finset.card_le_card (show S ⊆ abs_le_lem_6 o.φ w from fun v core_arithmetic_eq_lem_15176 => sum_iff_lem_32.2 (hS v core_arithmetic_eq_lem_15176).2)
    have b := Finset.card_nsmul_le_sum (abs_le_lem_6 o.φ w) (IsArtinGaloisLtPred2 o.φ) 1 fun v _ => artin_galois_lt_lem_686 _ v
    rw [sum_mem_lem_272, smul_eq_mul] at b
    omega
  have un : ∀ v, v ≠ v₀ → v ≠ v₁ → IsArtinGaloisLtPred2 o.φ v = 1 := fun v a b => by
    have s := sum_le_lem_252 o.φ {v, v₀, v₁}
    have := artin_galois_lt_lem_686 o.φ v
    rw [Finset.sum_insert (by simp [a, b]), Finset.sum_pair ne, (off h₀).2, (off h₁).2, complex_analytic_eq_lem_908 n, complex_analytic_eq_lem_908 n'] at s
    omega
  obtain ⟨O, hO⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  have n0 := fun v core_arithmetic_eq_lem_15176 => ne_of_mem_of_not_mem (a := v) core_arithmetic_eq_lem_15176 (off h₀).1
  have n1 := fun v core_arithmetic_eq_lem_15176 => ne_of_mem_of_not_mem (a := v) core_arithmetic_eq_lem_15176 (off h₁).1
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872⟩ : ∃ u, ArtinGaloisNs144 v₁ u ∧ v₁.nat_deg_exists_lem u = -1 ∧ v₀.nat_deg_exists_lem u = 1 ∧
      (∀ v, v ≠ v₀ → v ≠ v₁ → v.nat_deg_exists_lem u = 0) ∧ PolynomialRingsNs1928 O u 1 := by
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := polynomial_rings_exists_lem_630 n' ne
    have u0 : u ≠ 0 := fun e => by simp [e] at core_arithmetic_eq_lem_20322
    obtain ⟨c, hc : PolynomialRingsNs1928 O u c⟩ := O.abelian_heights_prop_of_mvpoly_poly_lem_34 (u1.reg O (n1 O hO))
    have c0 : c ≠ 0 := fun e => by
      rw [e, polynomial_rings_iff_lem_318, O.artin_galois_iff_lem_16 u0, u4 O (n0 O hO) (n1 O hO)] at hc
      omega
    have s : ∀ v : Place (AlgClosureLoc6 K) P'.Φ, v.nat_deg_exists_lem (algebraMap _ _ c⁻¹ * u) = v.nat_deg_exists_lem u := fun v => by
      rw [v.artin_galois_ne_zero_lem_4 ((map_ne_zero _).2 (inv_ne_zero c0)) u0, v.artin_galois_ne_zero_lem_566, zero_add]
    exact ⟨_, by simpa only [Algebra.smul_def, map_zero, add_zero] using (u1.mvpolyPolyIdealDef_66 (inv_ne_zero c0) 0).1, (s _).trans core_arithmetic_eq_lem_20322,
      (s _).trans wittMvpolyPolyDef_84, fun v a b => (s v).trans (u4 v a b), inv_mul_cancel₀ c0 ▸ (polynomial_rings_iff_lem_382 O c⁻¹).mul hc⟩
  have u0 : u ≠ 0 := fun e => by simp [e] at core_arithmetic_eq_lem_20322
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := polynomial_rings_exists_lem_630 n fun e => ne (h₁ _ e)
  obtain ⟨c, c0, hc⟩ := sum_mem_lem_1602 v₁ ((map_ne_zero o.φ).2 fun e => by simp [e] at matrix_linear_ne_zero_lem_38 : o.φ z ≠ 0)
    (pow_ne_zero (artinGaloisDef_56 o.φ) u0) fun v b => by
      rw [artin_galois_iff_lem_626, v.artin_galois_eq_lem_18]
      by_cases a : v = v₀
      · rw [a, matrix_linear_mem_lem_616, wittMvpolyPolyDef_84, (off h₀).2]
      · rw [polynomialRingsDef_754 _ (mt (h₀ v) a) (mt (h₁ v) b), u4 v a b, mul_zero, mul_zero]
  have IsMvpolyPolyCoeffNeZeroPred : ∀ v ∈ S, ∀ ζ, PolynomialRingsNs1928 v u ζ → ζ ^ artinGaloisDef_56 o.φ = 1 := fun v core_arithmetic_eq_lem_15176 ζ s => by
    have a := (polynomial_rings_iff_lem_382 O c).mul (h_lt_hyp_1872.pow (artinGaloisDef_56 o.φ))
    rw [← hc, PolynomialRingsNs1928, ← o.φ.commutes, ← map_sub, artin_galois_iff_lem_674, (hS O hO).2, ← (hS v core_arithmetic_eq_lem_15176).2, ← artin_galois_iff_lem_674, map_sub,
      o.φ.commutes, hc, one_pow] at a
    exact mul_left_cancel₀ c0 (((polynomial_rings_iff_lem_382 v c).mul (s.pow _)).eq a)
  have convexMeasureDef_662 : ∀ σ τ', CombinatoricsGraphNs618 P' σ τ' → τ' u = u ∨ τ' u * u = 1 := fun σ τ' t' => by
    obtain ⟨τ, t⟩ := d σ
    have t0 := (map_ne_zero τ').2 u0
    have a : ∀ v, v ≠ v₀ → v ≠ v₁ → v.nat_deg_exists_lem (τ' u) = 0 := fun v a b => by
      obtain ⟨s, hs⟩ := t.surj_eq_lem (tensor_liouville_le_lem_2 o.φ v).deriv_norm_eventually_lem
      have s1 : v.nat_deg_exists_lem (τ' (o.φ s)) = _ := artin_galois_iff_lem_626 o.φ (t'.mvpoly_poly_coeff_ne_zero_lem v) s
      rw [matrix_linear_mem_lem_14 hf o t' t, hs, artin_galois_iff_lem_626, un v a b, Place.artin_galois_eq_zero_lem_734] at s1
      have s2 : IsArtinGaloisLtPred2 o.φ (t'.mvpoly_poly_coeff_ne_zero_lem v) = 1 := by
        exact_mod_cast Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg _) s1.symm
      exact u4 (t'.mvpoly_poly_coeff_ne_zero_lem v) (fun e => by rw [e, (off h₀).2] at s2; omega) fun e => by rw [e, (off h₁).2] at s2; omega
    have b : PolynomialRingsNs1928 O (τ' u) 1 := by
      have s := ((hS O hO).1.suppSumProdDef t' _ _).2 h_lt_hyp_1872
      rwa [map_sub, t'.1, map_one σ] at s
    have one : ∀ {s s' : P'.Φ}, PolynomialRingsNs1928 O s 1 → PolynomialRingsNs1928 O s' 1 → v₀.nat_deg_exists_lem s = v₀.nat_deg_exists_lem s' →
        (∀ v, v ≠ v₀ → v ≠ v₁ → v.nat_deg_exists_lem s = v.nat_deg_exists_lem s') → s = s' := fun p p' q q' => by
      obtain ⟨c, -, e⟩ := sum_mem_lem_1602 v₁ (p.tensor_liouville_prop_lem_2 one_ne_zero).1 (p'.tensor_liouville_prop_lem_2 one_ne_zero).1 fun v core_arithmetic_eq_lem_15176 =>
        (eq_or_ne v v₀).elim (fun e => e ▸ q) fun e => q' v e core_arithmetic_eq_lem_15176
      have := (e ▸ p).eq ((polynomial_rings_iff_lem_382 O c).mul p')
      rw [e, ← mul_one c, ← this, map_one, one_mul]
    have e1 : PolynomialRingsNs1928 O 1 1 := by simp [PolynomialRingsNs1928]
    by_cases x₀ : t'.mvpoly_poly_coeff_ne_zero_lem v₀ = v₀
    · exact .inl (one b h_lt_hyp_1872 (congrArg (Place.nat_deg_exists_lem · u) x₀) fun v p q => (a v p q).trans (u4 v p q).symm)
    by_cases x₁ : t'.mvpoly_poly_coeff_ne_zero_lem v₀ = v₁
    · refine .inr (one (by simpa using b.mul h_lt_hyp_1872) e1 ?_ fun v p q => by rw [v.artin_galois_ne_zero_lem_4 t0 u0, a v p q, u4 v p q]; simp)
      rw [v₀.artin_galois_ne_zero_lem_4 t0 u0, show v₀.nat_deg_exists_lem (τ' u) = _ from congrArg (Place.nat_deg_exists_lem · u) x₁, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84]; simp
    · have s := one b e1 ((u4 _ x₀ x₁).trans v₀.artin_galois_eq_zero_lem_10.symm) fun v p q => (a v p q).trans v.artin_galois_eq_zero_lem_10.symm
      simp [(map_eq_one_iff τ' τ'.injective).1 s] at core_arithmetic_eq_lem_20322
  have hm := fun (c : K) (i : Fin 2) => (isHomogeneous_X_pow (R := K) i 2).C_mul c
  let ψ : AbelianHeightsNs180 K 2 := ⟨_, _, (hm 1 0).add (hm (-2) 1), hm 1 1, fun v v0 => by
    by_contra z
    rw [not_or, not_not, not_not] at z
    have v1 : v 1 = 0 := by simpa using z.2
    exact v0 (_root_.funext (Fin.forall_fin_two.2 ⟨by simpa [v1] using z.1, v1⟩))⟩
  obtain ⟨V, PolynomialRingsNs1990, MatrixLinearNs1474⟩ := u1.ideal_mem_of_mvpoly_poly_lem (m := 1) core_arithmetic_eq_lem_20322.ge S (off h₁).1 (n := 2 * B) (by omega)
  have z0 : ∀ {ζ : AlgClosureLoc6 K}, ζ ^ artinGaloisDef_56 o.φ = 1 → ζ ≠ 0 := fun s e => by simp [e, zero_pow (artin_galois_lt_lem_434 o.φ).ne'] at s
  have matrix_linear_eq_zero_lem_172 : ∀ ζ ∈ V, ζ ≠ 0 := fun ζ h => let ⟨v, a, b⟩ := MatrixLinearNs1474 ζ h; z0 (IsMvpolyPolyCoeffNeZeroPred v a ζ b)
  refine PolynomialRingsNs1990.not_ge ((Finset.card_le_mul_card_image (f := fun ζ => ζ + ζ⁻¹) V 2 fun b hb => ?_).trans
    (Nat.mul_le_mul_left 2 (MvpolyPolyStruct26 pp ψ
      (A := some '' (algebraMap K (AlgClosureLoc6 K) ⁻¹' ((fun ζ => ζ + ζ⁻¹) '' {ζ | ζ ^ artinGaloisDef_56 o.φ = 1})))
      (((((Polynomial.nthRootsFinset (artinGaloisDef_56 o.φ) (1 : AlgClosureLoc6 K)).finite_toSet.subset fun ζ s =>
        (Polynomial.mem_nthRootsFinset (artin_galois_lt_lem_434 o.φ) 1).2 s).image _).preimage (algebraMap K _).injective.injOn).image _)
      ?_ _ fun b hb => ?_)))
  · obtain ⟨ζ, h, rfl⟩ := Finset.mem_image.1 hb
    refine (Finset.card_le_card (t := {ζ, ζ⁻¹}) fun ξ s => ?_).trans Finset.card_le_two
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 s
    rw [Finset.mem_insert, Finset.mem_singleton, ← sub_eq_zero, ← sub_eq_zero (b := ζ⁻¹), ← mul_eq_zero]
    linear_combination ξ * s2 + mul_inv_cancel₀ (matrix_linear_eq_zero_lem_172 ζ h) - mul_inv_cancel₀ (matrix_linear_eq_zero_lem_172 ξ s1)
  · rintro _ ⟨a, ⟨ζ, s, e⟩, rfl⟩
    refine ⟨_, ⟨a ^ 2 - 2, ⟨ζ ^ 2, (pow_right_comm _ _ _).trans (by rw [s, one_pow]), ?_⟩, rfl⟩, 1, by
      simp [ψ, AbelianHeightsNs180.arithmeticAction, mvpolyPolyMatrixDef_112, sub_eq_add_neg]⟩
    rw [map_sub, map_pow, map_ofNat, ← e]
    linear_combination -2 * mul_inv_cancel₀ (z0 s)
  · obtain ⟨ζ, h, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨v, core_arithmetic_eq_lem_15176, s : PolynomialRingsNs1928 v u ζ⟩ := MatrixLinearNs1474 ζ h
    obtain ⟨a, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (ζ + ζ⁻¹)).2 fun σ => by
      obtain ⟨τ, t⟩ := d' σ
      have s1 := ((hS v core_arithmetic_eq_lem_15176).1.suppSumProdDef t _ _).2 s
      rw [map_sub, t.1] at s1
      rw [map_add, map_inv₀]
      rcases convexMeasureDef_662 σ τ t with q | q
      · rw [q] at s1
        rw [PolynomialRingsNs1928.eq s1 s]
      · rw [eq_inv_of_mul_eq_one_left ((PolynomialRingsNs1928.mul s1 s).eq (by simp [q, PolynomialRingsNs1928])), inv_inv, add_comm]
    exact ⟨a, ⟨a, ⟨ζ, IsMvpolyPolyCoeffNeZeroPred v core_arithmetic_eq_lem_15176 ζ s, e.symm⟩, rfl⟩, e⟩

end
end ArtinGaloisNs2890.C
