import Proofs.PolynomialRings.PolynomialRingsNs1370ArtinGaloisNs2300
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial hiding funext
open Module MatrixLinearNs184
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
noncomputable section
variable {K L τ : Type} [Field K] [Field L]

theorem PolynomialRingsNs2090.polynomial_rings_eq_lem_4 {P : MvPolynomial MatrixLinearNs848 K} {e : ℕ × ℕ} (h : PolynomialRingsNs2090 P e) {u : Fin 3 → MvPolynomial τ K}
    {v : Fin 2 → MvPolynomial τ K} {a b : ℕ} (hu : ∀ i, (u i).IsHomogeneous a) (core_arithmetic_eq_lem_15176 : ∀ i, (v i).IsHomogeneous b) :
    (bind₁ (Sum.elim u v) P).IsHomogeneous (e.1 * a + e.2 * b) := by
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have w := h (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro; exact zero_smul _ _)] at w
  have abelianHeightsDef_260 : e.1 = ∑ i, d (.inl i) := by rw [← w]; simp [Fintype.sum_sum_type, Prod.fst_sum]
  have complexAnalyticDef_38 : e.2 = ∑ i, d (.inr i) := by rw [← w]; simp [Fintype.sum_sum_type, Prod.snd_sum]
  show (aeval (Sum.elim u v) (monomial d (P.coeff d))).IsHomogeneous _
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by intro; exact pow_zero _), Fintype.prod_sum_type, abelianHeightsDef_260, complexAnalyticDef_38, Finset.sum_mul,
    Finset.sum_mul]
  exact ((IsHomogeneous.prod _ (fun i => u i ^ d (.inl i)) _ fun i _ => mul_comm a _ ▸ (hu i).pow _).mul
    (IsHomogeneous.prod _ (fun i => v i ^ d (.inr i)) _ fun i _ => mul_comm b _ ▸ (core_arithmetic_eq_lem_15176 i).pow _)).C_mul _
theorem PolynomialRingsNs2090.map {P : MvPolynomial MatrixLinearNs848 K} {e : ℕ × ℕ} (h : PolynomialRingsNs2090 P e) (s : K →+* L) : PolynomialRingsNs2090 (map s P) e :=
  fun _ a => h fun z => a (by rw [coeff_map, z, map_zero])
theorem mvpoly_poly_tot_deg_ne_zero_lem_12 (u : Fin 3 → MvPolynomial τ K) (v : Fin 2 → MvPolynomial τ K) (P : MvPolynomial MatrixLinearNs848 K) (x : τ → K) :
    eval x (bind₁ (Sum.elim u v) P) = eval (Sum.elim (fun i => eval x (u i)) fun i => eval x (v i)) P :=
  (matrix_linear_eq_lem_13820 _ _ _).trans (congrArg (fun z : MatrixLinearNs848 → K => eval z P) (funext fun i => by cases i <;> rfl))
theorem PolynomialRingsNs2090.smul {P : MvPolynomial MatrixLinearNs848 K} {e : ℕ × ℕ} (h : PolynomialRingsNs2090 P e) (c : K) (y : Fin 3 → K) (s : Fin 2 → K) :
    eval (Sum.elim (c • y) s) P = c ^ e.1 * eval (Sum.elim y s) P := by
  have := matrix_linear_eq_lem_136 (h.polynomial_rings_eq_lem_4 (isHomogeneous_X K) fun i => isHomogeneous_C _ (s i)) c y
  simpa only [mvpoly_poly_tot_deg_ne_zero_lem_12, eval_X, eval_C, mul_one, mul_zero, add_zero] using this
theorem polynomial_rings_eq_lem_5830 (s : K →+* L) (c : K) (v : τ → K) : s ∘ (c • v) = s c • s ∘ v := funext fun _ => map_mul s _ _
theorem polynomial_rings_eq_lem_5626 {N e : ℕ} (g : ArtinGaloisNs82 K N e) (s : K →+* L) (n : ℕ) (v : ArtinGaloisStruct14 K N) :
    (g.map s).arithmeticAction^[n] (s ∘ v) = s ∘ g.arithmeticAction^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ArtinGaloisNs82.matrix_linear_eq_lem_50]
theorem mvpoly_poly_ne_zero_lem_26 {v : Fin 2 → K} (h : v ≠ 0) : ∃ x, ∃ c : K, c ≠ 0 ∧ v = c • mvpolyPolyMatrixDef_112 x := by
  by_cases e : v 1 = 0
  · exact ⟨none, v 0, fun z => h (funext (Fin.forall_fin_two.2 ⟨z, e⟩)),
      funext (Fin.forall_fin_two.2 ⟨(mul_one _).symm, e.trans (mul_zero _).symm⟩)⟩
  · exact ⟨some (v 0 / v 1), v 1, e, funext (Fin.forall_fin_two.2 ⟨(mul_div_cancel₀ _ e).symm, (mul_one _).symm⟩)⟩
theorem abs_eq_zero_of_mvpoly_poly_lem_20 [Infinite L] (s : K →+* L) {G : MvPolynomial (Fin 2) L} {e : ℕ} (h : G.IsHomogeneous e) (MatrixLinearNs1222 : G ≠ 0) :
    {x : Option K | eval (s ∘ mvpolyPolyMatrixDef_112 x) G = 0}.Finite := by
  have hp : ∀ a : L, (aeval ![Polynomial.X, 1] G : Polynomial L).eval a = eval ![a, 1] G := fun a =>
    (congrFun (Polynomial.coe_aeval_eq_eval a) _).symm.trans ((comp_aeval_apply _ (Polynomial.aeval a) G).trans
      (congrArg (fun z : Fin 2 → L => eval z G) (funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩))))
  have p0 : (aeval ![Polynomial.X, 1] G : Polynomial L) ≠ 0 := fun z =>
    mul_ne_zero MatrixLinearNs1222 (X_ne_zero 1) (MvPolynomial.funext fun t => by
      rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
      intro n
      rw [show t = t 1 • ![t 0 / t 1, 1] from
        funext (Fin.forall_fin_two.2 ⟨(mul_div_cancel₀ _ n).symm, (mul_one _).symm⟩), matrix_linear_eq_lem_136 h, ← hp, z,
        Polynomial.eval_zero, mul_zero])
  refine ((((Polynomial.finite_setOf_isRoot p0).preimage s.injective.injOn).image some).insert none).subset ?_
  rintro (_ | a) q
  · exact .inl rfl
  · refine .inr ⟨a, (hp _).trans (Eq.trans ?_ q), rfl⟩
    exact congrArg (fun z : Fin 2 → L => eval z G) (funext (Fin.forall_fin_two.2 ⟨rfl, (map_one s).symm⟩))
theorem polynomial_rings_eq_lem_4578 {N e : ℕ} (F : ArtinGaloisNs82 L N e) {y : ArtinGaloisStruct14 L N} {m p : ℕ} {c : L} (h : F.arithmeticAction^[m + p] y = c • F.arithmeticAction^[m] y)
    (i k : ℕ) : ∃ c' : L, F.arithmeticAction^[m + i + k * p] y = c' • F.arithmeticAction^[m + i] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨c', ih⟩ := ih
    refine ⟨c ^ e ^ (i + k * p) * c', ?_⟩
    rw [show m + i + (k + 1) * p = i + k * p + (m + p) by ring, Function.iterate_add_apply F.arithmeticAction (i + k * p), h,
      ← F.abs_eq_lem_86 (i + k * p), ArtinGaloisNs82.convex_measure_eq_lem_5700, F.abs_eq_lem_86, ← Function.iterate_add_apply F.arithmeticAction (i + k * p),
      show i + k * p + m = m + i + k * p by ring, ih, smul_smul]
theorem sum_ne_zero_lem_92 {I : Type} (s : K →+* L) (a : I → Fin 2 → K) {c : Fin 2 → L} (c0 : c ≠ 0) {Y : Set I}
    (h : ∀ z ∈ Y, ∑ i, c i * s (a z i) = 0) : ∃ c : Fin 2 → K, c ≠ 0 ∧ ∀ z ∈ Y, ∑ i, c i * a z i = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 c0
  obtain ⟨φ, -, a1, a2, -⟩ := mvpoly_poly_coeff_exists_lem_48 (σ := Unit) s hi
  exact ⟨fun i => φ (c i), fun z => a1 (congrFun z i), fun z hz => by
    simpa only [map_sum, a2, map_zero] using congrArg φ (h z hz)⟩
theorem polynomial_rings_le_lem_1930 (b B c k e e' : ℕ) : ∃ n₀, ∀ n, n₀ ≤ n → ∀ d D m r t : ℕ, 1 ≤ d → 1 ≤ D → m ≤ D → r ≤ c * d →
    t ≤ B * r ^ k + 1 → b * m + t * (e * m + e') ≤ n * (d * D) ^ n := by
  refine ⟨b + (B * c ^ k + 1) * (e + e') + (k + 1), fun n hn d D m r t d1 D1 hm hr ht => ?_⟩
  have a1 : d ≤ d * D := Nat.le_mul_of_pos_right _ D1
  have a2 : m ≤ d * D := hm.trans (Nat.le_mul_of_pos_left _ d1)
  generalize d * D = W at a1 a2
  have w : 1 ≤ W := d1.trans a1
  have a3 : 1 ≤ W ^ k := Nat.one_le_pow _ _ w
  have polynomial_rings_le_lem_1128 : t ≤ B * (c * W) ^ k + W ^ k := ht.trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hr.trans (Nat.mul_le_mul_left _ a1)) _)) a3)
  calc _ ≤ b * (W ^ k * W) + (B * (c * W) ^ k + W ^ k) * (e * W + e' * W) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (a2.trans (Nat.le_mul_of_pos_left _ a3)))
          (Nat.mul_le_mul polynomial_rings_le_lem_1128 (Nat.add_le_add (Nat.mul_le_mul_left _ a2) (Nat.le_mul_of_pos_right _ w)))
    _ = (b + (B * c ^ k + 1) * (e + e')) * W ^ (k + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right w (by omega))

variable [Algebra K L] {f : PolynomialRingsNs.ArtinGaloisNs82 K 2} {l : ℕ} {ψ : PolynomialRingsNs.ArtinGaloisNs82 K 1} {R : Finset (MvPolynomial MatrixLinearNs848 K)}
theorem inj_iff_lem_16 {y : Fin 3 → K} {s : Fin 2 → K} :
    CoreArithmeticNs1934 R (fun i => algebraMap K L (y i)) (fun i => algebraMap K L (s i)) ↔ CoreArithmeticNs1934 R y s := forall₂_congr fun P _ => by
  rw [show Sum.elim (fun i => algebraMap K L (y i)) (fun i => algebraMap K L (s i)) =
    algebraMap K L ∘ Sum.elim y s from funext fun i => by cases i <;> rfl, aeval_algebraMap_apply,
    map_eq_zero]
theorem polynomial_rings_eq_of_mvpoly_poly_lem_496 (F : PolynomialRingsNs.ArtinGaloisNs82 K 2) (v : Fin 2 → MvPolynomial MatrixLinearNs848 K) (P : MvPolynomial MatrixLinearNs848 K) (z : MatrixLinearNs848 → L) :
    aeval z (bind₁ (Sum.elim (fun i => rename Sum.inl (F.F i)) v) P) =
      aeval (Sum.elim (F.matrix_linear_exists_lem_20 (z ∘ .inl)) fun i => aeval z (v i)) P :=
  (aeval_bind₁ _ _ _).trans (congrArg (fun x : MatrixLinearNs848 → L => aeval x P) (funext fun i => by
    cases i
    exacts [aeval_rename _ _ _, rfl]))
variable [IsAlgClosed K]
theorem MatrixLinearNs510.polynomial_rings_prop_lem_2010 (h : MatrixLinearNs510 f l ψ R) (y : Fin 3 → L) (s : Fin 2 → L) (z : CoreArithmeticNs1934 R y s) :
    CoreArithmeticNs1934 R ((f.pow l).matrix_linear_exists_lem_20 y) (ψ.matrix_linear_exists_lem_20 s) := fun P hP => by
  have := transfer (Z := {G | G ∈ R}) (H := bind₁ (Sum.elim (fun i => rename Sum.inl ((f.pow l).F i))
    fun i => rename Sum.inr (ψ.F i)) P) (fun z q => (polynomial_rings_eq_of_mvpoly_poly_lem_496 _ _ P z).trans (by
      simp only [aeval_rename]
      exact h.fwd _ _ (fun G g => by rw [Sum.elim_comp_inl_inr]; exact q G g) P hP)) (Sum.elim y s) fun G g => z G g
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_496] at this
  simp only [aeval_rename] at this
  exact this
theorem MatrixLinearNs510.base' (h : MatrixLinearNs510 f l ψ R) (y : Fin 3 → L) (s : Fin 2 → L) (z : ∀ s, CoreArithmeticNs1934 R ((f.pow l).matrix_linear_exists_lem_20 y) s) : CoreArithmeticNs1934 R y s :=
  fun P hP => transfer (Z := {H | ∃ G ∈ R, ∃ s : Fin 2 → K,
      H = bind₁ (Sum.elim (fun i => rename Sum.inl ((f.pow l).F i)) fun i => C (s i)) G}) (fun z q => by
    have := h.base (z ∘ .inl) (fun s G g => by
      have := (polynomial_rings_eq_of_mvpoly_poly_lem_496 _ _ G z).symm.trans (q _ ⟨G, g, s, rfl⟩)
      simp only [aeval_C] at this
      exact this) (z ∘ .inr) P hP
    rwa [Sum.elim_comp_inl_inr] at this) _ (by
      rintro _ ⟨G, g, s', rfl⟩
      exact (polynomial_rings_eq_of_mvpoly_poly_lem_496 _ _ G _).trans (z _ G g))

end
end ArtinGaloisNs2890.PolynomialRingsNs1370
