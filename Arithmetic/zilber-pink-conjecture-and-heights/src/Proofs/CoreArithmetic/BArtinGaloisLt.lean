import Proofs.CoreArithmetic.BDetNeZero
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.B
open Matrix PolynomialRingsNs280 K
open PolynomialRingsNs1684 (ConvexMeasureSitesNs matrixMatrixDef_106)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
variable {D : PolynomialRingsNs280} {p d M N m : ℕ} {a b k t t' κ γ η : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {q : primeDef_186 p}

theorem artin_galois_lt_of_deriv_lem (h : m ≠ 0) : ∀ x : PolynomialRingsNs402 p, (∀ q, ‖x q‖ ≤ 1) → ∃ z : ℤ, ∀ q : primeDef_186 p, ‖(z : ℚ_[q.1.1]) - x q‖ ≤ ‖(m : ℚ_[q.1.1])‖ := by
  have i : ∀ (z : ℤ) (x : PolynomialRingsNs402 p) (q : primeDef_186 p), ‖x q‖ ≤ 1 → ‖(z : ℚ_[q.1.1]) - x q‖ ≤ 1 := fun z x q h => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_intCast_le_one _ _) ((norm_neg _).trans_le h))
  induction m using induction_on_primes with
  | zero => exact (h rfl).elim
  | one => exact fun x h => ⟨0, fun q => (i 0 x q (h q)).trans_eq (by rw [Nat.cast_one, norm_one])⟩
  | prime_mul l m hl ih =>
    intro x hx
    have o := fun q : primeDef_186 p => core_arithmetic_lt_lem_222 q (Nat.pos_of_ne_zero (right_ne_zero_of_mul h))
    obtain ⟨z, hz⟩ := ih (right_ne_zero_of_mul h) x hx
    obtain ⟨y, hy, core_arithmetic_le_lem_1694⟩ : ∃ y : PolynomialRingsNs402 p, (∀ q, x q = z + m * y q) ∧ ∀ q, ‖y q‖ ≤ 1 := ⟨fun q => (x q - z) / m, fun q => by
      rw [mul_div_cancel₀ _ (norm_pos_iff.1 (o q)), add_sub_cancel], fun q => by
      rw [norm_div, div_le_one (o q), norm_sub_rev]; exact hz q⟩
    obtain ⟨z', hz'⟩ : ∃ z' : ℤ, ∀ q : primeDef_186 p, q.1.1 = l → ‖(z' : ℚ_[q.1.1]) - y q‖ ≤ ‖(l : ℚ_[q.1.1])‖ := by
      by_cases c : ∃ q : primeDef_186 p, q.1.1 = l
      · obtain ⟨q, rfl⟩ := c
        obtain ⟨z', e⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨y q, core_arithmetic_le_lem_1694 q⟩ : ℤ_[q.1.1]) (core_arithmetic_lt_lem_222 q hl.pos)
        refine ⟨z', fun q' c => ?_⟩
        obtain rfl : q' = q := Subtype.ext (Subtype.ext c)
        exact ((dist_eq_norm' _ _).symm.trans_lt e).le
      · exact ⟨0, fun q e => (c ⟨q, e⟩).elim⟩
    refine ⟨z + m * z', fun q => ?_⟩
    rw [hy, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_add_left_eq_sub, ← mul_sub, Nat.cast_mul, norm_mul, norm_mul,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases c : q.1.1 = l
    exacts [hz' q c, (i z' y q (core_arithmetic_le_lem_1694 q)).trans_eq (polynomial_rings_exists_of_coeff_lem_6 hl ⟨q.1, c⟩).symm]
theorem matrix_linear_mem_lem_2758 (h : M ∣ N) (u : k ∈ matrix_linear_exists_lem_1216 D p N) : k ∈ matrix_linear_exists_lem_1216 D p M := ⟨u.1, norm_le_lem_270.2 fun q => (norm_le_lem_270.1 u.2.1 q).mono (ideal_dvd_lem_2 q h), u.2.2⟩
theorem core_arithmetic_eq_lem_21700 (h : a * a⁻¹ = 1) (j : ℕ) : (a⁻¹ * γ * a) ^ j = a⁻¹ * γ ^ j * a := (map_pow (val_lt_lem_128 (mul_eq_one_comm.1 h) h) γ j).symm
theorem core_arithmetic_eq_lem_10684 (h : CoreArithmeticNs2324 1 (a⁻¹ * γ * a)) (j : ℕ) : CoreArithmeticNs2324 1 (a⁻¹ * γ ^ j * a) := by
  obtain ⟨o, u, h1, h2⟩ := h
  rw [← core_arithmetic_eq_lem_21700 (mul_nonsing_inv _ (isUnit_of_mul_isUnit_right (det_mul (a⁻¹ * γ) a ▸ (isUnit_iff_isUnit_det _).1 u))), CoreArithmeticNs2324,
    ← Matrix.inv_pow']
  simp only [Nat.cast_one, one_smul, core_arithmetic_iff_lem_468] at h1 h2 ⊢
  exact ⟨o, u.pow j, fun q => (h1 q).pow j, fun q => (h2 q).pow j⟩

variable [Fact p.Prime]
variable (D p) in
theorem IsSubmoduleIffPred (h : m ≠ 0) : ∃ cl : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p) → CoreArithmeticNs1920 D.n (ZMod m), ∀ a b, IsNormLePred52 1 a 0 → IsNormLePred52 1 b 0 → cl a = cl b → IsNormLePred52 m a b := by
  choose! z hz using artin_galois_lt_of_deriv_lem (p := p) h
  have k : ∀ a : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p), IsNormLePred52 1 a 0 → IsNormLePred52 m (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 (a.map z))) a := fun a u i j q =>
    (congrArg (fun x => ‖x - a i j q‖) (Rat.cast_intCast _)).trans_le (hz _ (fun q => core_arithmetic_iff_lem_468.1 u q i j) q)
  exact ⟨fun a => (a.map z).map Int.cast, fun a b u v e => norm_le_lem_270.2 fun q => ((norm_le_lem_270.1 (k a u) q).symm.trans (norm_le_lem_270.1 (core_arithmetic_eq_lem_21358 combinatorics_graph_prop_lem_2
    fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j).symm) q)).trans (norm_le_lem_270.1 (k b v) q)⟩
theorem abs_mem_lem_312 (h : k ∈ matrix_linear_exists_lem_1216 D p M) (j : ℕ) : k ^ j ∈ matrix_linear_exists_lem_1216 D p M := by
  induction j with
  | zero => rw [pow_zero]; exact core_arithmetic_mem_lem_1244
  | succ j ih => rw [pow_succ]; exact matrix_mem_lem_130 ih h

variable {C : D.LinearRecurrenceNs6} {e : ConvexMeasureNs1330 D C p} {P Q T P' Q' : ArtinGaloisNs1088 e}
def CoreArithmeticNs1720 (P Q : ArtinGaloisNs1088 e) : Prop := ∃ d α, Nat.Coprime d p ∧ ArtinGaloisNs3002 D D d α ∧ Q.y = mvpoly_poly_eq_lem_4 α P.y ∧ Q.a = matrix_linear_prop_lem_860 p α * P.a
theorem eq' (h : Eq P Q) : CoreArithmeticNs1720 P Q := let ⟨d, c, α, a, b, f, _⟩ := h; ⟨d, α, c, a, b, f⟩
theorem core_arithmetic_eq_lem_8946 (h : Q.y = P.y) (h' : Q.a = P.a) : CoreArithmeticNs1720 P Q :=
  ⟨1, 1, Nat.coprime_one_left p, complex_analytic_ne_zero_lem_18, h.trans (matrix_linear_ne_zero_lem_240 _).symm, by rw [convex_measure_eq_lem_3208, one_mul, h']⟩
theorem CoreArithmeticNs1720.symm (h : CoreArithmeticNs1720 P Q) : CoreArithmeticNs1720 Q P := let ⟨d, _, c, a, b, f⟩ := h
  ⟨d, _, c, core_arithmetic_eq_lem_25606 a, by rw [b, ← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_21856 a, matrix_linear_ne_zero_lem_240], by rw [f, ← mul_assoc, core_arithmetic_eq_lem_19636 a, one_mul]⟩
theorem CoreArithmeticNs1720.trans (h : CoreArithmeticNs1720 P Q) (h' : CoreArithmeticNs1720 Q T) : CoreArithmeticNs1720 P T := let ⟨_, _, c, a, b, f⟩ := h; let ⟨_, _, c', a', b', f'⟩ := h'
  ⟨_, _, c'.mul_left c, complex_analytic_prop_lem_10 a' a, by rw [b', b, core_arithmetic_eq_lem_9512], by rw [f', f, matrix_eq_lem_1392, mul_assoc]⟩
theorem CoreArithmeticNs1720.core_arithmetic_eq_lem_134 (h : CoreArithmeticNs1720 P Q) (η) : CoreArithmeticNs1720 (P.core_arithmetic_eq_lem_134 η) (Q.core_arithmetic_eq_lem_134 η) := let ⟨d, α, c, a, b, f⟩ := h
  ⟨d, α, c, a, b, (congrArg (· * η) f).trans (mul_assoc _ _ _)⟩
theorem CoreArithmeticNs1720.eq (h : CoreArithmeticNs1720 P Q) : ∃ E, Eq P ⟨Q.y, Q.a, E⟩ := let ⟨d, α, c, a, b, f⟩ := h
  ⟨P.E * coeff_deg_sum_mem_lem α⁻¹, d, c, α, a, b, f, by rw [Matrix.mul_assoc, ← matrix_eq_lem_2252, core_arithmetic_eq_lem_21856 a, matrix_mem_lem_142, Matrix.mul_one]⟩
theorem CoreArithmeticNs1720.IsAnalyticLtPred (h : CoreArithmeticNs1720 P Q) (o : P.ConvexMeasureSitesNs2) : Q.ConvexMeasureSitesNs2 := let ⟨_, _, _, a, b, f⟩ := h
  ⟨by rw [b]; exact e.IsMvpolyPolyCardExistsPred10 _ _ _ a o.1, by rw [f]; exact core_arithmetic_mem_lem_1212 (prime_mem_lem_40 a) o.2⟩
theorem core_arithmetic_eq_lem_2850 {δ : matrixLinearDef_768 D.n} (g : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (h : Q.y = arithmeticAction δ P.y) (h' : Q.a = matrix_linear_prop_lem_860 p (submoduleDef_162 δ) * P.a) : CoreArithmeticNs1720 P Q :=
  ⟨1, _, Nat.coprime_one_left p, matrix_linear_mem_lem_924 g, h.trans (core_arithmetic_eq_lem_4192 _ _).symm, h'⟩
theorem artin_galois_eq_of_prime_lem_52 (h : CoreArithmeticNs1720 P P') (h' : CoreArithmeticNs1720 Q Q') (r : PolynomialRingsNs6 P' Q') : PolynomialRingsNs6 P Q :=
  let ⟨_, _, a, b, c⟩ := r; let ⟨_, a'⟩ := (h.trans (eq' a)).eq; let ⟨_, b'⟩ := (h'.trans (eq' b)).eq
  ⟨_, _, a', b', c⟩
theorem core_arithmetic_eq_lem_13442 (r : PolynomialRingsNs6 P Q) : P.ConvexMeasureSitesNs2 := by
  obtain ⟨P', Q', a, -, c, h⟩ := r
  obtain ⟨δ, g, ⟨i, s, -⟩, -⟩ := h 1 one_pos (Nat.coprime_one_left p)
  exact ((eq' a).trans (core_arithmetic_eq_lem_2850 (Q := ⟨_, _, P.E⟩) g rfl rfl)).symm.IsAnalyticLtPred ⟨⟨i, s⟩, core_arithmetic_mem_lem_1212 (prime_mem_lem_40 (matrix_linear_mem_lem_924 g)) c.1⟩
theorem core_arithmetic_mem_lem_422 (o : P.ConvexMeasureSitesNs2) : P.y ∈ D.X := let ⟨_, c⟩ := o.1; c.1
theorem core_arithmetic_eq_lem_19172 (P : ArtinGaloisNs1088 e) (a b) : (P.core_arithmetic_eq_lem_134 a).core_arithmetic_eq_lem_134 b = P.core_arithmetic_eq_lem_134 (a * b) := congrArg (ArtinGaloisNs1088.mk P.y · P.E) (mul_assoc _ _ _)
theorem core_arithmetic_eq_lem_14808 (P : ArtinGaloisNs1088 e) : P.core_arithmetic_eq_lem_134 1 = P := congrArg (ArtinGaloisNs1088.mk P.y · P.E) (mul_one _)
theorem artin_galois_eq_lem_56 {κ : Type} {x x' : κ → ℂ} (h : ConvexMeasureNs1122 x x') (j i) : x' j / x' i = x j / x i :=
  let ⟨_, z, e⟩ := h; e ▸ mul_div_mul_left _ _ z
theorem core_arithmetic_prop_lem_2418 {δ δ' : matrixLinearDef_768 D.n} (g : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (g' : δ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) {y y'} (m : y ∈ D.X) (m' : y' ∈ D.X)
    (h : CoreArithmeticNs3762.IsMultiplicativeSpectrumPoint e.w C 3 0 (arithmeticAction δ y) (arithmeticAction δ' y')) : CoreArithmeticNs3762.IsMultiplicativeSpectrumPoint e.w C 3 0 y y' := by
  have k : ∀ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ y ∈ D.X, ∀ i, CoreArithmeticNs3762.CoreArithmeticNs812 e.w C i (arithmeticAction δ y) → CoreArithmeticNs3762.CoreArithmeticNs812 e.w C i y ∧
      ∀ j, C.θ 3 (arithmeticAction δ y) j / C.θ 3 (arithmeticAction δ y) i = C.θ 3 y j / C.θ 3 y i := fun δ g y m i ⟨a, b, c, f⟩ => by
    have r := fun j => artin_galois_eq_lem_56 (((C.base 3 three_pos dvd_rfl).1.sep y m _ a).2 ⟨δ, g, rfl⟩) j i
    simp only [r] at c f
    exact ⟨⟨m, fun z => one_ne_zero ((div_self b).symm.trans ((r i).trans (by rw [z, zero_div]))), c, f⟩, r⟩
  obtain ⟨i, a, b, c⟩ := (e.prod_mem_of_submodule_lem_12.red _ _).1 h
  simp only [(k δ g y m i a).2, (k δ' g' y' m' i b).2] at c
  exact (e.prod_mem_of_submodule_lem_12.red _ _).2 ⟨i, (k δ g y m i a).1, (k δ' g' y' m' i b).1, c⟩
def MatrixLinearNs718 (P P' : ArtinGaloisNs1088 e) : Prop := ∃ u u', C.SchemesCurvesNs244 e.v.σ P.y P'.y u ∧ MatrixLinearNs2860 u u' ∧ P'.a = u' * P.a
theorem MatrixLinearNs718.core_arithmetic_eq_lem_134 (h : MatrixLinearNs718 P P') (η) : MatrixLinearNs718 (P.core_arithmetic_eq_lem_134 η) (P'.core_arithmetic_eq_lem_134 η) := let ⟨u, u', a, b, c⟩ := h
  ⟨u, u', a, b, (congrArg (· * η) c).trans (mul_assoc _ _ _)⟩
theorem artin_galois_eq_lem_202 {V : ValuationSubring ℂ} (x y : V) : IsLocalRing.residue V x = IsLocalRing.residue V y ↔ V.valuation (x - y : ℂ) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]; rfl
omit [Fact p.Prime] in
theorem coeff_eq_lem_654 (e : Loc p) (x : e.w.V) (j : ℕ) : ∃ m : (e.v.σ ^ j) x ∈ e.w.V,
    IsLocalRing.residue _ (⟨_, m⟩ : e.w.V) = IsLocalRing.residue _ x ^ p ^ j := by
  induction j with
  | zero => exact ⟨x.2, (pow_one _).symm⟩
  | succ j ih =>
    obtain ⟨m, h⟩ := ih
    rw [pow_succ', pow_succ p, pow_mul, ← h, ← map_pow]
    exact ⟨(e.matrixDetDef_36 _).2 ((e.v.fr _).1.trans_le ((e.matrixDetDef_36 _).1 m)), (artin_galois_eq_lem_202 _ _).2 (core_arithmetic_eq_lem_482 e _ m)⟩

variable (h3 : 3 < p)
include h3
theorem norm_le_lem_928 (u : a ∈ matrix_linear_exists_lem_1216 D p 1) (v : b ∈ matrix_linear_exists_lem_1216 D p 1) (h : IsNormLePred52 m a b) : a * b⁻¹ ∈ matrix_linear_exists_lem_1216 D p m :=
  have w := matrix_mem_lem_130 u (coprime_exists_lem_14 h3 v)
  ⟨w.1, norm_le_lem_270.2 fun q => by
    rw [← core_arithmetic_mem_lem_406 h3 v.1, ← sub_mul, ← mul_one ‖_‖]; exact (norm_le_lem_270.1 h q).mul (core_arithmetic_iff_lem_468.1 v.2.2 q) (norm_nonneg _) one_pos.le, w.2.2⟩
theorem core_arithmetic_mem_lem_596 (u : t ∈ MatrixLinearNs806 D p) (u' : t' ∈ MatrixLinearNs806 D p) (h : CoreArithmeticNs2324 N t) (h' : CoreArithmeticNs2324 N t') (c : IsNormLePred52 (3 * N ^ 2) ((N : PolynomialRingsNs402 p) • t) ((N : PolynomialRingsNs402 p) • t'))
    (v : κ ∈ matrix_linear_exists_lem_1216 D p (3 * N ^ 2)) : t * κ * t'⁻¹ ∈ matrix_linear_exists_lem_1216 D p 3 := by
  have k : ∀ t t' κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p), t' ∈ MatrixLinearNs806 D p → CoreArithmeticNs2324 N t → CoreArithmeticNs2324 N t' → κ ∈ matrix_linear_exists_lem_1216 D p (3 * N ^ 2) → ∀ q : primeDef_186 p,
      CoreArithmeticNs816 q ‖((3 * N ^ 2 : ℕ) : ℚ_[q.1.1])‖ ((N : PolynomialRingsNs402 p) • t - (N : PolynomialRingsNs402 p) • t') → CoreArithmeticNs816 q ‖((3 : ℕ) : ℚ_[q.1.1])‖ (t * κ * t'⁻¹ - 1) := by
    intro t t' κ u' h h' v q c
    have o := core_arithmetic_lt_lem_222 q h.1
    have c' : CoreArithmeticNs816 q (‖(N : ℚ_[q.1.1])‖⁻¹ * ‖((3 * N ^ 2 : ℕ) : ℚ_[q.1.1])‖) (t - t') := fun i j => by
      rw [le_inv_mul_iff₀ o, ← norm_mul]
      rw [← smul_sub] at c
      exact c i j
    have := ((((matrix_eq_lem_202 h.1).1 h.2.2.1 q).mul (norm_le_lem_270.1 v.2.1 q) (by positivity) (norm_nonneg _)).add c').mul
      ((matrix_eq_lem_202 h.1).1 h'.2.2.2 q) (by positivity) (by positivity)
    rw [mul_sub, mul_one, sub_add_sub_cancel, sub_mul, core_arithmetic_mem_lem_406 h3 u'] at this
    exact this.mono (le_of_eq (by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; field_simp))
  refine ⟨core_arithmetic_mem_lem_1212 (core_arithmetic_mem_lem_1212 u v.1) (core_arithmetic_mem_lem_938 h3 u').2, norm_le_lem_270.2 fun q => k _ _ _ u' h h' v q (norm_le_lem_270.1 c q), core_arithmetic_iff_lem_468.2 fun q => ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (core_arithmetic_mem_lem_406 h3 u'), ← mul_assoc]
  exact (k _ _ _ u h' h (coprime_exists_lem_14 h3 v) q (norm_le_lem_270.1 c q).symm).core_arithmetic_eq_lem_12460 (norm_le_lem_1184 q 3) matrix_linear_mem_lem_1998
theorem core_arithmetic_mem_lem_598 (g : γ ∈ MatrixLinearNs806 D p) (h : ∀ j, CoreArithmeticNs2324 N (γ ^ j)) : γ ^ ((3 * N ^ 2) ^ (D.n * D.n)).factorial ∈ matrix_linear_exists_lem_1216 D p 3 := by
  haveI : NeZero (3 * N ^ 2) := ⟨(mul_pos three_pos (pow_pos (h 0).1 2)).ne'⟩
  obtain ⟨cl, hc⟩ := IsSubmoduleIffPred D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, n, c⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin ((3 * N ^ 2) ^ (D.n * D.n) + 1) =>
    cl ((N : PolynomialRingsNs402 p) • γ ^ i.1)) (by simp [Matrix, pow_mul])
  generalize (3 * N ^ 2) ^ (D.n * D.n) = K at i j n c
  wlog l : j < i generalizing i j
  · exact this j i n.symm c.symm (n.lt_or_gt.resolve_right l)
  obtain ⟨s, hs⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ i.2))
  have := core_arithmetic_mem_lem_596 h3 (abs_exists_lem_514 g _) (abs_exists_lem_514 g _) (h _) (h _) (hc _ _ (h _).2.2.1 (h _).2.2.1 c) core_arithmetic_mem_lem_1244
  rw [mul_one, ← pow_sub_mul_pow γ (le_of_lt l : j.1 ≤ i.1), mul_assoc, core_arithmetic_mem_lem_406 h3 (abs_exists_lem_514 g _), mul_one] at this
  rw [hs, pow_mul]
  exact abs_mem_lem_312 this s
theorem core_arithmetic_exists_lem_642 (h : CoreArithmeticNs1720 P Q) (u : P.a ∈ matrix_linear_exists_lem_1216 D p 3) (v : Q.a ∈ matrix_linear_exists_lem_1216 D p 3) : ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, Q.y = arithmeticAction δ P.y := by
  obtain ⟨d, α, c, a, b, f⟩ := h
  have := matrix_mem_lem_130 v (coprime_exists_lem_14 h3 u)
  rw [f, mul_assoc, core_arithmetic_mem_lem_406 h3 u.1, mul_one] at this
  obtain ⟨δ, g, rfl⟩ := artin_galois_le_lem_2804 a c three_pos (matrix_linear_eq_lem_12938 h3) this
  exact ⟨δ, g, b.trans (core_arithmetic_eq_lem_4192 _ _)⟩
theorem matrix_linear_exists_lem_1314 (r : PolynomialRingsNs6 P Q) (u : P.a ∈ matrix_linear_exists_lem_1216 D p 3) (v : Q.a ∈ matrix_linear_exists_lem_1216 D p 3) (m : Q.y ∈ D.X) : CoreArithmeticNs3762.IsMultiplicativeSpectrumPoint e.w C 3 0 P.y Q.y := by
  have o := core_arithmetic_mem_lem_422 (core_arithmetic_eq_lem_13442 r)
  obtain ⟨P', Q', a, b, c, h⟩ := r
  have := matrix_mem_lem_130 (core_arithmetic_mem_lem_744 h3 (k := Q'.a * P'.a⁻¹) fun M m l => (h M m l).imp fun δ g => ⟨g.1, norm_le_lem_270.2 fun q => by
    have := ((norm_le_lem_270.1 g.2.2 q).mono (ideal_dvd_lem_2 q (dvd_mul_left M 3))).mul (core_arithmetic_iff_lem_468.1 c.2.2 q) (norm_nonneg _) one_pos.le
    rwa [mul_one, sub_mul, mul_assoc, core_arithmetic_mem_lem_406 h3 c.1, mul_one] at this⟩) c
  rw [mul_assoc, core_arithmetic_mem_lem_1310 h3 c.1, mul_one] at this
  obtain ⟨δ, g, s, -⟩ := h 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨δ₁, g₁, e₁⟩ := core_arithmetic_exists_lem_642 h3 (eq' a) u c
  obtain ⟨δ₂, g₂, e₂⟩ := core_arithmetic_exists_lem_642 h3 (eq' b) v this
  rw [e₁, e₂, ← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_4192 δ₁, ← core_arithmetic_eq_lem_9512, ← core_arithmetic_eq_lem_18252, core_arithmetic_eq_lem_4192] at s
  exact core_arithmetic_prop_lem_2418 (mul_mem g g₁) g₂ o m s
theorem matrix_exists_lem_78 (o : P.ConvexMeasureSitesNs2) : ∃ P', MatrixLinearNs718 P P' ∧ (P.a ∈ matrix_linear_exists_lem_1216 D p 3 → P'.a ∈ matrix_linear_exists_lem_1216 D p 3) ∧ ConvexMeasureNs1122 (fun i => e.v.σ (C.θ 3 P.y i)) (C.θ 3 P'.y) :=
  let ⟨y, u, m, c⟩ := core_arithmetic_exists_lem_584 e (core_arithmetic_mem_lem_422 o); let ⟨u', a, b⟩ := core_arithmetic_exists_lem_352 h3 e m
  ⟨⟨y, u' * P.a, P.E⟩, ⟨u, u', m, b, rfl⟩, matrix_mem_lem_130 a, c⟩
theorem core_arithmetic_eq_lem_10230 (h : MatrixLinearNs718 P P') (h' : MatrixLinearNs718 P Q') : CoreArithmeticNs1720 P' Q' := by
  obtain ⟨u, u', a, b, c⟩ := h
  obtain ⟨v, v', a', b', c'⟩ := h'
  obtain ⟨δ, g, e1, e2⟩ := (MatrixLinearNs806.matrix_abs_lt_lem_2 D (MatrixLinearNs806.matrixLinearDef_1564 C) _ _ _ _ a).2.1 1 (one_mem _) _ v (by
    rw [← core_arithmetic_eq_lem_4192, show submoduleDef_162 (1 : matrixLinearDef_768 D.n) = 1 from L.matrix_eq_lem_1670, matrix_linear_ne_zero_lem_240]; exact a')
  refine core_arithmetic_eq_lem_2850 g e1 (c'.trans (by
    rw [c, ← mul_assoc]
    refine congrArg (· * _) (matrix_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 h3 fun M l => norm_le_lem_270.2 fun q => ?_)
    have := norm_le_lem_270.1 (core_arithmetic_eq_lem_21358 combinatorics_graph_prop_lem_2 (e2 M l.1)) q
    rw [Units.val_one, mul_one, matrix_eq_lem_1324, matrix_eq_lem_1392] at this
    exact ((norm_le_lem_270.1 (b' M l.1 l.2.2) q).symm.trans this).trans ((core_arithmetic_le_lem_1774 (norm_nonneg _)).matrix_det_eq_zero_lem_2 (norm_le_lem_270.1 (b M l.1 l.2.2) q)
      (norm_nonneg _) (core_arithmetic_eq_lem_18032 _) b.int)))

end PureShimura.CoreArithmeticNs1734.B
