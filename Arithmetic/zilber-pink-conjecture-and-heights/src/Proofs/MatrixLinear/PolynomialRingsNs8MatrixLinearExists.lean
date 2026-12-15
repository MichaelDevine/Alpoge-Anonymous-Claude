import Proofs.MatrixLinear.PolynomialRingsNs8TendstoSumEq
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.MatrixLinear.MatrixLinearNs1270MatrixDetExists
import Proofs.MatrixLinear.MatrixLinearNs844Lam
import Proofs.MatrixLinear.MatrixLinearNs2372ProdExists4

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.PolynomialRingsNs8
open Matrix Complex PureShimura PureShimura.L MixedShimura.S Set Filter Topology
open OptimalSubvarieties (complexAnalyticDef_42 matrixMatrixDef_14)
variable {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ μ' : IsPolynomialRingsEqPred490 n ℂ} {a b : CoreArithmeticNs1920 n ℝ} {s : IsPolynomialRingsEqPred490 n ℂ} {B B' B₀ : MatrixLinearNs718 D μ₀} {g : CoreArithmeticNs1920 (matrixLinearDef_510 D μ₀) ℂ}
  {k k' k₀ : ℕ} {χ χ' χ₀ : IsPolynomialRingsEqPred490 n ℚ} {f f' E : MatrixLinearNs718 D μ₀ → ℂ} {Γ : Subgroup (matrixLinearDef_768 n)} {p p' : ℤ}

theorem matrix_linear_exists_of_has_sum_norm_lem {ι : Type} {x x' z z' : ι → ℂ} {X X' Z Z' : ℕ → ℂ} (hx : ∀ j, HasSum (fun i => x i ^ (j + 1)) (X j))
    (hx' : ∀ j, HasSum (fun i => x' i ^ (j + 1)) (X' j)) (hz : ∀ j, HasSum (fun i => z i ^ (j + 1)) (Z j))
    (hz' : ∀ j, HasSum (fun i => z' i ^ (j + 1)) (Z' j)) {i i' : ι} (h : ∀ t t', ‖z' t' * x t‖ < ‖x' i' * z i‖) :
    ∃ j, X' j * Z j - Z' j * X j ≠ 0 := by_contra fun c => by
  refine norm_pos_iff.1 ((norm_nonneg _).trans_lt (h i i')) (matrix_linear_eq_zero_of_norm_sum_lem (z := fun t : ι × ι => x' t.1 * z t.2) (z' := fun t : ι × ι => z' t.1 * x t.2)
    (by simpa only [zero_add, pow_one] using (hx' 0).summable.norm.mul_norm (hz 0).summable.norm)
    (by simpa only [zero_add, pow_one] using (hz' 0).summable.norm.mul_norm (hx 0).summable.norm) (fun j => ?_) (i', i) fun t => h _ _)
  simp only [mul_pow]
  rw [← tsum_mul_tsum_of_summable_norm (hx' j).summable.norm (hz j).summable.norm, ← tsum_mul_tsum_of_summable_norm
    (hz' j).summable.norm (hx j).summable.norm, (hx j).tsum_eq, (hx' j).tsum_eq, (hz j).tsum_eq, (hz' j).tsum_eq]
  exact sub_eq_zero.1 (not_not.1 fun w => c ⟨j, w⟩)
theorem coreArithmeticDef_1958 {x e : ℂ} {C t : ℝ} {P r : ℕ} (C0 : 0 ≤ C) (e0 : e ≠ 0) (u : ‖x‖ ≤ C * ‖e‖ ^ (-P : ℤ)) (v : ‖e‖ ≤ t) :
    ‖x * e ^ (P + r)‖ ≤ C * t ^ r := by
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at u
  rw [norm_mul, norm_pow, pow_add, ← mul_assoc]
  gcongr
theorem witt_subspace_le_lem_932 {ι : Type} {e e' x z' : ι → ℂ} {x' z : ℂ} {i i' : ι} {C C' : ℝ} {P : ℕ} (c : 0 ≤ C) (c' : 0 ≤ C') (n : ∀ t, e t ≠ 0)
    (n' : ∀ t, e' t ≠ 0) (m : ∀ t, ‖e t‖ ≤ ‖e i‖) (b : ∀ t, ‖x t‖ ≤ C * ‖e t‖ ^ (-P : ℤ)) (b' : ∀ t, ‖z' t‖ ≤ C' * ‖e' t‖ ^ (-P : ℤ))
    (h : ∀ t, ‖e' i'‖ / 2 ≤ ‖e' t‖ → z' t = 0) (x0 : x' ≠ 0) (z0 : z ≠ 0) : ∀ᶠ r in atTop, ∀ t t',
      ‖z' t' * e' t' ^ (P + r) * (x t * e t ^ (P + r))‖ < ‖x' * e' i' ^ (P + r) * (z * e i ^ (P + r))‖ := by
  have e₁ := n i
  have e₂ := n' i'
  refine (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul (C' * C)).eventually_lt_const
    ((mul_zero _).trans_lt (show 0 < ‖x'‖ * ‖z‖ * (‖e' i'‖ * ‖e i‖) ^ P by positivity))).mono fun r u t t' => lt_of_le_of_lt
      (b := C' * (‖e' i'‖ / 2) ^ r * (C * ‖e i‖ ^ r)) ?_ ?_
  · rw [norm_mul]
    refine mul_le_mul ?_ (coreArithmeticDef_1958 c (n t) (b t) (m t)) (norm_nonneg _) (by positivity)
    rcases le_total (‖e' i'‖ / 2) ‖e' t'‖ with w | w
    · rw [h _ w, zero_mul, norm_zero]; positivity
    · exact coreArithmeticDef_1958 c' (n' t') (b' t') w
  · simp only [norm_mul, norm_pow]
    exact (le_of_eq (by ring)).trans_lt ((mul_lt_mul_of_pos_right u (show 0 < (‖e' i'‖ * ‖e i‖) ^ r by positivity)).trans_eq (by ring))
def MatrixLinearProductsNs (B₀ B : MatrixLinearNs718 D μ₀) (a : CoreArithmeticNs1920 n ℝ) (s : IsPolynomialRingsEqPred490 n ℂ) (g : CoreArithmeticNs1920 (matrixLinearDef_510 D μ₀) ℂ) : Prop :=
  IsMatrixLinearEqPred634 D μ₀ a ∧ s ∈ G D ℂ 2 ∧ g.det ≠ 0 ∧ B = coreArithmeticDef_2634 (matrix_linear_eq_lem_120 (nu_2 D s) (matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B₀)) g
def MatrixLinearNs1644 (B₀ : MatrixLinearNs718 D μ₀) (k : ℕ) (χ : IsPolynomialRingsEqPred490 n ℚ) (f : MatrixLinearNs718 D μ₀ → ℂ) : Prop :=
  CoreArithmeticStepNs2 D μ₀ k χ f ∧ ∃ (C : ℝ) (N : ℕ), ∀ a, IsMatrixLinearEqPred634 D μ₀ a → ‖f (matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B₀)‖ ≤ C * matrix_linear_le_lem_4 a ^ N
def ArtinGaloisMemNs (f : MatrixLinearNs718 D μ₀ → ℂ) : Prop := ∀ B ∈ mvpolyPolyDef_48 D μ₀, f B ≠ 0
structure SchemesCurvesNs38 (B₀ : MatrixLinearNs718 D μ₀) (k₀ : ℕ) (χ₀ : IsPolynomialRingsEqPred490 n ℚ) (E : MatrixLinearNs718 D μ₀ → ℂ) : Prop extends CoreArithmeticNs2664 D μ₀ where
  fr : B₀ ∈ mvpolyPolyDef_48 D μ₀
  loc : ∃ (Ω : Set (IsPolynomialRingsEqPred490 (matrixLinearDef_510 D μ₀) ℂ)) (fb : _ → MatrixLinearNs718 D μ₀) (w : MatrixLinearNs718 D μ₀ → _) (d : MatrixLinearNs718 D μ₀ → CoreArithmeticNs1920 _ ℂ), IsOpen Ω ∧ (∀ x, AnalyticAt ℂ fb x) ∧
    MapsTo fb Ω (mvpolyPolyDef_48 D μ₀) ∧ (∀ B ∈ mvpolyPolyDef_48 D μ₀, AnalyticAt ℂ w B ∧ AnalyticAt ℂ (fun B => (d B).det) B ∧ w B ∈ Ω ∧ (d B).det ≠ 0 ∧
      B = coreArithmeticDef_2634 (fb (w B)) (d B)) ∧ ∀ x ∈ Ω, ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∃ a s g, MatrixLinearProductsNs B₀ (fb y) a s g ∧ ‖s‖ ≤ R ∧ ‖g.det⁻¹‖ ≤ R
  sec : CoreArithmeticStepNs2 D μ₀ k₀ χ₀ E
  ne : ArtinGaloisMemNs E
  dec : ∃ (C : ℝ) (N : ℕ), ∀ a, IsMatrixLinearEqPred634 D μ₀ a → ∃ s ∈ G D ℝ 2, matrix_linear_le_lem_4 (a * nu_2 D s) * ‖E (matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B₀)‖ ^ (N + 1) ≤ C ∧
    matrix_linear_le_lem_4 (a * nu_2 D s)⁻¹ * ‖E (matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B₀)‖ ^ (N + 1) ≤ C
  sep : ∀ μ μ' B B', IsFrame D μ₀ μ B → IsFrame D μ₀ μ' B' → (∀ s ∈ G D ℂ 2, μ ≠ nu_2 D s *ᵥ μ') → ∃ f, MatrixLinearNs1644 B₀ 0 0 f ∧ f B ≠ f B'
  ind : ∀ χ, ∃ (m : ℕ) (f f' : _), MatrixLinearNs1644 B₀ 0 (χ + m • χ₀) f ∧ MatrixLinearNs1644 B₀ 0 (m • χ₀) f' ∧ ArtinGaloisMemNs f ∧ ArtinGaloisMemNs f'
def MatrixLinearNs596 (D : SchemesCurvesNs262 n) (Γ : Subgroup (matrixLinearDef_768 n)) (𝒳 : Set (IsPolynomialRingsEqPred490 n ℚ)) : Subgroup Γ where
  carrier := {γ | ∃ s ∈ G D ℝ 2, artinGaloisDef_1108 ℝ γ.1 = nu_2 D s ∧ ∀ χ ∈ 𝒳, complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ mvpoly_poly_eq_lem_10 s) = 1}
  one_mem' := ⟨0, zero_mem _, matrix_eq_lem_1670.trans matrix_linear_mem_lem_1738.symm, fun _ _ => by simp [complexAnalyticDef_42, mvpoly_poly_eq_lem_10, dotProduct]⟩
  mul_mem' := fun ⟨s, u, e, v⟩ ⟨s', u', e', v'⟩ => ⟨s + s', add_mem u u', (matrix_eq_lem_940 _ _).trans (by rw [e, e', val_mem_lem_20 u u']), fun χ w => by
    rw [show mvpoly_poly_eq_lem_10 (s + s') = mvpoly_poly_eq_lem_10 s + mvpoly_poly_eq_lem_10 s' from funext fun _ => ofReal_add _ _, dotProduct_add, tensor_liouville_eq_lem_242, v χ w, v' χ w, one_mul]⟩
  inv_mem' := fun {γ} ⟨s, u, e, v⟩ => ⟨-s, neg_mem u, left_inv_eq_right_inv (matrix_linear_eq_lem_8980 γ.1).2 (by rw [e, core_arithmetic_eq_lem_12408 u]), fun χ w => by
    rw [show mvpoly_poly_eq_lem_10 (-s) = -mvpoly_poly_eq_lem_10 s from funext fun _ => ofReal_neg _, dotProduct_neg, complexAnalyticDef_42, mul_neg, exp_neg, ← complexAnalyticDef_42, v χ w, inv_one]⟩
theorem cont_eq_lem_68 (m : ℤ) : complexAnalyticDef_42 m = 1 := by rw [complexAnalyticDef_42, mul_comm, exp_int_mul_two_pi_mul_I]
theorem cont_eq_lem_180 : Continuous (matrix_linear_le_lem_4 : CoreArithmeticNs1920 n ℝ → ℝ) := by unfold matrix_linear_le_lem_4; fun_prop
theorem cont_deriv_eq_lem_10 {R : Type} [RCLike R] : Continuous (nu_2 D : IsPolynomialRingsEqPred490 n R → _) := by unfold nu_2 ad; fun_prop
theorem norm_exists_of_cont_lem_2 {X : Type} [NormedAddCommGroup X] [ProperSpace X] {φ : X → ℝ} (h : Continuous φ) (R : ℝ) :
    ∃ C, 0 < C ∧ ∀ x, ‖x‖ ≤ R → φ x ≤ C :=
  let ⟨C, u⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn h.continuousOn
  ⟨|C| + 1, by positivity, fun x v => by linarith [le_abs_self C, (le_abs_self _).trans (u x (mem_closedBall_zero_iff.2 v))]⟩
theorem CoreArithmeticNs2664.polynomial_rings_ne_zero_of_matrix_abs_lem (c : CoreArithmeticNs2664 D μ₀) (A : SchemesCurvesGaloisNs D μ₀ Γ) : ∃ M : ℕ, 0 < M ∧ ∀ z : IsPolynomialRingsEqPred490 n ℤ, matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 z) ∈ G D ℝ 2 →
    ∃ γ ∈ Γ, artinGaloisDef_1108 ℝ γ = nu_2 D ((M : ℝ) • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 z)) := by
  obtain ⟨T, t, h⟩ := A.2
  refine (sum_le_of_card_lem_18 Γ t).imp fun M q => ⟨q.1, fun z u => ?_⟩
  have e : (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ z) = ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 z)) := by
    ext; simp [ad, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Matrix.sum_apply, -zsmul_eq_mul]
  have z0 : ad D.L ℤ z * ad D.L ℤ z = 0 := map_injective Int.cast_injective
    (show (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _ by rw [map_mul, e, matrix_linear_eq_zero_lem_1014 u u, map_zero])
  let ν : matrixLinearDef_768 n := ⟨1 + ad D.L ℤ z, 1 - ad D.L ℤ z, by simp [mul_sub, add_mul, z0], by simp [sub_mul, mul_add, z0]⟩
  have r : ∀ j : ℕ, artinGaloisDef_1108 ℝ (ν ^ j) = nu_2 D ((j : ℝ) • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 z)) := fun j => by
    induction j with
    | zero => rw [pow_zero, matrix_eq_lem_1670, Nat.cast_zero, zero_smul, matrix_linear_mem_lem_1738]
    | succ j ih =>
      rw [pow_succ, matrix_eq_lem_940, ih, Nat.cast_succ, add_smul, one_smul, ← val_mem_lem_20 (Submodule.smul_mem _ _ u) u]
      exact congrArg _ (show (Int.castRingHom ℝ).mapMatrix (1 + _) = _ by rw [map_add, map_one, e, nu_2])
  exact ⟨_, q.2 ν fun j => h _ (show IsMatrixLinearEqPred634 D μ₀ (artinGaloisDef_1108 ℝ _) from r j ▸ c.polynomial_rings_eq_lem_90 (Submodule.smul_mem _ _ u)), r M⟩
theorem CoreArithmeticNs2664.IsAbsPropPred42 (c : CoreArithmeticNs2664 D μ₀) (A : SchemesCurvesGaloisNs D μ₀ Γ) {𝒳 : Set (IsPolynomialRingsEqPred490 n ℚ)} (h : 𝒳.Finite) : ∃ C : ℝ, ∀ s ∈ G D ℝ 2,
    ∃ γ ∈ MatrixLinearNs596 D Γ 𝒳, ∃ r ∈ G D ℝ 2, artinGaloisDef_1108 ℝ γ.1 = nu_2 D s * nu_2 D r ∧ matrix_linear_le_lem_4 (nu_2 D r) ≤ C := by
  have := h.fintype
  obtain ⟨M, M0, q⟩ := c.polynomial_rings_ne_zero_of_matrix_abs_lem A
  obtain ⟨F, artinGaloisDef_144, ρ, e⟩ := MatrixLinearNs2372.PolynomialRingsNs244.prod_exists_lem_4 fun p : (Fin n ⊕ 𝒳) × Fin n => p.1.elim (fun i j => BinaryPolynomial D ℚ i j) (fun χ => χ.1 ᵥ* BinaryPolynomial D ℚ) p.2
  obtain ⟨C, -, w⟩ := norm_exists_of_cont_lem_2 (cont_eq_lem_180.comp ((cont_deriv_eq_lem_10 (D := D)).comp
    ((continuous_const (y := BinaryPolynomial D ℝ)).matrix_mulVec continuous_id))) (M * F)
  refine ⟨C, fun s u => ?_⟩
  have p : (0 : ℝ) < M * F := by positivity
  obtain ⟨t, t1⟩ : ∃ t : IsPolynomialRingsEqPred490 n ℤ, ‖((M * F : ℝ) • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t)) - s‖ ≤ M * F := ⟨fun j => ⌊s j / (M * F)⌋, (pi_norm_le_iff_of_nonneg p.le).2 fun j => by
    have a1 := (le_div_iff₀ p).1 (Int.floor_le (s j / (M * F)))
    have a2 := (div_lt_iff₀ p).1 (Int.lt_floor_add_one (s j / (M * F)))
    simp only [Pi.sub_apply, Pi.smul_apply, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Rat.cast_intCast, smul_eq_mul, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith⟩
  have e1 : submoduleDef_248 (fun i => ∑ j, ρ (.inl i, j) * t j) = (F : ℚ) • BinaryPolynomial D ℚ *ᵥ submoduleDef_248 t := funext fun i => by
    simp [submoduleDef_248, ← e, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have e2 : matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 fun i => ∑ j, ρ (.inl i, j) * t j) = (F : ℝ) • BinaryPolynomial D ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) := by
    rw [e1, ← matrix_linear_eq_zero_lem_510 (R := ℝ)]; exact funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, show mvpolyPolyMvpolyDef_106 ℝ (BinaryPolynomial D ℚ) *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = _ from matrix_linear_eq_of_matrix_lem_546 _ _]
  have m := e2.symm ▸ (G D ℝ 2).smul_mem F (log_sum_prod_exists_lem (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t)))
  obtain ⟨γ, g1, g2⟩ := q _ m
  refine ⟨⟨γ, g1⟩, ⟨_, Submodule.smul_mem _ _ m, g2, fun χ v => Eq.trans (congrArg complexAnalyticDef_42 ?_) (cont_eq_lem_68 (M * ∑ j, ρ (.inr ⟨χ, v⟩, j) * t j))⟩,
    _, log_sum_prod_exists_lem _, by rw [g2, val_mem_lem_20 u (log_sum_prod_exists_lem _), id, mulVec_sub, (polynomial_rings_exists_lem_626 u).2.2, add_sub_cancel, e2, smul_smul, mulVec_smul], w _ t1⟩
  rw [(fun y => funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, matrix_det_eq_lem_2] : ∀ y, mvpoly_poly_eq_lem_10 ((M : ℝ) • matrix_linear_prop_of_prime_lem_26 y) = (M : ℂ) • matrix_det_eq_lem_2 ℂ y), dotProduct_smul, matrix_linear_mem_lem_2164, e1,
    dotProduct_smul, dotProduct_mulVec, ← Rat.cast_intCast]
  simp [← e, dotProduct, submoduleDef_248, Finset.mul_sum, mul_assoc]

def polynomial_rings_eq_lem_48 {Λ : Subgroup Γ} (q : Γ ⧸ Λ) (B : MatrixLinearNs718 D μ₀) : MatrixLinearNs718 D μ₀ := matrix_linear_eq_lem_120 (matrixMatrixDef_14 (artinGaloisDef_1108 ℝ q.out.1)) B
def MatrixLinearNs92 (Λ : Subgroup Γ) (f : MatrixLinearNs718 D μ₀ → ℂ) : Prop := ∀ γ ∈ Λ, ∀ B ∈ mvpolyPolyDef_48 D μ₀, f (matrix_linear_eq_lem_120 (matrixMatrixDef_14 (artinGaloisDef_1108 ℝ γ.1)) B) = f B
def AbelianHeightsNs314 (E : MatrixLinearNs718 D μ₀ → ℂ) (B : MatrixLinearNs718 D μ₀) (p : ℤ) (f : MatrixLinearNs718 D μ₀ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a, IsMatrixLinearEqPred634 D μ₀ a → ‖f (matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B)‖ ≤ C * ‖E (matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B)‖ ^ p
def CoreArithmeticNs3798 (E : MatrixLinearNs718 D μ₀ → ℂ) (B : MatrixLinearNs718 D μ₀) (Λ : Subgroup Γ) (c : ℕ) : Prop := ∃ u : Γ ⧸ Λ → ℝ, Summable u ∧
  ∀ a, IsMatrixLinearEqPred634 D μ₀ a → ∀ γ : Γ, (‖E (matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B)‖ * ‖E (matrix_linear_eq_lem_120 (matrixMatrixDef_14 (a * artinGaloisDef_1108 ℝ γ.1)) B)‖) ^ c ≤ u γ
def IsMvpolyPolySubmoduleIffPred6 (E : MatrixLinearNs718 D μ₀ → ℂ) (B₀ : MatrixLinearNs718 D μ₀) (Λ : Subgroup Γ) (p : ℤ) (k : ℕ) (χ : IsPolynomialRingsEqPred490 n ℚ) : Submodule ℂ (MatrixLinearNs718 D μ₀ → ℂ) :=
  Submodule.span ℂ {f | ∃ χ', CoreArithmeticStepNs2 D μ₀ k χ' f ∧ CoreArithmeticNs3388 D χ' χ ∧ MatrixLinearNs92 Λ f ∧ AbelianHeightsNs314 E B₀ p f}
variable {Λ : Subgroup Γ} {c : ℕ} {𝒳 : Set (IsPolynomialRingsEqPred490 n ℚ)}
theorem CoreArithmeticStepNs2.core_arithmetic_eq_lem_90 (h : CoreArithmeticStepNs2 D μ₀ k χ f) (u : χ ∈ AddSubmonoid.closure 𝒳) : MatrixLinearNs92 (MatrixLinearNs596 D Γ 𝒳) f := fun γ ⟨s, v, e, w⟩ B m => by
  have : complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ mvpoly_poly_eq_lem_10 s) = 1 := by
    clear h
    induction u using AddSubmonoid.closure_induction with
    | mem χ u => exact w χ u
    | zero => simp [complexAnalyticDef_42, matrix_det_eq_lem_2, dotProduct]
    | add χ χ' _ _ u u' => rw [matrix_linear_eq_lem_1232, add_dotProduct, tensor_liouville_eq_lem_242, u, u', one_mul]
  rw [e, matrix_eq_lem_2578, h.index _ (matrix_linear_mem_lem_418 v) B m, this, one_mul]
theorem MatrixLinearNs92.polynomial_rings_eq_lem_48 (A : SchemesCurvesGaloisNs D μ₀ Γ) (h : MatrixLinearNs92 Λ f) (m : B ∈ mvpolyPolyDef_48 D μ₀) (γ : Γ) : f (polynomial_rings_eq_lem_48 (γ : Γ ⧸ Λ) B) = f (matrix_linear_eq_lem_120 (matrixMatrixDef_14 (artinGaloisDef_1108 ℝ γ.1)) B) := by
  obtain ⟨l, e⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  rw [PolynomialRingsNs8.polynomial_rings_eq_lem_48, e, Subgroup.coe_mul, matrix_eq_lem_940, matrix_eq_lem_156, ← submodule_eq_lem_418, h _ l.2 _ (matrix_linear_mem_lem_1334 (A.1 _ γ.2) m)]
variable (K : SchemesCurvesNs38 B₀ k₀ χ₀ E)
include K
theorem SchemesCurvesNs38.mvpoly_poly_eq_lem : IsMatrixLinearEqPred634 D μ₀ 1 := matrix_linear_mem_lem_1738 (D := D) (R := ℝ) ▸ K.polynomial_rings_eq_lem_90 (zero_mem _)
theorem SchemesCurvesNs38.nat_deg_exists_lem_2 (h : B ∈ mvpolyPolyDef_48 D μ₀) : ∃ a s g, MatrixLinearProductsNs B₀ B a s g := by
  obtain ⟨Ω, fb, w, d, -, -, -, l, l'⟩ := K.loc
  obtain ⟨-, -, u, v, e⟩ := l B h
  obtain ⟨R, r⟩ := l' _ u
  obtain ⟨a, s, g, ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩, -⟩ := r.self_of_nhds
  exact ⟨a, s, g * d B, p1, p2, by rw [det_mul]; exact mul_ne_zero core_arithmetic_ne_zero_lem_70 v, e.trans (by rw [matrix_linear_le_lem_512]; exact Matrix.mul_assoc _ g _)⟩
theorem SchemesCurvesNs38.val (h : MatrixLinearProductsNs B₀ B a s g) (q : CoreArithmeticStepNs2 D μ₀ k χ f) (u : IsMatrixLinearEqPred634 D μ₀ b) :
    ‖f (matrix_linear_eq_lem_120 (matrixMatrixDef_14 b) B)‖ = ‖complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ s)‖ * ‖g.det⁻¹‖ ^ k * ‖f (matrix_linear_eq_lem_120 (matrixMatrixDef_14 (a * b)) B₀)‖ := by
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, rfl⟩ := h
  obtain ⟨μ, m⟩ := matrix_linear_mem_lem_1334 (K.grp a b p1 u).1 K.fr
  have := q.wt _ ⟨_, K.matrix_linear_mem_lem_1902 p2 m⟩ g core_arithmetic_ne_zero_lem_70
  rw [q.index s p2 _ ⟨μ, m⟩] at this
  rw [matrix_det_ne_zero_lem_82, submodule_eq_lem_418, ← det_ne_zero_lem_128 u p2, ← submodule_eq_lem_418, submodule_eq_lem_418 (matrixMatrixDef_14 a), ← matrix_eq_lem_156, ← norm_pow, ← norm_mul, ← norm_mul, mul_right_comm, ← this,
    mul_assoc, ← mul_pow, mul_inv_cancel₀ core_arithmetic_ne_zero_lem_70, one_pow, mul_one]
theorem SchemesCurvesNs38.tensor_liouville_eq_lem (m : B ∈ mvpolyPolyDef_48 D μ₀) (u : IsMatrixLinearEqPred634 D μ₀ a) : 0 < ‖E (matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B)‖ := norm_pos_iff.2 (K.ne _ (matrix_linear_mem_lem_1334 u m))
theorem SchemesCurvesNs38.mvpoly_poly_eq_lem_4 (m : B ∈ mvpolyPolyDef_48 D μ₀) : ∃ a, IsMatrixLinearEqPred634 D μ₀ a ∧ ∀ k χ, ∃ κ : ℝ, 0 < κ ∧ ∀ f, CoreArithmeticStepNs2 D μ₀ k χ f → ∀ b, IsMatrixLinearEqPred634 D μ₀ b →
    ‖f (matrix_linear_eq_lem_120 (matrixMatrixDef_14 b) B)‖ = κ * ‖f (matrix_linear_eq_lem_120 (matrixMatrixDef_14 (a * b)) B₀)‖ :=
  let ⟨a, _, _, h⟩ := K.nat_deg_exists_lem_2 m
  ⟨a, h.1, fun _ _ => ⟨_, mul_pos (norm_pos_iff.2 (tensor_liouville_ne_zero_lem_10 _)) (pow_pos (norm_pos_iff.2 (inv_ne_zero h.2.2.1)) _), fun _ q _ => K.val h q⟩⟩
theorem SchemesCurvesNs38.mono (h : AbelianHeightsNs314 E B₀ p f) (u : p' ≤ p) : AbelianHeightsNs314 E B₀ p' f := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨C', C0, h⟩ := h
  obtain ⟨m, rfl⟩ := Int.le.dest u
  refine ⟨C' * max 1 C ^ m, by positivity, fun a v => (h a v).trans ?_⟩
  obtain ⟨s, -, q, -⟩ := d a v
  have e := K.tensor_liouville_eq_lem K.fr v
  have : ‖E (matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B₀)‖ ≤ max 1 C := (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right
    (((le_self_pow₀ w N.succ_ne_zero).trans (le_mul_of_one_le_left (by positivity) (abs_le_lem_1016 _))).trans q)
  rw [zpow_add₀ e.ne', zpow_natCast, mul_comm (_ ^ p'), mul_assoc]
  gcongr
theorem SchemesCurvesNs38.IsMvpolyPolyCardExistsPred10 (h : MatrixLinearNs1644 B₀ k χ f) : ∀ᶠ m : ℕ in atTop, AbelianHeightsNs314 E B₀ (-m) f := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨q, C', N', h⟩ := h
  refine (eventually_ge_atTop ((N + 1) * N')).mono fun m u => K.mono (p := -((N + 1) * N' : ℕ)) ⟨|C'| * |C| ^ N', by positivity,
    fun a v => ?_⟩ (by omega)
  obtain ⟨s, w, r, -⟩ := d a v
  have e := K.tensor_liouville_eq_lem K.fr v
  have := h _ (K.grp _ _ v (K.polynomial_rings_eq_lem_90 w)).1
  rw [matrix_eq_lem_156, ← submodule_eq_lem_418, matrix_eq_lem_2578, q.index _ (matrix_linear_mem_lem_418 w) _ (matrix_linear_mem_lem_1334 v K.fr), norm_mul, exp_norm_eq_lem_12,
    show (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ mvpoly_poly_eq_lem_10 s).im = 0 by simp [dotProduct, matrix_det_eq_lem_2, mvpoly_poly_eq_lem_10]] at this
  have z := abs_le_lem_1016 (a * nu_2 D s)
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), pow_mul]
  refine (mul_le_mul_of_nonneg_right ((le_of_eq (by simp)).trans (this.trans (mul_le_mul_of_nonneg_right (le_abs_self C')
    (by positivity)))) (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (r.trans (le_abs_self C)) _) (abs_nonneg _)
theorem SchemesCurvesNs38.matrix_linear_le_lem_2338 (A : SchemesCurvesGaloisNs D μ₀ Γ) (h : 𝒳.Finite) : ∃ c, ∀ B ∈ mvpolyPolyDef_48 D μ₀, CoreArithmeticNs3798 E B (MatrixLinearNs596 D Γ 𝒳) c := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨R, r⟩ := K.IsAbsPropPred42 A h
  obtain ⟨m, hm⟩ := CoreArithmeticNs192.MatrixLinearNs1270.matrix_linear_eq_of_inj_abs_lem (fun (γ : Γ) (p : Fin n × Fin n) => γ.1.1 p.1 p.2)
    (fun _ _ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))) (fun γ => matrix_linear_le_lem_4 (artinGaloisDef_1108 ℝ γ.1)) 1 1
    (fun γ => abs_le_lem_1016 _) fun γ p => by simpa using core_arithmetic_le_lem_4752 (artinGaloisDef_1108 ℝ γ.1) p.1 p.2
  refine ⟨(N + 1) * m, fun B u => ?_⟩
  obtain ⟨a₁, a1, t⟩ := K.mvpoly_poly_eq_lem_4 u
  obtain ⟨κ, h_ne_zero_hyp_520, t⟩ := t k₀ χ₀
  refine ⟨_, (hm.hasSum.tsum_fiberwise (QuotientGroup.mk (s := MatrixLinearNs596 D Γ 𝒳))).summable.mul_left (((κ * κ) ^ (N + 1) * (C * C * R)) ^ m),
    fun a v γ => ?_⟩
  have v1 := (K.grp _ _ a1 v).1
  have v' := (K.grp _ _ v (A.1 _ γ.2)).1
  have v2 := (K.grp _ _ a1 v').1
  obtain ⟨s, w, -, q⟩ := d _ v1
  obtain ⟨s', w', q', -⟩ := d _ v2
  obtain ⟨l, l1, ρ, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := r _ (add_mem (neg_mem w) w')
  have cm : nu_2 D s * artinGaloisDef_1108 ℝ γ.1 = artinGaloisDef_1108 ℝ γ.1 * nu_2 D s := by
    rw [nu_2, mul_add, add_mul, (A.1 _ γ.2).2.1, (A.1 _ γ.2).2.2.1 s w, mul_one, one_mul]
  have e : artinGaloisDef_1108 ℝ (γ * l).1 = (a₁ * a * nu_2 D s)⁻¹ * (a₁ * (a * artinGaloisDef_1108 ℝ γ.1) * nu_2 D s') * nu_2 D ρ := by
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left (a₁ * a * nu_2 D s) (artinGaloisDef_1108 ℝ (γ * l).1) (K.grp _ _ v1 (K.polynomial_rings_eq_lem_90 w)).1.1.isUnit,
      Subgroup.coe_mul, matrix_eq_lem_940, core_arithmetic_le_lem_1308, ← val_mem_lem_20 (neg_mem w) w', mul_assoc (a₁ * a), ← mul_assoc (nu_2 D s), cm]
    simp only [mul_assoc, ← mul_assoc (nu_2 D s), core_arithmetic_eq_lem_12408 w, one_mul]
  have z := fun a : CoreArithmeticNs1920 n ℝ => zero_le_one.trans (abs_le_lem_1016 a)
  have e1 := e ▸ (core_arithmetic_le_lem_6694 _ _).trans (mul_le_mul (core_arithmetic_le_lem_6694 _ _) core_arithmetic_le_lem_2090 (z _) (mul_nonneg (z _) (z _)))
  have MatrixLinearNs1918 := (z _).trans core_arithmetic_le_lem_2090
  have C0 := le_trans (mul_nonneg (z _) (by positivity)) q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hm.subtype _).le_tsum ⟨γ * l, QuotientGroup.mk_mul_of_mem γ l1⟩ fun _ _ =>
    pow_nonneg (inv_nonneg.2 (z _)) _) (by positivity))
  rw [pow_mul, Function.comp_apply, ← mul_pow, t E K.sec _ v, t E K.sec _ v', mul_mul_mul_comm, mul_pow, mul_assoc]
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) m
  rw [← div_eq_mul_inv, le_div_iff₀ (one_pos.trans_le (abs_le_lem_1016 _)), mul_pow]
  exact (mul_le_mul_of_nonneg_left e1 (by positivity)).trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul q q' (mul_nonneg (z _) (by positivity)) C0) MatrixLinearNs1918))
theorem SchemesCurvesNs38.matrix_linear_eq_of_sum_lem_12 (A : SchemesCurvesGaloisNs D μ₀ Γ) (S : CoreArithmeticNs3798 E B₀ Λ c) (q : CoreArithmeticStepNs2 D μ₀ k χ f) (i : MatrixLinearNs92 Λ f) (h : AbelianHeightsNs314 E B₀ (2 * c) f) :
    IsForm D μ₀ Γ k χ (fun B => ∑' q : Γ ⧸ Λ, f (polynomial_rings_eq_lem_48 q B)) ∧ ∀ B ∈ mvpolyPolyDef_48 D μ₀, Summable fun q : Γ ⧸ Λ => f (polynomial_rings_eq_lem_48 q B) := by
  obtain ⟨u, hu, S⟩ := S
  have o : ∀ q : Γ ⧸ Λ, IsMatrixLinearEqPred634 D μ₀ (artinGaloisDef_1108 ℝ q.out.1) := fun q => A.1 _ q.out.2
  replace S : ∀ a, IsMatrixLinearEqPred634 D μ₀ a → ∀ q : Γ ⧸ Λ, (‖E (matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B₀)‖ * ‖E (matrix_linear_eq_lem_120 (matrixMatrixDef_14 (a * artinGaloisDef_1108 ℝ q.out.1)) B₀)‖) ^ c ≤ u q :=
    fun a v q => by simpa only [QuotientGroup.out_eq'] using S a v q.out
  obtain ⟨C, C0, h1⟩ := K.mono h (p' := c) (by omega)
  have matrix_linear_mem_of_norm_lem_8 : ∀ {B a s g} {κ r : ℝ}, MatrixLinearProductsNs B₀ B a s g → ‖complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ s)‖ * ‖g.det⁻¹‖ ^ k ≤ κ → 0 < r → r ≤ ‖E (matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B₀)‖ →
      ∀ q : Γ ⧸ Λ, ‖f (polynomial_rings_eq_lem_48 q B)‖ ≤ κ * (C * (u q / r ^ c)) := fun {B a s g κ r} P v abelianHeightsDef_526 w t => by
    rw [polynomial_rings_eq_lem_48, K.val P q (o t)]
    refine mul_le_mul v ((h1 _ (K.grp _ _ P.1 (o t)).1).trans (mul_le_mul_of_nonneg_left ?_ C0)) (norm_nonneg _) (le_trans (by positivity) v)
    rw [zpow_natCast, le_div_iff₀' (by positivity), ← mul_pow]
    exact le_trans (by gcongr) (S a P.1 t)
  have mvpoly_poly_ideal_mem_lem_34 : ∀ κ r : ℝ, Summable fun q => κ * (C * (u q / r ^ c)) := fun κ r => ((hu.div_const _).mul_left _).mul_left _
  have wt : ∀ B ∈ mvpolyPolyDef_48 D μ₀, ∀ g : CoreArithmeticNs1920 _ ℂ, g.det ≠ 0 → (∑' t : Γ ⧸ Λ, f (polynomial_rings_eq_lem_48 t (coreArithmeticDef_2634 B g))) * g.det ^ k = ∑' t : Γ ⧸ Λ, f (polynomial_rings_eq_lem_48 t B) :=
    fun B m g d => tsum_mul_right.symm.trans (tsum_congr fun t => by rw [polynomial_rings_eq_lem_48, matrix_det_ne_zero_lem_82, q.wt _ (matrix_linear_mem_lem_1334 (o t) m) g d, polynomial_rings_eq_lem_48])
  have F : CoreArithmeticStepNs2 D μ₀ k χ fun B => ∑' q : Γ ⧸ Λ, f (polynomial_rings_eq_lem_48 q B) := ⟨?_, wt, fun s v B m => (tsum_congr fun t => by
    rw [polynomial_rings_eq_lem_48, submodule_eq_lem_418, ← det_ne_zero_lem_128 (o t) v, ← submodule_eq_lem_418, q.index s v _ (matrix_linear_mem_lem_1334 (o t) m), polynomial_rings_eq_lem_48]).trans tsum_mul_left⟩
  · have core_arithmetic_iff_lem_206 : ∀ δ : Γ, ∀ B ∈ mvpolyPolyDef_48 D μ₀, ∑' t : Γ ⧸ Λ, f (polynomial_rings_eq_lem_48 t (matrix_linear_eq_lem_120 (matrixMatrixDef_14 (artinGaloisDef_1108 ℝ δ.1)) B)) = ∑' t : Γ ⧸ Λ, f (polynomial_rings_eq_lem_48 t B) := fun δ B m =>
      (tsum_congr fun t => by
        rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, i.polynomial_rings_eq_lem_48 A m, smul_eq_mul, Subgroup.coe_mul, matrix_eq_lem_940, matrix_eq_lem_156, ← submodule_eq_lem_418, polynomial_rings_eq_lem_48]
        ).trans ((MulAction.toPerm δ).tsum_eq fun t : Γ ⧸ Λ => f (polynomial_rings_eq_lem_48 t B))
    refine ⟨⟨F.holo, fun μ B m => wt B ⟨μ, m⟩, fun γ v μ B m => by rw [← core_arithmetic_iff_lem_206 ⟨γ, v⟩ B ⟨μ, m⟩, matrix_eq_lem_1366]; rfl,
      fun s v μ B m => F.index s v B ⟨μ, m⟩, fun μ B m => ?_⟩, fun B m => ?_⟩
    · obtain ⟨a₁, a1, t⟩ := K.mvpoly_poly_eq_lem_4 ⟨μ, m⟩
      obtain ⟨κ, h_ne_zero_hyp_520, t⟩ := t k χ
      obtain ⟨C', C1, h2⟩ := h
      obtain ⟨Z, -, z⟩ := K.mono (f := E) (p := 1) (p' := 0) ⟨1, zero_le_one, fun _ _ => by simp⟩ zero_le_one
      refine ⟨κ * ∑' t, C' * (2 ^ c * u t), fun b v => (t _ F b v).trans_le (mul_le_mul_of_nonneg_left ?_ h_ne_zero_hyp_520.le)⟩
      have v := (K.grp _ _ a1 v).1
      generalize a₁ * b = a at v
      have v' := fun γ : Γ => (K.grp _ _ v (A.1 _ γ.2)).1
      have matrix_det_ne_zero_of_lin_indep_lem_4 : BddAbove (range fun γ : Γ => ‖E (matrix_linear_eq_lem_120 (matrixMatrixDef_14 (a * artinGaloisDef_1108 ℝ γ.1)) B₀)‖) := ⟨Z, forall_mem_range.2 fun γ => by simpa using z _ (v' γ)⟩
      obtain ⟨δ, hδ⟩ := exists_lt_of_lt_ciSup (half_lt_self ((K.tensor_liouville_eq_lem K.fr (v' 1)).trans_le (le_ciSup matrix_det_ne_zero_of_lin_indep_lem_4 1)))
      rw [← core_arithmetic_iff_lem_206 δ _ (matrix_linear_mem_lem_1334 v K.fr)]
      refine tsum_of_norm_bounded ((hu.mul_left _).mul_left _).hasSum fun t => ?_
      have := le_ciSup matrix_det_ne_zero_of_lin_indep_lem_4 (δ * t.out)
      rw [Subgroup.coe_mul, matrix_eq_lem_940, ← mul_assoc] at this
      rw [polynomial_rings_eq_lem_48, submodule_eq_lem_418 (matrixMatrixDef_14 a), ← matrix_eq_lem_156, submodule_eq_lem_418, ← matrix_eq_lem_156]
      refine (h2 _ (K.grp _ _ (v' δ) (o t)).1).trans (mul_le_mul_of_nonneg_left (le_trans ?_
        (mul_le_mul_of_nonneg_left (S _ (v' δ) t) (by positivity))) C1)
      rw [_root_.zpow_mul, zpow_natCast, ← mul_pow, zpow_two, ← mul_assoc]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) c
    · obtain ⟨a, s, g, P⟩ := K.nat_deg_exists_lem_2 m
      exact (mvpoly_poly_ideal_mem_lem_34 _ _).of_norm_bounded (matrix_linear_mem_of_norm_lem_8 P le_rfl (K.tensor_liouville_eq_lem K.fr P.1) le_rfl)
  obtain ⟨Ω, fb, w, d, op, artinGaloisDef_1592, mp, l, l'⟩ := K.loc
  have matrix_linear_eq_lem_6810 : ∀ x ∈ Ω, AnalyticAt ℂ (fun y => ∑' t : Γ ⧸ Λ, f (polynomial_rings_eq_lem_48 t (fb y))) x := fun x m => by
    obtain ⟨R, r⟩ := l' x m
    have b : ∀ χ k, ∃ κ : ℝ, 0 < κ ∧ ∀ (s : IsPolynomialRingsEqPred490 n ℂ) (δ : ℂ), ‖s‖ ≤ R → ‖δ‖ ≤ R → ‖complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ s)‖ * ‖δ‖ ^ k ≤ κ := fun χ k =>
      (norm_exists_of_cont_lem_2 (φ := fun p : IsPolynomialRingsEqPred490 n ℂ × ℂ => ‖complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ p.1)‖ * ‖p.2‖ ^ k) (by unfold complexAnalyticDef_42 dotProduct; fun_prop) R).imp fun κ v =>
        ⟨v.1, fun s δ a b => v.2 (s, δ) (max_le a b)⟩
    obtain ⟨κ, -, mvpoly_poly_eq_lem_1986⟩ := b χ k
    obtain ⟨inf_place_fld_8, h_ne_zero_hyp_520, polynomial_rings_eq_lem_4406⟩ := b χ₀ k₀
    have e0 := norm_pos_iff.2 (K.ne _ (mp m))
    have ev := ((K.sec.holo.continuousOn.comp (fun y _ => (artinGaloisDef_1592 y).continuousAt.continuousWithinAt) mp).continuousAt
      (op.mem_nhds m)).norm.eventually_const_lt (half_lt_self e0)
    refine MatrixLinearNs642.MatrixLinearNs844.sum_eq_of_diff_on_diff_lem_4 (fun t => ((q.holo.comp (fun y _ => ((matrix_linear_eq_of_matrix_lem_658 _ _).comp (artinGaloisDef_1592 y)).analyticWithinAt) fun y v =>
      matrix_linear_mem_lem_1334 (o t) (mp v)).differentiableOn.mono fun y v => v.1)) (inter_mem (op.mem_nhds m) (r.and ev)) (mvpoly_poly_ideal_mem_lem_34 κ (‖E (fb x)‖ / 2 / inf_place_fld_8))
      fun t y ⟨_, ⟨a, s, g, P, p1, p2⟩, v⟩ => matrix_linear_mem_of_norm_lem_8 P (mvpoly_poly_eq_lem_1986 _ _ p1 p2) (by positivity) ?_ t
    have := K.val P K.sec K.mvpoly_poly_eq_lem
    rw [matrix_eq_lem_608, submodule_eq_lem_66, mul_one] at this
    exact (div_le_iff₀' h_ne_zero_hyp_520).2 (v.le.trans (this.trans_le (mul_le_mul_of_nonneg_right (polynomial_rings_eq_lem_4406 _ _ p1 p2) (norm_nonneg _))))
  refine AnalyticOn.congr (f := fun B => (∑' t : Γ ⧸ Λ, f (polynomial_rings_eq_lem_48 t (fb (w B)))) / (d B).det ^ k) (fun B m => ?_) fun B m => ?_
  · obtain ⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090, -⟩ := l B m
    exact (((matrix_linear_eq_lem_6810 _ core_arithmetic_le_lem_1308).comp l1).div (sqrtNormIntegralDef.pow k) (pow_ne_zero _ core_arithmetic_le_lem_2090)).analyticWithinAt
  · obtain ⟨-, -, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090, core_arithmetic_le_lem_6338⟩ := l B m
    exact eq_div_of_mul_eq (pow_ne_zero _ core_arithmetic_le_lem_2090) (by rw [← wt _ (mp core_arithmetic_le_lem_1308) _ core_arithmetic_le_lem_2090, ← core_arithmetic_le_lem_6338])
theorem SchemesCurvesNs38.sumDef_340 (A : SchemesCurvesGaloisNs D μ₀ Γ) (S : CoreArithmeticNs3798 E B₀ Λ c) (h : f ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ Λ (2 * c) k χ) :
    ∃ F ∈ MatrixLinearNs20 D μ₀ Γ k χ, ∀ B ∈ mvpolyPolyDef_48 D μ₀, HasSum (fun q : Γ ⧸ Λ => f (polynomial_rings_eq_lem_48 q B)) (F B) := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨χ', q, a, i, b⟩ := h
    exact ⟨_, Submodule.subset_span ⟨χ', (K.matrix_linear_eq_of_sum_lem_12 A S q i b).1, a⟩, fun B m => ((K.matrix_linear_eq_of_sum_lem_12 A S q i b).2 B m).hasSum⟩
  | zero => exact ⟨0, zero_mem _, fun _ _ => hasSum_zero⟩
  | add f f' _ _ h h' =>
    obtain ⟨F, u, v⟩ := h
    obtain ⟨F', u', v'⟩ := h'
    exact ⟨_, add_mem u u', fun B m => (v B m).add (v' B m)⟩
  | smul z f _ h =>
    obtain ⟨F, u, v⟩ := h
    exact ⟨_, Submodule.smul_mem _ z u, fun B m => (v B m).mul_left z⟩
theorem SchemesCurvesNs38.artin_galois_eq_lem_6384 (h : f ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ Λ p k χ) (h' : f' ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ Λ p' k' χ') : f * f' ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ Λ (p + p') (k + k') (χ + χ') := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul h h'))
  rintro _ ⟨f, ⟨ψ, q, a, i, C, C0, b⟩, f', ⟨ψ', q', a', i', C', C1, b'⟩, rfl⟩
  refine ⟨_, q.mul q', fun x v => by rw [add_dotProduct, add_dotProduct, a x v, a' x v],
    fun γ v B m => congrArg₂ (· * ·) (i γ v B m) (i' γ v B m), C * C', by positivity, fun t v => ?_⟩
  rw [zpow_add₀ (K.tensor_liouville_eq_lem K.fr v).ne', mul_mul_mul_comm]
  exact (norm_mul _ _).trans_le (mul_le_mul (b t v) (b' t v) (norm_nonneg _) (by positivity))
theorem SchemesCurvesNs38.artin_galois_eq_lem_2814 (h : f ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ Λ p k χ) (u : p' ≤ p) : f ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ Λ p' k χ :=
  Submodule.span_mono (by rintro _ ⟨ψ, q, a, i, b⟩; exact ⟨ψ, q, a, i, K.mono b u⟩) h
theorem SchemesCurvesNs38.matrix_linear_mem_lem_12 : 1 ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ Λ 0 0 0 :=
  Submodule.subset_span ⟨0, .c 1, fun _ _ => rfl, fun _ _ _ _ => rfl, 1, zero_le_one, fun _ _ => by simp⟩
theorem SchemesCurvesNs38.abs_eventually_lem_26 (h : f ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ Λ p k χ) (j : ℕ) : f ^ j ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ Λ (j * p) (j * k) (j • χ) := by
  induction j with
  | zero => simpa using K.matrix_linear_mem_lem_12
  | succ j ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul, succ_nsmul] using K.artin_galois_eq_lem_6384 ih h
theorem SchemesCurvesNs38.matrix_linear_mem_lem_1870 (h : MatrixLinearNs1644 B₀ k χ f) (u : χ ∈ AddSubmonoid.closure 𝒳) (v : CoreArithmeticNs3388 D χ χ') :
    ∀ᶠ m : ℕ in atTop, f ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ (MatrixLinearNs596 D Γ 𝒳) (-m) k χ' := (K.IsMvpolyPolyCardExistsPred10 h).mono fun _ w => Submodule.subset_span ⟨χ, h.1, v, h.1.core_arithmetic_eq_lem_90 u, w⟩
theorem SchemesCurvesNs38.mvpolyPolyDef_420 (u : χ₀ ∈ 𝒳) (h : f ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ (MatrixLinearNs596 D Γ 𝒳) p k χ) {m : ℕ} (v : 2 * c ≤ p + m) (j : ℕ) :
    (f * E ^ m) ^ (j + 1) ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ (MatrixLinearNs596 D Γ 𝒳) (2 * c) ((j + 1) * (k + m * k₀)) ((j + 1) • (χ + m • χ₀)) :=
  K.artin_galois_eq_lem_2814 (K.abs_eventually_lem_26 (K.artin_galois_eq_lem_6384 h (K.abs_eventually_lem_26 (p := 1) (Submodule.subset_span ⟨χ₀, K.sec, fun _ _ => rfl, K.sec.core_arithmetic_eq_lem_90 (AddSubmonoid.subset_closure u),
    1, zero_le_one, fun _ _ => by simp⟩) m)) _) (by push_cast; nlinarith)
theorem SchemesCurvesNs38.convexMeasureDef_212 (h : f ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ Λ p k χ) (m : B ∈ mvpolyPolyDef_48 D μ₀) : MatrixLinearNs92 Λ f ∧ AbelianHeightsNs314 E B p f := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨ψ, q, -, i, C, C0, b⟩ := h
    obtain ⟨a, a1, t⟩ := K.mvpoly_poly_eq_lem_4 m
    obtain ⟨κ, h_ne_zero_hyp_520, t1⟩ := t k ψ
    obtain ⟨κ', h_mem_hyp_2270, t2⟩ := t k₀ χ₀
    refine ⟨i, κ * C / κ' ^ p, by positivity, fun z v => ?_⟩
    rw [t1 f q z v, t2 E K.sec z v, mul_zpow, ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (b _ (K.grp _ _ a1 v).1) h_ne_zero_hyp_520.le
  | zero => exact ⟨fun _ _ _ _ => rfl, 0, le_rfl, fun _ _ => by simp⟩
  | add f f' _ _ h h' =>
    obtain ⟨i, C, C0, b⟩ := h
    obtain ⟨i', C', C1, b'⟩ := h'
    exact ⟨fun γ v B m => congrArg₂ (· + ·) (i γ v B m) (i' γ v B m), C + C', by positivity, fun z v =>
      (norm_add_le _ _).trans ((add_le_add (b z v) (b' z v)).trans_eq (add_mul _ _ _).symm)⟩
  | smul z f _ h =>
    obtain ⟨i, C, C0, b⟩ := h
    exact ⟨fun γ v B m => congrArg (z * ·) (i γ v B m), ‖z‖ * C, by positivity, fun t v =>
      (norm_mul _ _).trans_le ((mul_le_mul_of_nonneg_left (b t v) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)⟩
variable (A : SchemesCurvesGaloisNs D μ₀ Γ)
include A
omit K in
theorem matrix_linear_exists_lem_1504 (y : IsFrame D μ₀ μ B) (q : Γ ⧸ Λ) : ∃ μ', IsFrame D μ₀ μ' (polynomial_rings_eq_lem_48 q B) ∧ μ = artinGaloisDef_1108 ℂ q.out.1 *ᵥ μ' ∧ μ' = artinGaloisDef_1108 ℂ q.out.1⁻¹ *ᵥ μ := by
  obtain ⟨μ', e, v⟩ := matrix_linear_mem_lem_1144 (a := artinGaloisDef_1108 ℝ q.out.1) (A.1 _ q.out.2) y
  rw [matrix_eq_lem_1366] at e
  exact ⟨μ', v, e, by rw [e, mulVec_mulVec, (matrix_linear_eq_lem_8980 _).2, one_mulVec]⟩
theorem SchemesCurvesNs38.submodule_mem_lem_6 {W} (h : MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (IsNormAbsExistsPred8 D μ₀) W) (e : OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) W = W) :
    MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) W := by
  refine CoreArithmeticNs192.PolynomialRingsNs1144.linear_recurrence_iff_lem_94.2 ⟨(CoreArithmeticNs192.PolynomialRingsNs1144.linear_recurrence_iff_lem_94.1 h).1, fun μ u z => ?_⟩
  obtain ⟨F, ⟨k, σ, f, p, q⟩, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (CoreArithmeticNs192.PolynomialRingsNs1144.linear_recurrence_iff_lem_94.1 h).2 μ u z
  obtain ⟨B, y⟩ := K.ex μ u
  replace polynomial_rings_eq_lem_4406 := mt (q μ B y).2 polynomial_rings_eq_lem_4406
  obtain ⟨χ₁, o⟩ := Finset.nonempty_of_sum_ne_zero polynomial_rings_eq_lem_4406
  obtain ⟨c, S⟩ := K.matrix_linear_le_lem_2338 A (σ.finite_toSet.insert χ₀)
  obtain ⟨μ₁, y₁⟩ := K.fr
  obtain ⟨m, g⟩ := ((σ.eventually_all).2 fun χ v => K.matrix_linear_mem_lem_1870 (Γ := Γ) (𝒳 := insert χ₀ σ) ⟨matrix_linear_eq_lem_4790 (p χ v).1, (p χ v).1.submodule_mem_lem_284 μ₁ B₀ y₁⟩
    (AddSubmonoid.subset_closure (.inr v)) ((p χ v).2 χ₁ o)).exists
  have G := K.mvpolyPolyDef_420 (c := c) (m := 2 * c + m) (mem_insert _ _) (sum_mem g) (by omega)
  choose Φ a1 a2 using fun j => K.sumDef_340 A (S _ K.fr) (G j)
  obtain ⟨j, ne⟩ : ∃ j, Φ j B ≠ 0 := by_contra fun c => by
    have := matrix_linear_eq_zero_of_norm_sum_lem (z' := fun i : Empty => i.elim) (by simpa only [zero_add, pow_one] using (a2 0 B ⟨μ, y⟩).summable.norm) .of_finite
      (fun j => (a2 j B ⟨μ, y⟩).tsum_eq.trans ((not_not.1 fun v => c ⟨j, v⟩).trans tsum_empty.symm)) (1 : Γ) fun i => i.elim
    have i := (K.convexMeasureDef_212 (G 0) K.fr).1.polynomial_rings_eq_lem_48 A ⟨μ, y⟩ 1
    rw [zero_add, pow_one, this, Subgroup.coe_one, matrix_eq_lem_1670, matrix_eq_lem_608, submodule_eq_lem_66, Pi.mul_apply, Finset.sum_apply] at i
    exact mul_ne_zero polynomial_rings_eq_lem_4406 (pow_ne_zero _ (K.ne B ⟨μ, y⟩)) i.symm
  obtain ⟨Ψ, c1, c2⟩ := K.forms (a1 j)
  refine ⟨Ψ, c1, mt (c2 μ B y).1 ne, fun μ' u' => ?_⟩
  obtain ⟨B', y'⟩ := K.ex μ' ((CoreArithmeticNs192.PolynomialRingsNs1144.linear_recurrence_iff_lem_94.1 h).1 u')
  refine (c2 μ' B' y').2 ((a2 j B' ⟨μ', y'⟩).tsum_eq.symm.trans ((tsum_congr fun t => ?_).trans tsum_zero))
  obtain ⟨μ'', v, -, w⟩ := matrix_linear_exists_lem_1504 A y' t
  rw [Pi.pow_apply, Pi.mul_apply, Finset.sum_apply, (q _ _ v).1 (polynomial_rings_eq_lem_3516 _ (e.le ⟨μ', u', _, inv_mem t.out.2, 0, zero_mem _, by
    rw [sum_eq_zero_lem_176, add_zero, mul_one]; exact w⟩)), zero_mul, zero_pow j.succ_ne_zero]
theorem SchemesCurvesNs38.matrix_linear_eq_zero_of_det_lem : ∃ 𝒳 : Set (IsPolynomialRingsEqPred490 n ℚ), 𝒳.Finite ∧ χ₀ ∈ 𝒳 ∧ ∀ μ μ' B B', IsFrame D μ₀ μ B → IsFrame D μ₀ μ' B' → ¬ Eqv D Γ μ' μ →
    ∃ p χ h R, h ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ (MatrixLinearNs596 D Γ 𝒳) p 0 χ ∧ R ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ (MatrixLinearNs596 D Γ 𝒳) p 0 χ ∧ h B ≠ 0 ∧ h B' = 0 ∧ ArtinGaloisMemNs R := by
  obtain ⟨M, M0, polynomial_rings_ne_zero_of_matrix_abs_lem⟩ := K.polynomial_rings_ne_zero_of_matrix_abs_lem A
  obtain ⟨l, hl⟩ := D.u.subtype.exists_leftInverse_of_injective D.u.ker_subtype
  obtain ⟨π, h_step_hyp_35446, h_eq_hyp_3556⟩ : ∃ π : CoreArithmeticNs1920 n ℚ, (∀ x, π *ᵥ x ∈ D.u) ∧ ∀ x ∈ D.u, π *ᵥ x = x := ⟨LinearMap.toMatrix' (D.u.subtype ∘ₗ l), fun x => by
    rw [← toLin'_apply, toLin'_toMatrix']; exact (l x).2, fun x v => by
    rw [← toLin'_apply, toLin'_toMatrix']; exact congrArg Subtype.val (LinearMap.congr_fun hl ⟨x, v⟩)⟩
  refine ⟨insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j), (finite_range _).insert _, mem_insert _ _, fun μ μ' B B' y y' ne => ?_⟩
  by_cases e : ∀ s ∈ G D ℂ 2, μ ≠ nu_2 D s *ᵥ μ'
  · obtain ⟨f, f1, f2⟩ := K.sep μ μ' B B' y y' e
    obtain ⟨m, g⟩ := (K.matrix_linear_mem_lem_1870 (Γ := Γ) f1 (zero_mem _) fun _ _ => rfl).exists
    have o := K.artin_galois_eq_lem_2814 (K.matrix_linear_mem_lem_12 (Λ := MatrixLinearNs596 D Γ (insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j)))) (p' := -m) (by omega)
    exact ⟨_, _, f - f B' • 1, 1, sub_mem g (Submodule.smul_mem _ _ o), o, by simpa [sub_eq_zero] using f2, by simp, fun _ _ => one_ne_zero⟩
  push Not at e
  obtain ⟨s, u, rfl⟩ := e
  obtain ⟨i, hi⟩ : ∃ i, complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ (fun j => ((M : ℚ)⁻¹ • (1 - π)) i j) ⬝ᵥ s) ≠ 1 := by_contra fun c => by
    push Not at c
    choose z hz using fun i => exp_eq_one_iff.1 (c i)
    have u' : mvpolyPolyMvpolyDef_106 ℂ π *ᵥ s ∈ OptimalSubvarieties.submoduleDef_192 ℂ (D.u : Set (IsPolynomialRingsEqPred490 n ℚ)) := matrix_linear_mem_of_submodule_lem_112.2 fun φ => matrix_linear_eq_zero_lem_1356 φ π s ▸ h_step_hyp_35446 _
    have e : mvpoly_poly_eq_lem_10 ((M : ℝ) • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 z)) + mvpolyPolyMvpolyDef_106 ℂ π *ᵥ s = s := funext fun i => by
      have := mul_left_cancel₀ two_pi_I_ne_zero ((hz i).trans (mul_comm _ _))
      have MatrixLinearNs328 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
      simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, ← this, matrix_det_eq_lem_2, dotProduct, mulVec, mvpolyPolyMvpolyDef_106, one_apply, apply_ite (Rat.cast : ℚ → ℂ), mul_assoc, ← Finset.mul_sum,
        sub_mul, MatrixLinearNs328]
    have m : mvpoly_poly_eq_lem_10 ((M : ℝ) • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 z)) ∈ G D ℂ 2 := eq_sub_of_add_eq e ▸ sub_mem u (submodule_mem_lem_122 u')
    obtain ⟨γ, g1, g2⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem z (((G D ℝ 2).smul_mem_iff (Nat.cast_ne_zero.2 M0.ne')).1 (funext fun i => ofReal_injective (by
      have := congrFun (submodule_iff_lem_66.1 m) i
      rw [← matrix_eq_lem_550 ofRealHom, show ofRealHom.mapMatrix _ *ᵥ _ = _ from (matrix_linear_eq_of_matrix_lem_1158 _ _).symm] at this
      exact this.trans (by simp [mvpoly_poly_eq_lem_10]))))
    exact ne ⟨γ, g1, _, u', by rw [show γ.1.map _ = _ from (matrix_eq_lem_1366 γ).symm, g2, matrix_eq_lem_2578, ← nu_2, val_mem_lem_20 m (submodule_mem_lem_122 u'), e]⟩
  obtain ⟨m, f, f', f1, f2, n1, polynomial_rings_not_lem_24⟩ := K.ind fun j => ((M : ℚ)⁻¹ • (1 - π)) i j
  have c0 := AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (mem_insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j))) m
  obtain ⟨p, g1, g2⟩ := ((K.matrix_linear_mem_lem_1870 (Γ := Γ) (χ' := m • χ₀) f1 (add_mem (AddSubmonoid.subset_closure (.inr ⟨i, rfl⟩)) c0) fun x v => by
    rw [add_dotProduct, add_eq_right]
    show (((M : ℚ)⁻¹ • (1 - π)) *ᵥ x) i = 0
    rw [smul_mulVec, sub_mulVec, one_mulVec, h_eq_hyp_3556 x v, sub_self, smul_zero]; rfl).and (K.matrix_linear_mem_lem_1870 f2 c0 fun _ _ => rfl)).exists
  have z := matrix_det_ne_zero_lem_24 (matrix_linear_eq_lem_2722 u) (det_ne_zero_lem_62 u) y'.1 y
  obtain ⟨g, d, rfl⟩ := K.two _ _ _ z y'
  have abelianHeightsDef_260 := (f1.1.wt _ ⟨_, z⟩ g d).trans (f1.1.index s u B ⟨_, y⟩)
  have complexAnalyticDef_38 := (f2.1.wt _ ⟨_, z⟩ g d).trans (f2.1.index s u B ⟨_, y⟩)
  rw [pow_zero, mul_one] at abelianHeightsDef_260 complexAnalyticDef_38
  refine ⟨_, _, f' _ • f - f _ • f', f', sub_mem (Submodule.smul_mem _ _ g1) (Submodule.smul_mem _ _ g2), g2, fun c => hi ?_,
    sub_eq_zero.2 (mul_comm _ _), polynomial_rings_not_lem_24⟩
  rw [abelianHeightsDef_260, complexAnalyticDef_38, matrix_linear_eq_lem_1232, add_dotProduct, tensor_liouville_eq_lem_242] at c
  refine mul_right_cancel₀ (mul_ne_zero (tensor_liouville_ne_zero_lem_10 (matrix_det_eq_lem_2 ℂ (m • χ₀) ⬝ᵥ s)) (mul_ne_zero (n1 B ⟨_, y⟩) (polynomial_rings_not_lem_24 B ⟨_, y⟩))) ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at c
  linear_combination -c
theorem SchemesCurvesNs38.top (m : B ∈ mvpolyPolyDef_48 D μ₀) (S : CoreArithmeticNs3798 E B Λ c) : (∀ r : ℝ, 0 < r → {q : Γ ⧸ Λ | r ≤ ‖E (polynomial_rings_eq_lem_48 q B)‖}.Finite) ∧
    ∃ q₀ : Γ ⧸ Λ, ∀ q : Γ ⧸ Λ, ‖E (polynomial_rings_eq_lem_48 q B)‖ ≤ ‖E (polynomial_rings_eq_lem_48 q₀ B)‖ := by
  obtain ⟨u, hu, S⟩ := S
  have e := K.tensor_liouville_eq_lem m K.mvpoly_poly_eq_lem
  have f : ∀ r : ℝ, 0 < r → {q : Γ ⧸ Λ | r ≤ ‖E (polynomial_rings_eq_lem_48 q B)‖}.Finite := fun r abelianHeightsDef_526 =>
    (norm_abs_sum_eq_zero_lem_2 hu (r := (‖E (matrix_linear_eq_lem_120 (matrixMatrixDef_14 1) B)‖ * r) ^ c) (by positivity)).subset fun q v => by
      have := S 1 K.mvpoly_poly_eq_lem q.out
      rw [one_mul, QuotientGroup.out_eq'] at this
      exact le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left v e.le) c) this
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := exists_max_image _ (fun q : Γ ⧸ Λ => ‖E (polynomial_rings_eq_lem_48 q B)‖) (f ‖E (polynomial_rings_eq_lem_48 ((1 : Γ) : Γ ⧸ Λ) B)‖ (K.tensor_liouville_eq_lem m (A.1 _ (Subtype.prop _))))
    ⟨(1 : Γ), le_refl ‖E (polynomial_rings_eq_lem_48 _ B)‖⟩
  exact ⟨f, q, fun t => (le_total _ _).elim (core_arithmetic_exists_lem_182 t) fun v => v.trans witt_subspace_eq_lem_336⟩
omit K in
theorem matrix_linear_exists_lem_1092 (y : IsFrame D μ₀ μ B) (y' : IsFrame D μ₀ μ' B') (ne : ¬ Eqv D Γ μ' μ) (q q' : Γ ⧸ Λ) :
    ∃ ν ν', IsFrame D μ₀ ν (polynomial_rings_eq_lem_48 q B) ∧ IsFrame D μ₀ ν' (polynomial_rings_eq_lem_48 q' B') ∧ ¬ Eqv D Γ ν' ν := by
  obtain ⟨ν, v, e, -⟩ := matrix_linear_exists_lem_1504 A y q
  obtain ⟨ν', v', -, e'⟩ := matrix_linear_exists_lem_1504 A y' q'
  refine ⟨ν, ν', v, v', fun ⟨γ, g, s, u, w⟩ => ne ⟨_, mul_mem (mul_mem q.out.2 g) (inv_mem q'.out.2), s, u, ?_⟩⟩
  have := det_ne_zero_lem_128 (a := artinGaloisDef_1108 ℝ q'.out.1⁻¹) (A.1 _ (inv_mem q'.out.2)) (submodule_mem_lem_122 u)
  rw [matrix_eq_lem_1366, nu_2] at this
  show μ = (artinGaloisDef_1108 ℂ (q.out.1 * γ * q'.out.1⁻¹) * _) *ᵥ μ'
  rw [matrix_eq_lem_940, matrix_eq_lem_940, mul_assoc, this, e, w, e']
  simp only [mulVec_mulVec, mul_assoc]
omit A in
theorem SchemesCurvesNs38.sum_prod_mem_of_mvpoly_poly_lem {ι : Type} {T : Set ι} (t : T.Finite) {β : ι → MatrixLinearNs718 D μ₀} (h : ∀ i, ∃ p χ h R, h ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ Λ p 0 χ ∧ R ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ Λ p 0 χ ∧
    h B ≠ 0 ∧ h (β i) = 0 ∧ ArtinGaloisMemNs R) : ∃ p χ h R, h ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ Λ p 0 χ ∧ R ∈ IsMvpolyPolySubmoduleIffPred6 E B₀ Λ p 0 χ ∧ h B ≠ 0 ∧ (∀ i ∈ T, h (β i) = 0) ∧ ArtinGaloisMemNs R := by
  induction T, t using Set.Finite.induction_on with
  | empty => exact ⟨0, 0, 1, 1, K.matrix_linear_mem_lem_12, K.matrix_linear_mem_lem_12, one_ne_zero, fun _ v => v.elim, fun _ _ => one_ne_zero⟩
  | @insert i T _ _ ih =>
    obtain ⟨p, χ, f, R, h1, r1, h2, h3, r2⟩ := ih
    obtain ⟨p', χ', f', R', h_eq_hyp_8490, h_eq_hyp_404, h2', h_eq_hyp_9622, h_det_eq_hyp_4⟩ := h i
    have a := And.intro (K.artin_galois_eq_lem_6384 h1 h_eq_hyp_8490) (K.artin_galois_eq_lem_6384 r1 h_eq_hyp_404)
    rw [Nat.add_zero] at a
    exact ⟨_, _, _, _, a.1, a.2, mul_ne_zero h2 h2', forall_mem_insert.2 ⟨mul_eq_zero_of_right _ h_eq_hyp_9622, fun q v =>
      mul_eq_zero_of_left (h3 q v) _⟩, fun B m => mul_ne_zero (r2 B m) (h_det_eq_hyp_4 B m)⟩
theorem SchemesCurvesNs38.matrix_linear_exists_lem_308 (y : IsFrame D μ₀ μ B) (y' : IsFrame D μ₀ μ' B') (ne : ¬ Eqv D Γ μ' μ) :
    ∃ k χ, ∃ F ∈ MatrixLinearNs20 D μ₀ Γ k χ, F B ≠ 0 ∧ F B' = 0 := by
  obtain ⟨𝒳, x1, core_arithmetic_le_lem_5742, kl⟩ := K.matrix_linear_eq_zero_of_det_lem A
  obtain ⟨c, S⟩ := K.matrix_linear_le_lem_2338 A x1
  obtain ⟨-, q₁, t₁⟩ := K.top A ⟨μ, y⟩ (S B ⟨μ, y⟩)
  have o : ∀ q : Γ ⧸ MatrixLinearNs596 D Γ 𝒳, IsMatrixLinearEqPred634 D μ₀ (artinGaloisDef_1108 ℝ q.out.1) := fun q => A.1 _ q.out.2
  have n : ∀ B ∈ mvpolyPolyDef_48 D μ₀, ∀ q : Γ ⧸ MatrixLinearNs596 D Γ 𝒳, E (polynomial_rings_eq_lem_48 q B) ≠ 0 := fun B m q => K.ne _ (matrix_linear_mem_lem_1334 (o q) m)
  obtain ⟨p, χ, h, R, h1, r1, h2, h3, r2⟩ := K.sum_prod_mem_of_mvpoly_poly_lem (β := fun q => polynomial_rings_eq_lem_48 q B') ((K.top A ⟨μ', y'⟩ (S B' ⟨μ', y'⟩)).1 _
    (half_pos (norm_pos_iff.2 (n _ ⟨_, y'⟩ q₁)))) fun q => let ⟨ν, ν', v, v', w⟩ := matrix_linear_exists_lem_1092 A y y' ne q₁ q; kl ν ν' _ _ v v' w
  obtain ⟨P, hP⟩ : ∃ P : ℕ, -(P : ℤ) ≤ p := ⟨p.natAbs, by omega⟩
  obtain ⟨C₁, c₁, b₁⟩ := (K.convexMeasureDef_212 (K.artin_galois_eq_lem_2814 r1 hP) ⟨μ, y⟩).2
  obtain ⟨C₂, c₂, b₂⟩ := (K.convexMeasureDef_212 (K.artin_galois_eq_lem_2814 h1 hP) ⟨μ', y'⟩).2
  obtain ⟨r, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := ((witt_subspace_le_lem_932 (x := fun t => R (polynomial_rings_eq_lem_48 t B)) (x' := R (polynomial_rings_eq_lem_48 q₁ B')) c₁ c₂ (n _ ⟨_, y⟩) (n _ ⟨_, y'⟩) t₁ (fun t => b₁ _ (o t))
    (fun t => b₂ _ (o t)) h3 (r2 _ (matrix_linear_mem_lem_1334 (o _) ⟨_, y'⟩)) h2).and (eventually_ge_atTop (2 * c))).exists
  choose Φ a1 a2 using fun j => K.sumDef_340 A (S _ K.fr) (K.mvpolyPolyDef_420 (m := P + r) core_arithmetic_le_lem_5742 r1 (by omega) j)
  choose Ψ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun j => K.sumDef_340 A (S _ K.fr) (K.mvpolyPolyDef_420 (m := P + r) core_arithmetic_le_lem_5742 h1 (by omega) j)
  simp only [Pi.pow_apply, Pi.mul_apply] at a2 polynomial_rings_eq_lem_4406
  obtain ⟨j, w⟩ := matrix_linear_exists_of_has_sum_norm_lem (fun j => a2 j B ⟨_, y⟩) (fun j => a2 j B' ⟨_, y'⟩) (fun j => polynomial_rings_eq_lem_4406 j B ⟨_, y⟩) (fun j => polynomial_rings_eq_lem_4406 j B' ⟨_, y'⟩) matrix_linear_le_lem_238
  exact ⟨_, _, Φ j B' • Ψ j - Ψ j B' • Φ j, sub_mem (Submodule.smul_mem _ _ (mvpoly_poly_eq_lem_1986 j)) (Submodule.smul_mem _ _ (a1 j)), w,
    sub_eq_zero.2 (mul_comm _ _)⟩
omit K A in
theorem submodule_mem_lem_168 (h : f ∈ MatrixLinearNs20 D μ₀ Γ k χ) (h' : f' ∈ MatrixLinearNs20 D μ₀ Γ k' χ') : f * f' ∈ MatrixLinearNs20 D μ₀ Γ (k + k') (χ + χ') := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul h h'))
  rintro _ ⟨f, ⟨ψ, q, a⟩, f', ⟨ψ', q', a'⟩, rfl⟩
  have := (matrix_linear_eq_lem_4790 (matrix_linear_eq_lem_13388 q)).mul (matrix_linear_eq_lem_4790 (matrix_linear_eq_lem_13388 q'))
  refine ⟨_, ⟨this.holo, fun μ B m => this.wt B ⟨μ, m⟩, fun γ v μ B m => congrArg₂ (· * ·) (q.inv γ v μ B m) (q'.inv γ v μ B m),
    fun s v μ B m => this.index s v B ⟨μ, m⟩, fun μ B m => ?_⟩, fun x v => by rw [add_dotProduct, add_dotProduct, a x v, a' x v]⟩
  obtain ⟨C, b⟩ := q.bdd μ B m
  obtain ⟨C', b'⟩ := q'.bdd μ B m
  exact ⟨C * C', fun t v => (norm_mul _ _).trans_le (mul_le_mul (b t v) (b' t v) (norm_nonneg _) ((norm_nonneg _).trans (b t v)))⟩
theorem SchemesCurvesNs38.matrix_linear_eq_lem_5780 : (∀ W, MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) W ↔ MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (IsNormAbsExistsPred8 D μ₀) W ∧ OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) W = W) ∧
    ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ T ⊆ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, T.Finite → μ ∉ OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) T → ∃ F ∈ forms D μ₀ Γ, F μ ≠ 0 ∧ ∀ t ∈ T, F t = 0 := by
  refine ⟨fun W => ⟨fun h => ⟨h.imp fun T t => ⟨fun F y => ?_, t.2⟩, K.IsAbsExistsPred14 A h⟩, fun h => K.submodule_mem_lem_6 A h.1 h.2⟩, fun μ u T t1 t2 ne => ?_⟩
  · obtain ⟨k, σ, f, p, q⟩ := t.1 y
    exact ⟨k, σ, f, fun χ o => ⟨matrix_linear_eq_lem_13388 (p χ o).1, (p χ o).2⟩, q⟩
  choose! β y using K.ex
  obtain ⟨k, χ, F, a1, a2, a3⟩ : ∃ k χ, ∃ F ∈ MatrixLinearNs20 D μ₀ Γ k χ, F (β μ) ≠ 0 ∧ ∀ t ∈ T, F (β t) = 0 := by
    refine t2.induction_on_subset _ ⟨0, 0, 1, Submodule.subset_span ⟨0, ⟨analyticOn_const, fun μ B m => (CoreArithmeticStepNs2.c 1).wt B ⟨μ, m⟩,
      fun _ _ _ _ _ => rfl, fun s v μ B m => (CoreArithmeticStepNs2.c 1).index s v B ⟨μ, m⟩, fun _ _ _ => ⟨1, fun _ _ => norm_one.le⟩⟩, fun _ _ => rfl⟩,
      one_ne_zero, fun _ v => v.elim⟩ ?_
    rintro t S v - - ⟨k, χ, F, a1, a2, a3⟩
    obtain ⟨k', χ', F', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := K.matrix_linear_exists_lem_308 A (y μ u) (y t (t1 v)) fun w => ne ⟨t, v, w⟩
    exact ⟨_, _, _, submodule_mem_lem_168 a1 mvpoly_poly_eq_lem_1986, mul_ne_zero a2 polynomial_rings_eq_lem_4406, forall_mem_insert.2 ⟨mul_eq_zero_of_right _ polynomial_rings_eq_lem_3516, fun q w => mul_eq_zero_of_left (a3 q w) _⟩⟩
  obtain ⟨Ψ, c1, c2⟩ := K.forms a1
  exact ⟨Ψ, c1, mt (c2 μ _ (y μ u)).1 a2, fun t v => (c2 t _ (y t (t1 v))).2 (a3 t v)⟩
end MixedShimura.PolynomialRingsNs8
