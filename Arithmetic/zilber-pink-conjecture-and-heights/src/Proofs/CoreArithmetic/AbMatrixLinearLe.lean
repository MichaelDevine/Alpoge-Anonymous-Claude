import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearIff
import Proofs.CoreArithmetic.LArtinGalois720
import Proofs.MatrixLinear.PContEq186
import Proofs.MatrixLinear.AMatrixLinearEventually
import Proofs.MatrixLinear.MatrixLinearNs852MvpolyPolySum

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.Ab
open Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs1676.MatrixLinearNs2072
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 CoreArithmeticNs4008 CoreArithmeticNs86 CombinatoricsGraphNs186)
open CombinatoricsGraphNs1064 (IsAbsPropPred2)
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 ConvexMeasureNs412)
open NormedSpace (exp)

theorem matrix_linear_le_lem_226 (P : Polynomial ℕ) : ∃ c, ∀ t, P.eval t ≤ (t + 2) ^ c := by
  induction P using Polynomial.induction_on' with
  | add P Q a b =>
    obtain ⟨⟨c, a⟩, d, b⟩ := a, b
    refine ⟨c + d + 1, fun t => ?_⟩
    have := (a t).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c d))
    have := (b t).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d c))
    rw [Polynomial.eval_add, pow_succ]
    nlinarith [Nat.zero_le ((t + 2) ^ (c + d) * t)]
  | monomial n a => exact ⟨a + n, fun t => by
      rw [Polynomial.eval_monomial, pow_add]; exact Nat.mul_le_mul (matrix_linear_exists_lem_1464 a t) (Nat.pow_le_pow_left (by omega) n)⟩
theorem matrix_linear_le_lem_4 {x y z t e c c' : ℕ} (a : x ≤ (t + 2) ^ e) (b : y ≤ (t + 2) ^ e) (d : z ≤ t) (l : (e + 2) * c ≤ c') :
    ((x : ℝ) + y + z + 2) ^ c ≤ ((t + 2 : ℕ) : ℝ) ^ c' := by
  have : 1 ≤ (t + 2) ^ e := Nat.one_le_pow _ _ (by omega)
  have : x + y + z + 2 ≤ (t + 2) ^ (e + 2) := by rw [pow_add]; nlinarith [Nat.zero_le ((t + 2) ^ e * t ^ 2), Nat.mul_le_mul_right t this]
  exact_mod_cast (Nat.pow_le_pow_left this c).trans ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) l))
theorem matrix_linear_eq_lem_3854 {P Q : ℕ → Prop} (a : ConvexMeasureNs412 P) (b : ConvexMeasureNs412 Q) : ConvexMeasureNs412 fun M => P M ∧ Q M :=
  let ⟨_, p, a⟩ := a; let ⟨_, q, b⟩ := b
  ⟨_, mul_pos p q, fun M m d => ⟨a M m ((dvd_mul_right _ _).trans d), b M m ((dvd_mul_left _ _).trans d)⟩⟩
section
variable {κ κ' : Type} {β β' : ℝ} {x : κ → ℂ} {x' : κ' → ℂ}
theorem core_arithmetic_eq_lem_6486 (h : CoreArithmeticNs86 β x) (k : ℕ) (l : k * β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j ^ k) : CoreArithmeticNs86 β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨n, s ^ k, pow_ne_zero _ s0, fun i => (e i).elim fun j q => by rw [q, ← mul_pow]; exact W.MatrixLinearNs852.mono (W.MatrixLinearNs852.pow (a j) k) l⟩
theorem core_arithmetic_eq_lem_17718 (h : CoreArithmeticNs86 β x) (l : β ≤ β') {x' : κ → ℂ} {c c' : ℂ} (c0 : c ≠ 0) (c1 : c' ≠ 0) (e : ∀ i, c * x i = c' * x' i) : CoreArithmeticNs86 β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨fun z => h.1 (funext fun i => (mul_eq_zero.1 ((e i).trans (by simp [z]))).resolve_left c0), s / c * c',
    mul_ne_zero (div_ne_zero s0 c0) c1, fun i => by rw [mul_assoc, ← e, ← mul_assoc, div_mul_cancel₀ _ c0]; exact W.MatrixLinearNs852.mono (a i) l⟩
end
theorem mvpolyPolyIdealDef_66 {a b : ℕ} (Λ : Matrix (Fin a) (Fin b) ℚ) (z : IsPolynomialRingsEqPred490 a ℝ) (C : ℝ) (j : ℕ) :
    ∃ C' : ℝ, ∀ y, C * (1 + ‖coreArithmeticDef_224 Λ y + z‖) ^ j ≤ C' * (1 + ‖y‖) ^ j := by
  obtain ⟨A, p, e⟩ := (submoduleMatrixMatrixDef_2 Λ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨|C| * (1 + A + ‖z‖) ^ j, fun y => ?_⟩
  have : ‖coreArithmeticDef_224 Λ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by
    nlinarith [norm_nonneg y, norm_nonneg z, norm_add_le (coreArithmeticDef_224 Λ y) z, mul_nonneg (norm_nonneg y) (norm_nonneg z)]) j)
      (by positivity) (abs_nonneg C)
theorem core_arithmetic_mem_lem_652 {a : ℕ} (y : IsPolynomialRingsEqPred490 a ℝ) : coreArithmeticDef_224 1 y = y := (congrArg (· *ᵥ y) matrix_eq_lem_870).trans (one_mulVec y)
open scoped Matrix.Norms.Operator in
theorem mvpoly_poly_tot_deg_le_lem_236 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Λ : CoreArithmeticNs1920 n ℝ →ₗ[ℝ] V) {A : CoreArithmeticNs1920 n ℝ}
    (h : ∀ s : ℝ, Λ (exp (s • A)) = 0) : Λ A = 0 := by
  have := ((LinearMap.toContinuousLinearMap Λ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const' A (0 : ℝ))).unique
    ((hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq (.of_forall h))
  rwa [zero_smul, NormedSpace.exp_zero, mul_one] at this

variable {D H : PolynomialRingsNs280} {l l' : CoreArithmeticNs1920 D.n ℚ} {y z : IsPolynomialRingsEqPred490 D.n ℝ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : matrixLinearDef_768 D.n}
  {t : CoreArithmeticNs1920 D.n ℚ} {B B' : ℕ}
theorem val_lt_lem_18 : SchemesCurvesNs450 D (artin_galois_iff_lem_86 1) = D.X := Set.ext fun y => and_iff_left (core_arithmetic_mem_lem_652 y)
theorem polynomial_rings_eq_lem_90 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : IsMatrixLinearEqPred634 D.L D.y₀ γ := (((card_abs_eq_lem_4 D 3).1 γ).1 h).1
theorem core_arithmetic_eq_of_matrix_lem_184 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : D.MatrixLinearNs62 D (matrixMatrixDef_106 γ) := (card_abs_eq_lem_4 D 3).2 γ (polynomial_rings_eq_lem_90 h)
theorem matrix_eq_lem_1854 (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : coreArithmeticDef_224 (matrixMatrixDef_106 γ) y = arithmeticAction γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem matrix_linear_mem_lem_2120 (γ : matrixLinearDef_768 D.n) : matrixMatrixDef_106 γ * matrixMatrixDef_106 γ⁻¹ = 1 ∧ matrixMatrixDef_106 γ⁻¹ * matrixMatrixDef_106 γ = 1 := matrix_linear_eq_lem_8980 γ
theorem matrix_linear_eq_of_matrix_lem_776 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : IsPolynomialRingsEqPred490 c ℝ) : coreArithmeticDef_224 (α * β) y = coreArithmeticDef_224 α (coreArithmeticDef_224 β y) :=
  (congrArg (· *ᵥ y) (matrix_eq_lem_2850 α β)).trans (mulVec_mulVec y _ _).symm
theorem core_arithmetic_mem_lem_44 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : arithmeticAction γ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹)) := ⟨polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 h) m.1, by
  change coreArithmeticDef_224 _ _ = _
  rw [← matrix_eq_lem_1854, ← matrix_linear_eq_of_matrix_lem_776, mul_assoc, (matrix_linear_mem_lem_2120 γ).2, mul_one, matrix_linear_eq_of_matrix_lem_776, show coreArithmeticDef_224 l y = y from m.2]⟩
theorem matrix_linear_eq_lem_7406 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : IsMultiplicativeSpectrumPoint D B y) : IsMultiplicativeSpectrumPoint D B (arithmeticAction γ y) := by
  simpa only [one_pow, mul_one, matrix_eq_lem_1854] using matrix_linear_prop_lem_1582 (core_arithmetic_eq_of_matrix_lem_184 h) (mvpoly_poly_mem_lem_126 _) ((congrArg (IsMatrixMatrixExistsPred24 1) (inv_eq_right_inv (matrix_linear_mem_lem_2120 γ).1)).mpr (mvpoly_poly_mem_lem_126 γ⁻¹.1)) m
theorem matrix_linear_eq_lem_13144 (gp : IsPolynomialRingsIffPred) (sum_eq_lem_2258 : IsCoprimeMemPred4) (s : IsPolynomialRingsNeZeroPred D) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : SchemesCurvesNs922 D B t l) : SchemesCurvesNs922 D B t (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, a3⟩, e⟩ := m
  choose A hA using (((card_abs_eq_lem_4 D 3).1 γ).1 h).2
  have := sum_eq_lem_2258 D _ 1 s (core_arithmetic_eq_of_matrix_lem_184 h) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [matrixMatrixDef_106, Matrix.one_apply, this])
  exact ⟨matrixMatrixDef_106 γ * α, ⟨det_eq_lem_328 (core_arithmetic_eq_of_matrix_lem_184 h) a1, (congrArg (· ∈ CoreArithmeticNs4008 D) (matrix_eq_lem_2850 (matrixMatrixDef_106 γ) α)).mpr (((gp D).2.2.1 _ this).2.2 _ a2),
     one_mul B ▸ combinatorics_graph_eq_lem_24 (mvpoly_poly_mem_lem_126 _) a3⟩, by
    rw [mul_assoc, ← mul_assoc (matrixMatrixDef_106 γ⁻¹), (matrix_linear_mem_lem_2120 γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
theorem matrix_linear_le_lem_2302 (m : SchemesCurvesNs922 D B t l) (h : B ≤ B') : SchemesCurvesNs922 D B' t l := m.imp fun _ a => ⟨⟨a.1.1, a.1.2.1, matrix_linear_eq_lem_4126 a.1.2.2 h⟩, a.2⟩
theorem core_arithmetic_iff_lem_556 {Γ k f} : CoreArithmeticStepNs2 D Γ 1 k f ↔ f ∈ D.IsNormAbsExistsPred8 ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * f y := by
  simp only [CoreArithmeticStepNs2, CoreArithmeticNs3740.TensorLiouvilleNs16, val_lt_lem_18, mul_one, one_mul, forall_const]; rfl
theorem core_arithmetic_eq_lem_23796 {g r τ q} (h : ConvexMeasureNs1758 (g := g) D l r τ B q) (a : B ≤ B') : ConvexMeasureNs1758 D l r τ B' q :=
  ⟨⟨h.inv.1, h.inv.2.1, matrix_linear_eq_lem_4126 h.inv.2.2.1 a, fun k => (h.inv.2.2.2.1 k).imp fun _ b => ⟨b.1, b.2.1.trans a, b.2.2⟩,
    h.inv.2.2.2.2⟩, h.lie, h.cen.imp fun _ => Exists.imp fun _ b => ⟨b.1, fun A m => (b.2.1 A m).imp_left (le_trans' (Nat.cast_le.2 a)),
    b.2.2⟩, fun y m v e => (h.mvpoly_poly_tot_deg_le_lem_20 y m v e).imp_right fun b z => (b z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a) (matrix_linear_le_lem_2120 m.1 v))⟩
theorem det_lt_lem_14 (h : IsMatrixPrimeNormExistsPred4 H D φ B B) (a : B ≤ B') : IsMatrixPrimeNormExistsPred4 H D φ B' B' :=
  ⟨matrix_linear_eq_lem_4126 h.1 a, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Nat.cast_le.2 a), h.2.2.2.2.2⟩
theorem schemes_curves_prop_of_matrix_lem_10 {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (a : D.ComplexAnalyticNs154 f) (b : D.ComplexAnalyticNs154 g) (k : ℕ) : D.ComplexAnalyticNs154 fun y => f y * g y ^ k :=
  let ⟨u, a, a'⟩ := a; let ⟨v, b, b'⟩ := b
  ⟨fun x => u x * v x ^ k, a.mul (b.pow k), fun y m => congrArg₂ (· * · ^ k) (a' y m) (b' y m)⟩
theorem finrank_det_le_of_submodule_matrix_lem (s : IsPolynomialRingsNeZeroPred D) : MatrixStruct80 D 1 D 1 0 := ⟨⟨s, by simp, fun x => by simp [sum_eq_zero_lem_176]⟩, by simp [core_arithmetic_mem_lem_652, val_lt_lem_18],
  ⟨fun ω m => ⟨ω, m, by simp⟩, fun ω m => ⟨ω, m, by simp⟩⟩, 1, one_pos, by simp⟩
theorem artin_galois_le_lem_3720 (s : MatrixStruct80 D l H φ z) : ∃ ψ : Matrix (Fin H.n) (Fin D.n) ℚ, ∀ y, coreArithmeticDef_224 ψ (coreArithmeticDef_224 φ y + z) + -coreArithmeticDef_224 ψ z = y := by
  obtain ⟨q, q0, e⟩ := s.matrix_linear_mem_lem_2370
  refine ⟨q⁻¹ • ((matrix_linear_mem_lem_2370 H.L ℚ)⁻¹ * (φᵀ * matrix_linear_mem_lem_2370 D.L ℚ)), fun y => ((congrArg (· + _) (mulVec_add _ _ _)).trans (add_neg_cancel_right _ _)).trans
    ((matrix_linear_eq_of_matrix_lem_776 _ _ _).symm.trans ?_)⟩
  rw [Matrix.smul_mul, Matrix.mul_assoc, e, Matrix.mul_smul, inv_smul_smul₀ q0.ne', nonsing_inv_mul _ (det_ne_zero_lem_14 H.mem).isUnit, core_arithmetic_mem_lem_652]
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (s : IsPolynomialRingsNeZeroPred D) (b : ContainsSpecialLinear D) (u : MatrixStruct80 D l H φ z) : ContainsSpecialLinear H := by
  obtain ⟨ω, m, n⟩ := b
  obtain ⟨ω', m', e⟩ := u.cen.1 ω m
  obtain ⟨ψ, i⟩ := artin_galois_le_lem_3720 u
  refine ⟨ω', m', fun q k => (s.2 (LinearMap.ker (ω - q • 1).mulVecLin) fun x v h => ?_).elim (fun h => u.hom.1.1 ?_) fun h =>
    n q (sub_eq_zero.1 (ext_iff_mulVec.2 fun v => (h.ge trivial : v ∈ _).trans (zero_mulVec v).symm))⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at h ⊢
    rw [mulVec_mulVec, (Commute.sub_left (m x) ((Commute.one_left _).smul_left q)).eq, ← mulVec_mulVec, h, mulVec_zero]
  · obtain rfl : φ = 0 := ext_iff_mulVec.2 fun v => (h.le (show (ω - q • 1) *ᵥ φ *ᵥ v = 0 by
      rw [mulVec_mulVec, Matrix.sub_mul, e, k]; simp) : φ *ᵥ v = 0).trans (zero_mulVec v).symm
    simpa [coreArithmeticDef_224] using (i _).symm
open scoped Matrix.Norms.Operator in
theorem det_eq_lem_278 (a : D.MatrixLinearNs62 D l) (b : l * l = 1) (e : SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) ⊆ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l')) (m : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) :
    submoduleMatrixMatrixDef_2 l' * (ad D.L ℝ y * (1 + submoduleMatrixMatrixDef_2 l)) = ad D.L ℝ y * (1 + submoduleMatrixMatrixDef_2 l) ∧ submoduleMatrixMatrixDef_2 l * submoduleMatrixMatrixDef_2 l = 1 ∧ (submoduleMatrixMatrixDef_2 l)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ = matrix_linear_mem_lem_2370 D.L ℝ * submoduleMatrixMatrixDef_2 l ∧
      Commute (submoduleMatrixMatrixDef_2 l) (ad D.L ℝ y) := by
  have q : submoduleMatrixMatrixDef_2 l * submoduleMatrixMatrixDef_2 l = 1 := (matrix_eq_lem_2850 l l).symm.trans ((congrArg submoduleMatrixMatrixDef_2 b).trans matrix_eq_lem_870)
  have c : ∀ v, submoduleMatrixMatrixDef_2 l *ᵥ v = v → Commute (submoduleMatrixMatrixDef_2 l) (ad D.L ℝ v) := fun v h => (submodule_abs_mem_lem_16 a.2.2 v).trans (by rw [h])
  refine ⟨ext_iff_mulVec.2 fun u => ?_, q, by rw [← mul_one (_ * _), ← q, ← mul_assoc, (prod_exists_lem a).matrix_linear_mem_lem_2370], c y m.2⟩
  have k := c ((1 + submoduleMatrixMatrixDef_2 l) *ᵥ u) (by rw [mulVec_mulVec, mul_add, q, mul_one, add_comm])
  rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 y, mulVec_neg, neg_inj, ← sub_eq_zero]
  generalize (1 + submoduleMatrixMatrixDef_2 l) *ᵥ u = v at k
  refine mvpoly_poly_tot_deg_le_lem_236 (((submoduleMatrixMatrixDef_2 l').mulVecLin - LinearMap.id) ∘ₗ (mulVecBilin ℝ ℝ).flip y) fun s => sub_eq_zero.2 (e ⟨?_, ?_⟩).2
  · exact matrix_linear_eq_zero_lem_1314 (L := D.L) s v ▸ (det_mem_lem_16 D (s • v)).2 y m.1
  · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) (k.smul_right s).exp_right.eq).trans
      ((mulVec_mulVec _ _ _).symm.trans (congrArg _ m.2)))
open scoped Matrix.Norms.Operator in
theorem statement_type_bridge (s : IsPolynomialRingsNeZeroPred D) (a : D.MatrixLinearNs62 D l) (a' : D.MatrixLinearNs62 D l') (b : l * l = 1) (b' : l' * l' = 1) (e : SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) ⊆ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l'))
    (e' : SchemesCurvesNs450 D (artin_galois_iff_lem_86 l') ⊆ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (m : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : l = l' := by
  obtain ⟨p, q, k, c⟩ := det_eq_lem_278 a b e m
  obtain ⟨p', -, k', c'⟩ := det_eq_lem_278 a' b' e' (e m)
  have u := (isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_14 (R := ℝ) D.mem).isUnit
  have sk := fun x => eq_neg_of_add_eq_zero_left (matrix_eq_zero_lem_202 (L := D.L) (R := ℝ) x)
  have t : submoduleMatrixMatrixDef_2 l * (submoduleMatrixMatrixDef_2 l' * ad D.L ℝ y) = ad D.L ℝ y := by
    have h := congrArg (·ᵀ * matrix_linear_mem_lem_2370 D.L ℝ) p
    simp only [transpose_mul, transpose_add, transpose_one, mul_assoc, k'] at h
    simp only [← mul_assoc _ (matrix_linear_mem_lem_2370 D.L ℝ), sk, neg_mul, mul_neg, neg_inj, add_mul, one_mul, k] at h
    simp only [← mul_assoc, k] at h
    simp only [mul_assoc, ← mul_add] at h
    replace h := u.mul_left_cancel h
    simp only [mul_add, mul_one] at p'
    rw [c'.eq, show ad D.L ℝ y * submoduleMatrixMatrixDef_2 l' = submoduleMatrixMatrixDef_2 l * ad D.L ℝ y from smul_right_injective _ (two_ne_zero' ℝ) (by
      linear_combination (norm := module) h - p'), ← mul_assoc, q, one_mul]
  have f : ∀ x ∈ D.X, submoduleMatrixMatrixDef_2 l' *ᵥ x = submoduleMatrixMatrixDef_2 l *ᵥ x := fun x o => by
    obtain ⟨_, ⟨v, rfl⟩, rfl, -⟩ := ((A.mvpolyPolySumDef D).2.2.2.2 y m.1).2.2.1 x o
    have : Commute (submoduleMatrixMatrixDef_2 l * submoduleMatrixMatrixDef_2 l') (ad D.L ℝ (ad D.L ℝ y *ᵥ v)) := (((prod_exists_lem a').mul (prod_exists_lem a)).h _).trans (by rw [mulVec_mulVec, mul_assoc, t])
    rw [← one_mulVec (submoduleMatrixMatrixDef_2 l' *ᵥ _), ← q, ← mulVec_mulVec, mulVec_mulVec _ (submoduleMatrixMatrixDef_2 l) (submoduleMatrixMatrixDef_2 l'), mulVec_mulVec y, mulVecLin_apply, this.exp_right.eq,
      ← mulVec_mulVec, ← mulVec_mulVec, show submoduleMatrixMatrixDef_2 l' *ᵥ y = y from (e m).2, show submoduleMatrixMatrixDef_2 l *ᵥ y = y from m.2]
  let U : MatrixLinearNs1520 D.n :=
    { carrier := {w | ∀ x ∈ D.X, matrix_linear_prop_of_prime_lem_26 w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0}
      zero_mem' x _ := by simp [matrix_linear_prop_of_prime_lem_26, dotProduct]
      add_mem' := fun {v w} g h x o => by
        rw [show matrix_linear_prop_of_prime_lem_26 (v + w) = matrix_linear_prop_of_prime_lem_26 v + matrix_linear_prop_of_prime_lem_26 w from funext fun _ => Rat.cast_add _ _, add_dotProduct, g x o, h x o, add_zero]
      smul_mem' r w h x o := by rw [matrix_linear_exists_of_matrix_lem_18, smul_dotProduct, h x o, smul_zero] }
  refine (s.2 U fun v w h x o => ?_).elim (fun h => ext_iff_mulVec.2 fun v => sub_eq_zero.1 (h.le fun x o => ?_)) fun h =>
    (s.1 (eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 D.mem) (funext fun i => ?_))).elim
  · rw [← matrix_linear_eq_lem_6016, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, sk, neg_mulVec, dotProduct_neg, neg_eq_zero, ← mulVec_mulVec]
    exact mvpoly_poly_tot_deg_le_lem_236 (dotProductBilin ℝ ℝ (matrix_linear_prop_of_prime_lem_26 w) ∘ₗ (matrix_linear_mem_lem_2370 D.L ℝ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip x) fun r =>
      h _ (matrix_linear_eq_zero_lem_1314 (L := D.L) r (matrix_linear_prop_of_prime_lem_26 v) ▸ (det_mem_lem_16 D (r • matrix_linear_prop_of_prime_lem_26 v)).2 x o)
  · rw [show matrix_linear_prop_of_prime_lem_26 (l *ᵥ v - l' *ᵥ v) = matrix_linear_prop_of_prime_lem_26 (l *ᵥ v) - matrix_linear_prop_of_prime_lem_26 (l' *ᵥ v) from funext fun _ => Rat.cast_sub _ _, ← matrix_eq_lem_1592, ← matrix_eq_lem_1592, sub_dotProduct,
      ← vecMul_transpose, ← vecMul_transpose (submoduleMatrixMatrixDef_2 l'), ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, k, k',
      ← mulVec_mulVec, ← mulVec_mulVec, f x o, sub_self]
  · simpa [matrix_linear_prop_of_prime_lem_26, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)] using (h.ge trivial : Pi.single i 1 ∈ U) _ mvpoly_poly_coeff_le_lem_62
theorem core_arithmetic_eq_lem_9248 (h : matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ) : matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹ = l := by rw [h, mul_assoc, (matrix_linear_mem_lem_2120 γ).1, mul_one]
theorem polynomialRingsDef_124 (s : IsPolynomialRingsNeZeroPred D) (a : D.MatrixLinearNs62 D l) (b : l * l = 1) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (e : arithmeticAction γ '' SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) = SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (m : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) :
    matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ := by
  have c : ∀ A, matrixMatrixDef_106 γ⁻¹ * (matrixMatrixDef_106 γ * A) = A := fun A => by rw [← mul_assoc, (matrix_linear_mem_lem_2120 γ).2, one_mul]
  have := statement_type_bridge s a (det_eq_lem_328 (det_eq_lem_328 (core_arithmetic_eq_of_matrix_lem_184 h) a) (core_arithmetic_eq_of_matrix_lem_184 (inv_mem h))) b (by
    rw [mul_assoc, mul_assoc, mul_assoc, c, ← mul_assoc l, b, one_mul, (matrix_linear_mem_lem_2120 γ).1])
      (e.ge.trans (Set.image_subset_iff.2 fun x o => core_arithmetic_mem_lem_44 h o)) (fun x o => e.le ⟨_, by
        simpa only [mul_assoc, c, inv_inv, (matrix_linear_mem_lem_2120 γ).2, mul_one] using core_arithmetic_mem_lem_44 (inv_mem h) o, by
          rw [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, mul_inv_cancel, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248]⟩) m
  rw [← mul_one (_ * l), ← (matrix_linear_mem_lem_2120 γ).2, ← mul_assoc, ← this]
theorem core_arithmetic_le_lem_6248 {M N : ℕ} (d : M ∣ N) : D.core_arithmetic_eq_of_matrix_lem_476 N ≤ D.core_arithmetic_eq_of_matrix_lem_476 M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem polynomial_rings_prop_lem_952 {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : ConvexMeasureCellNs8 D (D.core_arithmetic_eq_of_matrix_lem_476 M) (M ^ D.n ^ 2) := by
  have : NeZero M := ⟨p.ne'⟩
  have e : D.core_arithmetic_eq_of_matrix_lem_476 M = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.core_arithmetic_eq_of_matrix_lem_476 3 := Subgroup.ext fun γ => by
    have : MatrixLinearNs774 M γ.1 1 ↔ γ ∈ (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker := by
      rw [MonoidHom.mem_ker, Units.ext_iff, ← Matrix.ext_iff]
      refine forall₂_congr fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans (eq_comm.trans (Eq.congr_right ?_))
      simp [one_apply]
    exact ⟨fun h => ⟨this.1 (((card_abs_eq_lem_4 D M).1 γ).1 h).2, core_arithmetic_le_lem_6248 d h⟩, fun h => ((card_abs_eq_lem_4 D M).1 γ).2 ⟨polynomial_rings_eq_lem_90 h.2, this.2 h.1⟩⟩
  rw [ConvexMeasureCellNs8, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨inf_le_right, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, sq]

end PureShimura.MatrixLinearNs1676.Ab
