import Proofs.ArtinGalois.MatrixLinearNs796LocArtinGaloisLoc
import Proofs.ComplexAnalytic.OptimalSubvarietiesComplexAnalytic96
import Proofs.CoreArithmetic.CoreArithmeticNs3844PolynomialRingsEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open Matrix Complex MatrixLinearNs2372 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ}

def polynomialRingsDef_562 (o : complexAnalyticDef_96 r) : Fin r → ℂ := fun j => (suppCoeffDef o j : ℂ)
def coeff_exists_lem_24 (T : ArtinGaloisNs1088 (g + r)) (o : complexAnalyticDef_96 r) : Fin g → ℂ := submoduleDef_176 T *ᵥ polynomialRingsDef_562 o
def primeDef (S : ArtinGaloisNs1088 r) (o : complexAnalyticDef_96 r) : ℂ := polynomialRingsDef_562 o ⬝ᵥ S *ᵥ polynomialRingsDef_562 o / 2
def core_arithmetic_eq_lem_166 (T : ArtinGaloisNs1088 (g + r)) (o : complexAnalyticDef_96 r) : ℂ := primeDef (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) o

theorem convexMeasureDef_116 {T : ArtinGaloisNs1088 (g + r)} (h : T.IsSymm) (p : Fin g → ℂ) (q : Fin r → ℂ) :
    Fin.append p q ⬝ᵥ T *ᵥ Fin.append p q = p ⬝ᵥ tau_2 T *ᵥ p + 2 * (p ⬝ᵥ submoduleDef_176 T *ᵥ q) +
      q ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ q := by
  have e : ∑ i, q i * ∑ j, T (Fin.natAdd g i) (Fin.castAdd r j) * p j =
      ∑ j, p j * ∑ i, T (Fin.castAdd r j) (Fin.natAdd g i) * q i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [h.apply (Fin.castAdd r j)]; ring
  simp only [dotProduct, mulVec, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_add, Finset.sum_add_distrib,
    tau_2, submoduleDef_176, submatrix_apply, e]
  ring
theorem tensor_liouville_eq_lem_252 (p b : Fin g → ℂ) (q : Fin r → ℂ) : Fin.append p q ⬝ᵥ Fin.append b 0 = p ⬝ᵥ b := by
  simp [dotProduct, Fin.sum_univ_add]
theorem term {T : ArtinGaloisNs1088 (g + r)} (h : T.IsSymm) {u a b : Fin (g + r) → ℂ} {p a' b' : Fin g → ℂ} {q : Fin r → ℂ}
    (hu : u = Fin.append p q) (ha : a = Fin.append a' q) (hb : b = Fin.append b' 0) :
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2) = ex (p ⬝ᵥ tau_2 T *ᵥ p / 2 + p ⬝ᵥ (b' + submoduleDef_176 T *ᵥ q) - a' ⬝ᵥ b' / 2) *
      ex (q ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ q / 2) := by
  rw [hu, ha, hb, convexMeasureDef_116 h, tensor_liouville_eq_lem_252, tensor_liouville_eq_lem_252, ← CoreArithmeticNs4000.artin_galois_eq_lem_10166, dotProduct_add]
  congr 1
  ring
theorem complex_analytic_eq_lem_226 {T : ArtinGaloisNs1088 (g + r)} (h : T.IsSymm) (o : complexAnalyticDef_96 r) (c : MatrixLinearNs1568 g M) :
    OptimalSubvarieties.co M T (o, c) = MatrixLinearSizeNs M (tau_2 T) c (coeff_exists_lem_24 T o) * ex (core_arithmetic_eq_lem_166 T o) := by
  have e : ∀ j, -((o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -1 else 0 : ℚ) : ℂ) = polynomialRingsDef_562 o j := fun j => by
    rcases o with _ | p
    · simp [polynomialRingsDef_562, suppCoeffDef]
    · simp only [polynomialRingsDef_562, suppCoeffDef, Option.elim]
      split_ifs <;> simp
  rw [MatrixLinearSizeNs, sumDef_130, ← tsum_mul_right]
  refine tsum_congr fun n => term h (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_) <;>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr, e,
      zero_add, Rat.cast_zero, Pi.zero_apply]
theorem tensor_liouville_eq_of_diff_lem {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (c : MatrixLinearNs1568 g M) (z v : Fin g → ℂ) :
    Differentiable ℂ fun s : ℂ => MatrixLinearSizeNs M τ c (z + s • v) := by
  rw [CoreArithmeticNs3844.polynomial_rings_eq_lem_206]
  exact CoreArithmeticNs3844.core_arithmetic_eq_of_diff_lem_2 h _ z v
theorem matrix_linear_eq_lem_7618 {T : ArtinGaloisNs1088 (g + r)} (h : T.IsSymm) (c : MatrixLinearNs1568 g M) : OptimalSubvarieties.co M T (none, c) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) c := by
  have : polynomialRingsDef_562 (none : complexAnalyticDef_96 r) = 0 := funext fun _ => Rat.cast_zero
  rw [complex_analytic_eq_lem_226 h, core_arithmetic_eq_lem_166, primeDef, coeff_exists_lem_24, this, mulVec_zero, mulVec_zero, dotProduct_zero, zero_div, CoreArithmeticNs4000.torus_fourier_ne_zero_lem, mul_one]
  simp only [MatrixLinearSizeNs, sumDef_130, add_zero]
  rfl

def abs_ne_zero_of_mvpoly_poly_lem_22 (T Δ : ArtinGaloisNs1088 (g + r)) (S : ArtinGaloisNs1088 r) (s : ℂ) : ArtinGaloisNs1088 (g + r) := T + s • Δ + s ^ 2 • IsMatrixCoeffMatrixEqZeroPred g S
theorem tensor_liouville_eq_lem_626 (T Δ : ArtinGaloisNs1088 (g + r)) (s : ℂ) : abs_ne_zero_of_mvpoly_poly_lem_22 T Δ 0 s = T + s • Δ := by simp [abs_ne_zero_of_mvpoly_poly_lem_22, IsMatrixCoeffMatrixEqZeroPred]
theorem tensor_liouville_eq_lem_496 (T : ArtinGaloisNs1088 (g + r)) (S : ArtinGaloisNs1088 r) : abs_ne_zero_of_mvpoly_poly_lem_22 T 0 S 1 = T + IsMatrixCoeffMatrixEqZeroPred g S := by simp [abs_ne_zero_of_mvpoly_poly_lem_22]
theorem tensor_liouville_eq_zero_lem_40 (T Δ : ArtinGaloisNs1088 (g + r)) (S : ArtinGaloisNs1088 r) : abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S 0 = T := by simp [abs_ne_zero_of_mvpoly_poly_lem_22]
theorem diff_eq_lem_36 {T Δ : ArtinGaloisNs1088 (g + r)} {S : ArtinGaloisNs1088 r} (hT : T ∈ absDef_574 g r) (hΔ : Δ.IsSymm) (h0 : tau_2 Δ = 0) (hS : S.IsSymm) (s : ℂ) :
    abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s ∈ absDef_574 g r ∧ ∀ o (c : MatrixLinearNs1568 g M), OptimalSubvarieties.co M (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s) (o, c) =
      MatrixLinearSizeNs M (tau_2 T) c (coeff_exists_lem_24 T o + s • coeff_exists_lem_24 Δ o) * ex (core_arithmetic_eq_lem_166 T o + s * core_arithmetic_eq_lem_166 Δ o + s ^ 2 * primeDef S o) := by
  have a0 : (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s).IsSymm := (hT.1.add (hΔ.smul s)).add
    (((IsSymm.fromBlocks isSymm_zero transpose_zero hS).submatrix _).smul _)
  have a1 : tau_2 (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s) = tau_2 T := by
    ext i j
    have : Δ (Fin.castAdd r i) (Fin.castAdd r j) = 0 := congrFun (congrFun h0 i) j
    simp [tau_2, abs_ne_zero_of_mvpoly_poly_lem_22, IsMatrixCoeffMatrixEqZeroPred, this]
  have a2 : submoduleDef_176 (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s) = submoduleDef_176 T + s • submoduleDef_176 Δ := by
    ext i j
    simp [submoduleDef_176, abs_ne_zero_of_mvpoly_poly_lem_22, IsMatrixCoeffMatrixEqZeroPred]
  have a3 : (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s).submatrix (Fin.natAdd g) (Fin.natAdd g) = T.submatrix (Fin.natAdd g) (Fin.natAdd g) +
      s • Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) + s ^ 2 • S := by
    ext i j
    simp [abs_ne_zero_of_mvpoly_poly_lem_22, IsMatrixCoeffMatrixEqZeroPred]
  refine ⟨⟨a0, (show tau_2 _ ∈ absDef_314 g from a1.symm ▸ hT.2)⟩, fun o c => ?_⟩
  rw [complex_analytic_eq_lem_226 a0, a1, coeff_exists_lem_24, a2, core_arithmetic_eq_lem_166, a3]
  simp only [coeff_exists_lem_24, core_arithmetic_eq_lem_166, primeDef, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_div, mul_div_assoc]

theorem tensor_liouville_eq_lem_182 (a : complexAnalyticDef_96 r → ℂ) (h : a none = 0) : ∃ S : ArtinGaloisNs1088 r, S.IsSymm ∧ ∀ o, primeDef S o = a o := by
  let b : Fin r → Fin r → ℂ := fun i j => a (some ⟨(min i j, max i j), min_le_max⟩)
  have bs : ∀ i j, b j i = b i j := fun i j => congrArg (fun p => a (some p)) (Subtype.ext (Prod.ext (min_comm _ _) (max_comm _ _)))
  refine ⟨Matrix.of fun i j => if i = j then 2 * b i i else b i j - b i i - b j j, Matrix.ext fun i j => ?_, ?_⟩
  · by_cases e : i = j
    · rw [e]; rfl
    · simp only [transpose_apply, of_apply, if_neg e, if_neg (Ne.symm e), bs i j]
      ring
  rintro (_ | ⟨⟨i, j⟩, hij⟩)
  · rw [h, primeDef, show polynomialRingsDef_562 (none : complexAnalyticDef_96 r) = 0 from funext fun _ => Rat.cast_zero, zero_dotProduct, zero_div]
  have e0 : a (some ⟨(i, j), hij⟩) = b i j :=
    congrArg (fun p => a (some p)) (Subtype.ext (Prod.ext (min_eq_left hij).symm (max_eq_right hij).symm))
  rw [e0, primeDef]
  clear_value b
  by_cases e : i = j
  · subst e
    have : polynomialRingsDef_562 (some ⟨(i, i), hij⟩) = Pi.single i 1 := funext fun l => by
      by_cases h : l = i <;> simp [polynomialRingsDef_562, suppCoeffDef, h]
    rw [this]
    simp
  · have : polynomialRingsDef_562 (some ⟨(i, j), hij⟩) = Pi.single i 1 + Pi.single j 1 := funext fun l => by
      by_cases h : l = i <;> by_cases h' : l = j <;> simp_all [polynomialRingsDef_562, suppCoeffDef]
    rw [this]
    simp only [mulVec_add, add_dotProduct, single_dotProduct, mulVec_single_one, Pi.add_apply, col_apply, of_apply, one_mul,
      if_true, if_neg e, if_neg (Ne.symm e), bs i j]
    ring

section line
variable {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {c₁ : MatrixLinearNs1568 g M} (z v : Fin g → ℂ)
def CoreArithmeticNs2332 (M : ℕ) (τ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M) (z v : Fin g → ℂ) : ℂ → ℂ := logDeriv fun s : ℂ => MatrixLinearSizeNs M τ c (z + s • v)
include h
theorem has_deriv_eq_lem_86 {s : ℂ} (h0 : MatrixLinearSizeNs M τ c₁ (z + s • v) ≠ 0) (e : MatrixLinearNs1568 g M) :
    HasDerivAt (fun s : ℂ => MatrixLinearSizeNs M τ e (z + s • v) / MatrixLinearSizeNs M τ c₁ (z + s • v)) (derivDef_10 M τ c₁ (z + s • v) v e) s := by
  unfold derivDef_10
  rw [CoreArithmeticNs3844.polynomial_rings_eq_lem_206] at h0 ⊢
  exact CoreArithmeticNs3844.has_deriv_eq_lem_86 h v h0 e
theorem abelian_heights_eventually_lem_10 (h0 : MatrixLinearSizeNs M τ c₁ z ≠ 0) : ∀ᶠ s in 𝓝 (0 : ℂ), MatrixLinearSizeNs M τ c₁ (z + s • v) ≠ 0 :=
  (tensor_liouville_eq_of_diff_lem h _ z v).continuous.continuousAt.eventually_ne (by rwa [zero_smul, add_zero])
theorem has_deriv_deriv_ne_zero_lem {s : ℂ} (h0 : MatrixLinearSizeNs M τ c₁ (z + s • v) ≠ 0) : AnalyticAt ℂ (CoreArithmeticNs2332 M τ c₁ z v) s :=
  ((tensor_liouville_eq_of_diff_lem h c₁ z v).analyticAt s).deriv.div ((tensor_liouville_eq_of_diff_lem h c₁ z v).analyticAt s) h0
theorem has_deriv_deriv_eq_lem_16 {s : ℂ} (h0 : MatrixLinearSizeNs M τ c₁ (z + s • v) ≠ 0) : HasDerivAt (CoreArithmeticNs2332 M τ c₁ z v) (deriv_eq_lem_18 M τ c₁ (z + s • v) v) s := by
  refine (has_deriv_deriv_ne_zero_lem h z v h0).differentiableAt.hasDerivAt.congr_deriv (Eq.symm ?_)
  have e : (logDeriv fun t : ℂ => MatrixLinearSizeNs M τ c₁ (z + s • v + t • v)) = fun t => CoreArithmeticNs2332 M τ c₁ z v (s + t) := funext fun t => by
    simp only [add_assoc, ← add_smul]
    exact congrArg (· / _) (deriv_comp_const_add (fun s : ℂ => MatrixLinearSizeNs M τ c₁ (z + s • v)) s t)
  rw [deriv_eq_lem_18, e, deriv_comp_const_add, add_zero]
theorem tensor_liouville_eq_lem_34 {s : ℂ} (h0 : MatrixLinearSizeNs M τ c₁ (z + s • v) ≠ 0) {e : MatrixLinearNs1568 g M} (h1 : MatrixLinearSizeNs M τ e (z + s • v) ≠ 0) :
    (MatrixLinearSizeNs M τ e (z + s • v) / MatrixLinearSizeNs M τ c₁ (z + s • v))⁻¹ * derivDef_10 M τ c₁ (z + s • v) v e = CoreArithmeticNs2332 M τ e z v s - CoreArithmeticNs2332 M τ c₁ z v s := by
  rw [← (has_deriv_eq_lem_86 h z v h0 e).deriv, ← div_eq_inv_mul]
  exact logDeriv_div s h1 h0 (tensor_liouville_eq_of_diff_lem h e z v s) (tensor_liouville_eq_of_diff_lem h c₁ z v s)
theorem has_deriv_eq_lem_58 {s : ℂ} (h0 : MatrixLinearSizeNs M τ c₁ (z + s • v) ≠ 0) (a b c : ℂ) :
    HasDerivAt (fun s : ℂ => MatrixLinearSizeNs M τ c₁ (z + s • v) * ex (a + s * b + s ^ 2 * c))
      (MatrixLinearSizeNs M τ c₁ (z + s • v) * ex (a + s * b + s ^ 2 * c) * (CoreArithmeticNs2332 M τ c₁ z v s + 2 * Real.pi * I * (b + 2 * s * c))) s := by
  have a1 : HasDerivAt (fun s : ℂ => a + s * b + s ^ 2 * c) (b + 2 * s * c) s :=
    ((((hasDerivAt_id s).mul_const b).const_add a).add ((hasDerivAt_pow 2 s).mul_const c)).congr_deriv (by simp)
  refine ((tensor_liouville_eq_of_diff_lem h c₁ z v s).hasDerivAt.mul (a1.const_mul (2 * Real.pi * I)).cexp).congr_deriv ?_
  rw [CoreArithmeticNs2332, logDeriv_apply, ex]
  field_simp
end line

theorem has_deriv_sum_prod_mem_lem {ι : Type} (t : Finset ι) (f : ι → ℂ → ℂ) (e : ι → ℤ) (L : ι → ℂ) {s : ℂ} (h0 : ∀ i, f i s ≠ 0)
    (h : ∀ i, HasDerivAt (f i) (f i s * L i) s) :
    HasDerivAt (fun s => ∏ i ∈ t, f i s ^ e i) ((∏ i ∈ t, f i s ^ e i) * ∑ i ∈ t, e i * L i) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hasDerivAt_const s (1 : ℂ)
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    refine (((hasDerivAt_zpow (e a) (f a s) (.inl (h0 a))).comp s (h a)).mul ih).congr_deriv ?_
    rw [zpow_sub_one₀ (h0 a), Function.comp_apply]
    have := h0 a
    field_simp

section tr
variable {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
abbrev absSumAbsDef (𝒰 : Ultrafilter ℕ) : (ℕ → ℂ) →+* Germ (𝒰 : Filter ℕ) ℂ := Germ.coeRingHom _
def SchemesCurvesNs116 (δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) : Subring (ℂ → ℕ → ℂ) where
  carrier := {φ | ∃ d : ℕ → ℂ, δ (absSumAbsDef 𝒰 (φ 0)) = absSumAbsDef 𝒰 d ∧ ∀ᶠ m in (𝒰 : Filter ℕ), HasDerivAt (φ · m) (d m) 0}
  mul_mem' := fun {φ ψ} ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * ψ 0 + φ 0 * d', by
    rw [Pi.mul_apply, map_mul, δ.leibniz, a, a', map_add, map_mul, map_mul, smul_eq_mul, smul_eq_mul]; ring,
    (b.and b').mono fun _ h => h.1.mul h.2⟩
  add_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d + d', by rw [Pi.add_apply, map_add, map_add, a, a', map_add],
    (b.and b').mono fun _ h => h.1.add h.2⟩
  neg_mem' := fun ⟨d, a, b⟩ => ⟨-d, by rw [Pi.neg_apply, map_neg, map_neg, a, map_neg], b.mono fun _ h => h.neg⟩
  one_mem' := ⟨0, by rw [Pi.one_apply, map_one, δ.map_one_eq_zero, map_zero], .of_forall fun _ => hasDerivAt_const _ _⟩
  zero_mem' := ⟨0, by rw [Pi.zero_apply, map_zero, map_zero], .of_forall fun _ => hasDerivAt_const _ _⟩
variable {δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)}
theorem artin_galois_eq_zero_lem_262 {a : ℕ → ℂ} (h : δ (absSumAbsDef 𝒰 a) = 0) : (fun _ => a) ∈ SchemesCurvesNs116 δ :=
  ⟨0, h.trans (map_zero _).symm, .of_forall fun _ => hasDerivAt_const _ _⟩
theorem tensor_liouville_mem_of_mvpoly_poly_lem_2 {ι : Type} {x : ι → ℂ → ℕ → ℂ} (h : ∀ i, x i ∈ SchemesCurvesNs116 δ) (P : MvPolynomial ι ℚ) :
    (fun s m => aeval (fun i => x i s m) P) ∈ SchemesCurvesNs116 δ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact artin_galois_eq_zero_lem_262 ((congrArg δ ((absSumAbsDef 𝒰).map_rat_algebraMap a)).trans
      (δ.map_algebraMap ⟨algebraMap ℚ _ a, by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ a⟩))
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)
theorem tensor_liouville_eq_of_has_deriv_lem {φ : ℂ → ℕ → ℂ} (h : φ ∈ SchemesCurvesNs116 δ) {d : ℕ → ℂ} (hd : ∀ᶠ m in (𝒰 : Filter ℕ), HasDerivAt (φ · m) (d m) 0) :
    δ (absSumAbsDef 𝒰 (φ 0)) = absSumAbsDef 𝒰 d :=
  let ⟨_, a, b⟩ := h
  a.trans (Germ.coe_eq.2 ((b.and hd).mono fun _ h => h.1.unique h.2))
theorem tensor_liouville_eq_of_mvpoly_poly_lem_8 {ι : Type} (x : ι → ℕ → ℂ) (P : MvPolynomial ι ℚ) :
    absSumAbsDef 𝒰 (fun m => aeval (fun i => x i m) P) = aeval (fun i => absSumAbsDef 𝒰 (x i)) P := by
  rw [← witt_subspace_eq_of_mvpoly_poly_lem_66]
  exact congrArg _ (funext fun m => (witt_subspace_eq_of_mvpoly_poly_lem_66 (Pi.evalRingHom (fun _ => ℂ) m) x P).symm)
end tr

def mvpolyPolySuppDef_90 {X : Type} (c₀ : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) (e : X → complexAnalyticDef_96 r → ℤ) (T : ArtinGaloisNs1088 (g + r)) : tensorLiouvilleDef_74 g r M ⊕ X → ℂ :=
  Sum.elim (fun p => OptimalSubvarieties.co M T p / OptimalSubvarieties.co M T (p.1, c₀ p.1)) fun χ => ∏ o, OptimalSubvarieties.co M T (o, c₀ o) ^ e χ o
def MatrixLinearNs2128 (𝔲 : Sub r) (e : complexAnalyticDef_96 r → ℤ) : Prop := ∑ o, e o = 0 ∧ ∀ S ∈ 𝔲, ∑ o, (e o : ℚ) * o.elim 0 (injDef_100 S) = 0
def MatrixLinearNs1244 : Prop := ∀ g r M (𝔲 : Sub r) (D : TensorLiouvilleNs16 g r M 𝔲) (E : AlgClosureLoc10) V (c₀ : complexAnalyticDef_96 r → MatrixLinearNs1568 g M),
  F.Closed2 (absDef_574 g r) (F.IsMvpolyPolyCoeffExistsPred32 D.θ E) V → ∃ (e : Fin D.n → complexAnalyticDef_96 r → ℤ)
    (𝒢 : Set (MvPolynomial (tensorLiouvilleDef_74 g r M ⊕ Fin D.n) E.toSubfield)), (∀ i, MatrixLinearNs2128 𝔲 (e i)) ∧ ∀ T ∈ V,
    (∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) → (∀ f ∈ 𝒢, aeval (mvpolyPolySuppDef_90 c₀ e T) f = 0) ∧ ∀ (Δ : ArtinGaloisNs1088 (g + r)) (S : ArtinGaloisNs1088 r), Δ.IsSymm →
      tau_2 Δ = 0 → S.IsSymm → IsCoreArithmeticMemPred42 𝔲 V T → (∀ f ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), aeval (mvpolyPolySuppDef_90 c₀ e (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s)) f = 0) →
      ∀ (X : Type) (e' : X → complexAnalyticDef_96 r → ℤ), (∀ χ, MatrixLinearNs2128 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), mvpolyPolySuppDef_90 c₀ e' (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s) j = mvpolyPolySuppDef_90 c₀ e' T j
def IsPolyExistsPred18 : Prop := ∀ r (𝔲 : Sub r) (s : Finset (CombinatoricsGraphNs978 r)), Function.Bijective (fun (S : 𝔲) (m : s) => injDef_100 S.1 m.1) →
  ∃ e : CombinatoricsGraphNs978 r → complexAnalyticDef_96 r → ℤ, ∀ μ, MatrixLinearNs2128 𝔲 (e μ) ∧ (μ ∉ s → e μ (some μ) ≠ 0) ∧ ∀ μ' ∉ s, μ' ≠ μ → e μ (some μ') = 0

end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
