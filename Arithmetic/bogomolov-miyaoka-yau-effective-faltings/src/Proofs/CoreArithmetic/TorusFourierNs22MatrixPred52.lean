import Mathlib.Algebra.Module.StablyFree.Basic
import Proofs.TorusFourier.TorusFourierNs22AbsMemPred46
import Proofs.ComplexAnalytic.TorusFourierNs22ComplexAnalyticEq

section

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def IsMatrixPropPred52 (Ω : Matrix n n ℂ) (L : AddSubgroup (WittSubspaceStruct296 n)) (F : MatrixStruct42 n → ℂ) :
    Prop :=
  ComplexAnalyticNs112 Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧
    complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 b) F = ε • F

structure CoreArithmeticStruct440 {M : artinGaloisDef_1604} (E : ℚ → artinGaloisDef_782) (θ : WittSubspaceStruct296 n →
    artinGaloisDef_782) (Φ : primeDef_158 M →* AddMonoid.End (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n)) :
    Prop where
  matrixDef_210 : ∀ r, 2 ≤ r → ArtinGaloisNs1016 r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, IsWittSubspacePropPred48 E θ g.1 N U ∧ ∀ a : WittSubspaceStruct296 n,
    N • a ∈ submoduleMatrixPrimeDef n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset artinGaloisDef_782, ∀ g : primeDef_158 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  polynomial_rings_eq_zero_of_inj_lem_4 : ∃ m, ∀ g : primeDef_158 M, IsPrimeExistsPred10 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  artinGaloisDef_132 : ∀ e : artinGaloisDef_782 →+* ℂ, ∃ Ω F, ComplexAnalyticNs12 Ω ∧ IsMatrixPropPred52 Ω (submoduleMatrixPrimeDef n) F ∧
    ∀ N : ℕ, N ≠ 0 → ∃ U : WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n,
    (∀ l ∈ submoduleMatrixPrimeDef n, U l ∈ submoduleMatrixPrimeDef n) ∧ ∀ a, N • a ∈ submoduleMatrixPrimeDef n →
      e (θ a) = F (wittSubspaceDef_998 (U a)) ∧
      ∀ b, N • b ∈ submoduleMatrixPrimeDef n →
        e (E (wittSubspaceDef_194 a b)) = wittSubspaceDef_304 (wittSubspaceDef_194 (U a) (U b))

structure MatrixStruct30 (e : artinGaloisDef_782 →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ →
    artinGaloisDef_782) (θ : WittSubspaceStruct296 n → artinGaloisDef_782) : Prop where
  sg : ComplexAnalyticNs12 Ω
  ex : ∀ t, e (E t) = wittSubspaceDef_304 t
  mvpolyPolyDef_720 : ∀ a, matrixDef_518 Ω (wittSubspaceDef_998 a) = c * e (θ a)

end ExplicitBounds.TorusFourierNs22

end

namespace ExplicitBounds.TorusFourierNs22

open Matrix
open NumberField
section
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def IsMatrixPropPred48 (Ω : Matrix n n ℂ) (Ω' : Matrix n' n' ℂ) (φ : WittSubspaceStruct296 n → WittSubspaceStruct296 n') :
    Prop :=
  ∃ N : Matrix n' n ℂ, ∀ a, matrixDef_640 Ω' (wittSubspaceDef_998 (φ a)) = N *ᵥ matrixDef_640 Ω
    (wittSubspaceDef_998 a)

end

end ExplicitBounds.TorusFourierNs22

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22

open Matrix
open NumberField

structure CoreArithmeticStruct62 {n : Type} [Fintype n] [DecidableEq n] {M : artinGaloisDef_1604} (E : ℚ →
    artinGaloisDef_782) (θ : WittSubspaceStruct296 n → artinGaloisDef_782)
    (Φ : primeDef_158 M →* AddMonoid.End (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, IsWittSubspacePropPred48 E θ g.1 N U ∧ ∀ a : WittSubspaceStruct296 n,
    N • a ∈ submoduleMatrixPrimeDef n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset artinGaloisDef_782, ∀ g : primeDef_158 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

structure CombinatoricsGraphNs302 {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n') (N : ℕ) : Prop where
  lin : ∀ i, IsMatrixPropPred48 Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, wittSubspaceDef_194 (φ i a) (φ i b) = wittSubspaceDef_194 a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ submoduleMatrixPrimeDef n, N • φ i a ∈ submoduleMatrixPrimeDef n'

end ExplicitBounds.TorusFourierNs22

end

end

section

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : artinGaloisDef_1604} [NumberField M] {E : ℚ →
    artinGaloisDef_782} {θ : WittSubspaceStruct296 n → artinGaloisDef_782}
  {Φ : primeDef_158 M →* AddMonoid.End (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n)} {e : artinGaloisDef_782 →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (WittSubspaceStruct296 n)} {R : Finset (WittSubspaceStruct296 n)} {F : MatrixStruct42 n → ℂ}
section
open Complex

theorem core_arithmetic_ne_zero_lem_586 (h : ComplexAnalyticNs12 Ω) :
    ∃ J : MatrixStruct42 n → MatrixStruct42 n, (∀ a, matrixDef_640 Ω (J a) = Complex.I • matrixDef_640 Ω a) ∧
    (∀ a b, wittSubspaceDef_82 (J a) (J b) = wittSubspaceDef_82 a b ∧
      wittSubspaceDef_82 (J a) b = wittSubspaceDef_82 (J b) a) ∧
      ∀ a ≠ 0, 0 < wittSubspaceDef_82 (J a) a := by
  obtain ⟨E, hE⟩ := h.complex_analytic_eq_lem_676
  choose J matrix_eq_zero_lem_168 using fun a => E.surjective (Complex.I • matrixDef_640 Ω a)
  rw [hE] at matrix_eq_zero_lem_168
  have d := matrix_linear_eq_lem_1098 h.1
  have im : ∀ a b : MatrixStruct42 n,
    (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω b).im = a.1 ⬝ᵥ Ω.map im *ᵥ b.1 := fun a b => by
    rw [matrix_linear_eq_lem_6356, ← matrix_linear_eq_lem_6370]
    simp [matrixDef_640, matrixDef_856]
  refine ⟨J, matrix_eq_zero_lem_168, fun a b => ?_, fun a ha => ?_⟩
  · have e₁ := d (J a) (J b)
    have e₂ := d (J a) b
    have e₃ := d (J b) a
    simp only [matrix_eq_zero_lem_168, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
    have : (wittSubspaceDef_82 (J a) (J b) : ℂ) = wittSubspaceDef_82 a b + Complex.I *
      (wittSubspaceDef_82 (J a) b - wittSubspaceDef_82 (J b) a) := by
      linear_combination -e₁ + Complex.I * e₂ - Complex.I * e₃ + d a b +
        (matrixDef_856 b.1 ⬝ᵥ matrixDef_640 Ω a - matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω b) * I_mul_I
    exact ⟨by simpa using congrArg Complex.re this, by simpa [sub_eq_zero] using (congrArg
      Complex.im this).symm⟩
  · have e₁ := congrArg Complex.re (d (J a) a)
    have e₂ := im (J a) (J a)
    simp only [matrix_eq_zero_lem_168, dotProduct_smul, smul_eq_mul, add_re, I_mul_re, I_mul_im, ofReal_re, im] at e₁ e₂
    have p := fun x => h.2.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at p
    refine (add_nonneg (p a.1) (p (J a).1)).lt_of_ne' (fun q => ha ?_) |>.trans_eq (by linarith)
    have z : ∀ x : n → ℝ, x ⬝ᵥ Ω.map Complex.im *ᵥ x = 0 → x = 0 := fun x e => by_contra fun n =>
      (h.2.dotProduct_mulVec_pos n).ne' e
    have a1 := z a.1 (by linarith [p a.1, p (J a).1])
    have a2 := z (J a).1 (by linarith [p a.1, p (J a).1])
    refine Prod.ext a1 (funext fun i => ?_)
    have := (congrArg (fun v => (v i).im) (matrix_eq_zero_lem_168 a)).symm
    simpa [matrixDef_640, a1, a2, matrixDef_856, mulVec, dotProduct] using this

variable (Ω) in
noncomputable def matrixDef_146 (T : MatrixStruct42 n → MatrixStruct42 n) : Matrix n n ℂ :=
  (Matrix.of fun j => matrixDef_640 Ω (T (Pi.single j 1, 0)))ᵀ

variable (Ω) in
noncomputable def IsMatrixBijEqPred2 (T : MatrixStruct42 n → MatrixStruct42 n) : Matrix n n ℂ :=
  (Matrix.of fun j => matrixDef_640 Ω (T (0, Pi.single j 1)))ᵀ

omit [DecidableEq n] in
theorem bij_prop_lem_24 {T : MatrixStruct42 n →ₗ[ℝ] MatrixStruct42 n} (hs : ∀ a b,
    wittSubspaceDef_82 (T a) (T b) = wittSubspaceDef_82 a b) :
    Function.Bijective T := by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [wittSubspaceDef_82, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg,
      sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by
      linarith))
  exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩

theorem det_ne_zero_lem_36 (h : ComplexAnalyticNs12 Ω)
    {T₀ : MatrixStruct42 n →ₗ[ℝ] MatrixStruct42 n} (k : ∀ a b,
    wittSubspaceDef_82 (T₀ a) (T₀ b) = wittSubspaceDef_82 a b) :
    (IsMatrixBijEqPred2 Ω T₀).det ≠ 0 ∧
      ComplexAnalyticNs12 ((IsMatrixBijEqPred2 Ω T₀)⁻¹ * matrixDef_146 Ω T₀) ∧
      ∀ a, matrixDef_640 Ω (T₀ a) = IsMatrixBijEqPred2 Ω T₀ *ᵥ matrixDef_640
        ((IsMatrixBijEqPred2 Ω T₀)⁻¹ * matrixDef_146 Ω T₀) a := by
  obtain ⟨T, rfl⟩ : ∃ T : MatrixStruct42 n ≃ₗ[ℝ] MatrixStruct42 n, T₀ = T :=
    ⟨.ofBijective T₀ (bij_prop_lem_24 k), rfl⟩
  replace k : ∀ a b, wittSubspaceDef_82 (T a) (T b) = wittSubspaceDef_82 a b := k
  obtain ⟨J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := core_arithmetic_ne_zero_lem_586 h
  obtain ⟨E, hE⟩ := h.complex_analytic_eq_lem_676
  let φ := T.trans E.toLinearEquiv
  have h_step_hyp_60618 : ∀ a, φ a = matrixDef_640 Ω (T a) := fun a => congrFun hE _
  let K := fun a => T.symm (J (T a))
  have φK : ∀ a, φ (K a) = Complex.I • φ a := fun a => by rw [h_step_hyp_60618, h_step_hyp_60618, T.apply_symm_apply, mvpolyPolyDef_950]
  have k' : ∀ a b, wittSubspaceDef_82 (T.symm a) b = wittSubspaceDef_82 a (T b) := fun a b => by
    rw [← k, T.apply_symm_apply]
  have linear_recurrence_eq_lem_500 : ∀ a b, wittSubspaceDef_82 (K a) (K b) = wittSubspaceDef_82 a b ∧
    wittSubspaceDef_82 (K a) b = wittSubspaceDef_82 (K b) a := fun a b =>
    ⟨by rw [k', T.apply_symm_apply, (core_arithmetic_eq_lem_9840 _ _).1, k], by rw [k', k', (core_arithmetic_eq_lem_9840 _ _).2]⟩
  have linear_recurrence_eq_lem_320 : ∀ a ≠ 0, 0 < wittSubspaceDef_82 (K a) a := fun a ha => k' _ _ ▸ prop_fld_68 _ (by simpa using ha)
  have e : ∀ a : MatrixStruct42 n,
    φ a = matrixDef_146 Ω T.toLinearMap *ᵥ matrixDef_856 a.1 + IsMatrixBijEqPred2 Ω
    T.toLinearMap *ᵥ matrixDef_856 a.2 :=
    fun a => by
      conv_lhs => rw [show a = ∑ i, a.1 i • (Pi.single i 1, 0) + ∑ i, a.2 i • (0, Pi.single i 1) by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
      simp only [map_add, map_sum, map_smul]
      simp only [h_step_hyp_60618]
      ext i
      simp [matrixDef_146, IsMatrixBijEqPred2, mulVec, dotProduct, matrixDef_856, mul_comm]
  generalize matrixDef_146 Ω T.toLinearMap = A, IsMatrixBijEqPred2 Ω T.toLinearMap = N at e ⊢
  have c0 : matrixDef_856 (0 : n → ℝ) = 0 := torus_fourier_eq_zero_lem_6
  have u : IsUnit N := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero N.mulVecLin).2
    fun v q => by
      have s : v = matrixDef_856 (fun i => (v i).re) + Complex.I • matrixDef_856 fun i =>
        (v i).im := by
        ext i
        simp [matrixDef_856, mul_comm Complex.I]
      generalize (fun i => (v i).re) = x, (fun i => (v i).im) = y at s
      subst s
      have z : (0, x) + K (0, y) = 0 := φ.map_eq_zero_iff.1 (by
        rw [map_add, φK, e, e]
        simpa [c0, mulVec_add, mulVec_smul] using q)
      have sumDef_200 : ((0, y) : MatrixStruct42 n) = 0 := by_contra fun m => (linear_recurrence_eq_lem_320 _ m).ne' (by
        rw [eq_neg_of_add_eq_zero_right z]
        simp [wittSubspaceDef_82])
      obtain rfl : y = 0 := congrArg Prod.snd sumDef_200
      simp only [mulVecLin_apply, c0, smul_zero, add_zero] at q ⊢
      have : φ (0, x) = 0 := by rw [e, c0, mulVec_zero, zero_add, q]
      rw [show x = 0 from congrArg Prod.snd (φ.map_eq_zero_iff.1 this), c0])
  have u' := (isUnit_iff_isUnit_det _).1 u
  have p : ∀ a, N *ᵥ matrixDef_640 (N⁻¹ * A) a = φ a := fun a => by
    rw [matrixDef_640, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u', e]
  generalize N⁻¹ * A = W at p
  have w : ∀ x, K (0, W.map im *ᵥ x) = (x, -(W.map Complex.re *ᵥ x)) := fun x =>
    φ.injective (by
      rw [φK, ← p, ← p, ← mulVec_smul]
      congr 1
      ext i
      apply Complex.ext <;> simp [matrixDef_640, matrixDef_856, mulVec, dotProduct])
  have s1 : ∀ i j, (W i j).re = (W j i).re ∧ (W i j).im = (W j i).im := fun i j => by
    have := linear_recurrence_eq_lem_500 (0, W.map im *ᵥ Pi.single i 1) (0, W.map im *ᵥ Pi.single j 1)
    simp only [w] at this
    simpa [wittSubspaceDef_82, sub_eq_zero, neg_add_eq_zero] using this
  refine ⟨u'.ne_zero, ⟨Matrix.ext fun i j => Complex.ext (s1 j i).1 (s1 j i).2,
    .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simpa using (s1 j i).2) fun x hx => ?_⟩,
    fun a => (h_step_hyp_60618 a).symm.trans (p a).symm⟩
  have := linear_recurrence_eq_lem_320 (0, W.map im *ᵥ x) fun q => hx (by
    have := w x
    rw [q] at this
    have z : φ (K 0) = 0 := by rw [φK, map_zero, smul_zero]
    rw [φ.map_eq_zero_iff.1 z] at this
    exact (congrArg Prod.fst this).symm)
  rw [w] at this
  simpa [wittSubspaceDef_82] using this

end

omit [Fintype n] [DecidableEq n] in
theorem core_arithmetic_eq_lem_4126 (a b : WittSubspaceStruct296 n) :
    wittSubspaceDef_998 (a + b) = wittSubspaceDef_998 a + wittSubspaceDef_998 b := by ext <;> simp [wittSubspaceDef_998]

omit [DecidableEq n] in
theorem core_arithmetic_eq_lem_8998 (a b : WittSubspaceStruct296 n) :
    wittSubspaceDef_82 (wittSubspaceDef_998 a) (wittSubspaceDef_998 b) = wittSubspaceDef_194 a b := by
      simp [wittSubspaceDef_82, wittSubspaceDef_194, wittSubspaceDef_998, dotProduct]

theorem core_arithmetic_exists_lem_1378 : DenseRange (wittSubspaceDef_998 : WittSubspaceStruct296 n → MatrixStruct42 n) :=
  abs_eq_lem_900.mono fun _ => complex_analytic_exists_lem_112

theorem core_arithmetic_eq_lem_5754 {T : WittSubspaceStruct296 n ≃ₗ[ℚ] WittSubspaceStruct296 n} (h : ∀ a b,
    wittSubspaceDef_194 (T a) (T b) = wittSubspaceDef_194 a b) :
    ∃ T' : MatrixStruct42 n →L[ℝ] MatrixStruct42 n, (∀ a, T' (wittSubspaceDef_998 a) = wittSubspaceDef_998 (T a)) ∧ ∀ a b,
      wittSubspaceDef_82 (T' a) (T' b) = wittSubspaceDef_82 a b := by
  let r : WittSubspaceStruct296 n →ₗ[ℚ] MatrixStruct42 n :=
    (AddMonoidHom.mk' wittSubspaceDef_998 core_arithmetic_eq_lem_4126).toRatLinearMap
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T' := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => wittSubspaceDef_998 (T (b' i)))
  have e : ∀ a, T' (wittSubspaceDef_998 a) = wittSubspaceDef_998 (T a) := LinearMap.congr_fun (b'.ext
    (f₁ := (T'.toLinearMap.restrictScalars ℚ).comp r) (f₂ := r.comp T.toLinearMap) fun i => by
      have : wittSubspaceDef_998 (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [wittSubspaceDef_998, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (wittSubspaceDef_998 (b' i)) = _
      rw [this, b.constr_basis]
      rfl)
  refine ⟨T', e, fun x y => core_arithmetic_exists_lem_1378.induction_on₂ (p := fun x y =>
    wittSubspaceDef_82 (T' x) (T' y) = wittSubspaceDef_82 x y)
    (isClosed_eq (by unfold wittSubspaceDef_82; fun_prop) (by
      unfold wittSubspaceDef_82; fun_prop)) (fun a b => ?_) x y⟩
  rw [e, e, core_arithmetic_eq_lem_8998, core_arithmetic_eq_lem_8998, h]

end ExplicitBounds.TorusFourierNs22

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : artinGaloisDef_1604} [NumberField M]
  {E : ℚ → artinGaloisDef_782} {θ : WittSubspaceStruct296 n → artinGaloisDef_782} {Φ : primeDef_158 M →* AddMonoid.End
    (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n)} {θ' : WittSubspaceStruct296 n' → artinGaloisDef_782}
  {Φ' : primeDef_158 M →* AddMonoid.End (WittSubspaceStruct296 n' ⧸ submoduleMatrixPrimeDef n')} {e : artinGaloisDef_782 →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def coreArithmeticDef_288 (l : ℝ →ₗ[ℚ] ℚ) : MatrixStruct42 n →ₗ[ℚ] WittSubspaceStruct296 n :=
  (l.compLeft n).prodMap (l.compLeft n)

noncomputable def coreArithmeticDef_580 : WittSubspaceStruct296 n →ₗ[ℚ] MatrixStruct42 n :=
  (AddMonoidHom.mk' wittSubspaceDef_998 core_arithmetic_eq_lem_4126).toRatLinearMap

omit [Fintype n] in
theorem core_arithmetic_eq_lem_8848 (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : WittSubspaceStruct296 n) :
    coreArithmeticDef_288 l (t • wittSubspaceDef_998 a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [coreArithmeticDef_288, wittSubspaceDef_998, this]

omit [Fintype n] in
theorem core_arithmetic_eq_lem_17092 {x y : MatrixStruct42 n} (h : ∀ l,
    coreArithmeticDef_288 l x = coreArithmeticDef_288 l y) : x = y := by
  have : ∀ s t : ℝ, (∀ l : ℝ →ₗ[ℚ] ℚ, l s = l t) → s = t := fun s t e => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, e, sub_self])
  exact Prod.ext (funext fun i => this _ _ fun l => congrFun (congrArg Prod.fst (h l)) i)
    (funext fun i => this _ _ fun l => congrFun (congrArg Prod.snd (h l)) i)

theorem core_arithmetic_eq_lem_8240 :
    ∃ (b : Module.Basis (n ⊕ n) ℝ (MatrixStruct42 n)) (b' : Module.Basis (n ⊕ n) ℚ (WittSubspaceStruct296 n)),
    (∀ i, wittSubspaceDef_998 (b' i) = b i) ∧ ∀ a ∈ submoduleMatrixPrimeDef n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [wittSubspaceDef_998, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := complex_analytic_eq_lem_902.1 ha
    rcases i with i | i <;> simp

theorem core_arithmetic_prop_lem_2866 {p : MatrixStruct42 n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y →
    p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • wittSubspaceDef_998 a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := core_arithmetic_eq_lem_8240 (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem core_arithmetic_eq_lem_14106 (φ : WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n') :
    ∃ φ' : MatrixStruct42 n →ₗ[ℝ] MatrixStruct42 n', (∀ a, φ' (wittSubspaceDef_998 a) = wittSubspaceDef_998 (φ a)) ∧
    ∀ l x, coreArithmeticDef_288 l (φ' x) = φ (coreArithmeticDef_288 l x) := by
  obtain ⟨b, b', e, -⟩ := core_arithmetic_eq_lem_8240 (n := n)
  have k : ∀ a, b.constr ℝ (fun i => wittSubspaceDef_998 (φ (b' i))) (wittSubspaceDef_998 a) = wittSubspaceDef_998
    (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => wittSubspaceDef_998 (φ (b' i))).restrictScalars ℚ).comp coreArithmeticDef_580)
    (f₂ := coreArithmeticDef_580.comp φ) fun i => by
      change b.constr ℝ _ (wittSubspaceDef_998 (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => core_arithmetic_prop_lem_2866 (by simp) (fun x y p q => by
    simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, core_arithmetic_eq_lem_8848, core_arithmetic_eq_lem_8848, map_smul]

end

structure CoreArithmeticNs2314 (Ω : Matrix n n ℂ) (P : MatrixStruct42 n ≃ₗ[ℝ] (n →
    ℂ)) (J : MatrixStruct42 n →ₗ[ℝ] MatrixStruct42 n)
    (j : (ℝ →ₗ[ℚ] ℚ) → WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n) : Prop where
  p : ∀ a, P a = matrixDef_640 Ω a
  i : ∀ a, P (J a) = Complex.I • P a
  j : ∀ l a, j l a = coreArithmeticDef_288 l (J (wittSubspaceDef_998 a))
  adj : ∀ a b, wittSubspaceDef_82 (J a) b = wittSubspaceDef_82 (J b) a
  pos : ∀ a ≠ 0, 0 < wittSubspaceDef_82 (J a) a

theorem core_arithmetic_exists_lem_278 (h : ComplexAnalyticNs12 Ω) :
    ∃ P J j, CoreArithmeticNs2314 Ω P J j := by
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  obtain ⟨J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := core_arithmetic_ne_zero_lem_586 h
  rw [← hP] at mvpolyPolyDef_950
  let J' : MatrixStruct42 n →ₗ[ℝ] MatrixStruct42 n :=
    ⟨⟨J, fun a b => P.injective (by simp only [mvpolyPolyDef_950, map_add, smul_add])⟩,
    fun t a => P.injective (by simp only [mvpolyPolyDef_950, map_smul, RingHom.id_apply]; exact smul_comm _ _ _)⟩
  exact ⟨P.toLinearEquiv, J', fun l =>
    coreArithmeticDef_288 l ∘ₗ J'.restrictScalars ℚ ∘ₗ coreArithmeticDef_580, congrFun hP, mvpolyPolyDef_950,
    fun _ _ => rfl, fun a b => (core_arithmetic_eq_lem_9840 a b).2, prop_fld_68⟩

variable {P : MatrixStruct42 n ≃ₗ[ℝ] (n → ℂ)} {J : MatrixStruct42 n →ₗ[ℝ] MatrixStruct42 n} {j : (ℝ →ₗ[ℚ] ℚ) →
    WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n}
  {P' : MatrixStruct42 n' ≃ₗ[ℝ] (n' → ℂ)} {J' : MatrixStruct42 n' →ₗ[ℝ] MatrixStruct42 n'} {j' : (ℝ →ₗ[ℚ] ℚ) →
    WittSubspaceStruct296 n' →ₗ[ℚ] WittSubspaceStruct296 n'}

theorem CoreArithmeticNs2314.core_arithmetic_iff_lem_68 (h : CoreArithmeticNs2314 Ω P J j)
    (h' : CoreArithmeticNs2314 Ω' P' J' j') {φ : WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n'} :
    IsMatrixPropPred48 Ω Ω' φ ↔ ∀ l a, φ (j l a) = j' l (φ a) := by
  obtain ⟨φ', p, q⟩ := core_arithmetic_eq_lem_14106 φ
  constructor
  · rintro ⟨N, hN⟩ l a
    have : ∀ x, P' (φ' x) = N *ᵥ P x := core_arithmetic_prop_lem_2866 (by simp)
      (fun x y p q => by simp only [map_add, p, q, mulVec_add]) fun t a => by
        rw [map_smul, map_smul, map_smul, mulVec_smul, p, h.p, h'.p, hN]
    rw [h.j, h'.j, ← q, ← p]
    refine congrArg _ (P'.injective ?_)
    rw [this, h.i, h'.i, this, mulVec_smul]
  · intro k
    have c : ∀ x, φ' (J x) = J' (φ' x) := core_arithmetic_prop_lem_2866 (by simp)
      (fun x y p q => by simp only [map_add, p, q]) fun t a => by
        simp only [map_smul]
        exact congrArg _ (core_arithmetic_eq_lem_17092 fun l => by rw [q, ← h.j, k, h'.j, p])
    have c' : ∀ z, P' (φ' (P.symm (Complex.I • z))) = Complex.I • P' (φ' (P.symm z)) := fun z => by
      rw [← h'.i, ← c]
      refine congrArg _ (congrArg _ (P.injective ?_))
      rw [h.i, P.apply_symm_apply, P.apply_symm_apply]
    let f : (n → ℂ) →ₗ[ℂ] n' → ℂ := ⟨⟨fun z => P' (φ' (P.symm z)), fun _ _ => by
      simp only [map_add]⟩, fun s z => by
        have e : ∀ {m : Type} (z : m → ℂ), s • z = s.re • z + s.im • Complex.I • z := fun z => by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          linear_combination (-z i) * Complex.re_add_im s
        simp only [RingHom.id_apply]
        rw [e, e]
        simp only [map_add, map_smul, c']⟩
    refine ⟨LinearMap.toMatrix' f, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← h.p, ← h'.p, ← p]
    exact congrArg _ (congrArg _ (P.symm_apply_apply _).symm)

end ExplicitBounds.TorusFourierNs22

end

end
