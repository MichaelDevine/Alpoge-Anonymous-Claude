import Proofs.CoreArithmetic.CoreArithmeticNs3620MatrixMatrixExists
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticNe

namespace CoreArithmeticNs3620

open ArtinGaloisNs790 PolynomialRingsNs410 CoreArithmeticNs1168.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : AlgClosureLoc10} [NumberField M]
  {E : ℚ → AlgebraicNumbers} {θ : PolynomialRingsStruct384 n → AlgebraicNumbers} {Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ PolynomialRingsNs410.MatrixLinearNs2444 n)} {θ' : PolynomialRingsStruct384 n' → AlgebraicNumbers}
  {Φ' : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n' ⧸ PolynomialRingsNs410.MatrixLinearNs2444 n')} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def coreArithmeticDef_1696 (l : ℝ →ₗ[ℚ] ℚ) : V n →ₗ[ℚ] PolynomialRingsStruct384 n := (l.compLeft n).prodMap (l.compLeft n)

noncomputable def coreArithmeticDef_2582 : PolynomialRingsStruct384 n →ₗ[ℚ] V n := (AddMonoidHom.mk' linear_recurrence_eq_of_computable_lem core_arithmetic_lt_lem_658).toRatLinearMap

omit [Fintype n] in
theorem core_arithmetic_eq_lem_25428 (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : PolynomialRingsStruct384 n) : coreArithmeticDef_1696 l (t • linear_recurrence_eq_of_computable_lem a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [coreArithmeticDef_1696, linear_recurrence_eq_of_computable_lem, this]

omit [Fintype n] in
theorem core_arithmetic_eq_lem_9872 {x y : V n} (h : ∀ l, coreArithmeticDef_1696 l x = coreArithmeticDef_1696 l y) : x = y := by
  have : ∀ s t : ℝ, (∀ l : ℝ →ₗ[ℚ] ℚ, l s = l t) → s = t := fun s t e => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, e, sub_self])
  exact Prod.ext (funext fun i => this _ _ fun l => congrFun (congrArg Prod.fst (h l)) i)
    (funext fun i => this _ _ fun l => congrFun (congrArg Prod.snd (h l)) i)

theorem core_arithmetic_eq_lem_9742 : ∃ (b : Module.Basis (n ⊕ n) ℝ (V n)) (b' : Module.Basis (n ⊕ n) ℚ (PolynomialRingsStruct384 n)),
    (∀ i, linear_recurrence_eq_of_computable_lem (b' i) = b i) ∧ ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [linear_recurrence_eq_of_computable_lem, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := CoreArithmeticNs2794.polynomial_rings_iff_lem_140.1 ha
    rcases i with i | i <;> simp

theorem core_arithmetic_prop_lem_510 {p : V n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y → p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • linear_recurrence_eq_of_computable_lem a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := core_arithmetic_eq_lem_9742 (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem core_arithmetic_eq_lem_3630 (φ : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n') : ∃ φ' : V n →ₗ[ℝ] V n', (∀ a, φ' (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (φ a)) ∧
    ∀ l x, coreArithmeticDef_1696 l (φ' x) = φ (coreArithmeticDef_1696 l x) := by
  obtain ⟨b, b', e, -⟩ := core_arithmetic_eq_lem_9742 (n := n)
  have k : ∀ a, b.constr ℝ (fun i => linear_recurrence_eq_of_computable_lem (φ (b' i))) (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => linear_recurrence_eq_of_computable_lem (φ (b' i))).restrictScalars ℚ).comp coreArithmeticDef_2582)
    (f₂ := coreArithmeticDef_2582.comp φ) fun i => by
      change b.constr ℝ _ (linear_recurrence_eq_of_computable_lem (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => core_arithmetic_prop_lem_510 (by simp) (fun x y p q => by simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, core_arithmetic_eq_lem_25428, core_arithmetic_eq_lem_25428, map_smul]

end

structure CoreArithmeticNs2956 (Ω : Matrix n n ℂ) (P : V n ≃ₗ[ℝ] (n → ℂ)) (J : V n →ₗ[ℝ] V n)
    (j : (ℝ →ₗ[ℚ] ℚ) → PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n) : Prop where
  p : ∀ a, P a = convex_measure_exists_lem_240 Ω a
  i : ∀ a, P (J a) = Complex.I • P a
  j : ∀ l a, j l a = coreArithmeticDef_1696 l (J (linear_recurrence_eq_of_computable_lem a))
  adj : ∀ a b, sym (J a) b = sym (J b) a
  pos : ∀ a ≠ 0, 0 < sym (J a) a

theorem core_arithmetic_exists_lem_216 (h : MatrixLinearNs1282 Ω) : ∃ P J j, CoreArithmeticNs2956 Ω P J j := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  obtain ⟨J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := core_arithmetic_ne_zero_lem_398 h
  rw [← hP] at mvpolyPolyDef_950
  let J' : V n →ₗ[ℝ] V n := ⟨⟨J, fun a b => P.injective (by simp only [mvpolyPolyDef_950, map_add, smul_add])⟩,
    fun t a => P.injective (by simp only [mvpolyPolyDef_950, map_smul, RingHom.id_apply]; exact smul_comm _ _ _)⟩
  exact ⟨P.toLinearEquiv, J', fun l => coreArithmeticDef_1696 l ∘ₗ J'.restrictScalars ℚ ∘ₗ coreArithmeticDef_2582, congrFun hP, mvpolyPolyDef_950,
    fun _ _ => rfl, fun a b => (core_arithmetic_eq_lem_9840 a b).2, prop_fld_68⟩

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → PolynomialRingsStruct384 n' →ₗ[ℚ] PolynomialRingsStruct384 n'}

theorem CoreArithmeticNs2956.matrix_linear_prop_of_mvpoly_poly_lem_16 (h : CoreArithmeticNs2956 Ω P J j) (h' : CoreArithmeticNs2956 Ω' P' J' j') {φ : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n'} :
    IsMatrixMatrixExistsPred6 Ω Ω' φ ↔ ∀ l a, φ (j l a) = j' l (φ a) := by
  obtain ⟨φ', p, q⟩ := core_arithmetic_eq_lem_3630 φ
  constructor
  · rintro ⟨N, hN⟩ l a
    have : ∀ x, P' (φ' x) = N *ᵥ P x := core_arithmetic_prop_lem_510 (by simp)
      (fun x y p q => by simp only [map_add, p, q, mulVec_add]) fun t a => by
        rw [map_smul, map_smul, map_smul, mulVec_smul, p, h.p, h'.p, hN]
    rw [h.j, h'.j, ← q, ← p]
    refine congrArg _ (P'.injective ?_)
    rw [this, h.i, h'.i, this, mulVec_smul]
  · intro k
    have c : ∀ x, φ' (J x) = J' (φ' x) := core_arithmetic_prop_lem_510 (by simp)
      (fun x y p q => by simp only [map_add, p, q]) fun t a => by
        simp only [map_smul]
        exact congrArg _ (core_arithmetic_eq_lem_9872 fun l => by rw [q, ← h.j, k, h'.j, p])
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

end CoreArithmeticNs3620
