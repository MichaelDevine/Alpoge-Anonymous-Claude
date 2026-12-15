import Proofs.CombinatoricsGraph.CoreArithmeticNs3620CombinatoricsGraphExists
import Proofs.CoreArithmetic.JCoreArithmeticNe
import Proofs.ArtinGalois.ArtinGaloisNs970AlgebraicNumbers

open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620
open ArtinGaloisNs790 hiding AlgebraicNumbers
open ArtinGaloisNs970 (AlgebraicNumbers)
open scoped InnerProductSpace
noncomputable section
namespace CoreArithmeticNs1650

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AlgClosureLoc10} [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}
section
variable (q : n ≃ n')

def IsMatrixDetNeZeroPred8 (a : V n') : V n := (a.1 ∘ q, a.2 ∘ q)

def coreArithmeticDef_224 : PolynomialRingsStruct384 n' →ₗ[ℚ] PolynomialRingsStruct384 n where
  toFun a := (a.1 ∘ q, a.2 ∘ q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem core_arithmetic_lt_lem_64 (a : V n) : IsMatrixDetNeZeroPred8 q (IsMatrixDetNeZeroPred8 q.symm a) = a := by ext <;> simp [IsMatrixDetNeZeroPred8]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem core_arithmetic_lt_lem_486 (a : PolynomialRingsStruct384 n) : coreArithmeticDef_224 q (coreArithmeticDef_224 q.symm a) = a := by ext <;> simp [coreArithmeticDef_224]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem core_arithmetic_mem_lem_488 {a : PolynomialRingsStruct384 n'} (h : a ∈ MatrixLinearNs2444 n') : coreArithmeticDef_224 q a ∈ MatrixLinearNs2444 n :=
  ⟨fun i _ => h.1 (q i) trivial, fun i _ => h.2 (q i) trivial⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem core_arithmetic_eq_lem_16038 (a b : V n') : sym (IsMatrixDetNeZeroPred8 q a) (IsMatrixDetNeZeroPred8 q b) = sym a b := by
  simp only [sym, IsMatrixDetNeZeroPred8, comp_equiv_dotProduct_comp_equiv]

omit [DecidableEq n] [DecidableEq n'] in
theorem matrix_eq_lem_194 (a b : PolynomialRingsStruct384 n') : IsMatrixSumEqPred2 (coreArithmeticDef_224 q a) (coreArithmeticDef_224 q b) = IsMatrixSumEqPred2 a b :=
  congrArg₂ (· - ·) (comp_equiv_dotProduct_comp_equiv _ _ q) (comp_equiv_dotProduct_comp_equiv _ _ q)

omit [DecidableEq n] [DecidableEq n'] in
theorem core_arithmetic_eq_lem_13226 (Ω : Matrix n' n' ℂ) (x : n' → ℂ) : Ω.submatrix q q *ᵥ (x ∘ q) = (Ω *ᵥ x) ∘ q := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

omit [DecidableEq n] [DecidableEq n'] in
theorem matrix_eq_lem_2890 (Ω : Matrix n' n' ℂ) (a : V n') : convex_measure_exists_lem_240 (Ω.submatrix q q) (IsMatrixDetNeZeroPred8 q a) = convex_measure_exists_lem_240 Ω a ∘ q :=
  congrArg (· + artinGaloisDef_132 a.2 ∘ q) (core_arithmetic_eq_lem_13226 q Ω (artinGaloisDef_132 a.1))

omit [DecidableEq n] [DecidableEq n'] in
theorem core_arithmetic_eq_of_matrix_lem_90 (Ω : Matrix n' n' ℂ) (a : V n') :
    artinGaloisDef_132 (IsMatrixDetNeZeroPred8 q a).1 ⬝ᵥ convex_measure_exists_lem_240 (Ω.submatrix q q) (IsMatrixDetNeZeroPred8 q a) = artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a := by
  rw [matrix_eq_lem_2890]
  exact comp_equiv_dotProduct_comp_equiv (artinGaloisDef_132 a.1) (convex_measure_exists_lem_240 Ω a) q

omit [DecidableEq n] [DecidableEq n'] in
theorem core_arithmetic_eq_of_matrix_lem_864 (Ω : Matrix n' n' ℂ) (a : V n') : CoreArithmeticNs1748 (Ω.submatrix q q) (IsMatrixDetNeZeroPred8 q a) = CoreArithmeticNs1748 Ω a := by
  rw [CoreArithmeticNs1748, CoreArithmeticNs1748, core_arithmetic_eq_of_matrix_lem_90, matrix_eq_lem_2890]
  congr 1
  unfold CoreArithmeticNs1168.K.matrixLinearDef_20
  rw [← (Equiv.arrowCongr q.symm (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun l => congrArg ex ?_
  rw [← comp_equiv_dotProduct_comp_equiv (fun i => (l i : ℂ)) _ q]
  congr 1
  exact congrArg (· + 2 • (convex_measure_exists_lem_240 Ω a ∘ q)) (core_arithmetic_eq_lem_13226 q Ω fun i => (l i : ℂ))

theorem core_arithmetic_eq_lem_10964 (h : MatrixLinearNs1282 Ω') : MatrixLinearNs1282 (Ω'.submatrix q q) :=
  ⟨h.1.submatrix q, h.2.submatrix q.injective⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem core_arithmetic_eq_lem_23004 {F : V n' → ℂ} (h : CoreArithmeticStepNs2 Ω' (MatrixLinearNs2444 n') F) :
    CoreArithmeticStepNs2 (Ω'.submatrix q q) (MatrixLinearNs2444 n) fun a => F (IsMatrixDetNeZeroPred8 q.symm a) := by
  obtain ⟨⟨f, f1, f2⟩, s⟩ := h
  refine ⟨⟨fun z => f (z ∘ q.symm), f1.comp (differentiable_pi.2 fun i => by fun_prop),
    fun a => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ x, a = IsMatrixDetNeZeroPred8 q x := ⟨_, (core_arithmetic_lt_lem_64 q a).symm⟩
    have := core_arithmetic_lt_lem_64 q.symm a
    rw [Equiv.symm_symm] at this
    simp only [this, core_arithmetic_eq_of_matrix_lem_90, f2]
    rw [matrix_eq_lem_2890]
    congr 2
    funext i
    simp
  · refine (s _ (core_arithmetic_mem_lem_488 q.symm hb)).imp fun ε k => ⟨k.1, funext fun a => ?_⟩
    have := congrFun k.2 (IsMatrixDetNeZeroPred8 q.symm a)
    simp only [mvpoly_poly_eq_lem_4, Pi.smul_apply] at this ⊢
    rw [← this, ← core_arithmetic_eq_lem_16038 q.symm]
    rfl

end

theorem core_arithmetic_mem_lem_556 (h : MatrixLinearNs1282 Ω) (σ : RingAut ℂ) : ∃ Ω' F, MatrixLinearNs1282 Ω' ∧ CoreArithmeticStepNs2 Ω' (MatrixLinearNs2444 n) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n, (∀ l ∈ MatrixLinearNs2444 n, U l ∈ MatrixLinearNs2444 n) ∧ ∀ a, N • a ∈ MatrixLinearNs2444 n →
      σ (CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a)) = F (linear_recurrence_eq_of_computable_lem (U a)) ∧
        ∀ b, N • b ∈ MatrixLinearNs2444 n → σ (ex (IsMatrixSumEqPred2 a b : ℚ)) = ex (IsMatrixSumEqPred2 (U a) (U b) : ℚ) := by
  let q := Fintype.equivFin n
  obtain ⟨Ω', F, s, f, k⟩ := CoreArithmeticNs3620.J.core_arithmetic_mem_lem_506 (core_arithmetic_eq_lem_10964 q.symm h) σ
  refine ⟨_, _, core_arithmetic_eq_lem_10964 q s, core_arithmetic_eq_lem_23004 q f, fun N hN => ?_⟩
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322⟩ := k N hN
  have m : ∀ a, N • a ∈ MatrixLinearNs2444 n → N • coreArithmeticDef_224 q.symm a ∈ MatrixLinearNs2444 _ := fun a ha => by
    rw [← map_nsmul]
    exact core_arithmetic_mem_lem_488 _ ha
  refine ⟨coreArithmeticDef_224 q ∘ₗ U ∘ₗ coreArithmeticDef_224 q.symm, fun l hl => core_arithmetic_mem_lem_488 _ (u1 _ (core_arithmetic_mem_lem_488 _ hl)), fun a ha =>
    ⟨?_, fun b hb => ?_⟩⟩
  · rw [← core_arithmetic_eq_of_matrix_lem_864 q.symm]
    refine (core_arithmetic_eq_lem_20322 _ (m a ha)).1.trans (congrArg F ?_)
    exact (core_arithmetic_lt_lem_64 q.symm _).symm
  · rw [← matrix_eq_lem_194 q.symm, (core_arithmetic_eq_lem_20322 _ (m a ha)).2 _ (m b hb)]
    simp only [LinearMap.comp_apply, matrix_eq_lem_194]

theorem core_arithmetic_prop_lem_2664 {c : ℂ} {θ : PolynomialRingsStruct384 n → AlgebraicNumbers} {Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ MatrixLinearNs2444 n)}
    (h : MatrixLinearNs1644 e Ω c ε θ) (k : CoreArithmeticNs3620.Lw ε θ Φ)
    (u : ∃ m, ∀ g : CoreArithmeticNs92 M, IsPrimeExistsPred200 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    MatrixLinearOneNs2 ε θ Φ := by
  have hc : c ≠ 0 := left_ne_zero_of_mul (sum_exists_lem_110 h 0).choose_spec
  refine ⟨fun r hr => PolynomialRingsNs1700.matrix_linear_prop_of_mvpoly_poly_lem e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.mvpolyPolyDef_720] using polynomial_rings_eq_lem_4538 h.sg (r := r) (by omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable AlgebraicNumbers := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicNumbers).trans (by simp))
  obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_1838 e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, linear_recurrence_eq_lem_228⟩ := core_arithmetic_mem_lem_556 h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q => ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [mvpoly_poly_eq_lem_4, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (linear_recurrence_eq_lem_228 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.mvpolyPolyDef_720, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end CoreArithmeticNs1650

end
