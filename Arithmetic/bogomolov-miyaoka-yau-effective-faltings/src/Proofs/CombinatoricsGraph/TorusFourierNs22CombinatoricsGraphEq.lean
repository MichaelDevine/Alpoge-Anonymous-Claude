import Proofs.WittSubspace.WittSubspaceNs914InfPlaceNorm
import Proofs.MatrixLinear.CombinatoricsGraphNs38Matrix722

section

open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22

open Matrix
variable {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
    {M : artinGaloisDef_1604}
  [NumberField M] {E : ℚ → artinGaloisDef_782} {θ : WittSubspaceStruct296 n →
    artinGaloisDef_782} {Φ : primeDef_158 M →* AddMonoid.End (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n)}
  {θ' : WittSubspaceStruct296 n' → artinGaloisDef_782} {Φ' : primeDef_158 M →* AddMonoid.End
    (WittSubspaceStruct296 n' ⧸ submoduleMatrixPrimeDef n')} {e : artinGaloisDef_782 →+* ℂ} {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {c c' : ℂ} {φ : ι → WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n'} {N : ℕ}

omit [Fintype n] [DecidableEq n] in
theorem combinatorics_graph_eq_lem_2096 (k : ℕ) (a : WittSubspaceStruct296 n) :
    wittSubspaceDef_998 (k • a) = (k : ℝ) • wittSubspaceDef_998 a := by ext <;> simp [wittSubspaceDef_998]

omit [DecidableEq n'] [Fintype n'] in
theorem combinatorics_graph_eq_lem_2042 (φ : WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n') :
    ∃ T : MatrixStruct42 n →L[ℝ] MatrixStruct42 n', ∀ a, T (wittSubspaceDef_998 a) = wittSubspaceDef_998 (φ a) := by
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => wittSubspaceDef_998 (φ (b' i)))
  exact ⟨T, LinearMap.congr_fun (b'.ext (f₁ := (T.toLinearMap.restrictScalars ℚ).comp
    (AddMonoidHom.mk' wittSubspaceDef_998 core_arithmetic_eq_lem_4126).toRatLinearMap)
    (f₂ := (AddMonoidHom.mk' wittSubspaceDef_998 core_arithmetic_eq_lem_4126).toRatLinearMap.comp φ) fun i => by
      have : wittSubspaceDef_998 (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [wittSubspaceDef_998, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (wittSubspaceDef_998 (b' i)) = _
      rw [this, b.constr_basis]
      rfl)⟩

theorem combinatorics_graph_eq_lem_6366 (h : ComplexAnalyticNs12 Ω) (l : (n → ℤ) × (n → ℤ)) :
    complex_analytic_prop_lem_48 1 ((2 : ℝ) • wittSubspaceDef_170 l) (matrixDef_518 Ω) = matrixDef_518 Ω := by
  have := h.complex_analytic_eq_lem_76 ((2 : ℤ) • l)
  rw [core_arithmetic_eq_zero_lem_986, Int.cast_ofNat] at this
  rw [this, Prod.smul_fst, smul_dotProduct, smul_eq_mul, _root_.zpow_mul]
  simp

theorem combinatorics_graph_eq_lem_1916 (h : ComplexAnalyticNs12 Ω) {u l : WittSubspaceStruct296 n}
    (hu : 2 • u ∈ submoduleMatrixPrimeDef n) (hl : l ∈ submoduleMatrixPrimeDef n) :
    complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 (2 • l)) (complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 u) (matrixDef_518 Ω)) =
      complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 u) (matrixDef_518 Ω) := by
  obtain ⟨z, hz⟩ := complex_analytic_eq_lem_670 hu hl
  obtain ⟨x, hx⟩ := complex_analytic_iff_lem_10.1 hl
  have := complex_analytic_eq_lem_106 1 (wittSubspaceDef_998 u) (wittSubspaceDef_998 (2 • l)) (matrixDef_518 Ω)
  rw [combinatorics_graph_eq_lem_2096 2 l, hx, Nat.cast_ofNat,
    combinatorics_graph_eq_lem_6366 h] at this
  rw [complex_analytic_eq_lem_106, combinatorics_graph_eq_lem_2096 2 l, hx, Nat.cast_ofNat, this,
    add_comm, core_arithmetic_eq_zero_lem_1002 (wittSubspaceDef_998 u)]
  congr 1
  refine core_arithmetic_eq_lem_5658 z ?_
  rw [← hx, core_arithmetic_eq_lem_12668, core_arithmetic_eq_zero_lem_1002, ← Rat.cast_intCast (α := ℂ), ← hz,
    ← Complex.ofReal_ratCast,
    ← core_arithmetic_eq_lem_8998, combinatorics_graph_eq_lem_2096, core_arithmetic_eq_lem_12668]
  push_cast
  ring

theorem prod_mem_lem_74 (h : CombinatoricsGraphNs302 Ω Ω' φ N) (h_step_hyp_61992 : ComplexAnalyticNs12 Ω)
    (h_step_hyp_31450 : ComplexAnalyticNs12 Ω') : ∃ T : ι → MatrixStruct42 n → MatrixStruct42 n',
    (∀ i a, T i (wittSubspaceDef_998 a) = wittSubspaceDef_998 (φ i a)) ∧ ∀ u : ι → WittSubspaceStruct296 n',
      (∀ i, 2 • u i ∈ submoduleMatrixPrimeDef n') →
      ComplexAnalyticNs112 Ω 1 (fun a => ∏ i, complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 (u i)) (matrixDef_518 Ω')
        (T i a)) ∧ ∀ l, complex_analytic_prop_lem_48 1 (((2 * N : ℕ) : ℝ) • wittSubspaceDef_170 l)
        (fun a => ∏ i, complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 (u i)) (matrixDef_518 Ω') (T i a)) = fun a => ∏ i,
          complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 (u i)) (matrixDef_518 Ω') (T i a) := by
  choose T hT using fun i => combinatorics_graph_eq_lem_2042 (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, wittSubspaceDef_82 (T i x) (T i y) = wittSubspaceDef_82 x y :=
    fun x y => core_arithmetic_exists_lem_1378.induction_on₂
    (p := fun x y => ∑ i, wittSubspaceDef_82 (T i x) (T i y) = wittSubspaceDef_82 x y)
    (isClosed_eq (by unfold wittSubspaceDef_82; fun_prop) (by
      unfold wittSubspaceDef_82; fun_prop)) (fun a b => by
      simp only [hT, core_arithmetic_eq_lem_8998]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨ComplexAnalyticNs112.sum_prod_mem_of_mvpoly_poly_lem h_step_hyp_61992 (l := fun _ => 1) (fun _ =>
    h_step_hyp_31450)
    (fun _ => h_step_hyp_31450.complex_analytic_prop_lem_72.complex_analytic_prop_lem_48 h_step_hyp_31450 _) (fun i =>
      (T i).toLinearMap) A (fun i x => core_arithmetic_exists_lem_1378.induction_on
      (p := fun x => matrixDef_640 Ω' (T i x) = A i *ᵥ matrixDef_640 Ω x) x
      (isClosed_eq (by unfold matrixDef_640 matrixDef_856; fun_prop) (by
        unfold matrixDef_640 matrixDef_856; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun l => funext fun x => ?_⟩⟩
  obtain ⟨w, hw⟩ := complex_analytic_exists_lem_112 (core_arithmetic_prop_lem_2208 l)
  have abelianHeightsDef_260 := complex_analytic_iff_lem_10.2 ⟨l, hw⟩
  rw [complex_analytic_prop_lem_48, ← s, ← hw, ← combinatorics_graph_eq_lem_2096, Complex.ofReal_sum,
    Finset.mul_sum,
    show ∀ f : ι → ℂ, wittSubspaceDef_304 (∑ i, f i) = ∏ i, wittSubspaceDef_304 (f i) from fun f => by
      rw [wittSubspaceDef_304, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT, map_nsmul, mul_smul]
  exact congrFun (combinatorics_graph_eq_lem_1916 h_step_hyp_31450 (hu i) (h.den i w abelianHeightsDef_260)) _

noncomputable def combinatoricsGraphDef_570 (E : ℚ → artinGaloisDef_782) (θ : WittSubspaceStruct296 n →
    artinGaloisDef_782) (b a : WittSubspaceStruct296 n) : artinGaloisDef_782 := E (wittSubspaceDef_194 b a) * θ (a + b)

omit [DecidableEq n] in
theorem combinatorics_graph_eq_lem_4320 (k : MatrixStruct30 e Ω c E θ) (b a : WittSubspaceStruct296 n) :
    complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 b) (matrixDef_518 Ω) (wittSubspaceDef_998 a) = c * e
      (combinatoricsGraphDef_570 E θ b a) := by
  rw [complex_analytic_prop_lem_48, ← core_arithmetic_eq_lem_4126, k.mvpolyPolyDef_720, combinatoricsGraphDef_570, map_mul, k.ex,
    core_arithmetic_eq_lem_8998, Complex.ofReal_one, one_mul,
    Complex.ofReal_ratCast, mul_left_comm]

theorem combinatorics_graph_eq_lem_4892 (k : MatrixStruct30 e Ω c E θ) (a : WittSubspaceStruct296 n)
    (b : CoreArithmeticStruct10 n 2) :
    combinatoricsGraphDef_348 2 Ω (wittSubspaceDef_998 ((2 : ℚ)⁻¹ • a)) b = c * e (combinatoricsGraphDef_570 E θ
      (wittSubspaceDef_624 b) a) := by
  rw [combinatoricsGraphDef_348, ← combinatorics_graph_eq_lem_2096, ← complex_analytic_eq_lem_890,
    combinatorics_graph_eq_lem_4320 k, two_nsmul, ← add_smul]
  norm_num

theorem combinatorics_graph_ne_zero_lem_124 (k : MatrixStruct30 e Ω c E θ) (a : WittSubspaceStruct296 n) :
    ∃ b : CoreArithmeticStruct10 n 2, c * e (combinatoricsGraphDef_570 E θ (wittSubspaceDef_624 b) a) ≠ 0 :=
  (Function.ne_iff.1 (k.sg.complex_analytic_ne_zero_lem_2 even_two two_ne_zero _)).imp fun b h =>
    combinatorics_graph_eq_lem_4892 k a b ▸ h

theorem CombinatoricsGraphNs302.sum_exists_lem_238 (h : CombinatoricsGraphNs302 Ω Ω' φ N) (h_step_hyp_61992 : ComplexAnalyticNs12 Ω)
    (k' : MatrixStruct30 e Ω' c' E θ') :
    ∃ (y : WittSubspaceStruct296 n) (u : WittSubspaceStruct296 n') (d : ℂ), (2 * N) • y ∈ submoduleMatrixPrimeDef n ∧
      2 • u ∈ submoduleMatrixPrimeDef n' ∧
      ∀ a, matrixDef_518 Ω (wittSubspaceDef_998 a) = d * e (∑ b : CoreArithmeticStruct10 n (2 * N),
        let x := (2 * N) • wittSubspaceDef_624 b
        E (x.1 ⬝ᵥ x.2 + wittSubspaceDef_194 x a + wittSubspaceDef_194 y (a + x)) *
          ∏ i, E (wittSubspaceDef_194 u (φ i (a + x + y))) * θ' (φ i (a + x + y) + u)) := by
  have N2 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero h.ne
  have := NeZero.mk N2
  obtain ⟨T, t1, t2⟩ := prod_mem_lem_74 h h_step_hyp_61992 k'.sg
  obtain ⟨β, hβ⟩ := combinatorics_graph_ne_zero_lem_124 k' 0
  obtain ⟨s1, s2⟩ :=
    t2 (fun _ => wittSubspaceDef_624 β) fun i => matrix_linear_mem_lem_1900 two_ne_zero _
  have v : ∀ a, ∏ i, complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 (wittSubspaceDef_624 β)) (matrixDef_518 Ω')
    (T i (wittSubspaceDef_998 a)) =
      c' ^ Fintype.card ι * e (∏ i, combinatoricsGraphDef_570 E θ' (wittSubspaceDef_624 β) (φ i a)) :=
        fun a => by
    simp only [t1, combinatorics_graph_eq_lem_4320 k', Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, map_prod]
  generalize hF :
    (fun a => ∏ i, complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 (wittSubspaceDef_624 β)) (matrixDef_518 Ω') (T i a)) =
    F at s1 s2
  replace v : ∀ a, F (wittSubspaceDef_998 a) = _ := fun a => (congrFun hF _).symm.trans (v a)
  choose κ hκ using core_arithmetic_eq_lem_20392 h_step_hyp_61992 (even_two_mul N) s1 s2
  obtain ⟨b, hb⟩ : ∃ b, κ b ≠ 0 := by
    by_contra! z
    have := congrFun (card_eq_of_sum_lem_8 (m := 2 * N) (F := F)) (wittSubspaceDef_998 0)
    simp only [hκ, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, v, map_zero,
      Finset.prod_const, Finset.card_univ, map_pow, ← mul_pow] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hβ) this.symm
  refine ⟨-wittSubspaceDef_624 b, wittSubspaceDef_624 β, c' ^ Fintype.card ι / κ b, by
    rw [smul_neg]; exact neg_mem (matrix_linear_mem_lem_1900 N2
      b), matrix_linear_mem_lem_1900 two_ne_zero _, fun a => ?_⟩
  have p := congrFun (hκ b) (wittSubspaceDef_998 (a - wittSubspaceDef_624 b))
  rw [Pi.smul_apply, complex_analytic_prop_lem_48, ← complex_analytic_eq_lem_890, ← core_arithmetic_eq_lem_4126,
    sub_add_cancel, core_arithmetic_eq_lem_8998, smul_eq_mul, IsSubmoduleIffPred22,
    Finset.sum_apply] at p
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, map_sum, Finset.mul_sum]
  refine mul_left_cancel₀ (matrix_linear_ne_zero_lem_250 _) ((mul_left_comm _ _ _).trans (p.symm.trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e₁ : wittSubspaceDef_170 (coreArithmeticDef_2590 x) = wittSubspaceDef_998 ((2 * N) • wittSubspaceDef_624 x) := by
    rw [combinatorics_graph_eq_lem_2096, complex_analytic_eq_lem_890,
      core_arithmetic_eq_lem_22874, smul_inv_smul₀ (Nat.cast_ne_zero.2 N2)]
  have e₂ : (((coreArithmeticDef_2590 x).1 ⬝ᵥ (coreArithmeticDef_2590 x).2 : ℤ) : ℂ) =
      (((2 * N) • wittSubspaceDef_624 x).1 ⬝ᵥ ((2 * N) • wittSubspaceDef_624 x).2 : ℚ) := by
    have : ((2 * N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N2
    rw [show (2 * N) • wittSubspaceDef_624 x = (fun i => (x.1 i : ℚ), fun i =>
      (x.2 i : ℚ)) from Prod.ext
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))]
    simp [coreArithmeticDef_2590, dotProduct]
  simp only [Pi.smul_apply, coreArithmeticDef_124, complex_analytic_prop_lem_48, smul_eq_mul, e₁, e₂,
    ← complex_analytic_eq_lem_890, ← core_arithmetic_eq_lem_4126, core_arithmetic_eq_lem_8998, v]
  generalize (2 * N) • wittSubspaceDef_624 x = w, wittSubspaceDef_624 b = y
  rw [map_mul e (E _), k'.ex, show a - y + w = a + w + -y by abel, ← mul_assoc, ← mul_assoc,
    ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, mul_left_comm (c' ^ _), ← mul_assoc (wittSubspaceDef_304 _) (wittSubspaceDef_304 _),
      ← matrix_linear_eq_lem_13108]
  congr 2
  simp only [wittSubspaceDef_194, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
    Prod.snd_neg,
    dotProduct_add, dotProduct_sub, sub_dotProduct, neg_dotProduct,
      dotProduct_comm y.2, dotProduct_comm w.2,
    dotProduct_neg]
  push_cast
  ring

end ExplicitBounds.TorusFourierNs22

end

section

open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.WittSubspaceNs914
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace ExplicitBounds.TorusFourierNs22

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : artinGaloisDef_1604} [NumberField M] {e : infPlaceNormDef →+* ℂ} {ε : ℚ →
    infPlaceNormDef}
section
variable (q : n ≃ n')

def combinatoricsGraphDef_512 (a : MatrixStruct42 n') : MatrixStruct42 n := (a.1 ∘ q, a.2 ∘ q)

def combinatoricsGraphDef_394 : WittSubspaceStruct296 n' →ₗ[ℚ] WittSubspaceStruct296 n where
  toFun a := (a.1 ∘ q, a.2 ∘ q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem combinatorics_graph_lt_lem_454 (a : MatrixStruct42 n) : combinatoricsGraphDef_512 q (combinatoricsGraphDef_512 q.symm a) = a := by
  ext <;> simp [combinatoricsGraphDef_512]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem combinatorics_graph_eq_lem_1644 (a : WittSubspaceStruct296 n) :
    combinatoricsGraphDef_394 q (combinatoricsGraphDef_394 q.symm a) = a := by ext <;> simp [combinatoricsGraphDef_394]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem combinatorics_graph_mem_lem_72 {a : WittSubspaceStruct296 n'} (h : a ∈ submoduleMatrixPrimeDef n') :
    combinatoricsGraphDef_394 q a ∈ submoduleMatrixPrimeDef n :=
  ⟨fun i _ => h.1 (q i) trivial, fun i _ => h.2 (q i) trivial⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem combinatorics_graph_eq_lem_3670 (a b : MatrixStruct42 n') :
    wittSubspaceDef_82 (combinatoricsGraphDef_512 q a) (combinatoricsGraphDef_512 q b) = wittSubspaceDef_82 a b := by
  simp only [wittSubspaceDef_82, combinatoricsGraphDef_512, comp_equiv_dotProduct_comp_equiv]

omit [DecidableEq n] [DecidableEq n'] in
theorem combinatorics_graph_eq_lem_4598 (a b : WittSubspaceStruct296 n') :
    wittSubspaceDef_194 (combinatoricsGraphDef_394 q a) (combinatoricsGraphDef_394 q b) = wittSubspaceDef_194 a b :=
  congrArg₂ (· - ·) (comp_equiv_dotProduct_comp_equiv _ _ q)
    (comp_equiv_dotProduct_comp_equiv _ _ q)

omit [DecidableEq n] [DecidableEq n'] in
theorem combinatorics_graph_eq_of_matrix_lem_134 (Ω : Matrix n' n' ℂ) (x : n' → ℂ) :
    Ω.submatrix q q *ᵥ (x ∘ q) = (Ω *ᵥ x) ∘ q := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

omit [DecidableEq n] [DecidableEq n'] in
theorem combinatorics_graph_eq_of_matrix_lem_84 (Ω : Matrix n' n' ℂ) (a : MatrixStruct42 n') :
    matrixDef_640 (Ω.submatrix q q) (combinatoricsGraphDef_512 q a) = matrixDef_640 Ω a ∘ q :=
  congrArg (· + matrixDef_856 a.2 ∘ q) (combinatorics_graph_eq_of_matrix_lem_134 q Ω (matrixDef_856 a.1))

omit [DecidableEq n] [DecidableEq n'] in
theorem combinatorics_graph_eq_of_matrix_lem_48 (Ω : Matrix n' n' ℂ) (a : MatrixStruct42 n') :
    matrixDef_856 (combinatoricsGraphDef_512 q a).1 ⬝ᵥ matrixDef_640 (Ω.submatrix q q)
      (combinatoricsGraphDef_512 q a) = matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a := by
  rw [combinatorics_graph_eq_of_matrix_lem_84]
  exact comp_equiv_dotProduct_comp_equiv (matrixDef_856 a.1) (matrixDef_640 Ω a) q

omit [DecidableEq n] [DecidableEq n'] in
theorem combinatorics_graph_eq_of_matrix_lem_120 (Ω : Matrix n' n' ℂ) (a : MatrixStruct42 n') :
    matrixDef_518 (Ω.submatrix q q) (combinatoricsGraphDef_512 q a) = matrixDef_518 Ω a := by
  rw [matrixDef_518, matrixDef_518, combinatorics_graph_eq_of_matrix_lem_48, combinatorics_graph_eq_of_matrix_lem_84]
  congr 1
  unfold matrixSumMatrixDef_28
  rw [← (Equiv.arrowCongr q.symm (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun l => congrArg wittSubspaceDef_304 ?_
  rw [← comp_equiv_dotProduct_comp_equiv (fun i => (l i : ℂ)) _ q]
  congr 1
  exact congrArg (· + 2 • (matrixDef_640 Ω a ∘ q)) (combinatorics_graph_eq_of_matrix_lem_134 q Ω fun i => (l i : ℂ))

theorem combinatorics_graph_eq_lem_5004 (h : ComplexAnalyticNs12 Ω') : ComplexAnalyticNs12 (Ω'.submatrix q q) :=
  ⟨h.1.submatrix q, h.2.submatrix q.injective⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem combinatorics_graph_eq_lem_4644 {F : MatrixStruct42 n' →
    ℂ} (h : IsMatrixPropPred52 Ω' (submoduleMatrixPrimeDef n') F) :
    IsMatrixPropPred52 (Ω'.submatrix q q) (submoduleMatrixPrimeDef n) fun a => F (combinatoricsGraphDef_512 q.symm a) := by
  obtain ⟨⟨f, f1, f2⟩, s⟩ := h
  refine ⟨⟨fun z => f (z ∘ q.symm), f1.comp (differentiable_pi.2 fun i => by fun_prop),
    fun a => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ x, a = combinatoricsGraphDef_512 q x := ⟨_, (combinatorics_graph_lt_lem_454 q a).symm⟩
    have := combinatorics_graph_lt_lem_454 q.symm a
    rw [Equiv.symm_symm] at this
    simp only [this, combinatorics_graph_eq_of_matrix_lem_48, f2]
    rw [combinatorics_graph_eq_of_matrix_lem_84]
    congr 2
    funext i
    simp
  · refine (s _ (combinatorics_graph_mem_lem_72 q.symm hb)).imp fun ε k => ⟨k.1, funext fun a => ?_⟩
    have := congrFun k.2 (combinatoricsGraphDef_512 q.symm a)
    simp only [complex_analytic_prop_lem_48, Pi.smul_apply] at this ⊢
    rw [← this, ← combinatorics_graph_eq_lem_3670 q.symm]
    rfl

end

theorem combinatorics_graph_mem_lem_146 (h : ComplexAnalyticNs12 Ω) (σ : RingAut ℂ) :
    ∃ Ω' F, ComplexAnalyticNs12 Ω' ∧ IsMatrixPropPred52 Ω' (submoduleMatrixPrimeDef n) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n, (∀ l ∈ submoduleMatrixPrimeDef n, U l ∈ submoduleMatrixPrimeDef n) ∧ ∀ a,
      N • a ∈ submoduleMatrixPrimeDef n →
      σ (matrixDef_518 Ω (wittSubspaceDef_998 a)) = F (wittSubspaceDef_998 (U a)) ∧
        ∀ b, N • b ∈ submoduleMatrixPrimeDef n →
          σ (wittSubspaceDef_304 (wittSubspaceDef_194 a b : ℚ)) = wittSubspaceDef_304 (wittSubspaceDef_194 (U a) (U b) : ℚ) := by
  let q := Fintype.equivFin n
  obtain ⟨Ω', F, s, f, k⟩ :=
    CombinatoricsGraphNs38.matrix_linear_mem_lem_380 (combinatorics_graph_eq_lem_5004 q.symm h) σ
  refine ⟨_, _, combinatorics_graph_eq_lem_5004 q s, combinatorics_graph_eq_lem_4644 q f, fun N hN => ?_⟩
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322⟩ := k N hN
  have m : ∀ a, N • a ∈ submoduleMatrixPrimeDef n → N • combinatoricsGraphDef_394 q.symm a ∈ submoduleMatrixPrimeDef _ :=
    fun a ha => by
    rw [← map_nsmul]
    exact combinatorics_graph_mem_lem_72 _ ha
  refine ⟨combinatoricsGraphDef_394 q ∘ₗ U ∘ₗ combinatoricsGraphDef_394 q.symm, fun l hl =>
    combinatorics_graph_mem_lem_72 _ (u1 _ (combinatorics_graph_mem_lem_72 _ hl)), fun a ha =>
    ⟨?_, fun b hb => ?_⟩⟩
  · rw [← combinatorics_graph_eq_of_matrix_lem_120 q.symm]
    refine (core_arithmetic_eq_lem_20322 _ (m a ha)).1.trans (congrArg F ?_)
    exact (combinatorics_graph_lt_lem_454 q.symm _).symm
  · rw [← combinatorics_graph_eq_lem_4598 q.symm, (core_arithmetic_eq_lem_20322 _ (m a ha)).2 _ (m b hb)]
    simp only [LinearMap.comp_apply, combinatorics_graph_eq_lem_4598]

theorem combinatorics_graph_prop_lem_1292 {c : ℂ} {θ : WittSubspaceStruct296 n →
    infPlaceNormDef} {Φ : primeDef_158 M →* AddMonoid.End (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n)}
    (h : MatrixStruct30 e Ω c ε θ) (k : CoreArithmeticStruct62 ε θ Φ)
    (u : ∃ m, ∀ g : primeDef_158 M, IsPrimeExistsPred10 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    CoreArithmeticStruct440 ε θ Φ := by
  have hc : c ≠ 0 := left_ne_zero_of_mul (combinatorics_graph_ne_zero_lem_124 h 0).choose_spec
  refine ⟨fun r hr => ArtinGaloisNs1016.matrix_linear_prop_of_mvpoly_poly_lem e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.mvpolyPolyDef_720] using schemes_curves_eq_lem_1198 h.sg (r := r) (by
      omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable infPlaceNormDef := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ infPlaceNormDef := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ infPlaceNormDef).trans (by simp))
  obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_1550 e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, linear_recurrence_eq_lem_228⟩ := combinatorics_graph_mem_lem_146 h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q =>
    ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [complex_analytic_prop_lem_48, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (linear_recurrence_eq_lem_228 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.mvpolyPolyDef_720, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end ExplicitBounds.TorusFourierNs22

end

end
