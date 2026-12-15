import Mathlib.Data.Rat.Star
import Proofs.PolynomialRings.CombinatoricsGraphNs38PolynomialRingsExists
import Proofs.MatrixLinear.AbelianHeightsNs2MatrixLinearMem

section
open ExplicitBounds.WittSubspaceNs492
namespace ExplicitBounds.TorusFourierNs22.CombinatoricsGraphNs38

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × MatrixStruct42 (Fin g))} {ϑ : (Fin g → ℂ) → CoreArithmeticStruct10 (Fin g) 4 → ℂ}

noncomputable def matrixDef_722 (H : Matrix (Fin g) (Fin g) ℂ) :
    LinearMap.BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun a b => (matrixDef_234 H a b).im) (fun _ _ _ => by
    simp [matrixDef_234, mulVec_add])
    (fun _ _ _ => by simp [matrixDef_234, mulVec_smul]) (fun _ _ _ => by
      simp [matrixDef_234]) fun _ _ _ => by simp [matrixDef_234]

theorem matrix_linear_eq_lem_13032 (h : PolynomialRingsNs570 Ω σ Λ (wittSubspaceDef_940 g) G)
    (t : WittSubspaceNs142 Λ H ϑ)
    (k : ∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (combinatoricsGraphDef_348 4 Ω a b)) = c • ϑ z) :
    H.PosDef ∧ ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, matrixDef_722 H l l' = n := by
  obtain ⟨c₀, h₀⟩ := k 0 0 (zero_mem _)
  have x0 : c₀ • ϑ 0 ≠ 0 := fun e => (witt_subspace_prop_lem_164 h.sg).ne 0 (funext fun b => by
    simpa using congrFun (h₀.trans e) b)
  obtain ⟨a1, a2, a3⟩ := t.witt_subspace_exists_lem h.polynomial_rings_ne_zero_of_matrix_abs_lem fun e => x0 (by simp [e])
  refine ⟨a1.posDef_iff_isUnit.2 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero H.mulVecLin).2 fun v core_arithmetic_eq_lem_15176 => ?_)), a2⟩
  obtain ⟨L, l1, sqrtNormIntegralDef⟩ := witt_subspace_iff_lem_132 h.sg
  have m : ∀ r : ℝ, r • v ∈ Λ := fun r => by
    obtain ⟨a, ha⟩ := h.left (r • v)
    obtain ⟨c, hc⟩ := k _ _ ha
    rw [← zero_add (r • v), a3 _ (by rw [mulVec_smul, show H *ᵥ v = 0 from core_arithmetic_eq_lem_15176, smul_zero]),
      ← inv_smul_smul₀ (left_ne_zero_of_smul x0) (ϑ 0), ← h₀, smul_smul] at hc
    have e : combinatoricsGraphDef_348 4 Ω a = σ.symm (c * c₀⁻¹) • combinatoricsGraphDef_348 4 Ω 0 :=
      funext fun b => σ.injective (by
      simpa using congrFun hc b)
    rw [h.sg.complex_analytic_eq_lem_366,
      h.sg.complex_analytic_eq_lem_366, smul_smul,
      ← eq_inv_smul_iff₀ (matrix_linear_ne_zero_lem_250 _), smul_smul] at e
    have := (sqrtNormIntegralDef.inj _ _).1 ⟨_, e⟩
    rw [show matrixDef_640 Ω 0 = 0 by
      ext; simp [matrixDef_640, matrixDef_856, mulVec, dotProduct], sub_zero, l1, ← h.snd] at this
    simpa [h.fst] using sub_mem ha this
  have := h.polynomial_rings_ne_zero_of_matrix_abs_lem.1
  simpa using PreconnectedSpace.constant (f := fun r : ℝ => (⟨r • v, m r⟩ : Λ)) inferInstance
    (by fun_prop) (x := 1) (y := 0)

theorem matrix_linear_eq_lem_13662 {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0)
    (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem matrix_linear_exists_lem_1454 (h : PolynomialRingsNs570 Ω σ Λ (wittSubspaceDef_940 g) G) {n : ℕ}
    (hn : n ≠ 0) {U : MatrixStruct42 (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, n • a ∈ wittSubspaceDef_940 g → (U a, a) ∈ G) : (∀ l ∈ wittSubspaceDef_940 g, U l ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ l ∈ wittSubspaceDef_940 g, ∃ y ∈ Λ, x = U l + n • y := by
  refine ⟨fun l hl => by simpa [h.fst] using sub_mem (k l (nsmul_mem hl n)) ((h.snd l).2 hl),
    fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h.left ((n : ℝ)⁻¹ • x)
  have b : n • a ∈ wittSubspaceDef_940 g := by
    simpa [matrix_linear_eq_lem_13662 hn, h.snd] using sub_mem (nsmul_mem ha n) ((h.fst x).2 hx)
  refine ⟨_, b, _, by simpa [h.fst] using sub_mem ha (k a b), ?_⟩
  rw [smul_sub, matrix_linear_eq_lem_13662 hn, map_nsmul, add_sub_cancel]

theorem matrix_linear_eq_lem_1668 {l l' : MatrixStruct42 (Fin g)} (h : l ∈ wittSubspaceDef_940 g)
    (h' : l' ∈ wittSubspaceDef_940 g) : ∃ k : ℤ, wittSubspaceDef_82 l l' = k := by
  obtain ⟨l, rfl⟩ := schemes_curves_iff_lem_234.1 h
  obtain ⟨l', rfl⟩ := schemes_curves_iff_lem_234.1 h'
  exact ⟨_, core_arithmetic_eq_lem_18276 _ _⟩

theorem matrix_linear_ne_zero_lem_678 {t : ℝ} : wittSubspaceDef_304 (2 * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [wittSubspaceDef_304, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; push_cast; ring⟩
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show _ * (t : ℂ) = _ * (k : ℂ) by linear_combination e)

theorem matrix_linear_eq_lem_9144 {p : ℕ} (hp : p ≠ 0) {U : MatrixStruct42 (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, (16 * p) • a ∈ wittSubspaceDef_940 g → ∀ b, (16 * p) • b ∈ wittSubspaceDef_940 g →
      σ (wittSubspaceDef_304 (16 * wittSubspaceDef_82 a b)) = wittSubspaceDef_304 (matrixDef_722 H (U a) (U b))) {l l'}
        (h : l ∈ wittSubspaceDef_940 g) (h' : l' ∈ wittSubspaceDef_940 g) :
    (∃ k : ℤ, wittSubspaceDef_82 l l' = p * k) ↔ ∃ k : ℤ,
      matrixDef_722 H (U l) (U l') = 16 * (p * k) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have := k (((2 * p : ℕ) : ℝ)⁻¹ • l) (by
    rw [show 16 * p = 8 * (2 * p) by ring, mul_smul, matrix_linear_eq_lem_13662 (by omega)]
    exact nsmul_mem h _) (((4 : ℕ) : ℝ)⁻¹ • l') (by
    rw [show 16 * p = 4 * p * 4 by ring, mul_smul, matrix_linear_eq_lem_13662 (by omega)]
    exact nsmul_mem h' _)
  simp only [map_smul, LinearMap.smul_apply, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946,
    smul_eq_mul] at this
  replace this :
    σ (wittSubspaceDef_304 (2 * (wittSubspaceDef_82 l l' / p : ℝ))) = wittSubspaceDef_304
    (2 * (matrixDef_722 H (U l) (U l') / (16 * p) : ℝ)) := by
    convert this using 2
    · congr 1
      push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have e := matrix_linear_ne_zero_lem_678.symm.trans
    (((EmbeddingLike.map_eq_one_iff (f := σ)).symm.trans
    (by rw [this])).trans matrix_linear_ne_zero_lem_678)
  simp only [div_eq_iff p0, div_eq_iff (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) p0)] at e
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

theorem matrix_linear_exists_lem_182 {p : ℕ} {l : MatrixStruct42 (Fin g)} (h : l ∈ wittSubspaceDef_940 g)
    (k : ∀ l' ∈ wittSubspaceDef_940 g, ∃ k : ℤ, wittSubspaceDef_82 l l' = p * k) :
      ∃ l' ∈ wittSubspaceDef_940 g, l = p • l' := by
  obtain ⟨x, rfl⟩ := schemes_curves_iff_lem_234.1 h
  choose a ha using fun i => k _ (schemes_curves_iff_lem_234.2 ⟨(0, Pi.single i 1), rfl⟩)
  choose b hb using fun i => k _ (schemes_curves_iff_lem_234.2 ⟨(-Pi.single i 1, 0), rfl⟩)
  simp only [core_arithmetic_eq_lem_18276] at ha hb
  refine ⟨_, schemes_curves_iff_lem_234.2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i =>
    ?_)⟩
  · simpa [wittSubspaceDef_170] using ha i
  · simpa [wittSubspaceDef_170] using hb i

theorem matrix_linear_eq_of_diff_lem_4 (s : ComplexAnalyticNs12 Ω) (h : H.IsHermitian)
    (k : ∀ a b, matrixDef_722 H (N *ᵥ matrixDef_640 Ω a) (N *ᵥ matrixDef_640 Ω b) = 16 * wittSubspaceDef_82
      a b) {f : (Fin g → ℂ) → ℂ}
    (d : Differentiable ℂ f) : ComplexAnalyticNs112 Ω 1 fun a => Complex.exp (-(Real.pi / 2) *
      matrixDef_234 H (N *ᵥ matrixDef_640 Ω ((4⁻¹ : ℝ) • a)) (N *ᵥ matrixDef_640 Ω ((4⁻¹ : ℝ) • a))) *
        f (N *ᵥ matrixDef_640 Ω ((4⁻¹ : ℝ) • a)) := by
  have e : ∀ z y, matrixDef_234 (Nᴴ * H * N) z y = matrixDef_234 H (N *ᵥ z) (N *ᵥ y) :=
    fun z y => by
    simp only [matrixDef_234, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ :=
    diff_eq_lem_110 s (isHermitian_conjTranspose_mul_mul N h) fun a b =>
    e _ _ ▸ k a b
  obtain ⟨P, hP⟩ := s.complex_analytic_eq_lem_676
  have n : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z :=
    N.mulVecLin.toContinuousLinearMap.differentiable
  refine ⟨fun z => Complex.exp (-(Real.pi / 2) * q ((4⁻¹ : ℝ) • z)) * f (N *ᵥ (4⁻¹ : ℝ) • z),
    by fun_prop, fun a => ?_⟩
  have e1 : matrixDef_640 Ω ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℝ) • matrixDef_640 Ω a := hP ▸ map_smul P _ _
  have e2 : matrixDef_856 ((4⁻¹ : ℝ) • a).1 = (4⁻¹ : ℝ) • matrixDef_856 a.1 := by
    ext; simp [matrixDef_856]
  simp only [← e1, core_arithmetic_exists_lem_182, e, wittSubspaceDef_304, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [e2, e1, smul_dotProduct, dotProduct_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem matrix_linear_eq_lem_10200 (h : H.IsHermitian) {z l : Fin g → ℂ} :
    Complex.exp (-(Real.pi / 2) * matrixDef_234 H (z + l) (z + l)) *
      Complex.exp (Real.pi * (matrixDef_234 H z l + matrixDef_234 H l l / 2)) =
    wittSubspaceDef_304 (matrixDef_722 H z l) * Complex.exp (-(Real.pi / 2) * matrixDef_234 H z z) := by
  rw [wittSubspaceDef_304, ← Complex.exp_add, ← Complex.exp_add, witt_subspace_eq_lem_2022, witt_subspace_eq_lem_1926 h z l]
  congr 1
  have := Complex.sub_conj (matrixDef_234 H z l)
  push_cast at this
  change _ = _ * ((matrixDef_234 H z l).im : ℂ) + _
  linear_combination (Real.pi / 2 : ℂ) * this

def IsMatrixPropPred42 (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (F : MatrixStruct42 (Fin g) → ℂ) (n : ℕ)
    (U : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)) : Prop :=
  (∀ l ∈ wittSubspaceDef_940 g, U l ∈ wittSubspaceDef_940 g) ∧ (∀ x ∈ wittSubspaceDef_940 g, ∃ l ∈ wittSubspaceDef_940 g,
    ∃ y ∈ wittSubspaceDef_940 g, x = U l + (4 * n) • y) ∧
    ∀ a, n • a ∈ wittSubspaceDef_940 g → σ (matrixDef_518 Ω a) = F (U a) ∧
      ∀ b, n • b ∈ wittSubspaceDef_940 g →
        σ (wittSubspaceDef_304 (wittSubspaceDef_82 a b)) = wittSubspaceDef_304 (wittSubspaceDef_82 (U a) (U b))

theorem matrix_linear_exists_lem_452 (s : ComplexAnalyticNs12 Ω) (σ : RingAut ℂ) :
    ∃ (Ω' : _) (F : MatrixStruct42 (Fin g) → ℂ)
    (Γ : AddSubgroup (MatrixStruct42 (Fin g) × MatrixStruct42 (Fin g))), ComplexAnalyticNs12 Ω' ∧
      ComplexAnalyticNs112 Ω' 1 F ∧
    (∀ l ∈ wittSubspaceDef_940 g, ∀ x, F (x + 4 • l) = wittSubspaceDef_304 (4 * wittSubspaceDef_82 x l) * F x) ∧
      (∀ x, (x, 0) ∈ Γ → x ∈ wittSubspaceDef_940 g) ∧
    ∀ n, n ≠ 0 → ∃ (U : _) (d : ℂ), IsMatrixPropPred42 Ω σ (d • F) n U ∧ ∀ a, n • a ∈ wittSubspaceDef_940 g →
      (U a, a) ∈ Γ := by
  obtain ⟨Λ, G, h⟩ := artin_galois_exists_lem_632 s σ
  obtain ⟨H, ϑ, t, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := h.polynomial_rings_exists_of_matrix_lem_6
  obtain ⟨pd, it⟩ := matrix_linear_eq_lem_13032 h t core_arithmetic_exists_lem_182
  have sc : ∀ z y, (matrixDef_234 ((16⁻¹ : ℝ) • H) z y).im = 16⁻¹ * matrixDef_722 H z y :=
    fun z y => by
    simp [matrixDef_234, matrixDef_722, smul_mulVec]
  obtain ⟨Ω', N, m, x, s', n0, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := matrix_det_prime_exists_lem_2 h.polynomial_rings_ne_zero_of_matrix_abs_lem
    (pd.smul (show (0 : ℝ) < 16⁻¹ by norm_num)) fun l hl l' hl' => by
      obtain ⟨U, d, hU⟩ := matrix_linear_ne_zero_lem_334 (16 * 1) (by omega)
      obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_exists_lem_1454 h (by omega) fun a ha => (hU a ha).1
      obtain ⟨a, a1, b, a2, rfl⟩ := core_arithmetic_eq_lem_20322 l hl
      obtain ⟨i, hi⟩ := it b a2 l' hl'
      obtain ⟨a', a3, b', polynomial_rings_le_lem_1128, e⟩ := core_arithmetic_eq_lem_20322 l' hl'
      obtain ⟨j, hj⟩ := it _ (u1 a a1) b' polynomial_rings_le_lem_1128
      obtain ⟨k, hk⟩ :=
        (matrix_linear_eq_lem_9144 one_ne_zero (fun a ha => (hU a ha).2.2) a1 a3).1
        (by simpa using matrix_linear_eq_lem_1668 a1 a3)
      refine ⟨i + j + k, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hi, e, map_add,
        map_nsmul, hj, hk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨rfl, rfl⟩ := polynomial_rings_exists_lem_690 fun p hp l hl k => by
    obtain ⟨U, d, hU⟩ := matrix_linear_ne_zero_lem_334 (16 * p) (by have := hp.pos; omega)
    obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_exists_lem_1454 h (by have := hp.pos; omega) fun a ha =>
      (hU a ha).1
    obtain ⟨a, a1, b, a2, rfl⟩ := core_arithmetic_eq_lem_20322 l hl
    obtain ⟨a', a3, rfl⟩ := matrix_linear_exists_lem_182 (p := p) a1 fun l' hl' => by
      obtain ⟨i, hi⟩ := k _ (u1 l' hl')
      obtain ⟨j, hj⟩ := it b a2 _ (u1 l' hl')
      refine (matrix_linear_eq_lem_9144 hp.ne_zero (fun a ha => (hU a ha).2.2) a1 hl').2 ⟨i - j,
        ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hj,
        nsmul_eq_mul] at hi
      push_cast at hi ⊢
      linarith
    exact ⟨_, add_mem (u1 a' a3) (nsmul_mem a2 16), by rw [map_nsmul, smul_add, mul_comm, mul_smul]⟩
  obtain ⟨P, hP⟩ := s'.complex_analytic_eq_lem_676
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : MatrixStruct42 (Fin g) ≃ₗ[ℝ] Fin g → ℂ, ∀ a, N *ᵥ matrixDef_640 Ω' a = Ψ a :=
    ⟨P.toLinearEquiv.trans ((N.toLinearEquiv' (N.invertibleOfIsUnitDet n0.isUnit)).restrictScalars
      ℝ), fun a => hP ▸ rfl⟩
  have c1 : ∀ a b,
    matrixDef_722 H (N *ᵥ matrixDef_640 Ω' a) (N *ᵥ matrixDef_640 Ω' b) = 16 * wittSubspaceDef_82 a b :=
    fun a b => by
    rw [polynomial_rings_eq_lem_3516, sc]
    ring
  have ho := matrix_linear_eq_of_diff_lem_4 s' t.core_arithmetic_eq_lem_19180 c1 (differentiable_pi.1 t.diff 0)
  simp only [hΨ, one_smul] at ho c1 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  have four : ∀ x : MatrixStruct42 (Fin g), (4⁻¹ : ℝ) • 4 • x = x := fun x => by
    rw [smul_comm]
    exact matrix_linear_eq_lem_13662 four_ne_zero x
  refine ⟨Ω', _, G.comap (Ψ.toAddEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id _)), s', ho,
    fun l hl x => ?_, fun x hx => mvpoly_poly_eq_lem_1986 x ((h.fst _).1 hx), fun n hn => ?_⟩
  · rw [smul_add, four, map_add, witt_subspace_eq_lem_336 _ (polynomial_rings_eq_lem_4406 l hl), Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      matrix_linear_eq_lem_10200 t.core_arithmetic_eq_lem_19180, c1, core_arithmetic_eq_lem_12668, mul_assoc]
    congr 2
    push_cast
    ring
  obtain ⟨U, d, hU⟩ := matrix_linear_ne_zero_lem_334 (4 * n) (by omega)
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_exists_lem_1454 h (by omega) fun a ha => (hU a ha).1
  have r : ∀ a, n • a ∈ wittSubspaceDef_940 g → (4 * n) • (4⁻¹ : ℝ) • a ∈ wittSubspaceDef_940 g := fun a ha => by
    rwa [smul_comm, mul_smul, four]
  refine ⟨Ψ.symm.toLinearMap ∘ₗ U, d, ⟨fun l hl => mvpoly_poly_eq_lem_1986 _ (by simpa using u1 l hl), fun x hx => ?_,
    fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun a ha => by
      simpa using (hU a (by rw [mul_smul]; exact nsmul_mem ha 4)).1⟩
  · obtain ⟨l, l1, y, core_arithmetic_le_lem_1694, e⟩ := core_arithmetic_eq_lem_20322 _ (polynomial_rings_eq_lem_4406 x hx)
    exact ⟨l, l1, Ψ.symm y, mvpoly_poly_eq_lem_1986 _ (by simpa using core_arithmetic_le_lem_1694), Ψ.injective (by
      simpa [-nsmul_eq_mul] using e)⟩
  · have := congrFun (hU _ (r a ha)).2.1 0
    rw [combinatoricsGraphDef_348, complex_analytic_prop_lem_48, show matrixDef_680 (0 : CoreArithmeticStruct10 (Fin g) 4) = 0 by
      ext <;> simp [matrixDef_680], smul_smul] at this
    simpa [wittSubspaceDef_82, matrix_linear_ne_zero_lem_794, mul_assoc] using this
  · have := (hU _ (r a ha)).2.2 _ (r b hb)
    change _ = wittSubspaceDef_304 (matrixDef_722 H _ _) at this
    rw [← Ψ.apply_symm_apply (U _), ← Ψ.apply_symm_apply (U ((4⁻¹ : ℝ) • b)), c1] at this
    simp only [map_smul, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946] at this
    convert this using 2
    · congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      push_cast
      ring

end ExplicitBounds.TorusFourierNs22.CombinatoricsGraphNs38

end

section
open ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22.CombinatoricsGraphNs38

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : artinGaloisDef_1604}
  {e : artinGaloisDef_782 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (MatrixStruct42 (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × MatrixStruct42 (Fin g))}
variable {Ω' : Matrix (Fin g) (Fin g) ℂ} {F : MatrixStruct42 (Fin g) → ℂ}

theorem matrix_linear_ne_zero_lem_370 {a : MatrixStruct42 (Fin g)} (h : IsMatrixExistsPred50 a) :
    ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ wittSubspaceDef_940 g :=
  let ⟨m, l, a, b⟩ := h
  ⟨m, a, schemes_curves_iff_lem_234.2 ⟨l, by rw [← b, Nat.cast_smul_eq_nsmul]⟩⟩

theorem matrix_linear_exists_lem_810 (s : ComplexAnalyticNs12 Ω) (σ : RingAut ℂ) :
    ∃ (Ω' : _) (F : MatrixStruct42 (Fin g) → ℂ), ComplexAnalyticNs12 Ω' ∧
    ComplexAnalyticNs112 Ω' 1 F ∧ (∀ l ∈ wittSubspaceDef_940 g, ∀ x,
      F (x + 4 • l) = wittSubspaceDef_304 (4 * wittSubspaceDef_82 x l) * F x) ∧
    (∃ x, IsMatrixExistsPred50 x ∧ F x ≠ 0) ∧ ∀ n, n ≠ 0 → ∃ U, IsMatrixPropPred42 Ω σ F n U := by
  obtain ⟨Ω', F, Γ, s', h, p, z, k⟩ := matrix_linear_exists_lem_452 s σ
  obtain ⟨a, a1, a2⟩ :=
    abs_eq_lem_900.exists_mem_open
    (isOpen_ne_fun s.complex_analytic_prop_lem_72.cont_eq_lem_16
    (continuous_const (y := 0))) (Function.ne_iff.1 s.complex_analytic_ne_zero_lem_10)
  obtain ⟨m, m0, hm⟩ := matrix_linear_ne_zero_lem_370 a1
  have mvpolyPolyDef_182 : ∀ {n : ℕ} (k : ℕ) {a}, n • a ∈ wittSubspaceDef_940 g → (k * n) • a ∈ wittSubspaceDef_940 g :=
    fun k a e => by
    rw [mul_smul]
    exact nsmul_mem e k
  obtain ⟨U₀, d₀, ⟨u1, -, core_arithmetic_eq_lem_20322⟩, wittMvpolyPolyDef_84⟩ := k (m * (4 * m)) (by positivity)
  have e0 := (core_arithmetic_eq_lem_20322 a (by rw [mul_comm]; exact mvpolyPolyDef_182 _ hm)).1
  have ne : (d₀ • F) (U₀ a) ≠ 0 := e0 ▸ (map_ne_zero σ).2 a2
  refine ⟨Ω', d₀ • F, s', h.smul _, fun l hl x => by
    simp only [Pi.smul_apply, p l hl, smul_eq_mul]; ring,
    ⟨_, (schemes_curves_iff_lem_234.1 (u1 _ hm)).elim fun l e => ⟨m, l, m0, by
      rw [e, map_nsmul, Nat.cast_smul_eq_nsmul]⟩, ne⟩, fun n n0 => ?_⟩
  obtain ⟨U, d, ⟨v1, v2, v3⟩, matrix_linear_le_lem_1238⟩ := k (n * (m * (4 * m))) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, a = (4 * m) • c := ⟨_, (matrix_linear_eq_lem_13662 (by omega) a).symm⟩
  rw [← mul_smul] at hm
  have l1 := z (U c - U₀ c) (by simpa using sub_mem (matrix_linear_le_lem_1238 c (mvpolyPolyDef_182 n hm)) (wittMvpolyPolyDef_84 c hm))
  have e1 := (v3 ((4 * m) • c) (mvpolyPolyDef_182 n (by
    rw [smul_comm]; exact nsmul_mem hm _))).1
  obtain ⟨i, hi⟩ := matrix_linear_eq_lem_1668 (u1 _ hm) l1
  rw [show U ((4 * m) • c) = U₀ ((4 * m) • c) + 4 • m • (U c - U₀ c) by
    rw [map_nsmul, map_nsmul, ← mul_smul, smul_sub, add_sub_cancel], e0, Pi.smul_apply,
    Pi.smul_apply, p _ (nsmul_mem l1 m), core_arithmetic_eq_lem_5658 (t := 0) (2 * i) (by
      rw [mul_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, core_arithmetic_eq_lem_12668] at hi
      rw [← Nat.cast_smul_eq_nsmul ℝ m, core_arithmetic_eq_lem_21946, hi]
      push_cast
      ring), matrix_linear_ne_zero_lem_794, one_mul] at e1
  obtain rfl : d₀ = d := mul_right_cancel₀ (right_ne_zero_of_mul ne) e1
  have prop_fld_1252 : ∀ {a}, n • a ∈ wittSubspaceDef_940 g → (n * (m * (4 * m))) • a ∈ wittSubspaceDef_940 g := fun e => by
    rw [mul_comm]
    exact mvpolyPolyDef_182 _ e
  refine ⟨U, v1, fun x hx => ?_, fun a ha => ⟨(v3 a (prop_fld_1252 ha)).1, fun b hb =>
    (v3 a (prop_fld_1252 ha)).2 b (prop_fld_1252 hb)⟩⟩
  obtain ⟨l, mvpoly_poly_eq_lem_1986, y, polynomial_rings_eq_lem_4406, e⟩ := v2 x hx
  exact ⟨l, mvpoly_poly_eq_lem_1986, _, nsmul_mem polynomial_rings_eq_lem_4406 (m * (4 * m)), by rw [e, smul_smul, mul_assoc 4 n]⟩

theorem matrix_linear_mem_lem_534 (s : ComplexAnalyticNs12 Ω) (p : ∀ l ∈ wittSubspaceDef_940 g,
    ∀ x, F (x + 4 • l) = wittSubspaceDef_304 (4 * wittSubspaceDef_82 x l) * F x)
    {n : ℕ} (hn : n ≠ 0) {U} (h : IsMatrixPropPred42 Ω σ F n U) {b} (hb : b ∈ wittSubspaceDef_940 g) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, n • x ∈ wittSubspaceDef_940 g → complex_analytic_prop_lem_48 1 b F x = ε * F x := by
  obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := h
  obtain ⟨l, a1, l₂, a2, rfl⟩ := core_arithmetic_eq_lem_20322 b hb
  obtain ⟨k, rfl⟩ := schemes_curves_iff_lem_234.1 a1
  refine ⟨(-1) ^ (k.1 ⬝ᵥ k.2), by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp,
    fun x hx => ?_⟩
  obtain ⟨a, a3, l₁, polynomial_rings_le_lem_1128, e⟩ := core_arithmetic_eq_lem_20322 _ hx
  obtain ⟨a, rfl⟩ : ∃ c, a = n • c := ⟨_, (matrix_linear_eq_lem_13662 hn a).symm⟩
  obtain rfl : x = U a + 4 • l₁ := nsmul_right_injective hn (by
    simp only [e, smul_add, map_nsmul, smul_smul, mul_comm])
  have c1 := congrArg σ (congrFun (s.complex_analytic_eq_lem_76 k) a)
  rw [complex_analytic_prop_lem_48, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, Complex.ofReal_one, one_mul,
    (wittMvpolyPolyDef_84 a a3).1,
    (wittMvpolyPolyDef_84 _ (nsmul_mem a1 n)).2 a a3, (wittMvpolyPolyDef_84 _ (by
      rw [smul_add]; exact add_mem a3 (nsmul_mem a1 n))).1, map_add, map_zpow₀, map_neg,
    map_one] at c1
  have m := u1 _ a1
  have log_sum_prod_exists_lem := nsmul_mem a2 n
  rw [mul_smul]
  generalize U (wittSubspaceDef_170 k) = β, U a = y, n • l₂ = l₃ at c1 m log_sum_prod_exists_lem ⊢
  obtain ⟨i, hi⟩ := matrix_linear_eq_lem_1668 m polynomial_rings_le_lem_1128
  obtain ⟨j, hj⟩ := matrix_linear_eq_lem_1668 m log_sum_prod_exists_lem
  obtain ⟨o, ho⟩ := matrix_linear_eq_lem_1668 log_sum_prod_exists_lem polynomial_rings_le_lem_1128
  rw [complex_analytic_prop_lem_48, add_add_add_comm, ← smul_add, p _ (add_mem polynomial_rings_le_lem_1128 log_sum_prod_exists_lem), p _ polynomial_rings_le_lem_1128,
    mul_left_comm ((-1) ^ _), ← c1,
    ← mul_assoc, ← mul_assoc, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108]
  congr 1
  refine core_arithmetic_eq_lem_5658 (4 * i + 2 * j + 8 * o) ?_
  simp only [← Nat.cast_smul_eq_nsmul ℝ, core_arithmetic_eq_lem_16490, core_arithmetic_eq_lem_17964,
    core_arithmetic_eq_lem_12668,
    core_arithmetic_eq_lem_21946, hi, hj, ho, core_arithmetic_eq_zero_lem_1002 (a := l₃) (b := y)]
  push_cast
  ring

theorem matrix_linear_mem_lem_380 (h : ComplexAnalyticNs12 Ω) (σ : RingAut ℂ) :
    ∃ Ω' F, ComplexAnalyticNs12 Ω' ∧ IsMatrixPropPred52 Ω' (submoduleMatrixPrimeDef _) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : WittSubspaceStruct296 (Fin g) →ₗ[ℚ] WittSubspaceStruct296 (Fin g), (∀ l ∈ submoduleMatrixPrimeDef _,
      U l ∈ submoduleMatrixPrimeDef _) ∧ ∀ a, N • a ∈ submoduleMatrixPrimeDef _ →
      σ (matrixDef_518 Ω (wittSubspaceDef_998 a)) = F (wittSubspaceDef_998 (U a)) ∧
        ∀ b, N • b ∈ submoduleMatrixPrimeDef _ →
          σ (wittSubspaceDef_304 (wittSubspaceDef_194 a b : ℚ)) = wittSubspaceDef_304 (wittSubspaceDef_194 (U a) (U b) : ℚ) := by
  obtain ⟨Ω', F, s, h1, p, ⟨x, x1, core_arithmetic_le_lem_5742⟩, k⟩ := matrix_linear_exists_lem_810 h σ
  refine ⟨Ω', F, s, ⟨h1, fun b hb => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨m, m0, hm⟩ := matrix_linear_ne_zero_lem_370 x1
    refine ⟨complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 b) F x / F x, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := k m m0
      obtain ⟨ε, e1, e2⟩ :=
        matrix_linear_mem_lem_534 h p m0 hU (schemes_curves_iff_lem_100.2 hb)
      rwa [e2 x hm, mul_div_cancel_right₀ _ core_arithmetic_le_lem_5742]
    · refine Continuous.ext_on abs_eq_lem_900 (h1.complex_analytic_prop_lem_48 s _).cont_eq_lem_16
        (h1.smul _).cont_eq_lem_16
        fun y hy => ?_
      obtain ⟨n, n0, hn⟩ := matrix_linear_ne_zero_lem_370 hy
      obtain ⟨U, hU⟩ := k (m * n) (by positivity)
      obtain ⟨ε, -, e2⟩ := matrix_linear_mem_lem_534 h p (by
        positivity) hU (schemes_curves_iff_lem_100.2 hb)
      rw [e2 x (by rw [mul_comm, mul_smul]; exact nsmul_mem hm _), mul_div_cancel_right₀ _ core_arithmetic_le_lem_5742]
      exact e2 y (by rw [mul_smul]; exact nsmul_mem hn _)
  · obtain ⟨U, u1, -, core_arithmetic_eq_lem_20322⟩ := k N hN
    obtain ⟨U', v1, v2⟩ := schemes_curves_mem_lem_140 u1
    have e : ∀ a b : WittSubspaceStruct296 (Fin g),
      ((wittSubspaceDef_194 a b : ℚ) : ℂ) = (wittSubspaceDef_82 (wittSubspaceDef_998 a) (wittSubspaceDef_998 b) : ℝ) :=
      fun a b => by
      simp [wittSubspaceDef_82, wittSubspaceDef_194, wittSubspaceDef_998, dotProduct]
    exact ⟨U', v2, fun a ha => ⟨v1 a ▸ (core_arithmetic_eq_lem_20322 _ (schemes_curves_iff_lem_82.2 ha)).1, fun b hb => by
      rw [e, e, v1, v1,
        (core_arithmetic_eq_lem_20322 _ (schemes_curves_iff_lem_82.2 ha)).2 _ (schemes_curves_iff_lem_82.2 hb)]⟩⟩

theorem matrix_linear_prop_lem_1130 {c E θ} {Φ : primeDef_158 M →* AddMonoid.End
    (WittSubspaceStruct296 (Fin g) ⧸ submoduleMatrixPrimeDef (Fin g))} (h : MatrixStruct30 e Ω c E θ)
    (hc : c ≠ 0) (k : ArtinGaloisStruct510 E θ Φ)
    (u : ∃ m, ∀ g : primeDef_158 M, IsPrimeExistsPred10 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    CoreArithmeticStruct440 E θ Φ := by
  refine ⟨fun r hr => ArtinGaloisNs1016.matrix_linear_prop_of_mvpoly_poly_lem e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.mvpolyPolyDef_720] using schemes_curves_eq_lem_1198 h.sg (r := r) (by
      omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable artinGaloisDef_782 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ artinGaloisDef_782 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ artinGaloisDef_782).trans (by simp))
  obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_1550 e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, linear_recurrence_eq_lem_228⟩ := matrix_linear_mem_lem_380 h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q =>
    ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [complex_analytic_prop_lem_48, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (linear_recurrence_eq_lem_228 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.mvpolyPolyDef_720, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end ExplicitBounds.TorusFourierNs22.CombinatoricsGraphNs38

end
