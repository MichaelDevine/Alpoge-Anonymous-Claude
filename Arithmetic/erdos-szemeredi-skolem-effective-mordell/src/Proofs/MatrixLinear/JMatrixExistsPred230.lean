import Proofs.SchemesCurves.TSchemesCurvesIff
import Proofs.PolynomialRings.JConvexMeasure116
import Proofs.MatrixLinear.JMatrixLinearNs674
import Proofs.ArtinGalois.JArtinGaloisExists

namespace CoreArithmeticNs3620.J

open Matrix ArtinGaloisNs790 SchemesCurvesNs286 SchemesCurvesNs286.T PolynomialRingsNs410 CoreArithmeticNs1168.K Filter Topology PolynomialRingsNs1402
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))} {ϑ : (Fin g → ℂ) → MatrixLinearNs1568 (Fin g) 4 → ℂ}

noncomputable def IsMatrixExistsPred230 (H : Matrix (Fin g) (Fin g) ℂ) : LinearMap.BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun a b => (coreArithmeticDef_20 H a b).im) (fun _ _ _ => by simp [coreArithmeticDef_20, mulVec_add])
    (fun _ _ _ => by simp [coreArithmeticDef_20, mulVec_smul]) (fun _ _ _ => by simp [coreArithmeticDef_20]) fun _ _ _ => by simp [coreArithmeticDef_20]

theorem matrix_linear_eq_lem_4286 (h : MatrixLinearNs774 Ω σ Λ (CoreArithmeticNs1946 g) G) (t : MatrixLinearNs948 Λ H ϑ)
    (k : ∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (suppCoeffDef 4 Ω a b)) = c • ϑ z) :
    H.PosDef ∧ ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, IsMatrixExistsPred230 H l l' = n := by
  obtain ⟨c₀, h₀⟩ := k 0 0 (zero_mem _)
  have x0 : c₀ • ϑ 0 ≠ 0 := fun e => (witt_subspace_eq_lem_3548 h.sg).ne 0 (funext fun b => by
    simpa using congrFun (h₀.trans e) b)
  obtain ⟨a1, a2, a3⟩ := t.nat_deg_exists_lem_2 h.polynomial_rings_ne_zero_of_matrix_abs_lem fun e => x0 (by simp [e])
  refine ⟨a1.posDef_iff_isUnit.2 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero H.mulVecLin).2 fun v core_arithmetic_eq_lem_15176 => ?_)), a2⟩
  obtain ⟨L, l1, sqrtNormIntegralDef⟩ := witt_subspace_iff_lem_84 h.sg
  have m : ∀ r : ℝ, r • v ∈ Λ := fun r => by
    obtain ⟨a, ha⟩ := h.left (r • v)
    obtain ⟨c, hc⟩ := k _ _ ha
    rw [← zero_add (r • v), a3 _ (by rw [mulVec_smul, show H *ᵥ v = 0 from core_arithmetic_eq_lem_15176, smul_zero]),
      ← inv_smul_smul₀ (left_ne_zero_of_smul x0) (ϑ 0), ← h₀, smul_smul] at hc
    have e : suppCoeffDef 4 Ω a = σ.symm (c * c₀⁻¹) • suppCoeffDef 4 Ω 0 := funext fun b => σ.injective (by
      simpa using congrFun hc b)
    rw [h.sg.complex_analytic_eq_lem_190, h.sg.complex_analytic_eq_lem_190, smul_smul, ← eq_inv_smul_iff₀ (torus_fourier_ne_zero_lem_4 _), smul_smul] at e
    have := (sqrtNormIntegralDef.inj _ _).1 ⟨_, e⟩
    rw [show convex_measure_exists_lem_240 Ω 0 = 0 by ext; simp [convex_measure_exists_lem_240, artinGaloisDef_132, mulVec, dotProduct], sub_zero, l1, ← h.snd] at this
    simpa [h.fst] using sub_mem ha this
  have := h.polynomial_rings_ne_zero_of_matrix_abs_lem.1
  simpa using PreconnectedSpace.constant (f := fun r : ℝ => (⟨r • v, m r⟩ : Λ)) inferInstance
    (by fun_prop) (x := 1) (y := 0)

theorem matrix_linear_eq_lem_13054 {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0) (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem matrix_linear_exists_lem_1322 (h : MatrixLinearNs774 Ω σ Λ (CoreArithmeticNs1946 g) G) {n : ℕ} (hn : n ≠ 0) {U : V (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, n • a ∈ CoreArithmeticNs1946 g → (U a, a) ∈ G) : (∀ l ∈ CoreArithmeticNs1946 g, U l ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ l ∈ CoreArithmeticNs1946 g, ∃ y ∈ Λ, x = U l + n • y := by
  refine ⟨fun l hl => by simpa [h.fst] using sub_mem (k l (nsmul_mem hl n)) ((h.snd l).2 hl),
    fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h.left ((n : ℝ)⁻¹ • x)
  have b : n • a ∈ CoreArithmeticNs1946 g := by
    simpa [matrix_linear_eq_lem_13054 hn, h.snd] using sub_mem (nsmul_mem ha n) ((h.fst x).2 hx)
  refine ⟨_, b, _, by simpa [h.fst] using sub_mem ha (k a b), ?_⟩
  rw [smul_sub, matrix_linear_eq_lem_13054 hn, map_nsmul, add_sub_cancel]

theorem matrix_linear_eq_lem_8610 {l l' : V (Fin g)} (h : l ∈ CoreArithmeticNs1946 g) (h' : l' ∈ CoreArithmeticNs1946 g) : ∃ k : ℤ, sym l l' = k := by
  obtain ⟨l, rfl⟩ := SchemesCurvesNs546.schemes_curves_iff_lem_202.1 h
  obtain ⟨l', rfl⟩ := SchemesCurvesNs546.schemes_curves_iff_lem_202.1 h'
  exact ⟨_, matrix_linear_eq_lem_4696 _ _⟩

theorem matrix_linear_ne_zero_lem_338 {t : ℝ} : ex (2 * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; push_cast; ring⟩
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show _ * (t : ℂ) = _ * (k : ℂ) by linear_combination e)

theorem matrix_linear_eq_lem_11078 {p : ℕ} (hp : p ≠ 0) {U : V (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, (16 * p) • a ∈ CoreArithmeticNs1946 g → ∀ b, (16 * p) • b ∈ CoreArithmeticNs1946 g →
      σ (ex (16 * sym a b)) = ex (IsMatrixExistsPred230 H (U a) (U b))) {l l'} (h : l ∈ CoreArithmeticNs1946 g) (h' : l' ∈ CoreArithmeticNs1946 g) :
    (∃ k : ℤ, sym l l' = p * k) ↔ ∃ k : ℤ, IsMatrixExistsPred230 H (U l) (U l') = 16 * (p * k) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have := k (((2 * p : ℕ) : ℝ)⁻¹ • l) (by
    rw [show 16 * p = 8 * (2 * p) by ring, mul_smul, matrix_linear_eq_lem_13054 (by omega)]
    exact nsmul_mem h _) (((4 : ℕ) : ℝ)⁻¹ • l') (by
    rw [show 16 * p = 4 * p * 4 by ring, mul_smul, matrix_linear_eq_lem_13054 (by omega)]
    exact nsmul_mem h' _)
  simp only [map_smul, LinearMap.smul_apply, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888, smul_eq_mul] at this
  replace this : σ (ex (2 * (sym l l' / p : ℝ))) = ex (2 * (IsMatrixExistsPred230 H (U l) (U l') / (16 * p) : ℝ)) := by
    convert this using 2
    · congr 1
      push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have e := matrix_linear_ne_zero_lem_338.symm.trans (((EmbeddingLike.map_eq_one_iff (f := σ)).symm.trans
    (by rw [this])).trans matrix_linear_ne_zero_lem_338)
  simp only [div_eq_iff p0, div_eq_iff (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) p0)] at e
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

theorem matrix_linear_exists_lem_70 {p : ℕ} {l : V (Fin g)} (h : l ∈ CoreArithmeticNs1946 g)
    (k : ∀ l' ∈ CoreArithmeticNs1946 g, ∃ k : ℤ, sym l l' = p * k) : ∃ l' ∈ CoreArithmeticNs1946 g, l = p • l' := by
  obtain ⟨x, rfl⟩ := SchemesCurvesNs546.schemes_curves_iff_lem_202.1 h
  choose a ha using fun i => k _ (SchemesCurvesNs546.schemes_curves_iff_lem_202.2 ⟨(0, Pi.single i 1), rfl⟩)
  choose b hb using fun i => k _ (SchemesCurvesNs546.schemes_curves_iff_lem_202.2 ⟨(-Pi.single i 1, 0), rfl⟩)
  simp only [matrix_linear_eq_lem_4696] at ha hb
  refine ⟨_, SchemesCurvesNs546.schemes_curves_iff_lem_202.2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · simpa [polynomial_rings_ne_zero_of_matrix_abs_lem] using ha i
  · simpa [polynomial_rings_ne_zero_of_matrix_abs_lem] using hb i

theorem matrix_linear_eq_of_diff_lem_2 (s : MatrixLinearNs1282 Ω) (h : H.IsHermitian)
    (k : ∀ a b, IsMatrixExistsPred230 H (N *ᵥ convex_measure_exists_lem_240 Ω a) (N *ᵥ convex_measure_exists_lem_240 Ω b) = 16 * sym a b) {f : (Fin g → ℂ) → ℂ}
    (d : Differentiable ℂ f) : ComplexAnalyticNs154 Ω 1 fun a => Complex.exp (-(Real.pi / 2) *
      coreArithmeticDef_20 H (N *ᵥ convex_measure_exists_lem_240 Ω ((4⁻¹ : ℝ) • a)) (N *ᵥ convex_measure_exists_lem_240 Ω ((4⁻¹ : ℝ) • a))) *
        f (N *ᵥ convex_measure_exists_lem_240 Ω ((4⁻¹ : ℝ) • a)) := by
  have e : ∀ z y, coreArithmeticDef_20 (Nᴴ * H * N) z y = coreArithmeticDef_20 H (N *ᵥ z) (N *ᵥ y) := fun z y => by
    simp only [coreArithmeticDef_20, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := WittSubspaceNs1196.artin_galois_prop_lem_1672 s (isHermitian_conjTranspose_mul_mul N h) fun a b => e _ _ ▸ k a b
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  have n : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z :=
    N.mulVecLin.toContinuousLinearMap.differentiable
  refine ⟨fun z => Complex.exp (-(Real.pi / 2) * q ((4⁻¹ : ℝ) • z)) * f (N *ᵥ (4⁻¹ : ℝ) • z),
    by fun_prop, fun a => ?_⟩
  have e1 : convex_measure_exists_lem_240 Ω ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℝ) • convex_measure_exists_lem_240 Ω a := hP ▸ map_smul P _ _
  have e2 : artinGaloisDef_132 ((4⁻¹ : ℝ) • a).1 = (4⁻¹ : ℝ) • artinGaloisDef_132 a.1 := by ext; simp [artinGaloisDef_132]
  simp only [← e1, core_arithmetic_exists_lem_182, e, ex, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [e2, e1, smul_dotProduct, dotProduct_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem matrix_linear_eq_lem_10218 (h : H.IsHermitian) {z l : Fin g → ℂ} :
    Complex.exp (-(Real.pi / 2) * coreArithmeticDef_20 H (z + l) (z + l)) *
      Complex.exp (Real.pi * (coreArithmeticDef_20 H z l + coreArithmeticDef_20 H l l / 2)) =
    ex (IsMatrixExistsPred230 H z l) * Complex.exp (-(Real.pi / 2) * coreArithmeticDef_20 H z z) := by
  rw [ex, ← Complex.exp_add, ← Complex.exp_add, WittSubspaceNs1196.matrix_mem_lem_150, WittSubspaceNs1196.diff_exists_lem_4 h z l]
  congr 1
  have := Complex.sub_conj (coreArithmeticDef_20 H z l)
  push_cast at this
  change _ = _ * ((coreArithmeticDef_20 H z l).im : ℂ) + _
  linear_combination (Real.pi / 2 : ℂ) * this

def IsMatrixPropPred4 (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (F : V (Fin g) → ℂ) (n : ℕ)
    (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop :=
  (∀ l ∈ CoreArithmeticNs1946 g, U l ∈ CoreArithmeticNs1946 g) ∧ (∀ x ∈ CoreArithmeticNs1946 g, ∃ l ∈ CoreArithmeticNs1946 g, ∃ y ∈ CoreArithmeticNs1946 g, x = U l + (4 * n) • y) ∧
    ∀ a, n • a ∈ CoreArithmeticNs1946 g → σ (CoreArithmeticNs1748 Ω a) = F (U a) ∧
      ∀ b, n • b ∈ CoreArithmeticNs1946 g → σ (ex (sym a b)) = ex (sym (U a) (U b))

theorem matrix_linear_exists_lem_606 (s : MatrixLinearNs1282 Ω) (σ : RingAut ℂ) : ∃ (Ω' : _) (F : V (Fin g) → ℂ)
    (Γ : AddSubgroup (V (Fin g) × V (Fin g))), MatrixLinearNs1282 Ω' ∧ ComplexAnalyticNs154 Ω' 1 F ∧
    (∀ l ∈ CoreArithmeticNs1946 g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x) ∧ (∀ x, (x, 0) ∈ Γ → x ∈ CoreArithmeticNs1946 g) ∧
    ∀ n, n ≠ 0 → ∃ (U : _) (d : ℂ), IsMatrixPropPred4 Ω σ (d • F) n U ∧ ∀ a, n • a ∈ CoreArithmeticNs1946 g → (U a, a) ∈ Γ := by
  obtain ⟨Λ, G, h⟩ := artin_galois_exists_lem_1012 s σ
  obtain ⟨H, ϑ, t, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := h.convexMeasureDef_116
  obtain ⟨pd, it⟩ := matrix_linear_eq_lem_4286 h t core_arithmetic_exists_lem_182
  have sc : ∀ z y, (coreArithmeticDef_20 ((16⁻¹ : ℝ) • H) z y).im = 16⁻¹ * IsMatrixExistsPred230 H z y := fun z y => by
    simp [coreArithmeticDef_20, IsMatrixExistsPred230, smul_mulVec]
  obtain ⟨Ω', N, m, x, s', n0, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := matrix_det_prime_exists_lem h.polynomial_rings_ne_zero_of_matrix_abs_lem
    (pd.smul (show (0 : ℝ) < 16⁻¹ by norm_num)) fun l hl l' hl' => by
      obtain ⟨U, d, hU⟩ := matrix_linear_ne_zero_lem_334 (16 * 1) (by omega)
      obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_exists_lem_1322 h (by omega) fun a ha => (hU a ha).1
      obtain ⟨a, a1, b, a2, rfl⟩ := core_arithmetic_eq_lem_20322 l hl
      obtain ⟨i, hi⟩ := it b a2 l' hl'
      obtain ⟨a', a3, b', polynomial_rings_le_lem_1128, e⟩ := core_arithmetic_eq_lem_20322 l' hl'
      obtain ⟨j, hj⟩ := it _ (u1 a a1) b' polynomial_rings_le_lem_1128
      obtain ⟨k, hk⟩ := (matrix_linear_eq_lem_11078 one_ne_zero (fun a ha => (hU a ha).2.2) a1 a3).1
        (by simpa using matrix_linear_eq_lem_8610 a1 a3)
      refine ⟨i + j + k, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hi, e, map_add,
        map_nsmul, hj, hk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨rfl, rfl⟩ := polynomial_rings_exists_lem_690 fun p hp l hl k => by
    obtain ⟨U, d, hU⟩ := matrix_linear_ne_zero_lem_334 (16 * p) (by have := hp.pos; omega)
    obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_exists_lem_1322 h (by have := hp.pos; omega) fun a ha => (hU a ha).1
    obtain ⟨a, a1, b, a2, rfl⟩ := core_arithmetic_eq_lem_20322 l hl
    obtain ⟨a', a3, rfl⟩ := matrix_linear_exists_lem_70 (p := p) a1 fun l' hl' => by
      obtain ⟨i, hi⟩ := k _ (u1 l' hl')
      obtain ⟨j, hj⟩ := it b a2 _ (u1 l' hl')
      refine (matrix_linear_eq_lem_11078 hp.ne_zero (fun a ha => (hU a ha).2.2) a1 hl').2 ⟨i - j, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hj,
        nsmul_eq_mul] at hi
      push_cast at hi ⊢
      linarith
    exact ⟨_, add_mem (u1 a' a3) (nsmul_mem a2 16), by rw [map_nsmul, smul_add, mul_comm, mul_smul]⟩
  obtain ⟨P, hP⟩ := s'.polynomial_rings_prop_lem_1754
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : V (Fin g) ≃ₗ[ℝ] Fin g → ℂ, ∀ a, N *ᵥ convex_measure_exists_lem_240 Ω' a = Ψ a :=
    ⟨P.toLinearEquiv.trans ((N.toLinearEquiv' (N.invertibleOfIsUnitDet n0.isUnit)).restrictScalars
      ℝ), fun a => hP ▸ rfl⟩
  have c1 : ∀ a b, IsMatrixExistsPred230 H (N *ᵥ convex_measure_exists_lem_240 Ω' a) (N *ᵥ convex_measure_exists_lem_240 Ω' b) = 16 * sym a b := fun a b => by
    rw [polynomial_rings_eq_lem_3516, sc]
    ring
  have ho := matrix_linear_eq_of_diff_lem_2 s' t.core_arithmetic_eq_lem_19180 c1 (differentiable_pi.1 t.diff 0)
  simp only [hΨ, one_smul] at ho c1 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  have four : ∀ x : V (Fin g), (4⁻¹ : ℝ) • 4 • x = x := fun x => by
    rw [smul_comm]
    exact matrix_linear_eq_lem_13054 four_ne_zero x
  refine ⟨Ω', _, G.comap (Ψ.toAddEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id _)), s', ho,
    fun l hl x => ?_, fun x hx => mvpoly_poly_eq_lem_1986 x ((h.fst _).1 hx), fun n hn => ?_⟩
  · rw [smul_add, four, map_add, witt_subspace_eq_lem_336 _ (polynomial_rings_eq_lem_4406 l hl), Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      matrix_linear_eq_lem_10218 t.core_arithmetic_eq_lem_19180, c1, matrix_linear_eq_lem_5380, mul_assoc]
    congr 2
    push_cast
    ring
  obtain ⟨U, d, hU⟩ := matrix_linear_ne_zero_lem_334 (4 * n) (by omega)
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_exists_lem_1322 h (by omega) fun a ha => (hU a ha).1
  have r : ∀ a, n • a ∈ CoreArithmeticNs1946 g → (4 * n) • (4⁻¹ : ℝ) • a ∈ CoreArithmeticNs1946 g := fun a ha => by
    rwa [smul_comm, mul_smul, four]
  refine ⟨Ψ.symm.toLinearMap ∘ₗ U, d, ⟨fun l hl => mvpoly_poly_eq_lem_1986 _ (by simpa using u1 l hl), fun x hx => ?_,
    fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun a ha => by
      simpa using (hU a (by rw [mul_smul]; exact nsmul_mem ha 4)).1⟩
  · obtain ⟨l, l1, y, core_arithmetic_le_lem_1694, e⟩ := core_arithmetic_eq_lem_20322 _ (polynomial_rings_eq_lem_4406 x hx)
    exact ⟨l, l1, Ψ.symm y, mvpoly_poly_eq_lem_1986 _ (by simpa using core_arithmetic_le_lem_1694), Ψ.injective (by
      simpa [-nsmul_eq_mul] using e)⟩
  · have := congrFun (hU _ (r a ha)).2.1 0
    rw [CoreArithmeticNs1168.K.suppCoeffDef, mvpoly_poly_eq_lem_4, show IsConvexMeasureExistsPred2 (0 : MatrixLinearNs1568 (Fin g) 4) = 0 by ext <;> simp [IsConvexMeasureExistsPred2], smul_smul] at this
    simpa [sym, torus_fourier_ne_zero_lem, mul_assoc] using this
  · have := (hU _ (r a ha)).2.2 _ (r b hb)
    change _ = ex (IsMatrixExistsPred230 H _ _) at this
    rw [← Ψ.apply_symm_apply (U _), ← Ψ.apply_symm_apply (U ((4⁻¹ : ℝ) • b)), c1] at this
    simp only [map_smul, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888] at this
    convert this using 2
    · congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      push_cast
      ring

end CoreArithmeticNs3620.J
