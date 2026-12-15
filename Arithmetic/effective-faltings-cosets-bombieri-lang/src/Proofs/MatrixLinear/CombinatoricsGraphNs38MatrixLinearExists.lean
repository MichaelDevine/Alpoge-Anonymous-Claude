import Proofs.PolynomialRings.CombinatoricsGraphNs38PolynomialRingsExists

open ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22.CombinatoricsGraphNs38

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : artinGaloisDef_1604}
  {e : artinGaloisDef_782 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (MatrixStruct42 (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × MatrixStruct42 (Fin g))}
section
variable {j : MatrixStruct42 (Fin g) →+ A} {φ : artinGaloisDef_994 (e '' M) →* Module.End ℤ A}
    {τ : RingAut ℂ}
  {a a' a'' b b' : MatrixStruct42 (Fin g)} {n : ℕ}

variable (j φ) in
def IsMatrixLinearExistsPred470 (σ : RingAut ℂ) (a a' : MatrixStruct42 (Fin g)) : Prop :=
  ∃ h : σ ∈ artinGaloisDef_994 (e '' M), φ ⟨σ, h⟩ (j a) = j a'

theorem matrix_linear_mem_lem_1532 (hσ : ∀ z ∈ M, σ (e z) = e z) :
    σ ∈ artinGaloisDef_994 (e '' M) := by
  rintro _ ⟨z, hz, rfl⟩
  exact hσ z hz

theorem matrix_linear_eq_lem_5880 (s : artinGaloisDef_994 (e '' M)) (y : A) :
    φ s (φ s⁻¹ y) = y := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem inj_eq_lem_150 (s : artinGaloisDef_994 (e '' M)) : Function.Injective (φ s) :=
  Function.LeftInverse.injective (g := φ s⁻¹) fun y => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem matrix_linear_exists_lem_876 (h : MatrixLinearNs1320 Ω j φ) (hσ : ∀ z ∈ M,
    σ (e z) = e z) (a : MatrixStruct42 (Fin g)) :
    (∃ a', IsMatrixLinearExistsPred470 j φ σ a a') ∧ ∃ a', IsMatrixLinearExistsPred470 j φ σ a' a :=
  ⟨(h.mem ⟨σ, matrix_linear_mem_lem_1532 hσ⟩ a).imp fun _ k => ⟨_, k.symm⟩,
    (h.mem (⟨σ, matrix_linear_mem_lem_1532 hσ⟩ : artinGaloisDef_994 _)⁻¹ a).imp fun _ k =>
      ⟨matrix_linear_mem_lem_1532 hσ, (congrArg _ k).trans (matrix_linear_eq_lem_5880 _ _)⟩⟩

theorem matrix_linear_iff_lem_252 (_ : ∀ z ∈ M, σ (e z) = e z) (k : IsMatrixLinearExistsPred470 j φ σ a a')
    (n : ℕ) :
    j (n • a) = 0 ↔ j (n • a') = 0 := by
  rw [map_nsmul, map_nsmul, ← k.2, ← map_nsmul (φ _), map_eq_zero_iff _ (inj_eq_lem_150 _)]

theorem matrix_linear_prop_lem_508 (h : IsMatrixLinearExistsPred470 j φ σ a a') (k : IsMatrixLinearExistsPred470 j φ τ a' a'') :
    IsMatrixLinearExistsPred470 j φ (τ * σ) a a'' :=
  ⟨mul_mem k.1 h.1, by
    rw [← k.2, ← h.2, ← Module.End.mul_apply, ← map_mul]
    rfl⟩

theorem matrix_linear_mem_lem_2494 (a : MatrixStruct42 (Fin g)) : IsMatrixLinearExistsPred470 j φ 1 a a :=
  ⟨one_mem _, LinearMap.congr_fun φ.map_one _⟩

theorem matrix_linear_mem_lem_2172 (h : IsMatrixLinearExistsPred470 j φ σ a a') (k : IsMatrixLinearExistsPred470 j φ σ a a'') :
    a' - a'' ∈ j.ker := by
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  exact h.2.symm.trans k.2

theorem matrix_linear_mem_lem_1336 (h : MatrixLinearNs1320 Ω j φ) (hn : n ≠ 0) (ha : j (n • a) = 0) :
    ∃ S : Finset artinGaloisDef_782,
    ∀ σ τ : RingAut ℂ, (∀ z ∈ M, σ (e z) = e z) → (∀ z ∈ M, τ (e z) = e z) →
      (∀ z ∈ S, σ (e z) = τ (e z)) → ∀ a', IsMatrixLinearExistsPred470 j φ σ a a' → IsMatrixLinearExistsPred470 j φ τ a a' := by
  obtain ⟨S, hS⟩ := h.tor n (j a) hn (map_nsmul j n a ▸ ha)
  refine ⟨S, fun σ τ hσ hτ q a' m => ⟨matrix_linear_mem_lem_1532 hτ, ?_⟩⟩
  have := hS ((⟨σ, matrix_linear_mem_lem_1532 hσ⟩ : artinGaloisDef_994 _)⁻¹ * ⟨τ,
    matrix_linear_mem_lem_1532 hτ⟩) fun z hz => σ.symm_apply_eq.2 (q z hz).symm
  rw [← m.2, ← matrix_linear_eq_lem_5880 ⟨σ, matrix_linear_mem_lem_1532 hσ⟩ (φ _ (j a)),
    ← Module.End.mul_apply (φ _⁻¹), ← map_mul, this]

theorem matrix_linear_exists_lem_556 (h : MatrixLinearNs1320 Ω j φ) (hσ : ∀ z ∈ M, σ (e z) = e z) :
    ∃ (A : LinearMap.BilinForm ℝ (MatrixStruct42 (Fin g))) (F : MatrixStruct42 (Fin g) → ℂ),
      (∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n) ∧
      ((∀ a b, A a b = 16 * wittSubspaceDef_82 a b) → ComplexAnalyticNs112 Ω 1 F ∧ ∀ l ∈ j.ker,
        complex_analytic_prop_lem_48 1 (16 • l) F = F) ∧
      ∀ n : ℕ, n ≠ 0 → ∃ (U : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)) (d : ℂ), ∀ a,
        j (n • a) = 0 →
        IsMatrixLinearExistsPred470 j φ σ a (U a) ∧ σ (matrixDef_518 Ω (4 • a)) = d * F (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ (wittSubspaceDef_304 (16 * wittSubspaceDef_82 a b)) = wittSubspaceDef_304 (A (U a) (U b)) := by
  classical
  obtain ⟨P, hP⟩ := h.sg.complex_analytic_eq_lem_676
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : IsSubmoduleEqPred10 Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := witt_subspace_exists_lem_152 (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (wittSubspaceDef_170 l) = 0 ↔ ‖P.symm (P (wittSubspaceDef_170 l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i =>
        k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (schemesCurvesDef_86 g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (schemesCurvesDef_86 g i), map_smul,
        map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (abs_le_lem_766 i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × MatrixStruct42 (Fin g)) :=
    ((φ ⟨σ, matrix_linear_mem_lem_1532 hσ⟩).toAddMonoidHom.comp
      (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have mvpolyPolySumDef_62 {z a} : (z, a) ∈ G ↔ φ ⟨σ, matrix_linear_mem_lem_1532 hσ⟩ (j a) = j (P.symm z) :=
    Iff.rfl
  have cg : PolynomialRingsNs570 Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (matrix_linear_exists_lem_876 h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (matrix_linear_exists_lem_876 h hσ a).1.elim fun a' k => ⟨P a', mvpolyPolySumDef_62.2 (by
      rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [mvpolyPolySumDef_62, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [mvpolyPolySumDef_62, map_zero, map_zero, map_eq_zero_iff _ (inj_eq_lem_150 _)]; rfl,
    fun x => (h.artin_galois_prop_lem_1672 ⟨σ, matrix_linear_mem_lem_1532 hσ⟩ x).imp fun q k => k.mono fun z k =>
      ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, matrix_linear_eq_zero_of_norm_lem_2, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := cg.polynomial_rings_exists_of_matrix_lem_6
  let η : MatrixStruct42 (Fin g) → ℂ :=
    fun a => Complex.exp (-(Real.pi / 2) * matrixDef_234 H (P a) (P a))
  have mvpolyPolyIdealDef_142 := differentiable_pi.1 matrix_linear_eq_zero_of_norm_lem_2.diff
  let A : LinearMap.BilinForm ℝ (MatrixStruct42 (Fin g)) :=
    LinearMap.mk₂ ℝ (fun a b => (matrixDef_234 H (P a) (P b)).im)
    (fun _ _ _ => by simp [matrixDef_234, mulVec_add]) (fun _ _ _ => by
      simp [matrixDef_234, mulVec_smul])
    (fun _ _ _ => by simp [matrixDef_234]) fun _ _ _ => by simp [matrixDef_234]
  have pe' : ∀ l, j l = 0 → ∀ a, η (a + l) • ϑ (P (a + l)) = wittSubspaceDef_304 (A a l) • η a • ϑ (P a) :=
    fun l hl a => by
      simp only [η, map_add, witt_subspace_eq_lem_336 (P l) ⟨l, hl, rfl⟩, smul_smul, wittSubspaceDef_304]
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add, witt_subspace_eq_lem_2022,
        witt_subspace_eq_lem_1926 matrix_linear_eq_zero_of_norm_lem_2.core_arithmetic_eq_lem_19180 (P a) (P l)]
      congr 1
      have := Complex.sub_conj (matrixDef_234 H (P a) (P l))
      push_cast at this
      change _ = _ * ((matrixDef_234 H (P a) (P l)).im : ℂ) + _
      linear_combination (Real.pi / 2 : ℂ) * this
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := core_arithmetic_exists_lem_182 0 0 G.zero_mem
    exact (witt_subspace_prop_lem_164 h.sg).ne 0 (funext fun b => by
      simpa [z] using congrFun hc b)
  refine ⟨A, fun a => η ((4⁻¹ : ℝ) • a) * ϑ (P ((4⁻¹ : ℝ) • a)) 0, fun a ha b hb =>
    (WittSubspaceNs142.witt_subspace_exists_lem matrix_linear_eq_zero_of_norm_lem_2 lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩,
    fun k => ⟨?_, fun l hl => funext fun a => ?_⟩, fun n n0 => ?_⟩
  · obtain ⟨f, f1, f2⟩ :=
      diff_eq_lem_110 h.sg matrix_linear_eq_zero_of_norm_lem_2.core_arithmetic_eq_lem_19180 fun a b => hP ▸ k a b
    refine ⟨fun z => Complex.exp (-(Real.pi / 32) * f z) * ϑ ((4⁻¹ : ℂ) • z) 0,
      ((f1.const_mul _).cexp).mul ((mvpolyPolyIdealDef_142 0).comp (by fun_prop)), fun a => ?_⟩
    have e : P ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℂ) • matrixDef_640 Ω a := by
      rw [map_smul, hP, ← Complex.coe_smul]
      norm_num
    simp only [η, e, f2, wittSubspaceDef_304, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [matrixDef_234, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    simp
    ring
  · have e := congrFun (pe' (4 • l) (by rw [map_nsmul, show j l = 0 from hl, smul_zero])
      ((4⁻¹ : ℝ) • a)) 0
    rw [complex_analytic_prop_lem_48, show (4⁻¹ : ℝ) • (a + 16 • l) = (4⁻¹ : ℝ) • a + 4 • l by module]
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [e, ← mul_assoc, ← matrix_linear_eq_lem_13108, k, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946,
        core_arithmetic_eq_zero_lem_1002 l]
    push_cast
    rw [show _ + _ = (0 : ℂ) by ring, matrix_linear_ne_zero_lem_794, one_mul]
  · obtain ⟨U, d, hU⟩ := matrix_linear_ne_zero_lem_334 n n0
    refine ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, d, fun a ha => ?_⟩
    obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := hU a ha
    have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
    refine ⟨⟨matrix_linear_mem_lem_1532 hσ, u1⟩, ?_, fun b hb => (wittMvpolyPolyDef_84 b hb).trans (by
      rw [← p a, ← p b]; rfl)⟩
    beta_reduce
    rw [show ∀ x : MatrixStruct42 (Fin g), (4⁻¹ : ℝ) • 4 • x = x from fun x => by module]
    simp only [η, p]
    refine Eq.trans (congrArg σ ?_) ((congrFun core_arithmetic_eq_lem_20322 0).trans (mul_assoc _ _ _))
    have : matrixDef_680 (0 : CoreArithmeticStruct10 (Fin g) 4) = 0 := by ext <;> simp [matrixDef_680]
    rw [combinatoricsGraphDef_348, this, core_arithmetic_eq_lem_23008, Nat.cast_smul_eq_nsmul]

variable (j) in
def IsIntegralForm (B : LinearMap.BilinForm ℝ (MatrixStruct42 (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, B a b = n

variable (j φ) in
def IsMatrixLinearExistsPred562 (B : LinearMap.BilinForm ℝ (MatrixStruct42 (Fin g))) (σ : RingAut ℂ) : Prop :=
  ∀ (n : ℕ) a b a' b', n ≠ 0 → j (n • a) = 0 → j (n • b) = 0 → IsMatrixLinearExistsPred470 j φ σ a a' →
    IsMatrixLinearExistsPred470 j φ σ b b' →
    σ (wittSubspaceDef_304 (16 * wittSubspaceDef_82 a b) ^ (2 * n)) = wittSubspaceDef_304 (B a' b') ^ (2 * n)

variable {B B' : LinearMap.BilinForm ℝ (MatrixStruct42 (Fin g))}

theorem matrix_linear_prop_lem_674 (hσ : ∀ z ∈ M, σ (e z) = e z) (hB : IsIntegralForm j B)
    (h : ∀ n : ℕ, n ≠ 0 →
    ∃ U : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g), ∀ a, j (n • a) = 0 →
      IsMatrixLinearExistsPred470 j φ σ a (U a) ∧
      ∀ b, j (n • b) = 0 → σ (wittSubspaceDef_304 (16 * wittSubspaceDef_82 a b)) = wittSubspaceDef_304 (B (U a) (U b))) :
        IsMatrixLinearExistsPred562 j φ B σ := by
  intro n a b a' b' n0 ha hb m m'
  obtain ⟨U, hU⟩ := h n n0
  obtain ⟨x, hx⟩ :=
    hB _ (matrix_linear_mem_lem_2172 m (hU a ha).1) _
    ((matrix_linear_iff_lem_252 hσ m' n).1 hb)
  obtain ⟨y, hy⟩ :=
    hB _ ((matrix_linear_iff_lem_252 hσ (hU a ha).1 n).1 ha) _ (matrix_linear_mem_lem_2172 m'
    (hU b hb).1)
  rw [map_pow, (hU a ha).2 b hb, ← complex_analytic_eq_lem_426, ← complex_analytic_eq_lem_426]
  simp only [map_nsmul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub] at hx hy
  simp only [nsmul_eq_mul] at hx hy
  refine (core_arithmetic_eq_lem_5658 (x + y) ?_).symm
  have : ((n * (B a' b' - B (U a) (U b)) : ℝ) : ℂ) = (x + y : ℝ) := by
    rw [← hx, ← hy]
    congr 1
    ring
  push_cast at this ⊢
  linear_combination 2 * this

theorem matrix_linear_eq_lem_11050 (h : MatrixLinearNs1320 Ω j φ) (hσ : ∀ z ∈ M,
    σ (e z) = e z) (k : IsMatrixLinearExistsPred562 j φ B σ)
    (k' : IsMatrixLinearExistsPred562 j φ B' σ) : B = B' := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  refine schemes_curves_eq_lem_1558 m0 fun i i' => ?_
  have h1 := hm _ (abs_le_lem_766 i)
  have h2 := hm _ (abs_le_lem_766 i')
  generalize m • schemesCurvesDef_86 g i = x at h1
  generalize m • schemesCurvesDef_86 g i' = y at h2
  obtain ⟨n, hn⟩ := exists_nat_gt |B x y - B' x y|
  have n1 : (0 : ℝ) < n := (abs_nonneg _).trans_lt hn
  have n0 : n ≠ 0 := by exact_mod_cast n1.ne'
  have c : ∀ x : MatrixStruct42 (Fin g), n • (n : ℝ)⁻¹ • x = x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ n1.ne']
  obtain ⟨a, ha⟩ := (matrix_linear_exists_lem_876 h hσ ((n : ℝ)⁻¹ • x)).2
  obtain ⟨b, hb⟩ := (matrix_linear_exists_lem_876 h hσ ((n : ℝ)⁻¹ • y)).2
  have a1 := (matrix_linear_iff_lem_252 hσ ha n).2 (by rwa [c])
  have mvpoly_poly_eq_lem_1986 := (matrix_linear_iff_lem_252 hσ hb n).2 (by rwa [c])
  have q := (k n a b _ _ n0 a1 mvpoly_poly_eq_lem_1986 ha hb).symm.trans (k' n a b _ _ n0 a1 mvpoly_poly_eq_lem_1986 ha hb)
  rw [← complex_analytic_eq_lem_426, ← complex_analytic_eq_lem_426] at q
  obtain ⟨z, hz⟩ :=
    complex_analytic_eq_lem_766 (r := (B x y - B' x y) / n) (mul_right_cancel₀
    (matrix_linear_ne_zero_lem_250 ((2 * n : ℕ) * (B' ((n : ℝ)⁻¹ • x) ((n : ℝ)⁻¹ • y) : ℝ))) (by
      have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n0
      rw [← matrix_linear_eq_lem_13108, one_mul, ← q]
      congr 1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring))
  have : |(z : ℝ)| < 1 := by rwa [← hz, abs_div, abs_of_pos n1, div_lt_one n1]
  rw [Int.abs_lt_one_iff.1 (show |z| < 1 by exact_mod_cast this), Int.cast_zero,
    div_eq_zero_iff] at hz
  exact sub_eq_zero.1 (hz.resolve_right n1.ne')

theorem matrix_linear_exists_lem_1034 (h : MatrixLinearNs1320 Ω j φ) (n0 : n ≠ 0) (ha : j (n • a) = 0)
    (hb : j (n • b) = 0) :
    ∃ z, e z = wittSubspaceDef_304 (16 * wittSubspaceDef_82 a b) ^ (2 * n) := by
  obtain ⟨l, hl⟩ := schemes_curves_iff_lem_234.1 (h.ker.1 ha)
  obtain ⟨l', hl'⟩ := schemes_curves_iff_lem_234.1 (h.ker.1 hb)
  have := core_arithmetic_eq_lem_18276 l l'
  rw [hl, hl', ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, core_arithmetic_eq_lem_12668,
    core_arithmetic_eq_lem_21946] at this
  refine artin_galois_mem_of_ideal_lem_2 e (@IsAlgebraic.of_pow _ _ _ _ e.toAlgebra _ n
    (Nat.pos_of_ne_zero n0) ?_)
  rw [← pow_mul, ← complex_analytic_eq_lem_426, core_arithmetic_eq_lem_5658 (t := 0) (16 * (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1)) (by
    have := congrArg ((↑) : ℝ → ℂ) this
    push_cast at this ⊢
    linear_combination 32 * this), matrix_linear_ne_zero_lem_794]
  exact @isAlgebraic_one _ _ _ _ e.toAlgebra _

theorem abs_prop_lem_44 (h : MatrixLinearNs1320 Ω j φ) :
    {B | IsIntegralForm j B}.Countable := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  refine Set.Countable.mono (fun B k => ?_) (Set.Countable.preimage
    (f := fun (B : LinearMap.BilinForm ℝ (MatrixStruct42 (Fin g))) (i : (Fin g ⊕ Fin g) ×
      (Fin g ⊕ Fin g)) =>
      B (m • schemesCurvesDef_86 g i.1) (m • schemesCurvesDef_86 g i.2)) (Set.countable_univ_pi fun _ =>
      Set.countable_range ((↑) : ℤ → ℝ)) fun B B' k => schemes_curves_eq_lem_1558 m0 fun i i' =>
        congrFun k (i, i'))
  intro i _
  obtain ⟨z, hz⟩ :=
    k _ (hm _ (abs_le_lem_766 i.1)) _
    (hm _ (abs_le_lem_766 i.2))
  exact ⟨z, hz.symm⟩

theorem matrix_linear_eq_lem_11992 (h : MatrixLinearNs1320 Ω j φ) :
    ∃ S : Finset artinGaloisDef_782, ∀ γ : primeDef_158 M, (∀ z ∈ S, γ.1 z = z) →
    ∀ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) → IsMatrixLinearExistsPred562 j φ (IsSchemesCurvesNeZeroPred12 g) σ := by
  have polynomial_rings_iff_lem_218 : ∀ {γ : primeDef_158 M} {σ : RingAut ℂ}, (∀ z, σ (e z) = e (γ.1 z)) → ∀ z ∈ M,
    σ (e z) = e z :=
    fun {γ σ} h z hz => by rw [h, γ.2 z hz]
  have := (abs_prop_lem_44 h).to_subtype
  have fin : ∀ (n : ℕ) a b, n ≠ 0 → j (n • a) = 0 → j (n • b) = 0 → ∃ S : Finset artinGaloisDef_782,
      ∀ (γ γ' : primeDef_158 M) (σ σ' : RingAut ℂ), (∀ z, σ (e z) = e (γ.1 z)) →
      (∀ z, σ' (e z) = e (γ'.1 z)) → (∀ z ∈ S, γ'.1 z = γ.1 z) →
      (∀ a', IsMatrixLinearExistsPred470 j φ σ a a' → IsMatrixLinearExistsPred470 j φ σ' a a') ∧ (∀ b', IsMatrixLinearExistsPred470 j φ σ b b' →
        IsMatrixLinearExistsPred470 j φ σ' b b') ∧
        σ (wittSubspaceDef_304 (16 * wittSubspaceDef_82 a b) ^ (2 * n)) = σ'
          (wittSubspaceDef_304 (16 * wittSubspaceDef_82 a b) ^ (2 * n)) := fun n a b n0 ha hb => by
    classical
    obtain ⟨S, hS⟩ := matrix_linear_mem_lem_1336 h n0 ha
    obtain ⟨S', hS'⟩ := matrix_linear_mem_lem_1336 h n0 hb
    obtain ⟨z, hz⟩ := matrix_linear_exists_lem_1034 h n0 ha hb
    exact ⟨insert z (S ∪ S'), fun γ γ' σ σ' h₃ h₄ h₅ => ⟨hS σ σ' (polynomial_rings_iff_lem_218 h₃) (polynomial_rings_iff_lem_218 h₄) fun z hz => by
      rw [h₃, h₄, h₅ z (by simp [hz])], hS' σ σ' (polynomial_rings_iff_lem_218 h₃) (polynomial_rings_iff_lem_218 h₄) fun z hz => by
      rw [h₃, h₄, h₅ z (by simp [hz])], by rw [← hz, h₃, h₄, h₅ z (by simp)]⟩⟩
  obtain ⟨B, γ₀, S, -, k⟩ :=
    artin_galois_mem_lem_878 (M := M) (ι := {B | IsIntegralForm j B}) ∅
    (fun B => {γ | ∀ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) → IsMatrixLinearExistsPred562 j φ B.1 σ})
    (fun γ _ => by
      obtain ⟨σ₀, h₀⟩ := artin_galois_eq_lem_7670 e γ.1
      obtain ⟨B, F, a1, -, a2⟩ := matrix_linear_exists_lem_556 h (polynomial_rings_iff_lem_218 h₀)
      refine ⟨⟨B, a1⟩, fun σ hσ n a b a' b' n0 ha hb m m' => ?_⟩
      obtain ⟨S, hS⟩ := fin n a b n0 ha hb
      obtain ⟨u₁, tensorLiouvilleDef_56, u₃⟩ := hS γ γ σ σ₀ hσ h₀ fun _ _ => rfl
      exact u₃.trans (matrix_linear_prop_lem_674 (polynomial_rings_iff_lem_218 h₀) a1 (fun n n0 => let ⟨U, _, k⟩ := a2 n n0
        ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) n a b a' b' n0 ha hb (u₁ _ m) (tensorLiouvilleDef_56 _ m')))
    fun B γ _ q => by
      simp only [Set.mem_ofPred_eq, IsMatrixLinearExistsPred562, not_forall] at q
      obtain ⟨σ, hσ, n, a, b, a', b', n0, ha, hb, m, m', q⟩ := q
      obtain ⟨S, hS⟩ := fin n a b n0 ha hb
      refine ⟨S, fun γ' _ h₂ h₃ => ?_⟩
      obtain ⟨σ', h'⟩ := artin_galois_eq_lem_7670 e γ'.1
      obtain ⟨u₁, tensorLiouvilleDef_56, u₃⟩ := hS γ γ' σ σ' hσ h' h₂
      exact q (u₃.trans (h₃ σ' h' n a b a' b' n0 ha hb (u₁ _ m) (tensorLiouvilleDef_56 _ m')))
  refine ⟨S, fun γ hγ σ hσ n a b a' b' n0 ha hb m m' => ?_⟩
  obtain ⟨σ₀, h₀⟩ := artin_galois_eq_lem_7670 e γ₀.1
  obtain ⟨a'', q⟩ := (matrix_linear_exists_lem_876 h (polynomial_rings_iff_lem_218 h₀) a').1
  obtain ⟨b'', q'⟩ := (matrix_linear_exists_lem_876 h (polynomial_rings_iff_lem_218 h₀) b').1
  have e1 := k γ₀ (by
    simp) (fun _ _ => rfl) σ₀ h₀ n a' b' a'' b'' n0
      ((matrix_linear_iff_lem_252 (polynomial_rings_iff_lem_218 hσ) m n).1 ha)
    ((matrix_linear_iff_lem_252 (polynomial_rings_iff_lem_218 hσ) m' n).1 hb) q q'
  have e2 := k (γ₀ * γ) (by simp) (fun z hz => congrArg γ₀.1 (hγ z hz)) (σ₀ * σ)
    (fun z => (congrArg σ₀ (hσ z)).trans (h₀ _)) n a b a'' b'' n0 ha hb
      (matrix_linear_prop_lem_508 m q) (matrix_linear_prop_lem_508 m' q')
  refine (σ₀.injective (e2.trans e1.symm)).trans ?_
  simp [IsSchemesCurvesNeZeroPred12]

end

theorem MatrixLinearNs1320.matrix_linear_exists_lem_1382 [NumberField M] {j : MatrixStruct42 (Fin g) →+ A}
    {φ : artinGaloisDef_994 (e '' M) →* Module.End ℤ A}
    (h : MatrixLinearNs1320 Ω j φ) :
    ∃ S : Finset artinGaloisDef_782, ∀ σ : artinGaloisDef_994 (e '' M), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ n : ℕ,
      n ≠ 0 →
      ∃ (U : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)) (d : ℂ), (∀ l ∈ wittSubspaceDef_940 g,
        U l ∈ wittSubspaceDef_940 g) ∧ ∀ a, n • a ∈ wittSubspaceDef_940 g →
        φ σ (j a) = j (U a) ∧ σ.1 (matrixDef_518 Ω a) = d * matrixDef_518 Ω (U a) ∧
          ∀ b, n • b ∈ wittSubspaceDef_940 g →
            σ.1 (wittSubspaceDef_304 (wittSubspaceDef_82 a b)) = wittSubspaceDef_304 (wittSubspaceDef_82 (U a) (U b)) := by
  classical
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨S₀, h₀⟩ := matrix_linear_eq_lem_11992 h
  obtain ⟨c, hc⟩ : ∃ c, c = 16 * m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by omega
  have c1 : ((2 * c : ℕ) : ℝ) ≠ 0 := by positivity
  have inv : ∀ {k : ℕ} (x : MatrixStruct42 (Fin g)), (k : ℝ) ≠ 0 → k • (k : ℝ)⁻¹ • x = x :=
    fun x hk => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hk]
  choose S hS using fun i => matrix_linear_mem_lem_1336 h (n := m * (2 * c))
    (a := ((2 * c : ℕ) : ℝ)⁻¹ • schemesCurvesDef_86 g i) (by positivity) (by
      rw [mul_smul, inv _ c1]
      exact hm _ (abs_le_lem_766 i))
  refine ⟨S₀ ∪ Finset.univ.biUnion S, fun ⟨σ, h₁⟩ h₂ n n0 => ?_⟩
  obtain ⟨γ, hσ⟩ := artin_galois_eq_lem_2418 e (K := M) fun z hz => h₁ _ ⟨z, hz, rfl⟩
  have hγ (z) (hz : z ∈ S₀ ∪ Finset.univ.biUnion S) : γ.1 z = z :=
    e.injective ((hσ z).symm.trans (h₂ z hz))
  have polynomial_rings_iff_lem_218 : ∀ z ∈ M, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  obtain ⟨B, F, a1, a2, a3⟩ := matrix_linear_exists_lem_556 h polynomial_rings_iff_lem_218
  obtain rfl :=
    matrix_linear_eq_lem_11050 h polynomial_rings_iff_lem_218 (matrix_linear_prop_lem_674 polynomial_rings_iff_lem_218 a1 fun n n0 =>
    let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩)
    (h₀ γ (fun z hz => hγ z (Finset.mem_union_left _ hz)) σ hσ)
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  obtain ⟨U, d, hU⟩ := a3 (m * (n * (2 * c)) * 4) (by positivity)
  let Λ : AddSubgroup (MatrixStruct42 (Fin g)) :=
    (wittSubspaceDef_940 g).comap (nsmulAddMonoidHom (n * (2 * c)))
  have four : ∀ x : MatrixStruct42 (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by
    simpa only [Nat.cast_ofNat] using inv (k := 4) x (by norm_num)
  have l1 : ∀ a ∈ Λ, j ((m * (n * (2 * c)) * 4) • (4 : ℝ)⁻¹ • a) = 0 := fun a ha => by
    rw [mul_smul, four, mul_smul]
    exact hm _ ha
  have sqrtNormIntegralDef : ∀ a ∈ Λ, IsMatrixLinearExistsPred470 j φ σ a (U a) := fun a ha => (hU a (by
    rw [mul_smul, smul_comm, map_nsmul, mul_smul, hm ((n * (2 * c)) • a) ha, smul_zero])).1
  have core_arithmetic_le_lem_1308 : ∀ {k : ℕ} a, k ∣ n * (2 * c) → k • a ∈ wittSubspaceDef_940 g → a ∈ Λ := fun a ⟨r, hr⟩ ha => by
    change (n * (2 * c)) • a ∈ wittSubspaceDef_940 g
    rw [hr, mul_comm, mul_smul]
    exact nsmul_mem ha r
  have u0 : ∀ i, ((2 * c : ℕ) : ℝ)⁻¹ • (U (schemesCurvesDef_86 g i) - schemesCurvesDef_86 g i) ∈ wittSubspaceDef_940 g :=
    fun i => by
    have := h.ker.1 (matrix_linear_mem_lem_2172
      (sqrtNormIntegralDef _ (core_arithmetic_le_lem_1308 _ (dvd_mul_left _ _) ((inv _ c1).symm ▸ abs_le_lem_766 i)))
      (hS i 1 σ (fun _ _ => rfl) polynomial_rings_iff_lem_218 (fun z hz => ((hσ z).trans (congrArg e (hγ z
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩))))).symm) _
        (matrix_linear_mem_lem_2494 _)))
    rwa [map_smul, ← smul_sub] at this
  have u1 : ∀ l, ∃ l',
    U (wittSubspaceDef_170 l) = wittSubspaceDef_170 l + ((2 * c : ℕ) : ℝ) • wittSubspaceDef_170 l' := fun l => by
    obtain ⟨l', e⟩ :=
      schemes_curves_iff_lem_234.1 (schemes_curves_le_lem_188 (G := (wittSubspaceDef_940 g).comap
      (((2 * c : ℕ) : ℝ)⁻¹ • (U - LinearMap.id)).toAddMonoidHom) u0 (schemes_curves_iff_lem_234.2 ⟨l,
        rfl⟩))
    exact ⟨l', by
      rw [e]
      exact eq_add_of_sub_eq' (smul_inv_smul₀ c1 _).symm⟩
  have complexAnalyticDef_128 : ∀ a ∈ Λ, ∀ b ∈ Λ,
    σ (wittSubspaceDef_304 (wittSubspaceDef_82 a b)) = wittSubspaceDef_304 (wittSubspaceDef_82 (U a) (U b)) := fun a ha b hb => by
    have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [IsSchemesCurvesNeZeroPred12, LinearMap.mk₂_apply] at this
    simp only [map_smul, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946] at this
    convert this using 3 <;> push_cast <;> ring
  have : NeZero c := ⟨c0⟩
  obtain ⟨d', hd⟩ :=
    complex_analytic_prop_of_matrix_lem (σ := σ) (m := c) h.sg h.sg (hc ▸ ⟨8 * m, by
      ring⟩) h.sg.complex_analytic_prop_lem_72 f1
    h.sg.complex_analytic_ne_zero_lem_10 (fun l => by
      rw [← Int.cast_natCast, ← core_arithmetic_eq_zero_lem_986, h.sg.complex_analytic_eq_lem_76,
        Even.neg_one_zpow ⟨8 * m * c * (l.1 ⬝ᵥ l.2), by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul, hc]
        push_cast
        ring⟩, one_smul])
    (fun l => by
      rw [Nat.cast_smul_eq_nsmul, hc, mul_smul]
      exact f2 _ (hm _ (schemes_curves_iff_lem_234.2 ⟨l, rfl⟩))) U Λ (c := d)
    (fun l => (u1 l).elim fun l' e => ⟨(c : ℤ) • l', by
      rw [e, core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, core_arithmetic_eq_zero_lem_986, smul_smul]
      push_cast
      rfl⟩)
    (fun l l' e => (u1 l).elim fun l'' e' => ⟨l' + (-2 : ℤ) • l'', by
      rw [core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, smul_add, ← e, e']
      push_cast
      module⟩)
    (fun a ha => by
      have := (hU _ (l1 a ha)).2.1
      rwa [← map_nsmul, four] at this) complexAnalyticDef_128
    (fun l => core_arithmetic_le_lem_1308 _ (one_dvd _) (by simpa using schemes_curves_iff_lem_234.2 ⟨l, rfl⟩))
    fun b => core_arithmetic_le_lem_1308 (k := c) _ ⟨n * 2, by ring⟩ ((core_arithmetic_exists_lem_294 b).elim fun l e =>
      schemes_curves_iff_lem_234.2 ⟨l, by rw [← e, Nat.cast_smul_eq_nsmul]⟩)
  have core_arithmetic_le_lem_2090 : ∀ a, n • a ∈ wittSubspaceDef_940 g → a ∈ Λ := fun a => core_arithmetic_le_lem_1308 a (dvd_mul_right _ _)
  refine ⟨U, d', fun l hl => ?_, fun a ha => ⟨(sqrtNormIntegralDef a (core_arithmetic_le_lem_2090 a ha)).2, hd a (core_arithmetic_le_lem_2090 a ha),
    fun b hb => complexAnalyticDef_128 a (core_arithmetic_le_lem_2090 a ha) b (core_arithmetic_le_lem_2090 b hb)⟩⟩
  obtain ⟨l, rfl⟩ := schemes_curves_iff_lem_234.1 hl
  obtain ⟨l', e⟩ := u1 l
  rw [e, Nat.cast_smul_eq_nsmul]
  exact add_mem hl (nsmul_mem (schemes_curves_iff_lem_234.2 ⟨l', rfl⟩) _)

end ExplicitBounds.TorusFourierNs22.CombinatoricsGraphNs38
