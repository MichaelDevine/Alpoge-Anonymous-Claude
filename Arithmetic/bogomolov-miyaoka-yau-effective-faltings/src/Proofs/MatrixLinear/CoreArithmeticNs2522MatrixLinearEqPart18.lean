import Proofs.TorusFourier.CoreArithmeticNs2522DetNeZero
import Proofs.WittSubspace.CoreArithmeticNs2522AbelianHeightsNs520Part2
import Proofs.AbelianHeights.WittSubspaceNs1178AbelianHeightsMvpolyPart3

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g k m n : ℕ} {L : AddSubgroup (WittSubspaceStruct296 (Fin g))} {a a' a'' b b' l t : WittSubspaceStruct296 (Fin g)}

theorem matrix_linear_eq_zero_lem_906 (a b : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_998 (a + b) = wittSubspaceDef_998 a + wittSubspaceDef_998 b := by ext <;> simp [wittSubspaceDef_998]

theorem matrix_linear_eq_zero_lem_852 : wittSubspaceDef_998 (0 : WittSubspaceStruct296 (Fin g)) = 0 := by ext <;> simp [wittSubspaceDef_998]

theorem core_arithmetic_lt_lem_550 (c : ℚ) (a : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_998 (c • a) = (c : ℝ) • wittSubspaceDef_998 a := by ext <;> simp [wittSubspaceDef_998]

theorem core_arithmetic_lt_lem_812 (c : ℕ) (a : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_998 (c • a) = (c : ℝ) • wittSubspaceDef_998 a := by ext <;> simp [wittSubspaceDef_998]

theorem matrix_linear_eq_lem_6674 (b : CoreArithmeticStruct10 (Fin g) m) :
    wittSubspaceDef_998 (wittSubspaceDef_624 b) = matrixDef_680 b := by
      ext <;> simp [wittSubspaceDef_998, wittSubspaceDef_624, matrixDef_680]

theorem matrix_linear_eq_lem_5772 (a b : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_82 (wittSubspaceDef_998 a) (wittSubspaceDef_998 b) = wittSubspaceDef_194 a b := by
      simp [wittSubspaceDef_82, wittSubspaceDef_194, wittSubspaceDef_998, dotProduct]

private theorem core_arithmetic_eq_lem_9374 (a a' b : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_194 (a + a') b = wittSubspaceDef_194 a b + wittSubspaceDef_194 a' b := by
      simp [wittSubspaceDef_194]; ring

private theorem core_arithmetic_eq_lem_18646 (a b b' : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_194 a (b + b') = wittSubspaceDef_194 a b + wittSubspaceDef_194 a b' := by
      simp [wittSubspaceDef_194]; ring

private theorem core_arithmetic_eq_lem_12608 (c : ℚ) (a b : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_194 (c • a) b = c * wittSubspaceDef_194 a b := by simp [wittSubspaceDef_194]; ring

private theorem core_arithmetic_eq_lem_8026 (c : ℚ) (a b : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_194 a (c • b) = c * wittSubspaceDef_194 a b := by simp [wittSubspaceDef_194]; ring

theorem core_arithmetic_eq_lem_14402 (c : ℕ) (a b : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_194 (c • a) b = c * wittSubspaceDef_194 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, core_arithmetic_eq_lem_12608]

theorem core_arithmetic_eq_lem_11608 (c : ℕ) (a b : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_194 a (c • b) = c * wittSubspaceDef_194 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, core_arithmetic_eq_lem_8026]

theorem core_arithmetic_ne_zero_lem_744 (a b : WittSubspaceStruct296 (Fin g)) : wittSubspaceDef_194 a b = -wittSubspaceDef_194 b a := by
  simp [wittSubspaceDef_194, dotProduct_comm]

theorem core_arithmetic_eq_lem_6752 (n₀ : n ≠ 0) (a : WittSubspaceStruct296 (Fin g)) : n • (n : ℚ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]

def coreArithmeticDef_1954 (l : (Fin g → ℤ) × (Fin g → ℤ)) : WittSubspaceStruct296 (Fin g) :=
  (fun i => l.1 i, fun i => l.2 i)

theorem core_arithmetic_iff_lem_200 (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    wittSubspaceDef_998 (coreArithmeticDef_1954 l) = wittSubspaceDef_170 l := by
  ext <;> simp [wittSubspaceDef_998, wittSubspaceDef_170, coreArithmeticDef_1954]

theorem core_arithmetic_iff_lem_522 : a ∈ submoduleMatrixPrimeDef (Fin g) ↔ ∃ l, a = coreArithmeticDef_1954 l := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), by ext <;> simp [coreArithmeticDef_1954, ← hx, ← hy]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [coreArithmeticDef_1954]⟩, fun i _ => ⟨l.2 i, by simp [coreArithmeticDef_1954]⟩⟩

theorem inj_mem_lem_12 (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    coreArithmeticDef_1954 l ∈ submoduleMatrixPrimeDef (Fin g) :=
  core_arithmetic_iff_lem_522.2 ⟨l, rfl⟩

theorem inj_eq_lem_148 : Function.Injective (wittSubspaceDef_998 : WittSubspaceStruct296 (Fin g) → MatrixStruct42 (Fin g)) :=
    fun a b h => by
  ext i
  exacts [Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i),
    Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i)]

theorem core_arithmetic_eq_lem_9014 (ha : a ∈ submoduleMatrixPrimeDef (Fin g)) (hb : b ∈ submoduleMatrixPrimeDef (Fin g)) :
    ∃ z : ℤ, wittSubspaceDef_194 a b = z := by
  obtain ⟨l, rfl⟩ := core_arithmetic_iff_lem_522.1 ha
  obtain ⟨l', rfl⟩ := core_arithmetic_iff_lem_522.1 hb
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [wittSubspaceDef_194, coreArithmeticDef_1954, dotProduct]⟩

theorem core_arithmetic_mem_lem_446 (h : ∀ l ∈ submoduleMatrixPrimeDef (Fin g), ∃ z : ℤ, wittSubspaceDef_194 l a = z) :
    a ∈ submoduleMatrixPrimeDef (Fin g) := by
  obtain ⟨l, e⟩ :=
    torus_fourier_exists_lem (x := wittSubspaceDef_998 a) fun l =>
    (h _ (inj_mem_lem_12 l)).imp fun z hz => by
    rw [← core_arithmetic_iff_lem_200, matrix_linear_eq_lem_5772, hz, Rat.cast_intCast]
  exact core_arithmetic_iff_lem_522.2 ⟨l, inj_eq_lem_148 (by rw [e, core_arithmetic_iff_lem_200])⟩

theorem matrix_linear_exists_lem_1302 {x : MatrixStruct42 (Fin g)} (h : IsMatrixExistsPred50 x) :
    ∃ a, wittSubspaceDef_998 a = x := by
  obtain ⟨m, l, m₀, h⟩ := h
  exact ⟨(m : ℚ)⁻¹ • coreArithmeticDef_1954 l, by
    rw [core_arithmetic_lt_lem_550, core_arithmetic_iff_lem_200, ← h, Rat.cast_inv, Rat.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 m₀)]⟩

theorem core_arithmetic_exists_lem_90 (a : WittSubspaceStruct296 (Fin g)) :
    ∃ n ≠ 0, n • a ∈ submoduleMatrixPrimeDef (Fin g) := by
  have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    obtain ⟨c, rfl⟩ := h
    exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by
    positivity, fun i _ => key _ _ ?_, fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem core_arithmetic_mem_lem_1314 (h : m • a ∈ L) (hm : m ∣ n) : n • a ∈ L := by
  obtain ⟨c, rfl⟩ := hm
  rw [mul_comm, mul_smul]
  exact nsmul_mem h c

namespace ConvexMeasureNs1152

variable {u v : AddMonoid.End (WittSubspaceStruct296 (Fin g) ⧸ L)}

theorem add (h : ConvexMeasureNs1152 u n a a') (h' : ConvexMeasureNs1152 u n b b') : ConvexMeasureNs1152 u n (a + b) (a' + b') := by
  rw [ConvexMeasureNs1152, smul_add, smul_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, map_add, h, h']

theorem polynomial_rings_eq_zero_lem_4 (h : ConvexMeasureNs1152 u n a a') (c : ℕ) : ConvexMeasureNs1152 u n (c • a) (c • a') := by
  rw [ConvexMeasureNs1152, smul_comm, smul_comm _ c, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul,
    map_nsmul, h]

theorem core_arithmetic_ne_zero_lem_4 (h : ConvexMeasureNs1152 u (n * m) a a') : ConvexMeasureNs1152 u n ((m : ℚ)⁻¹ • a) ((m : ℚ)⁻¹ • a') := by
  rwa [ConvexMeasureNs1152, smul_smul, smul_smul, ← mul_inv, ← Nat.cast_mul]

theorem mono (h : ConvexMeasureNs1152 u n a a') (n₀ : n ≠ 0) (hm : m ∣ n) : ConvexMeasureNs1152 u m a a' := by
  obtain ⟨c, rfl⟩ := hm
  simpa only [core_arithmetic_eq_lem_6752 (right_ne_zero_of_mul n₀)] using h.core_arithmetic_ne_zero_lem_4.polynomial_rings_eq_zero_lem_4 c

theorem core_arithmetic_mem_of_norm_lem (h : ConvexMeasureNs1152 u n a a') (h' : ConvexMeasureNs1152 u n a a'') (n₀ : n ≠ 0) :
    ∃ l ∈ L, a'' = a' + n • l :=
  ⟨_, QuotientAddGroup.eq.1 (h.symm.trans h'), by
    rw [smul_add, smul_neg, core_arithmetic_eq_lem_6752 n₀, core_arithmetic_eq_lem_6752 n₀, add_neg_cancel_left]⟩

theorem core_arithmetic_mem_lem_36 (h : ConvexMeasureNs1152 u n a a') (n₀ : n ≠ 0) (ha : m • a ∈ L) : m • a' ∈ L := by
  have e := (h.mono n₀ (one_dvd n)).polynomial_rings_eq_zero_lem_4 m
  rw [ConvexMeasureNs1152, Nat.cast_one, inv_one, one_smul, one_smul, (QuotientAddGroup.eq_zero_iff _).2 ha,
    map_zero] at e
  exact (QuotientAddGroup.eq_zero_iff _).1 e.symm

theorem polynomial_rings_eq_lem_18 (h : ConvexMeasureNs1152 (v * u) n a a'') (h' : ConvexMeasureNs1152 u n a a') : ConvexMeasureNs1152 v n a' a'' := by
  rw [ConvexMeasureNs1152, ← h', ← h]
  rfl

end ConvexMeasureNs1152

namespace PolynomialRingsNs1366

variable {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {σ : Γ}

variable (X) in
theorem abs_ne_zero_of_finrank_lem (a : WittSubspaceStruct296 (Fin g)) : ∃ n ≠ 0, n • a ∈ X.lattice := by
  obtain ⟨n, n₀, h⟩ := core_arithmetic_exists_lem_90 a
  exact ⟨k * n, mul_ne_zero X.ne_zero n₀, by rw [mul_smul]; exact X.exponent _ h⟩

theorem core_arithmetic_eq_lem_9014 (ha : a ∈ X.lattice) (hb : b ∈ X.lattice) : ∃ z : ℤ, wittSubspaceDef_194 a b = z :=
  CoreArithmeticNs2522.core_arithmetic_eq_lem_9014 (X.le ha) (X.le hb)

theorem polynomial_rings_exists_lem_268 (σ : Γ) (n₀ : n ≠ 0) (a : WittSubspaceStruct296 (Fin g)) :
    ∃ a', ConvexMeasureNs1152 (X.action σ) n a a' := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (X.action σ ((n : ℚ)⁻¹ • a : WittSubspaceStruct296 (Fin g)))
  exact ⟨n • y, by rw [ConvexMeasureNs1152, smul_comm, core_arithmetic_eq_lem_6752 n₀, hy]⟩

theorem ConvexMeasureNs1152.polynomial_rings_eq_lem_88 {m : ℕ} (n₀ : n ≠ 0) (hm : m ∣ n) (h : ConvexMeasureNs1152 (X.action σ) n a a') :
    ConvexMeasureNs1152 (X.action σ) m a a' :=
  h.mono n₀ hm

private theorem core_arithmetic_exists_lem_176 (h : ConvexMeasureNs1152 (X.action σ) n a a') : ConvexMeasureNs1152 (X.action σ⁻¹) n a' a :=
  ConvexMeasureNs1152.polynomial_rings_eq_lem_18 (by rw [← map_mul, inv_mul_cancel, map_one]; rfl) h

theorem core_arithmetic_mem_lem_496 (σ : Γ) (n₀ : n ≠ 0) (a' : WittSubspaceStruct296 (Fin g)) :
    ∃ a, ConvexMeasureNs1152 (X.action σ) n a a' ∧ ∀ m : ℕ, m • a' ∈ X.lattice → m • a ∈ X.lattice :=
  (polynomial_rings_exists_lem_268 σ⁻¹ n₀ a').imp fun _ h => ⟨by
    simpa only [inv_inv] using core_arithmetic_exists_lem_176 h, fun _ => h.core_arithmetic_mem_lem_36 n₀⟩

theorem core_arithmetic_eq_lem_15688 {b b' : WittSubspaceStruct296 (Fin g)} (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (hb : n • b ∈ X.lattice)
    (h : ConvexMeasureNs1152 (X.action σ) (2 * n) a a') (h' : ConvexMeasureNs1152 (X.action σ) (2 * n) b b') :
    σ.1 (wittSubspaceDef_304 (wittSubspaceDef_194 a b : ℚ)) = wittSubspaceDef_304 (wittSubspaceDef_194 a' b' : ℚ) := by
  obtain ⟨m, m₀, e⟩ := X.pairing σ a b
  have n₁ : 2 * n ≠ 0 := by positivity
  have N₀ : 2 * n * m ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := polynomial_rings_exists_lem_268 (X := X) σ N₀ a
  obtain ⟨y, hy⟩ := polynomial_rings_exists_lem_268 (X := X) σ N₀ b
  rw [e x y (hx.mono N₀ (dvd_mul_left _ _)) (hy.mono N₀ (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.core_arithmetic_mem_of_norm_lem (hx.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨l', hl', rfl⟩ := h'.core_arithmetic_mem_of_norm_lem (hy.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨z₁, h₁⟩ := core_arithmetic_eq_lem_9014 (h.core_arithmetic_mem_lem_36 n₁ ha) hl'
  obtain ⟨z₂, h₂⟩ := core_arithmetic_eq_lem_9014 hl (h'.core_arithmetic_mem_lem_36 n₁ hb)
  obtain ⟨z₃, h₃⟩ := core_arithmetic_eq_lem_9014 hl hl'
  refine core_arithmetic_eq_lem_5658 (z₁ + z₂ + 2 * n * n * z₃) ?_
  rw [core_arithmetic_eq_lem_14402] at h₁
  rw [core_arithmetic_eq_lem_11608] at h₂
  simp only [core_arithmetic_eq_lem_9374, core_arithmetic_eq_lem_18646, core_arithmetic_eq_lem_14402, core_arithmetic_eq_lem_11608, h₃]
  norm_cast
  push_cast
  linear_combination 2 * h₁ + 2 * h₂

end PolynomialRingsNs1366

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g k q q' r n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (WittSubspaceStruct296 (Fin g))}
    {F F' F'' G G' : MatrixStruct42 (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {σ τ : Γ} {a a' t t' : WittSubspaceStruct296 (Fin g)}

def IsSubmoduleMatrixExistsPred2 (L : AddSubgroup (WittSubspaceStruct296 (Fin g))) (q : ℕ) (t : WittSubspaceStruct296 (Fin g)) : Prop :=
  ∀ l ∈ L, ∃ z : ℤ, q * wittSubspaceDef_194 t l = z

def submoduleMatrixDef_4 (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (WittSubspaceStruct296 (Fin g))) (q : ℕ) :
    Submodule ℂ (MatrixStruct42 (Fin g) → ℂ) where
  carrier := {F | MatrixLinearNs1424 Ω L q F}
  add_mem' h h' := ⟨h.1.add h'.1, fun l hl => funext fun x =>
    (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (h.2 l hl) x) (congrFun (h'.2 l hl) x))⟩
  zero_mem' := ⟨⟨0, differentiable_const 0, fun _ => (mul_zero _).symm⟩, fun _ _ => funext fun _ =>
    mul_zero _⟩
  smul_mem' c _ h := ⟨h.1.smul c, fun l hl => funext fun x =>
    (mul_left_comm _ _ _).trans (congrArg (c * ·) (congrFun (h.2 l hl) x))⟩

theorem MatrixLinearNs1424.mul (h : MatrixLinearNs1424 Ω L q F) (h' : MatrixLinearNs1424 Ω L q' G) :
    MatrixLinearNs1424 Ω L (q + q') (F * G) := by
  obtain ⟨⟨f, hf, e⟩, p⟩ := h
  obtain ⟨⟨f', hf', e'⟩, p'⟩ := h'
  refine ⟨⟨f * f', hf.mul hf', fun x => ?_⟩, fun l hl => funext fun x => ?_⟩
  · simp only [Pi.mul_apply, e, e', Nat.cast_add, Complex.ofReal_add, add_mul, matrix_linear_eq_lem_13108]
    ring
  · rw [Pi.mul_apply, ← congrFun (p l hl) x, ← congrFun (p' l hl) x]
    simp only [complex_analytic_prop_lem_48, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, matrix_linear_eq_lem_13108]
    ring

theorem MatrixLinearNs1424.matrix_linear_prop_lem_16 (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (h : MatrixLinearNs1424 Ω L q F)
    (ht : IsSubmoduleMatrixExistsPred2 L q t) :
    MatrixLinearNs1424 Ω L q (complex_analytic_prop_lem_48 q (wittSubspaceDef_998 t) F) := by
  refine ⟨h.1.complex_analytic_prop_lem_48 h_step_hyp_61992 _, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  conv_rhs => rw [← h.2 l hl]
  rw [complex_analytic_eq_lem_106, complex_analytic_eq_lem_106, add_comm,
    matrix_linear_eq_lem_5772, matrix_linear_eq_lem_5772, core_arithmetic_ne_zero_lem_744 l]
  refine congrArg (· • _) (core_arithmetic_eq_lem_5658 z ?_)
  have : (q : ℂ) * (wittSubspaceDef_194 t l : ℚ) = z := by exact_mod_cast hz
  push_cast
  linear_combination 2 * this

theorem matrix_linear_ne_zero_lem_384 (h_step_hyp_42408 : ComplexAnalyticNs12 Ω) {c : ℝ} (h : ComplexAnalyticNs112 Ω c F)
    (z : ∀ a, F (wittSubspaceDef_998 a) = 0) : F = 0 := by
  exact h.cont_eq_lem_16.ext_on abs_eq_lem_900 continuous_zero fun x hx =>
    (matrix_linear_exists_lem_1302 hx).elim fun a e => e ▸ z a

theorem matrix_linear_ne_zero_lem_496 (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (r₀ : r ≠ 0) (t : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_16 Ω r t ≠ 0 := by
  refine fun e => h_step_hyp_61992.complex_analytic_ne_zero_lem_10 (funext fun x => ?_)
  have := congrFun e ((r : ℝ)⁻¹ • (x - wittSubspaceDef_998 t))
  rw [wittSubspaceDef_16, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀), complex_analytic_prop_lem_48, sub_add_cancel] at this
  exact (mul_eq_zero.1 this).resolve_left (matrix_linear_ne_zero_lem_250 _)

theorem matrix_linear_eq_lem_756 {c : ℝ} (h : ComplexAnalyticNs112 Ω c F) (s : ℝ) :
    ComplexAnalyticNs112 Ω (s ^ 2 * c) fun x => F (s • x) := by
  obtain ⟨f, hf, e⟩ := h
  have cast (v : Fin g → ℝ) : matrixDef_856 (s • v) = (s : ℂ) • matrixDef_856 v :=
    funext fun i => by simp [matrixDef_856]
  refine ⟨fun z => f ((s : ℂ) • z), by fun_prop, fun x => ?_⟩
  have p : matrixDef_640 Ω (s • x) = (s : ℂ) • matrixDef_640 Ω x := by
    simp only [matrixDef_640, Prod.smul_fst, Prod.smul_snd, cast, mulVec_smul, smul_add]
  simp only [e, p, Prod.smul_fst, cast, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem matrix_linear_eq_lem_12928 (c s : ℝ) (b : MatrixStruct42 (Fin g)) (F : MatrixStruct42 (Fin g) → ℂ) :
    (complex_analytic_prop_lem_48 (s ^ 2 * c) b fun x => F (s • x)) = fun x =>
      complex_analytic_prop_lem_48 c (s • b) F (s • x) := by
  funext x
  rw [complex_analytic_prop_lem_48, complex_analytic_prop_lem_48, smul_add, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946]
  congr 2
  push_cast
  ring

private theorem matrix_linear_eq_lem_3050 (a : WittSubspaceStruct296 (Fin g)) (G : MatrixStruct42 (Fin g) → ℂ) :
    (complex_analytic_prop_lem_48 (r ^ 2 : ℕ) (wittSubspaceDef_998 a) fun x => G ((r : ℝ) • x)) = fun x =>
      complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 (r • a)) G ((r : ℝ) • x) := by
  rw [core_arithmetic_lt_lem_812, ← matrix_linear_eq_lem_12928, mul_one, Nat.cast_pow]

private theorem matrix_linear_exists_lem_332 (r₀ : r ≠ 0) (h : ComplexAnalyticNs112 Ω (r ^ 2 : ℕ) F) :
    ∃ G, ComplexAnalyticNs112 Ω 1 G ∧ F = fun x => G ((r : ℝ) • x) := by
  have z : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨fun x => F ((r : ℝ)⁻¹ • x), ?_, funext fun x => congrArg F (inv_smul_smul₀ z x).symm⟩
  simpa [z] using matrix_linear_eq_lem_756 h (r : ℝ)⁻¹

private theorem matrix_linear_ne_zero_lem_342 (r₀ : r ≠ 0) (h : (fun x => F ((r : ℝ) • x)) = fun x =>
    G ((r : ℝ) • x)) :
    F = G :=
  funext fun x => by
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)] using congrFun h ((r : ℝ)⁻¹ • x)

theorem matrix_linear_eq_lem_7416 (a t : WittSubspaceStruct296 (Fin g)) :
    complex_analytic_prop_lem_48 (r ^ 2 : ℕ) (wittSubspaceDef_998 a) (wittSubspaceDef_16 Ω r t) =
    wittSubspaceDef_304 (wittSubspaceDef_194 t (r • a) : ℚ) • wittSubspaceDef_16 Ω r (r • a + t) := by
  refine (matrix_linear_eq_lem_3050 a _).trans (funext fun x => ?_)
  simp [complex_analytic_eq_lem_106, matrix_linear_eq_lem_5772, wittSubspaceDef_16, matrix_linear_eq_zero_lem_906]

theorem matrix_linear_eq_lem_1140 (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (r₀ : r ≠ 0) (h : ComplexAnalyticNs112 Ω
    (r ^ 2 : ℕ) F) (e : ∀ a, r • a ∈ submoduleMatrixPrimeDef _ →
    complex_analytic_prop_lem_48 (r ^ 2 : ℕ) (wittSubspaceDef_998 a) F = wittSubspaceDef_304 ((r • a).1 ⬝ᵥ (r • a).2 : ℚ) • F) :
      ∃ d : ℂ, F = d • wittSubspaceDef_16 Ω r 0 := by
  obtain ⟨G, hG, rfl⟩ := matrix_linear_exists_lem_332 r₀ h
  refine (h_step_hyp_61992.complex_analytic_eq_lem_884 hG fun l => matrix_linear_ne_zero_lem_342 r₀ ?_).imp fun d hd =>
    funext fun x => by
    simp [hd, wittSubspaceDef_16, complex_analytic_prop_lem_48, matrix_linear_eq_zero_lem_852, wittSubspaceDef_82, wittSubspaceDef_304]
  have := e ((r : ℚ)⁻¹ • coreArithmeticDef_1954 l) ((core_arithmetic_eq_lem_6752 r₀ _).symm ▸ inj_mem_lem_12 l)
  rw [matrix_linear_eq_lem_3050, core_arithmetic_eq_lem_6752 r₀, core_arithmetic_iff_lem_200] at this
  rw [this, ← core_arithmetic_eq_lem_17550]
  exact congrArg (wittSubspaceDef_304 · • _) (by simp [coreArithmeticDef_1954, dotProduct])

theorem matrix_linear_eq_lem_10986 (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (ha : r • a ∈ submoduleMatrixPrimeDef _)
    (t : WittSubspaceStruct296 (Fin g)) : complex_analytic_prop_lem_48 (r ^ 2 : ℕ) (wittSubspaceDef_998 a) (wittSubspaceDef_16 Ω r t) =
    wittSubspaceDef_304 ((r • a).1 ⬝ᵥ (r • a).2 + 2 * wittSubspaceDef_194 t (r • a) : ℚ) • wittSubspaceDef_16 Ω r t := by
  obtain ⟨l, hl⟩ := core_arithmetic_iff_lem_522.1 ha
  have := complex_analytic_eq_lem_106 1 (wittSubspaceDef_998 t) (wittSubspaceDef_998 (coreArithmeticDef_1954 l))
    (matrixDef_518 Ω)
  rw [core_arithmetic_iff_lem_200, h_step_hyp_61992.complex_analytic_eq_lem_76, ← core_arithmetic_iff_lem_200,
    core_arithmetic_eq_lem_356, ← core_arithmetic_eq_lem_17550, add_comm, ← matrix_linear_eq_zero_lem_906,
    matrix_linear_eq_lem_5772, core_arithmetic_ne_zero_lem_744] at this
  rw [matrix_linear_eq_lem_7416, hl]
  funext x
  have e := congrFun this ((r : ℝ) • x)
  simp only [Pi.smul_apply, smul_eq_mul, wittSubspaceDef_16] at e ⊢
  rw [Rat.cast_add, matrix_linear_eq_lem_13108, show (((coreArithmeticDef_1954 l).1 ⬝ᵥ (coreArithmeticDef_1954 l).2 : ℚ) : ℂ) =
    (l.1 ⬝ᵥ l.2 : ℤ) by
    simp [coreArithmeticDef_1954, dotProduct], mul_right_comm, e, mul_right_comm, ← matrix_linear_eq_lem_13108]
  congr 2
  push_cast
  ring

private theorem matrix_linear_eq_lem_3332 (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (hr : Even r)
    (ha : a ∈ submoduleMatrixPrimeDef _) (t : WittSubspaceStruct296 (Fin g)) :
    complex_analytic_prop_lem_48 (r ^ 2 : ℕ) (wittSubspaceDef_998 a) (wittSubspaceDef_16 Ω r t) = wittSubspaceDef_304
      ((2 * (r * wittSubspaceDef_194 t a : ℚ) : ℝ) : ℂ) • wittSubspaceDef_16 Ω r t := by
  rw [matrix_linear_eq_lem_10986 h_step_hyp_61992 (nsmul_mem ha r), core_arithmetic_eq_lem_11608]
  obtain ⟨l, rfl⟩ := core_arithmetic_iff_lem_522.1 ha
  obtain ⟨s, rfl⟩ := hr
  refine congrArg (· • _) (core_arithmetic_eq_lem_5658 (2 * s ^ 2 * (l.1 ⬝ᵥ l.2)) ?_)
  have : (((coreArithmeticDef_1954 l).1 ⬝ᵥ (coreArithmeticDef_1954 l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by
    simp [coreArithmeticDef_1954, dotProduct]
  rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul,
    Int.cast_mul, ← this]
  push_cast
  ring

namespace PolynomialRingsNs1366

theorem matrix_linear_prop_lem_704 (hr : Even r) (ht : IsSubmoduleMatrixExistsPred2 X.lattice r t) :
    MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) (wittSubspaceDef_16 X.Ω r t) := by
  have := matrix_linear_eq_lem_756 (X.absDef_314.complex_analytic_prop_lem_72.complex_analytic_prop_lem_48 X.absDef_314
    (wittSubspaceDef_998 t)) r
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  rw [matrix_linear_eq_lem_3332 X.absDef_314 hr (X.le hl), hz, core_arithmetic_eq_lem_5658 (t := 0) z (by simp)]
  simp [wittSubspaceDef_304]

private theorem matrix_linear_eq_lem_12776 (r₀ : r ≠ 0) (h : MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) fun x =>
    G ((r : ℝ) • x)) (l) :
    complex_analytic_prop_lem_48 1 (((r * k : ℕ) : ℝ) • wittSubspaceDef_170 l) G = G := matrix_linear_ne_zero_lem_342 r₀ (by
  rw [← h.2 _ (X.exponent _ (inj_mem_lem_12 l)), matrix_linear_eq_lem_3050, smul_smul, core_arithmetic_lt_lem_812,
    core_arithmetic_iff_lem_200])

theorem sum_eq_lem_1220 (r₀ : r ≠ 0) (hr : Even r) (h : MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F) :
    ∃ c : CoreArithmeticStruct10 (Fin g) (r * k) → ℂ, (∀ b, ¬ IsSubmoduleMatrixExistsPred2 X.lattice r (wittSubspaceDef_624 b) →
      c b = 0) ∧
      F = ∑ b, c b • wittSubspaceDef_16 X.Ω r (wittSubspaceDef_624 b) ∧ ∀ b,
        ∃ u : CoreArithmeticStruct10 (Fin g) (r * k) → ℚ, ((r * k) ^ (2 * g) : ℕ) • c b •
        wittSubspaceDef_16 X.Ω r (wittSubspaceDef_624 b) = ∑ l,
          wittSubspaceDef_304 (u l) • complex_analytic_prop_lem_48 (r ^ 2 : ℕ) (wittSubspaceDef_998 (k • wittSubspaceDef_624 l)) F := by
  obtain ⟨G, hG, rfl⟩ := matrix_linear_exists_lem_332 r₀ h.1
  have := NeZero.mk (mul_ne_zero r₀ X.ne_zero)
  choose c hc using core_arithmetic_eq_lem_20392 X.absDef_314 (hr.mul_right k) hG (matrix_linear_eq_lem_12776 r₀ h)
  have card : Fintype.card (CoreArithmeticStruct10 (Fin g) (r * k)) = (r * k) ^ (2 * g) := by
    simp [two_mul, pow_add]
  have z : (((r * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  have vector (l : CoreArithmeticStruct10 (Fin g) (r * k)) :
    r • k • wittSubspaceDef_624 l = coreArithmeticDef_1954 (coreArithmeticDef_2590 l) := inj_eq_lem_148 (by
    rw [smul_smul, core_arithmetic_lt_lem_812, matrix_linear_eq_lem_6674,
      core_arithmetic_eq_lem_22874, smul_inv_smul₀ (NeZero.ne _), core_arithmetic_iff_lem_200])
  have part (b) :
    ∃ u : CoreArithmeticStruct10 (Fin g) (r * k) → ℚ, c b • wittSubspaceDef_16 X.Ω r (wittSubspaceDef_624 b) =
      ∑ l, wittSubspaceDef_304 (u l) • complex_analytic_prop_lem_48 (r ^ 2 : ℕ) (wittSubspaceDef_998 (k • wittSubspaceDef_624 l))
        fun x => G ((r : ℝ) • x) := by
    refine ⟨fun l => -2 * wittSubspaceDef_194 (wittSubspaceDef_624 b) (coreArithmeticDef_1954 (coreArithmeticDef_2590 l)) +
      ((coreArithmeticDef_2590 l).1 ⬝ᵥ (coreArithmeticDef_2590 l).2 : ℤ), funext fun x =>
      (matrix_linear_eq_lem_6674 b ▸ congrFun (hc b).symm ((r : ℝ) • x) :).trans ?_⟩
    simp only [IsSubmoduleIffPred22, coreArithmeticDef_124, matrix_linear_eq_lem_3050, vector, ← core_arithmetic_iff_lem_200,
      ← matrix_linear_eq_lem_6674, matrix_linear_eq_lem_5772, Finset.sum_apply,
      Pi.smul_apply,
      smul_eq_mul, Rat.cast_add, matrix_linear_eq_lem_13108, Rat.cast_intCast, core_arithmetic_eq_lem_17550, mul_assoc]
    simp
  refine ⟨fun b => (((r * k) ^ (2 * g) : ℕ) : ℂ)⁻¹ * c b, fun b nd =>
    mul_eq_zero_of_right _ (by_contra fun c₀ =>
    nd fun l hl => ?_), funext fun x => ?_, fun b => (part b).imp fun u e => ?_⟩
  · obtain ⟨u, e⟩ := part b
    have m : wittSubspaceDef_16 X.Ω r (wittSubspaceDef_624 b) ∈ submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2) :=
      (Submodule.smul_mem_iff _ c₀).1
      (e ▸ Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (h.matrix_linear_prop_lem_16 X.absDef_314 fun y hy => by
        obtain ⟨z, hz⟩ := CoreArithmeticNs2522.core_arithmetic_eq_lem_9014 (inj_mem_lem_12 (coreArithmeticDef_2590 a)) (X.le hy)
        exact ⟨r * z, by rw [Int.cast_mul, ← hz, ← vector, core_arithmetic_eq_lem_14402 r]; push_cast; ring⟩))
    obtain ⟨w, hw⟩ :=
      complex_analytic_eq_lem_766 (smul_left_injective ℂ (matrix_linear_ne_zero_lem_496 X.absDef_314 r₀
      (wittSubspaceDef_624 b))
      (((matrix_linear_eq_lem_3332 X.absDef_314 hr (X.le hl) _).symm.trans (m.2 l hl)).trans
        (one_smul _ _).symm))
    exact ⟨w, by exact_mod_cast hw⟩
  · have := congrFun (card_eq_of_sum_lem_8 (m := r * k) (F := G)) ((r : ℝ) • x)
    simp only [hc, card, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wittSubspaceDef_16,
      matrix_linear_eq_lem_6674, mul_assoc, ← Finset.mul_sum, this,
      inv_mul_cancel_left₀ z]
  · rw [← e, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ z]

theorem matrix_linear_eq_zero_lem_1394 (r₀ : r ≠ 0) (hr : Even r) (h : MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F)
    (z : ∀ a, (r ^ 2 * k ^ 2) • a ∈ X.lattice → F (wittSubspaceDef_998 a) = 0) : F = 0 := by
  obtain ⟨G, hG, rfl⟩ := matrix_linear_exists_lem_332 r₀ h.1
  have m₀ := mul_ne_zero r₀ X.ne_zero
  obtain rfl : G = 0 := by_contra fun G₀ => by
    obtain ⟨l, hl⟩ :=
      AbelianHeightsNs520.polynomial_rings_exists_of_mvpoly_poly_lem_20 (k := 1) ⟨by simpa using hG, by simpa using matrix_linear_eq_lem_12776 r₀ h⟩
      X.absDef_314 (hr.mul_right k) m₀ (by simp) G₀
    have := z ((r : ℚ)⁻¹ • ((r * k : ℕ) : ℚ)⁻¹ • coreArithmeticDef_1954 l) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k * r) by
        ring, mul_smul, mul_smul, core_arithmetic_eq_lem_6752 r₀, core_arithmetic_eq_lem_6752 m₀]
      exact X.exponent _ (inj_mem_lem_12 l))
    beta_reduce at this
    rw [← core_arithmetic_lt_lem_812, core_arithmetic_eq_lem_6752 r₀, core_arithmetic_lt_lem_550, core_arithmetic_iff_lem_200, Rat.cast_inv,
      Rat.cast_natCast] at this
    exact hl this
  rfl

end PolynomialRingsNs1366

end CoreArithmeticNs2522

end
