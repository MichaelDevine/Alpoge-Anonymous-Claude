import Proofs.CombinatoricsGraph.TorusFourierNs22CombinatoricsGraphEq
import Proofs.MatrixLinear.TorusFourierNs22MatrixLinearNe
import Proofs.MatrixLinear.CoreArithmeticNs2522CoreArithmeticNs2934
import Proofs.SchemesCurves.CoreArithmeticNs2522MatrixMatrix74

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Filter

variable {g : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : MatrixStruct42 (Fin g) →
    ℂ} {a a' l t : WittSubspaceStruct296 (Fin g)} {n : ℕ}

abbrev CoreArithmeticStruct232 (g : ℕ) : Type := WittSubspaceStruct296 (Fin g) ⧸ submoduleMatrixPrimeDef (Fin g)

def CoreArithmeticNs3616 (σ : RingAut ℂ) (u : AddMonoid.End (CoreArithmeticStruct232 g)) (F F' : MatrixStruct42 (Fin g) → ℂ) :
    Prop :=
  ∀ n ≠ 0, ∀ a a', n • a ∈ submoduleMatrixPrimeDef _ → ConvexMeasureNs1152 u (2 * n) a a' →
    σ (F (wittSubspaceDef_998 a)) = F' (wittSubspaceDef_998 a')

def CoreArithmeticNs2016 (σ : RingAut ℂ) (u : AddMonoid.End (CoreArithmeticStruct232 g)) : Prop :=
  ∀ n ≠ 0, ∀ a a' b b', n • a ∈ submoduleMatrixPrimeDef _ → n • b ∈ submoduleMatrixPrimeDef _ →
    ConvexMeasureNs1152 u (2 * n) a a' → ConvexMeasureNs1152 u (2 * n) b b' →
    σ (wittSubspaceDef_304 (wittSubspaceDef_194 a b : ℚ)) = wittSubspaceDef_304 (wittSubspaceDef_194 a' b' : ℚ)

theorem ConvexMeasureNs1152.core_arithmetic_mem_lem_24 {u : AddMonoid.End (CoreArithmeticStruct232 g)} {m : ℕ} (h : ConvexMeasureNs1152 u m a a')
    (m₀ : m ≠ 0)
    (ha : n • a ∈ submoduleMatrixPrimeDef _) : n • a' ∈ submoduleMatrixPrimeDef _ := by
  have k : ∀ x : WittSubspaceStruct296 (Fin g),
    (n * m) • (((m : ℚ)⁻¹ • x : WittSubspaceStruct296 (Fin g)) : CoreArithmeticStruct232 g) =
    (n • x : WittSubspaceStruct296 (Fin g)) := fun x => by
    rw [← QuotientAddGroup.mk_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ m,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
  rw [← QuotientAddGroup.eq_zero_iff, ← k, ← show _ = _ from h, ← map_nsmul, k,
    (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero]

theorem core_arithmetic_exists_lem_716 (u : AddMonoid.End (CoreArithmeticStruct232 g)) (n₀ : n ≠ 0) (a : WittSubspaceStruct296 (Fin g)) :
    ∃ a', ConvexMeasureNs1152 u n a a' := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (u ((n : ℚ)⁻¹ • a : WittSubspaceStruct296 (Fin g)))
  exact ⟨(n : ℚ) • x, by rw [ConvexMeasureNs1152, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), hx]⟩

private theorem core_arithmetic_eq_lem_20532 (a b : WittSubspaceStruct296 (Fin g)) :
    ((wittSubspaceDef_82 (wittSubspaceDef_998 a) (wittSubspaceDef_998 b) : ℝ) : ℂ) = (wittSubspaceDef_194 a b : ℚ) := by
  simp [wittSubspaceDef_82, wittSubspaceDef_194, wittSubspaceDef_998, dotProduct]

private theorem core_arithmetic_lt_lem_132 (a : WittSubspaceStruct296 (Fin g)) :
    ((2 : ℕ) : ℝ) • wittSubspaceDef_998 a = wittSubspaceDef_998 (2 • a) := by
  ext <;> simp [wittSubspaceDef_998]

private theorem core_arithmetic_eq_lem_16802 (c d : ℕ) (a b : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_194 (c • a) (d • b) = c * d * wittSubspaceDef_194 a b := by
  simp only [wittSubspaceDef_194, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  ring

private theorem core_arithmetic_eq_lem_3684 {x y : ℚ} (z : ℤ) (h : x = y + 2 * z) : wittSubspaceDef_304 x = wittSubspaceDef_304 y := by
  rw [h, Rat.cast_add, matrix_linear_eq_lem_13108, show ((2 * z : ℚ) : ℂ) = 2 * z by
    push_cast; rfl, sum_prod_mem_lem_124, mul_one]

private theorem core_arithmetic_eq_lem_1508 (a b : WittSubspaceStruct296 (Fin g)) (F : MatrixStruct42 (Fin g) → ℂ) :
    complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 a) (complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 b) F) = wittSubspaceDef_304
      (wittSubspaceDef_194 b a : ℚ) • complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 (a + b)) F := by
  rw [complex_analytic_eq_lem_106, core_arithmetic_eq_lem_4126, core_arithmetic_eq_lem_20532,
    Complex.ofReal_one, one_mul]

private theorem core_arithmetic_eq_lem_24748 (h : IsMatrixPropPred52 Ω (submoduleMatrixPrimeDef _) F)
    (hl : l ∈ submoduleMatrixPrimeDef _) : complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 (2 • l)) F = F := by
  obtain ⟨ε, e, k⟩ := h.2 l hl
  have : complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 l) (ε • F) = ε • complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 l) F :=
    funext fun _ => mul_left_comm _ _ _
  have z : wittSubspaceDef_194 l l = 0 := by linarith [core_arithmetic_ne_zero_lem_744 l l]
  rw [two_nsmul, ← one_smul ℂ (complex_analytic_prop_lem_48 _ _ _), ← matrix_linear_ne_zero_lem_794, ← Rat.cast_zero, ← z,
    ← core_arithmetic_eq_lem_1508, k, this, k, smul_smul, ← sq,
    e, one_smul]

private theorem core_arithmetic_eq_lem_17174 (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (h : IsMatrixPropPred52 Ω
    (submoduleMatrixPrimeDef _) F) (ht : 2 • t ∈ submoduleMatrixPrimeDef _) :
    MatrixLinearNs1424 Ω (submoduleMatrixPrimeDef _) (2 ^ 2) fun x =>
      complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 t) F (((2 : ℕ) : ℝ) • x) := by
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · obtain ⟨f, d, hf⟩ := h.1.complex_analytic_prop_lem_48 h_step_hyp_61992 (wittSubspaceDef_998 t)
    refine ⟨fun z => f ((2 : ℂ) • z), by fun_prop, fun x => ?_⟩
    have c : ∀ y : Fin g → ℝ, matrixDef_856 (((2 : ℕ) : ℝ) • y) = (2 : ℂ) • matrixDef_856 y :=
      fun y => funext fun i => by simp [matrixDef_856]
    have p : matrixDef_640 Ω (((2 : ℕ) : ℝ) • x) = (2 : ℂ) • matrixDef_640 Ω x := by
      rw [matrixDef_640, matrixDef_640, Prod.smul_fst, Prod.smul_snd, c, c, mulVec_smul, smul_add]
    beta_reduce
    rw [hf, p, Prod.smul_fst, c, smul_dotProduct, dotProduct_smul]
    congr 2
    simp only [smul_eq_mul]
    push_cast
    ring
  · obtain ⟨s, -, hs, -⟩ := complex_analytic_eq_lem_374 ht hl
    have : complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 (2 • l)) (complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 t) F) =
      complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 t) F := by
      conv_rhs => rw [← core_arithmetic_eq_lem_24748 h hl]
      rw [core_arithmetic_eq_lem_1508, core_arithmetic_eq_lem_1508, add_comm, core_arithmetic_eq_lem_3684 s]
      have a := core_arithmetic_eq_lem_16802 2 1 t l
      have b := core_arithmetic_eq_lem_16802 1 2 t l
      rw [one_smul] at a b
      rw [core_arithmetic_ne_zero_lem_744 (2 • l), ← hs, a, b]
      push_cast
      ring
    conv_rhs => rw [← this]
    rw [complex_analytic_prop_lem_48, complex_analytic_prop_lem_48, complex_analytic_prop_lem_48, complex_analytic_prop_lem_48, smul_add, core_arithmetic_lt_lem_132]
    congr 2
    rw [← core_arithmetic_lt_lem_132]
    simp only [wittSubspaceDef_82, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    push_cast
    ring

private theorem core_arithmetic_eventually_lem_4 (U : ℕ → WittSubspaceStruct296 (Fin g) →ₗ[ℚ] WittSubspaceStruct296 (Fin g)) (hU : ∀ N,
    ∀ l ∈ submoduleMatrixPrimeDef _, U N l ∈ submoduleMatrixPrimeDef _) :
    ∃ u : AddMonoid.End (CoreArithmeticStruct232 g), ∀ n ≠ 0, ∀ a a', ConvexMeasureNs1152 u n a a' →
      ∀ᶠ N in hyperfilter ℕ, ∃ l ∈ submoduleMatrixPrimeDef _, a' = U N a + n • l := by
  let W (N) : CoreArithmeticStruct232 g →+ CoreArithmeticStruct232 g :=
    QuotientAddGroup.map _ _ (U N).toAddMonoidHom (hU N)
  choose u hu using fun y : CoreArithmeticStruct232 g => show ∃ z, ∀ᶠ N in hyperfilter ℕ, W N y = z by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨m, m₀, hm⟩ := complex_analytic_ne_zero_lem_14 a
    obtain ⟨z, -, hz⟩ := ((hyperfilter ℕ).eventually_exists_mem_iff (P := fun z N => W N a = z)
      (ncard_abs_eq_zero_lem_22 (g := g) m₀).1).1 (.of_forall fun N =>
        ⟨_, show m • W N a = 0 by
        rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hm,
          map_zero], rfl⟩)
    exact ⟨z, hz⟩
  refine ⟨AddMonoidHom.mk' u fun x y => ?_, fun n n₀ a a' h =>
    (hu ((n : ℚ)⁻¹ • a : WittSubspaceStruct296 (Fin g))).mono fun N k => ?_⟩
  · obtain ⟨N, p, q, r⟩ := ((hu x).and ((hu y).and (hu (x + y)))).exists
    rw [← p, ← q, ← r, map_add]
  · refine ⟨_, QuotientAddGroup.eq_iff_sub_mem.1 (k.trans h).symm, ?_⟩
    change _ = _ + n • (_ - U N _)
    rw [map_smul, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀),
      add_sub_cancel]

theorem core_arithmetic_exists_lem_388 (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (σ : RingAut ℂ) :
    ∃ Ω' u, ComplexAnalyticNs12 Ω' ∧ CoreArithmeticNs2016 σ u ∧ ∀ t, 2 • t ∈ submoduleMatrixPrimeDef _ →
    ∃ F', MatrixLinearNs1424 Ω' (submoduleMatrixPrimeDef _) (2 ^ 2) F' ∧ CoreArithmeticNs3616 σ u (wittSubspaceDef_16 Ω 2 t) F' := by
  obtain ⟨Ω', F, s, sec, k⟩ := combinatorics_graph_mem_lem_146 h_step_hyp_61992 σ
  choose U keep hU using fun N : ℕ => k N.factorial N.factorial_ne_zero
  obtain ⟨u, hu⟩ := core_arithmetic_eventually_lem_4 U keep
  have deep : ∀ a : WittSubspaceStruct296 (Fin g), ∀ᶠ N :
    ℕ in hyperfilter ℕ, N.factorial • a ∈ submoduleMatrixPrimeDef _ := fun a => by
    obtain ⟨m, m₀, hm⟩ := complex_analytic_ne_zero_lem_14 a
    refine Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun N h => ?_)
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero m₀) h
    rw [hc, mul_nsmul]
    exact nsmul_mem hm c
  have int : ∀ N {n : ℕ} {a l}, n • a ∈ submoduleMatrixPrimeDef _ → l ∈ submoduleMatrixPrimeDef _ → ∃ z : ℤ,
    wittSubspaceDef_194 ((2 * n) • l) (U N a) = 2 * z := by
    intro N n a l ha hl
    obtain ⟨z, -, hz, -⟩ := complex_analytic_eq_lem_374 hl (keep N _ ha)
    refine ⟨z, ?_⟩
    rw [← hz, map_nsmul, ← one_smul ℕ (U N a), core_arithmetic_eq_lem_16802, one_smul, ← one_smul ℕ l, core_arithmetic_eq_lem_16802,
      one_smul]
    push_cast
    ring
  refine ⟨Ω', u, s, fun n n₀ a a' b b' ha hb p q => ?_, fun t ht => ?_⟩
  · obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d'⟩ := (((hu _ (by positivity) _ _ p).and
      (hu _ (by positivity) _ _ q)).and ((deep a).and (deep b))).exists
    obtain ⟨x, hx⟩ := int N hb hl
    obtain ⟨y, hy⟩ := int N ha hm
    obtain ⟨z, -, hz, -⟩ := complex_analytic_eq_lem_374 hl hm
    have w := core_arithmetic_eq_lem_16802 (2 * n) (2 * n) l m
    rw [(hU N a d).2 b d', eq_comm]
    refine core_arithmetic_eq_lem_3684 (x - y + 2 * n * n * z) ?_
    rw [core_arithmetic_ne_zero_lem_744] at hy
    simp only [matrix_linear_eq_lem_10550, map_add, LinearMap.add_apply] at hx hy hz w ⊢
    push_cast at w ⊢
    rw [w, hx, hz]
    linear_combination -hy
  obtain ⟨t', p⟩ := core_arithmetic_exists_lem_716 u (n := 2 * 2) (by decide) t
  have form := core_arithmetic_eq_lem_17174 s sec (p.core_arithmetic_mem_lem_24 (by decide) ht)
  refine ⟨_, form, fun n n₀ a a' ha q => ?_⟩
  obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d', d''⟩ := (((hu _ (by decide) _ _ p).and
    (hu _ (by positivity) _ _ q)).and ((deep t).and ((deep (2 • a)).and (deep (2 • a + t))))).exists
  obtain ⟨x, hx⟩ := int N ht hl
  obtain ⟨y, hy⟩ := int N ha hm
  have shift := congrFun (form.2 _ (nsmul_mem hm (2 * n))) (wittSubspaceDef_998 (U N a))
  rw [complex_analytic_prop_lem_48, core_arithmetic_eq_lem_20532, hy,
    show wittSubspaceDef_304 (((2 ^ 2 : ℕ) : ℝ) * ((2 * y : ℚ) : ℂ)) = 1 from
    (congrArg wittSubspaceDef_304 (by push_cast; ring)).trans (sum_prod_mem_lem_124 (4 * y)), one_mul,
      ← core_arithmetic_eq_lem_4126] at shift
  have move := core_arithmetic_eq_lem_1508 (U N t) ((2 * 2) • l) F
  rw [core_arithmetic_eq_lem_3684 (y := 0) x (by rw [hx, zero_add]), Rat.cast_zero, matrix_linear_ne_zero_lem_794, one_smul,
    mul_smul,
    core_arithmetic_eq_lem_24748 sec (nsmul_mem hl 2), ← mul_smul] at move
  rw [shift, ← move, wittSubspaceDef_16, core_arithmetic_lt_lem_132, core_arithmetic_lt_lem_132, complex_analytic_prop_lem_48, complex_analytic_prop_lem_48,
    core_arithmetic_eq_lem_20532, core_arithmetic_eq_lem_20532, Complex.ofReal_one, one_mul,
    one_mul,
    ← core_arithmetic_eq_lem_4126, ← core_arithmetic_eq_lem_4126, map_mul, (hU N t d).2 _ d', (hU N _ d'').1,
      map_add, map_nsmul]

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g n : ℕ} {σ τ : RingAut ℂ} {u v : AddMonoid.End (CoreArithmeticStruct232 g)}
    {F G H : MatrixStruct42 (Fin g) → ℂ}
  {a a' a'' : WittSubspaceStruct296 (Fin g)}

private theorem ConvexMeasureNs1152.right (h : ConvexMeasureNs1152 (v * u) n a a'') (k : ConvexMeasureNs1152 u n a a') : ConvexMeasureNs1152 v n a' a'' :=
  (congrArg v k).symm.trans h

private theorem ConvexMeasureNs1152.computable_eq_lem_36 (h : ConvexMeasureNs1152 v n a a') (one : u * v = 1) : ConvexMeasureNs1152 u n a' a :=
  ConvexMeasureNs1152.right (one ▸ rfl) h

private theorem CoreArithmeticNs3616.mul (h : CoreArithmeticNs3616 τ v G H) (k : CoreArithmeticNs3616 σ u F G) :
    CoreArithmeticNs3616 (τ * σ) (v * u) F H := by
  intro n n₀ a a'' ha p
  obtain ⟨a', q⟩ := core_arithmetic_exists_lem_716 u (mul_ne_zero two_ne_zero n₀) a
  rw [RingAut.mul_apply, k n n₀ a a' ha q, h n n₀ a' a'' (q.core_arithmetic_mem_lem_24 (by
    positivity) ha) (p.right q)]

private theorem CoreArithmeticNs3616.core_arithmetic_eq_lem_90 (h : CoreArithmeticNs3616 σ u F G) (one : u * v = 1) : CoreArithmeticNs3616 σ⁻¹ v G F :=
    fun n n₀ a a' ha p => by
  rw [← h n n₀ a' a (p.core_arithmetic_mem_lem_24 (by positivity) ha) (p.computable_eq_lem_36 one)]
  exact σ.symm_apply_apply _

private theorem CoreArithmeticNs2016.mul (h : CoreArithmeticNs2016 τ v) (k : CoreArithmeticNs2016 σ u) :
    CoreArithmeticNs2016 (τ * σ) (v * u) := by
  intro n n₀ a a'' b b'' ha hb p p'
  obtain ⟨a', q⟩ := core_arithmetic_exists_lem_716 u (mul_ne_zero two_ne_zero n₀) a
  obtain ⟨b', q'⟩ := core_arithmetic_exists_lem_716 u (mul_ne_zero two_ne_zero n₀) b
  rw [RingAut.mul_apply, k n n₀ a a' b b' ha hb q q', h n n₀ a' a'' b' b'' (q.core_arithmetic_mem_lem_24 (by
    positivity) ha)
    (q'.core_arithmetic_mem_lem_24 (by positivity) hb) (p.right q) (p'.right q')]

private theorem CoreArithmeticNs2016.core_arithmetic_eq_lem_90 (h : CoreArithmeticNs2016 σ u) (one : u * v = 1) : CoreArithmeticNs2016 σ⁻¹ v := by
  intro n n₀ a a' b b' ha hb p p'
  rw [← h n n₀ a' a b' b (p.core_arithmetic_mem_lem_24 (by positivity) ha) (p'.core_arithmetic_mem_lem_24 (by
    positivity) hb) (p.computable_eq_lem_36 one) (p'.computable_eq_lem_36 one)]
  exact σ.symm_apply_apply _

theorem CoreArithmeticNs2016.inj_exists_lem_2 (h : CoreArithmeticNs2016 σ u) : ∃ v, u * v = 1 ∧ v * u = 1 := by
  have inj : Function.Injective u := (injective_iff_map_eq_zero u).2 fun y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := complex_analytic_ne_zero_lem_14 a
    have m₀ := mul_ne_zero two_ne_zero n₀
    obtain ⟨a', p⟩ := core_arithmetic_exists_lem_716 u m₀ a
    have k : ∀ x : WittSubspaceStruct296 (Fin g), (2 * n) • (((2 * n : ℕ) : ℚ)⁻¹ • x : WittSubspaceStruct296 (Fin g)) = x :=
      fun x => by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
    have mem : a' ∈ submoduleMatrixPrimeDef _ := by
      rw [← QuotientAddGroup.eq_zero_iff, ← k a', QuotientAddGroup.mk_nsmul, ← show _ = _ from p,
        ← map_nsmul,
        ← QuotientAddGroup.mk_nsmul, k, hy]
    have int : ∀ b ∈ submoduleMatrixPrimeDef _, wittSubspaceDef_194 a b ∈ AddSubgroup.zmultiples 1 :=
      fun b hb => by
      obtain ⟨b', q⟩ := core_arithmetic_exists_lem_716 u m₀ b
      obtain ⟨s, -, hs, -⟩ :=
        complex_analytic_eq_lem_374 mem (one_smul ℕ b' ▸ q.core_arithmetic_mem_lem_24 m₀
        (nsmul_mem hb 1))
      have e := h n n₀ a a' b b' hn (nsmul_mem hb n) p q
      obtain ⟨z, hz⟩ :=
        Complex.exp_eq_one_iff.1 (show wittSubspaceDef_304 ((wittSubspaceDef_194 a b : ℚ) + (wittSubspaceDef_194 a b : ℚ)) =
        1 from σ.injective (by
        rw [matrix_linear_eq_lem_13108, map_mul, e, hs, ← matrix_linear_eq_lem_13108, ← two_mul, Rat.cast_intCast,
          sum_prod_mem_lem_124, map_one]))
      refine ⟨z, (zsmul_one z).trans (Rat.cast_injective (α := ℂ)
        (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_))⟩
      rw [Rat.cast_intCast]
      linear_combination -hz
    have unit : ∀ i, (Pi.single i 1 : Fin g → ℚ) ∈ AddSubgroup.pi Set.univ fun _ =>
      AddSubgroup.zmultiples 1 :=
      fun i => AddSubgroup.single_mem_pi i _ |>.2 fun _ => AddSubgroup.mem_zmultiples 1
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨fun i _ => ?_, fun i _ => ?_⟩
    · simpa [wittSubspaceDef_194] using int (0, Pi.single i 1) ⟨zero_mem _, unit i⟩
    · simpa [wittSubspaceDef_194] using int (Pi.single i 1, 0) ⟨unit i, zero_mem _⟩
  have combinatorics_graph_eq_lem_462 : Function.Surjective u := fun y => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := complex_analytic_ne_zero_lem_14 a
    exact (((ncard_abs_eq_zero_lem_22 (g := g) n₀).1.injOn_iff_bijOn_of_mapsTo (f := u) fun y
      (hy : n • y = 0) =>
      show n • u y = 0 by rw [← map_nsmul, hy, map_zero]).1 inj.injOn).surjOn
        ((QuotientAddGroup.eq_zero_iff _).2 hn : n • (a : CoreArithmeticStruct232 g) = 0) |>.imp fun _ =>
          And.right
  let e := AddEquiv.ofBijective u ⟨inj, combinatorics_graph_eq_lem_462⟩
  exact ⟨e.symm.toAddMonoidHom, AddMonoidHom.ext e.apply_symm_apply,
    AddMonoidHom.ext e.symm_apply_apply⟩

private theorem sum_prod_mem_lem_20 {I : Type} (s : Finset I) (x : I → ℚ) :
    wittSubspaceDef_304 (∑ i ∈ s, x i : ℚ) = ∏ i ∈ s, wittSubspaceDef_304 (x i) := by
  simp only [wittSubspaceDef_304, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]

private theorem core_arithmetic_prop_of_matrix_lem_94 {h : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    [MulAction (RingAut ℂ) I]
    (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_61992 : ∀ i, ComplexAnalyticNs12 (Ω i))
    (m : RingAut ℂ → I → AddMonoid.End (CoreArithmeticStruct232 g)) (one : ∀ i, m 1 i = 1)
    (mul : ∀ σ τ i, m (σ * τ) i = m σ i * m τ (σ⁻¹ • i)) (pair : ∀ σ i, CoreArithmeticNs2016 σ (m σ i))
    {F : I → MatrixStruct42 (Fin g) → ℂ} (F₀ : ∀ i, F i ≠ 0) (form : ∀ i,
      MatrixLinearNs1424 (Ω i) (submoduleMatrixPrimeDef _) (2 ^ 2) (F i))
    (conj : ∀ σ i, ∃ G, MatrixLinearNs1424 (Ω i) (submoduleMatrixPrimeDef _) (2 ^ 2) G ∧
      CoreArithmeticNs3616 σ (m σ i) (F (σ⁻¹ • i)) G) :
    ∃ Y : PolynomialRingsNs1366 h 1 ⊤,
      {y : I → CoreArithmeticStruct232 g | ∀ σ i, m σ i (y (σ⁻¹ • i)) = y i}.encard ≤ Y.finrank_abs_zmod_ne_zero_lem.encard := by
  obtain ⟨Q, hQ⟩ := matrix_linear_eq_lem_11920 ε
  obtain ⟨A, hA⟩ : ∃ A : RingAut ℂ → AddMonoid.End (CoreArithmeticStruct232 h), ∀ σ y i,
    Q (A σ y) i = m σ i (Q y (σ⁻¹ • i)) :=
    ⟨fun σ => Q.symm.toAddMonoidHom.comp ((AddMonoidHom.pi fun i => (m σ i).comp
      (Pi.evalAddMonoidHom (fun _ => CoreArithmeticStruct232 g) (σ⁻¹ • i))).comp Q.toAddMonoidHom),
      fun σ y i => congrFun (Q.apply_symm_apply _) i⟩
  have core_arithmetic_exists_lem_1016 : ∀ {σ n a a'}, ConvexMeasureNs1152 (A σ) n a a' → ∀ i,
      ConvexMeasureNs1152 (m σ i) n (IsMvpolyPolyCoeffLePred ε (σ⁻¹ • i) a) (IsMvpolyPolyCoeffLePred ε i a') := fun {σ n a a'} p i => by
    have := hA σ ((n : ℚ)⁻¹ • a : WittSubspaceStruct296 (Fin h)) i
    rw [show _ = _ from p, hQ, hQ] at this
    exact this.symm
  have mem : ∀ {n : ℕ} {a}, n • a ∈ submoduleMatrixPrimeDef (Fin h) → ∀ i,
    n • IsMvpolyPolyCoeffLePred ε i a ∈ submoduleMatrixPrimeDef (Fin g) := fun k i =>
    ⟨fun _ _ => k.1 _ trivial, fun _ _ => k.2 _ trivial⟩
  choose G hG carry using conj
  refine ⟨⟨matrixMatrixDef_74 ε Ω, submoduleMatrixPrimeDef _, ⟨⟨fun σ => A σ, AddMonoidHom.ext fun y =>
    Q.injective (funext fun i => ?_)⟩,
    fun σ τ => AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩,
      matrix_linear_eq_lem_10476 ε h_step_hyp_61992, one_ne_zero,
    le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_, fun σ =>
      ⟨2, two_ne_zero, _, prod_ne_zero_lem_32 ε F₀, _,
      finrank_prod_eq_lem_10 ε form, finrank_prod_eq_lem_10 ε (hG σ), fun a => ?_⟩⟩,
    Set.encard_le_encard_of_injOn (f := Q.symm) (fun y hy σ => Q.injective (funext fun i =>
      ?_)) Q.symm.injective.injOn⟩
  · exact (hA 1 y i).trans (by rw [one, inv_one, one_smul]; rfl)
  · refine (hA (σ * τ) y i).trans (Eq.trans ?_ (hA σ (A τ y) i).symm)
    rw [hA, mul, _root_.mul_inv_rev, mul_smul]
    rfl
  · obtain ⟨n, n₀, ha⟩ := complex_analytic_ne_zero_lem_14 a
    obtain ⟨k, k₀, hb⟩ := complex_analytic_ne_zero_lem_14 b
    refine ⟨2 * (n * k), by positivity, fun a' b' p q => ?_⟩
    rw [sum_eq_lem_2208 ε, sum_eq_lem_2208 ε, sum_prod_mem_lem_20, sum_prod_mem_lem_20, map_prod,
      ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => pair σ i _ (by positivity) _ _ _ _
      (mem (mul_nsmul a n k ▸ nsmul_mem ha k) _) (mem (mul_smul n k b ▸ nsmul_mem hb n) _)
        (core_arithmetic_exists_lem_1016 p i) (core_arithmetic_exists_lem_1016 q i)
  · obtain ⟨n, n₀, ha⟩ := complex_analytic_ne_zero_lem_14 a
    refine ⟨2 * n, by positivity, fun a' p => ?_⟩
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => carry σ i n n₀ _ _ (mem ha _) (core_arithmetic_exists_lem_1016 p i)
  · exact (hA σ _ i).trans (by rw [Q.apply_symm_apply, hy])

theorem core_arithmetic_eq_lem_11228 : IsNcardExistsPred26 := by
  classical
  rintro g Γ ⟨Ω₀, L, α, s₀, k₀, le, ge, pairing, conjugate⟩ index
  obtain rfl : L = submoduleMatrixPrimeDef _ := le.antisymm fun l hl => one_smul ℕ l ▸ ge l hl
  set X : PolynomialRingsNs1366 g 1 Γ := ⟨Ω₀, _, α, s₀, k₀, le, ge, pairing, conjugate⟩
  have := Subgroup.fintypeOfIndexNeZero index
  choose Ω u h_step_hyp_61992 pair coord using fun i : RingAut ℂ ⧸ Γ => core_arithmetic_exists_lem_388 s₀ i.out
  choose v right left using fun i => (pair i).inj_exists_lem_2
  have transport : ∀ i F, MatrixLinearNs1424 Ω₀ (submoduleMatrixPrimeDef _) (2 ^ 2) F →
      ∃ G, MatrixLinearNs1424 (Ω i) (submoduleMatrixPrimeDef _) (2 ^ 2) G ∧ CoreArithmeticNs3616 i.out (u i) F G :=
        fun i F hF => by
    obtain ⟨c, -, rfl, -⟩ := X.sum_eq_lem_1220 two_ne_zero even_two hF
    choose G hG carry using fun b : CoreArithmeticStruct10 (Fin g) (2 * 1) =>
      coord i (wittSubspaceDef_624 b) (matrix_linear_mem_lem_1900 two_ne_zero b)
    refine ⟨∑ b, i.out (c b) • G b, (submoduleMatrixDef_4 _ _ _).sum_mem fun b _ =>
      (submoduleMatrixDef_4 _ _ _).smul_mem _ (hG b),
      fun n n₀ a a' ha p => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (carry b n n₀ a a' ha p)
  let γ (σ : RingAut ℂ) (i : RingAut ℂ ⧸ Γ) : Γ :=
    ⟨i.out⁻¹ * (σ * (σ⁻¹ • i).out), QuotientGroup.eq.1 (by
    rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_inv_smul, QuotientGroup.out_eq'])⟩
  have split : ∀ σ i, i.out * ((γ σ i).1 * (σ⁻¹ • i).out⁻¹) = σ := fun σ i => by simp [γ, mul_assoc]
  obtain ⟨ρ, hρ, -⟩ := X.matrix_linear_eq_lem_12966 two_ne_zero even_two
  have base : MatrixLinearNs1424 Ω₀ (submoduleMatrixPrimeDef _) (2 ^ 2) (wittSubspaceDef_16 Ω₀ 2 0) :=
    X.matrix_linear_prop_lem_704 even_two fun l _ => ⟨0, by simp [wittSubspaceDef_194]⟩
  choose F form carry using fun i => transport i _ base
  obtain ⟨Y, hY⟩ := core_arithmetic_prop_of_matrix_lem_94 (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    (Finite.equivFinOfCardEq Γ.index_eq_card.symm).symm)) h_step_hyp_61992 (fun σ i =>
      u i * (α (γ σ i) * v (σ⁻¹ • i)))
    (fun i => by rw [show γ 1 i = 1 from Subtype.ext (by simp [γ]), map_one, one_mul, inv_one,
      one_smul, right])
    (fun σ τ i => by
      rw [show γ (σ * τ) i = γ σ i * γ τ (σ⁻¹ • i) from Subtype.ext (by
        simp [γ, mul_assoc, mul_smul]), map_mul,
        mul_assoc (u i), mul_assoc (α _) (v _), ← mul_assoc (v _), left, one_mul,
          _root_.mul_inv_rev, mul_smul,
        mul_assoc])
    (fun σ i => (congrArg (CoreArithmeticNs2016 · _) (split σ i)).mp ((pair i).mul (CoreArithmeticNs2016.mul
      (fun _ n₀ _ _ _ _ => X.core_arithmetic_eq_lem_15688 n₀) ((pair _).core_arithmetic_eq_lem_90 (right _)))))
    (fun i z => matrix_linear_ne_zero_lem_496 s₀ two_ne_zero 0 (matrix_linear_ne_zero_lem_384 s₀ base.1 fun a => by
      obtain ⟨n, n₀, ha⟩ := complex_analytic_ne_zero_lem_14 a
      obtain ⟨a', p⟩ := core_arithmetic_exists_lem_716 (u i) (mul_ne_zero two_ne_zero n₀) a
      exact (map_eq_zero i.out).1 ((carry i n n₀ a a' ha p).trans (congrFun z _)))) form fun σ i =>
    (transport i _ (ρ (γ σ i) ⟨_, base⟩).2).imp fun G k =>
      ⟨k.1, (congrArg (CoreArithmeticNs3616 · _ _ _) (split σ i)).mp
      (k.2.mul (CoreArithmeticNs3616.mul (fun _ n₀ _ _ => X.core_arithmetic_eq_lem_3816 (ρ (γ σ i) ⟨_, base⟩).2 (hρ _ _) n₀)
        ((carry _).core_arithmetic_eq_lem_90 (right _))))⟩
  refine ⟨Y, le_trans ?_ hY⟩
  refine Set.encard_le_encard_of_injOn (f := fun y i => u i y) (fun y hy σ i => congrArg (u i)
    ((congrArg (α _) (DFunLike.congr_fun (left _) y)).trans (hy _))) fun x _ y _ e => ?_
  exact (DFunLike.congr_fun (left default) x).symm.trans
    ((congrArg (v default) (congrFun e default)).trans
    (DFunLike.congr_fun (left default) y))

end CoreArithmeticNs2522

end
