import Proofs.Matrix.MatrixSubmoduleSubgroup3
import Proofs.NumberField.NumberFieldMatrixLinearMap4
import Proofs.NumberField.NumberFieldMatrixLinearMapEqZero2

namespace AuxNs4304

open AuxNs2092.K aux_sym_1701 Matrix Filter

variable {g : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ} {a a' l t : aux_sym_9092 (Fin g)} {n : ℕ}

abbrev auxDef_6298 (g : ℕ) : Type := aux_sym_9092 (Fin g) ⧸ AuxStruct291 (Fin g)

def aux_sym_9908 (σ : RingAut ℂ) (u : AddMonoid.End (auxDef_6298 g)) (F F' : V (Fin g) → ℂ) : Prop :=
  ∀ n ≠ 0, ∀ a a', n • a ∈ AuxStruct291 _ → AuxNs3684 u (2 * n) a a' → σ (F (aux_sym_152 a)) = F' (aux_sym_152 a')

def AuxNs3442 (σ : RingAut ℂ) (u : AddMonoid.End (auxDef_6298 g)) : Prop :=
  ∀ n ≠ 0, ∀ a a' b b', n • a ∈ AuxStruct291 _ → n • b ∈ AuxStruct291 _ → AuxNs3684 u (2 * n) a a' → AuxNs3684 u (2 * n) b b' →
    σ (ex (aux_sym_4960 a b : ℚ)) = ex (aux_sym_4960 a' b' : ℚ)

theorem AuxNs3684.aux_lem_408 {u : AddMonoid.End (auxDef_6298 g)} {m : ℕ} (h : AuxNs3684 u m a a') (m₀ : m ≠ 0)
    (ha : n • a ∈ AuxStruct291 _) : n • a' ∈ AuxStruct291 _ := by
  have k : ∀ x : aux_sym_9092 (Fin g), (n * m) • (((m : ℚ)⁻¹ • x : aux_sym_9092 (Fin g)) : auxDef_6298 g) = (n • x : aux_sym_9092 (Fin g)) := fun x => by
    rw [← QuotientAddGroup.mk_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
  rw [← QuotientAddGroup.eq_zero_iff, ← k, ← show _ = _ from h, ← map_nsmul, k,
    (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero]

theorem aux_exists_lem_297 (u : AddMonoid.End (auxDef_6298 g)) (n₀ : n ≠ 0) (a : aux_sym_9092 (Fin g)) : ∃ a', AuxNs3684 u n a a' := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (u ((n : ℚ)⁻¹ • a : aux_sym_9092 (Fin g)))
  exact ⟨(n : ℚ) • x, by rw [AuxNs3684, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), hx]⟩

private theorem complex_eq_lem_503 (a b : aux_sym_9092 (Fin g)) : ((sym (aux_sym_152 a) (aux_sym_152 b) : ℝ) : ℂ) = (aux_sym_4960 a b : ℚ) := by
  simp [sym, aux_sym_4960, aux_sym_152, dotProduct]

private theorem aux_eq_lem_3105 (a : aux_sym_9092 (Fin g)) : ((2 : ℕ) : ℝ) • aux_sym_152 a = aux_sym_152 (2 • a) := by
  ext <;> simp [aux_sym_152]

private theorem aux_eq_lem_10846 (c d : ℕ) (a b : aux_sym_9092 (Fin g)) : aux_sym_4960 (c • a) (d • b) = c * d * aux_sym_4960 a b := by
  simp only [aux_sym_4960, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  ring

private theorem aux_eq_lem_13795 (a b : aux_sym_9092 (Fin g)) : aux_sym_4960 a b = -aux_sym_4960 b a := by
  simp [aux_sym_4960, dotProduct_comm]

private theorem aux_eq_lem_3511 {x y : ℚ} (z : ℤ) (h : x = y + 2 * z) : ex x = ex y := by
  rw [h, Rat.cast_add, eq_of_complex_lem_376, show ((2 * z : ℚ) : ℂ) = 2 * z by push_cast; rfl, aux_eq_lem_6007, mul_one]

private theorem eq_of_complex_lem_872 (a b : aux_sym_9092 (Fin g)) (F : V (Fin g) → ℂ) :
    aux_sym_79 1 (aux_sym_152 a) (aux_sym_79 1 (aux_sym_152 b) F) = ex (aux_sym_4960 b a : ℚ) • aux_sym_79 1 (aux_sym_152 (a + b)) F := by
  rw [eq_of_complex_lem_1000, aux_sym_9917.aux_eq_lem_12072, complex_eq_lem_503, Complex.ofReal_one, one_mul]

private theorem aux_eq_lem_8340 (h : aux_sym_9917.aux_sym_4509 Ω (AuxStruct291 _) F) (hl : l ∈ AuxStruct291 _) : aux_sym_79 1 (aux_sym_152 (2 • l)) F = F := by
  obtain ⟨ε, e, k⟩ := h.2 l hl
  have : aux_sym_79 1 (aux_sym_152 l) (ε • F) = ε • aux_sym_79 1 (aux_sym_152 l) F := funext fun _ => mul_left_comm _ _ _
  have z : aux_sym_4960 l l = 0 := by linarith [aux_eq_lem_13795 l l]
  rw [two_nsmul, ← one_smul ℂ (aux_sym_79 _ _ _), ← aux_eq_lem_5886, ← Rat.cast_zero, ← z, ← eq_of_complex_lem_872, k, this, k, smul_smul, ← sq,
    e, one_smul]

private theorem aux_lem_22245 (h_step_54887 : aux_sym_4990 Ω) (h : aux_sym_9917.aux_sym_4509 Ω (AuxStruct291 _) F) (ht : 2 • t ∈ AuxStruct291 _) :
    AuxNs3529 Ω (AuxStruct291 _) (2 ^ 2) fun x => aux_sym_79 1 (aux_sym_152 t) F (((2 : ℕ) : ℝ) • x) := by
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · obtain ⟨f, d, hf⟩ := h.1.aux_sym_79 h_step_54887 (aux_sym_152 t)
    refine ⟨fun z => f ((2 : ℂ) • z), by fun_prop, fun x => ?_⟩
    have c : ∀ y : Fin g → ℝ, aux_sym_822 (((2 : ℕ) : ℝ) • y) = (2 : ℂ) • aux_sym_822 y := fun y => funext fun i => by simp [aux_sym_822]
    have p : aux_sym_5201 Ω (((2 : ℕ) : ℝ) • x) = (2 : ℂ) • aux_sym_5201 Ω x := by
      rw [aux_sym_5201, aux_sym_5201, Prod.smul_fst, Prod.smul_snd, c, c, mulVec_smul, smul_add]
    beta_reduce
    rw [hf, p, Prod.smul_fst, c, smul_dotProduct, dotProduct_smul]
    congr 2
    simp only [smul_eq_mul]
    push_cast
    ring
  · obtain ⟨s, -, hs, -⟩ := AuxNs4764.aux_eq_lem_15078 ht hl
    have : aux_sym_79 1 (aux_sym_152 (2 • l)) (aux_sym_79 1 (aux_sym_152 t) F) = aux_sym_79 1 (aux_sym_152 t) F := by
      conv_rhs => rw [← aux_eq_lem_8340 h hl]
      rw [eq_of_complex_lem_872, eq_of_complex_lem_872, add_comm, aux_eq_lem_3511 s]
      have a := aux_eq_lem_10846 2 1 t l
      have b := aux_eq_lem_10846 1 2 t l
      rw [one_smul] at a b
      rw [aux_eq_lem_13795 (2 • l), ← hs, a, b]
      push_cast
      ring
    conv_rhs => rw [← this]
    rw [aux_sym_79, aux_sym_79, aux_sym_79, aux_sym_79, smul_add, aux_eq_lem_3105]
    congr 2
    rw [← aux_eq_lem_3105]
    simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    ring

private theorem aux_lem_376 (U : ℕ → aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g)) (hU : ∀ N, ∀ l ∈ AuxStruct291 _, U N l ∈ AuxStruct291 _) :
    ∃ u : AddMonoid.End (auxDef_6298 g), ∀ n ≠ 0, ∀ a a', AuxNs3684 u n a a' →
      ∀ᶠ N in hyperfilter ℕ, ∃ l ∈ AuxStruct291 _, a' = U N a + n • l := by
  let W (N) : auxDef_6298 g →+ auxDef_6298 g := QuotientAddGroup.map _ _ (U N).toAddMonoidHom (hU N)
  choose u hu using fun y : auxDef_6298 g => show ∃ z, ∀ᶠ N in hyperfilter ℕ, W N y = z by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨m, m₀, hm⟩ := AuxNs4764.aux_lem_29426 a
    obtain ⟨z, -, hz⟩ := ((hyperfilter ℕ).eventually_exists_mem_iff (P := fun z N => W N a = z)
      (aux_sym_4240.aux_sym_7528.aux_eq_zero_lem_1411 (g := g) m₀).1).1 (.of_forall fun N => ⟨_, show m • W N a = 0 by
        rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hm, map_zero], rfl⟩)
    exact ⟨z, hz⟩
  refine ⟨AddMonoidHom.mk' u fun x y => ?_, fun n n₀ a a' h => (hu ((n : ℚ)⁻¹ • a : aux_sym_9092 (Fin g))).mono fun N k => ?_⟩
  · obtain ⟨N, p, q, r⟩ := ((hu x).and ((hu y).and (hu (x + y)))).exists
    rw [← p, ← q, ← r, map_add]
  · refine ⟨_, QuotientAddGroup.eq_iff_sub_mem.1 (k.trans h).symm, ?_⟩
    change _ = _ + n • (_ - U N _)
    rw [map_smul, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), add_sub_cancel]

theorem aux_lem_9416 (h_step_54887 : aux_sym_4990 Ω) (σ : RingAut ℂ) : ∃ Ω' u, aux_sym_4990 Ω' ∧ AuxNs3442 σ u ∧ ∀ t, 2 • t ∈ AuxStruct291 _ →
    ∃ F', AuxNs3529 Ω' (AuxStruct291 _) (2 ^ 2) F' ∧ aux_sym_9908 σ u (aux_sym_167 Ω 2 t) F' := by
  obtain ⟨Ω', F, s, sec, k⟩ := aux_sym_4240.linear_map_ne_zero_of_complex_lem_4 h_step_54887 σ
  choose U keep hU using fun N : ℕ => k N.factorial N.factorial_ne_zero
  obtain ⟨u, hu⟩ := aux_lem_376 U keep
  have deep : ∀ a : aux_sym_9092 (Fin g), ∀ᶠ N : ℕ in hyperfilter ℕ, N.factorial • a ∈ AuxStruct291 _ := fun a => by
    obtain ⟨m, m₀, hm⟩ := AuxNs4764.aux_lem_29426 a
    refine Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun N h => ?_)
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero m₀) h
    rw [hc, mul_nsmul]
    exact nsmul_mem hm c
  have int : ∀ N {n : ℕ} {a l}, n • a ∈ AuxStruct291 _ → l ∈ AuxStruct291 _ → ∃ z : ℤ, aux_sym_4960 ((2 * n) • l) (U N a) = 2 * z := by
    intro N n a l ha hl
    obtain ⟨z, -, hz, -⟩ := AuxNs4764.aux_eq_lem_15078 hl (keep N _ ha)
    refine ⟨z, ?_⟩
    rw [← hz, map_nsmul, ← one_smul ℕ (U N a), aux_eq_lem_10846, one_smul, ← one_smul ℕ l, aux_eq_lem_10846, one_smul]
    push_cast
    ring
  refine ⟨Ω', u, s, fun n n₀ a a' b b' ha hb p q => ?_, fun t ht => ?_⟩
  · obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d'⟩ := (((hu _ (by positivity) _ _ p).and
      (hu _ (by positivity) _ _ q)).and ((deep a).and (deep b))).exists
    obtain ⟨x, hx⟩ := int N hb hl
    obtain ⟨y, hy⟩ := int N ha hm
    obtain ⟨z, -, hz, -⟩ := AuxNs4764.aux_eq_lem_15078 hl hm
    have w := aux_eq_lem_10846 (2 * n) (2 * n) l m
    rw [(hU N a d).2 b d', eq_comm]
    refine aux_eq_lem_3511 (x - y + 2 * n * n * z) ?_
    rw [aux_eq_lem_13795] at hy
    simp only [MvpolyMatrixNs4.aux_eq_lem_9959, map_add, LinearMap.add_apply] at hx hy hz w ⊢
    push_cast at w ⊢
    rw [w, hx, hz]
    linear_combination -hy
  obtain ⟨t', p⟩ := aux_exists_lem_297 u (n := 2 * 2) (by decide) t
  have form := aux_lem_22245 s sec (p.aux_lem_408 (by decide) ht)
  refine ⟨_, form, fun n n₀ a a' ha q => ?_⟩
  obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d', d''⟩ := (((hu _ (by decide) _ _ p).and
    (hu _ (by positivity) _ _ q)).and ((deep t).and ((deep (2 • a)).and (deep (2 • a + t))))).exists
  obtain ⟨x, hx⟩ := int N ht hl
  obtain ⟨y, hy⟩ := int N ha hm
  have shift := congrFun (form.2 _ (nsmul_mem hm (2 * n))) (aux_sym_152 (U N a))
  rw [aux_sym_79, complex_eq_lem_503, hy, show ex (((2 ^ 2 : ℕ) : ℝ) * ((2 * y : ℚ) : ℂ)) = 1 from
    (congrArg ex (by push_cast; ring)).trans (aux_eq_lem_6007 (4 * y)), one_mul, ← aux_sym_9917.aux_eq_lem_12072] at shift
  have move := eq_of_complex_lem_872 (U N t) ((2 * 2) • l) F
  rw [aux_eq_lem_3511 (y := 0) x (by rw [hx, zero_add]), Rat.cast_zero, aux_eq_lem_5886, one_smul, mul_smul,
    aux_eq_lem_8340 sec (nsmul_mem hl 2), ← mul_smul] at move
  rw [shift, ← move, aux_sym_167, aux_eq_lem_3105, aux_eq_lem_3105, aux_sym_79, aux_sym_79, complex_eq_lem_503, complex_eq_lem_503, Complex.ofReal_one, one_mul, one_mul,
    ← aux_sym_9917.aux_eq_lem_12072, ← aux_sym_9917.aux_eq_lem_12072, map_mul, (hU N t d).2 _ d', (hU N _ d'').1, map_add, map_nsmul]

end AuxNs4304
