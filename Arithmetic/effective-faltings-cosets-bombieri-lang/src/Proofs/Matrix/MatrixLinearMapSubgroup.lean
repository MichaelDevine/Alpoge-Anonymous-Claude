import Proofs.NumberField.NumberFieldMatrixLinearMapEq9
import Proofs.NumberField.NumberFieldMatrixFinrankIff2
import Proofs.Matrix.MatrixSubmoduleSubgroup4
import Proofs.Scheme.SchemeNumberFieldMatrix7

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Filter

variable {g : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : auxDef_5114 (Fin g) →
    ℂ} {a a' l t : auxDef_12653 (Fin g)} {n : ℕ}

abbrev auxDef_6298 (g : ℕ) : Type := auxDef_12653 (Fin g) ⧸ auxDef_6338 (Fin g)

def aux_sym_9908 (σ : RingAut ℂ) (u : AddMonoid.End (auxDef_6298 g)) (F F' : auxDef_5114 (Fin g) → ℂ) :
    Prop :=
  ∀ n ≠ 0, ∀ a a', n • a ∈ auxDef_6338 _ → AuxNs3684 u (2 * n) a a' →
    σ (F (aux_sym_10426 a)) = F' (aux_sym_10426 a')

def AuxNs3442 (σ : RingAut ℂ) (u : AddMonoid.End (auxDef_6298 g)) : Prop :=
  ∀ n ≠ 0, ∀ a a' b b', n • a ∈ auxDef_6338 _ → n • b ∈ auxDef_6338 _ →
    AuxNs3684 u (2 * n) a a' → AuxNs3684 u (2 * n) b b' →
    σ (complexExpDef_7 (auxDef_2073 a b : ℚ)) = complexExpDef_7 (auxDef_2073 a' b' : ℚ)

theorem AuxNs3684.aux_lem_408 {u : AddMonoid.End (auxDef_6298 g)} {m : ℕ} (h : AuxNs3684 u m a a')
    (m₀ : m ≠ 0)
    (ha : n • a ∈ auxDef_6338 _) : n • a' ∈ auxDef_6338 _ := by
  have k : ∀ x : auxDef_12653 (Fin g),
    (n * m) • (((m : ℚ)⁻¹ • x : auxDef_12653 (Fin g)) : auxDef_6298 g) =
    (n • x : auxDef_12653 (Fin g)) := fun x => by
    rw [← QuotientAddGroup.mk_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ m,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
  rw [← QuotientAddGroup.eq_zero_iff, ← k, ← show _ = _ from h, ← map_nsmul, k,
    (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero]

theorem aux_exists_lem_297 (u : AddMonoid.End (auxDef_6298 g)) (n₀ : n ≠ 0) (a : auxDef_12653 (Fin g)) :
    ∃ a', AuxNs3684 u n a a' := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (u ((n : ℚ)⁻¹ • a : auxDef_12653 (Fin g)))
  exact ⟨(n : ℚ) • x, by rw [AuxNs3684, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), hx]⟩

private theorem complex_eq_lem_609 (a b : auxDef_12653 (Fin g)) :
    ((auxDef_850 (aux_sym_10426 a) (aux_sym_10426 b) : ℝ) : ℂ) = (auxDef_2073 a b : ℚ) := by
  simp [auxDef_850, auxDef_2073, aux_sym_10426, dotProduct]

private theorem aux_eq_lem_3105 (a : auxDef_12653 (Fin g)) :
    ((2 : ℕ) : ℝ) • aux_sym_10426 a = aux_sym_10426 (2 • a) := by
  ext <;> simp [aux_sym_10426]

private theorem aux_eq_lem_10846 (c d : ℕ) (a b : auxDef_12653 (Fin g)) :
    auxDef_2073 (c • a) (d • b) = c * d * auxDef_2073 a b := by
  simp only [auxDef_2073, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  ring

private theorem aux_eq_lem_2513 {x y : ℚ} (z : ℤ) (h : x = y + 2 * z) : complexExpDef_7 x = complexExpDef_7 y := by
  rw [h, Rat.cast_add, eq_of_complex_lem_1045, show ((2 * z : ℚ) : ℂ) = 2 * z by
    push_cast; rfl, aux_eq_lem_8318, mul_one]

private theorem eq_of_complex_lem_71 (a b : auxDef_12653 (Fin g)) (F : auxDef_5114 (Fin g) → ℂ) :
    aux_decl_655 1 (aux_sym_10426 a) (aux_decl_655 1 (aux_sym_10426 b) F) = complexExpDef_7
      (auxDef_2073 b a : ℚ) • aux_decl_655 1 (aux_sym_10426 (a + b)) F := by
  rw [eq_of_complex_lem_118, aux_eq_lem_2824, complex_eq_lem_609,
    Complex.ofReal_one, one_mul]

private theorem aux_eq_lem_15933 (h : matrixComplexDef_203 Ω (auxDef_6338 _) F)
    (hl : l ∈ auxDef_6338 _) : aux_decl_655 1 (aux_sym_10426 (2 • l)) F = F := by
  obtain ⟨ε, e, k⟩ := h.2 l hl
  have : aux_decl_655 1 (aux_sym_10426 l) (ε • F) = ε • aux_decl_655 1 (aux_sym_10426 l) F :=
    funext fun _ => mul_left_comm _ _ _
  have z : auxDef_2073 l l = 0 := by linarith [aux_eq_lem_15781 l l]
  rw [two_nsmul, ← one_smul ℂ (aux_decl_655 _ _ _), ← aux_eq_lem_15405, ← Rat.cast_zero, ← z,
    ← eq_of_complex_lem_71, k, this, k, smul_smul, ← sq,
    e, one_smul]

private theorem aux_lem_22245 (h_step_54887 : AuxNs628 Ω) (h : matrixComplexDef_203 Ω
    (auxDef_6338 _) F) (ht : 2 • t ∈ auxDef_6338 _) :
    AuxNs3529 Ω (auxDef_6338 _) (2 ^ 2) fun x =>
      aux_decl_655 1 (aux_sym_10426 t) F (((2 : ℕ) : ℝ) • x) := by
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · obtain ⟨f, d, hf⟩ := h.1.aux_decl_655 h_step_54887 (aux_sym_10426 t)
    refine ⟨fun z => f ((2 : ℂ) • z), by fun_prop, fun x => ?_⟩
    have c : ∀ y : Fin g → ℝ, complexDef_592 (((2 : ℕ) : ℝ) • y) = (2 : ℂ) • complexDef_592 y :=
      fun y => funext fun i => by simp [complexDef_592]
    have p : matrixComplexDef_131 Ω (((2 : ℕ) : ℝ) • x) = (2 : ℂ) • matrixComplexDef_131 Ω x := by
      rw [matrixComplexDef_131, matrixComplexDef_131, Prod.smul_fst, Prod.smul_snd, c, c, mulVec_smul, smul_add]
    beta_reduce
    rw [hf, p, Prod.smul_fst, c, smul_dotProduct, dotProduct_smul]
    congr 2
    simp only [smul_eq_mul]
    push_cast
    ring
  · obtain ⟨s, -, hs, -⟩ := aux_eq_lem_5918 ht hl
    have : aux_decl_655 1 (aux_sym_10426 (2 • l)) (aux_decl_655 1 (aux_sym_10426 t) F) =
      aux_decl_655 1 (aux_sym_10426 t) F := by
      conv_rhs => rw [← aux_eq_lem_15933 h hl]
      rw [eq_of_complex_lem_71, eq_of_complex_lem_71, add_comm, aux_eq_lem_2513 s]
      have a := aux_eq_lem_10846 2 1 t l
      have b := aux_eq_lem_10846 1 2 t l
      rw [one_smul] at a b
      rw [aux_eq_lem_15781 (2 • l), ← hs, a, b]
      push_cast
      ring
    conv_rhs => rw [← this]
    rw [aux_decl_655, aux_decl_655, aux_decl_655, aux_decl_655, smul_add, aux_eq_lem_3105]
    congr 2
    rw [← aux_eq_lem_3105]
    simp only [auxDef_850, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    push_cast
    ring

private theorem aux_lem_376 (U : ℕ → auxDef_12653 (Fin g) →ₗ[ℚ] auxDef_12653 (Fin g)) (hU : ∀ N,
    ∀ l ∈ auxDef_6338 _, U N l ∈ auxDef_6338 _) :
    ∃ u : AddMonoid.End (auxDef_6298 g), ∀ n ≠ 0, ∀ a a', AuxNs3684 u n a a' →
      ∀ᶠ N in hyperfilter ℕ, ∃ l ∈ auxDef_6338 _, a' = U N a + n • l := by
  let W (N) : auxDef_6298 g →+ auxDef_6298 g :=
    QuotientAddGroup.map _ _ (U N).toAddMonoidHom (hU N)
  choose u hu using fun y : auxDef_6298 g => show ∃ z, ∀ᶠ N in hyperfilter ℕ, W N y = z by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨m, m₀, hm⟩ := aux_ne_zero_lem_182 a
    obtain ⟨z, -, hz⟩ := ((hyperfilter ℕ).eventually_exists_mem_iff (P := fun z N => W N a = z)
      (aux_eq_zero_lem_1995 (g := g) m₀).1).1 (.of_forall fun N =>
        ⟨_, show m • W N a = 0 by
        rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hm,
          map_zero], rfl⟩)
    exact ⟨z, hz⟩
  refine ⟨AddMonoidHom.mk' u fun x y => ?_, fun n n₀ a a' h =>
    (hu ((n : ℚ)⁻¹ • a : auxDef_12653 (Fin g))).mono fun N k => ?_⟩
  · obtain ⟨N, p, q, r⟩ := ((hu x).and ((hu y).and (hu (x + y)))).exists
    rw [← p, ← q, ← r, map_add]
  · refine ⟨_, QuotientAddGroup.eq_iff_sub_mem.1 (k.trans h).symm, ?_⟩
    change _ = _ + n • (_ - U N _)
    rw [map_smul, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀),
      add_sub_cancel]

theorem aux_lem_9416 (h_step_54887 : AuxNs628 Ω) (σ : RingAut ℂ) :
    ∃ Ω' u, AuxNs628 Ω' ∧ AuxNs3442 σ u ∧ ∀ t, 2 • t ∈ auxDef_6338 _ →
    ∃ F', AuxNs3529 Ω' (auxDef_6338 _) (2 ^ 2) F' ∧ aux_sym_9908 σ u (aux_sym_167 Ω 2 t) F' := by
  obtain ⟨Ω', F, s, sec, k⟩ := linear_map_ne_zero_of_complex_lem_2 h_step_54887 σ
  choose U keep hU using fun N : ℕ => k N.factorial N.factorial_ne_zero
  obtain ⟨u, hu⟩ := aux_lem_376 U keep
  have deep : ∀ a : auxDef_12653 (Fin g), ∀ᶠ N :
    ℕ in hyperfilter ℕ, N.factorial • a ∈ auxDef_6338 _ := fun a => by
    obtain ⟨m, m₀, hm⟩ := aux_ne_zero_lem_182 a
    refine Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun N h => ?_)
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero m₀) h
    rw [hc, mul_nsmul]
    exact nsmul_mem hm c
  have int : ∀ N {n : ℕ} {a l}, n • a ∈ auxDef_6338 _ → l ∈ auxDef_6338 _ → ∃ z : ℤ,
    auxDef_2073 ((2 * n) • l) (U N a) = 2 * z := by
    intro N n a l ha hl
    obtain ⟨z, -, hz, -⟩ := aux_eq_lem_5918 hl (keep N _ ha)
    refine ⟨z, ?_⟩
    rw [← hz, map_nsmul, ← one_smul ℕ (U N a), aux_eq_lem_10846, one_smul, ← one_smul ℕ l, aux_eq_lem_10846,
      one_smul]
    push_cast
    ring
  refine ⟨Ω', u, s, fun n n₀ a a' b b' ha hb p q => ?_, fun t ht => ?_⟩
  · obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d'⟩ := (((hu _ (by positivity) _ _ p).and
      (hu _ (by positivity) _ _ q)).and ((deep a).and (deep b))).exists
    obtain ⟨x, hx⟩ := int N hb hl
    obtain ⟨y, hy⟩ := int N ha hm
    obtain ⟨z, -, hz, -⟩ := aux_eq_lem_5918 hl hm
    have w := aux_eq_lem_10846 (2 * n) (2 * n) l m
    rw [(hU N a d).2 b d', eq_comm]
    refine aux_eq_lem_2513 (x - y + 2 * n * n * z) ?_
    rw [aux_eq_lem_15781] at hy
    simp only [aux_eq_lem_12395, map_add, LinearMap.add_apply] at hx hy hz w ⊢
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
  have shift := congrFun (form.2 _ (nsmul_mem hm (2 * n))) (aux_sym_10426 (U N a))
  rw [aux_decl_655, complex_eq_lem_609, hy,
    show complexExpDef_7 (((2 ^ 2 : ℕ) : ℝ) * ((2 * y : ℚ) : ℂ)) = 1 from
    (congrArg complexExpDef_7 (by push_cast; ring)).trans (aux_eq_lem_8318 (4 * y)), one_mul,
      ← aux_eq_lem_2824] at shift
  have move := eq_of_complex_lem_71 (U N t) ((2 * 2) • l) F
  rw [aux_eq_lem_2513 (y := 0) x (by rw [hx, zero_add]), Rat.cast_zero, aux_eq_lem_15405, one_smul,
    mul_smul,
    aux_eq_lem_15933 sec (nsmul_mem hl 2), ← mul_smul] at move
  rw [shift, ← move, aux_sym_167, aux_eq_lem_3105, aux_eq_lem_3105, aux_decl_655, aux_decl_655,
    complex_eq_lem_609, complex_eq_lem_609, Complex.ofReal_one, one_mul,
    one_mul,
    ← aux_eq_lem_2824, ← aux_eq_lem_2824, map_mul, (hU N t d).2 _ d', (hU N _ d'').1,
      map_add, map_nsmul]

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g n : ℕ} {σ τ : RingAut ℂ} {u v : AddMonoid.End (auxDef_6298 g)}
    {F G H : auxDef_5114 (Fin g) → ℂ}
  {a a' a'' : auxDef_12653 (Fin g)}

private theorem AuxNs3684.right (h : AuxNs3684 (v * u) n a a'') (k : AuxNs3684 u n a a') : AuxNs3684 v n a' a'' :=
  (congrArg v k).symm.trans h

private theorem AuxNs3684.aux_lem_430 (h : AuxNs3684 v n a a') (one : u * v = 1) : AuxNs3684 u n a' a :=
  AuxNs3684.right (one ▸ rfl) h

private theorem aux_sym_9908.mul (h : aux_sym_9908 τ v G H) (k : aux_sym_9908 σ u F G) :
    aux_sym_9908 (τ * σ) (v * u) F H := by
  intro n n₀ a a'' ha p
  obtain ⟨a', q⟩ := aux_exists_lem_297 u (mul_ne_zero two_ne_zero n₀) a
  rw [RingAut.mul_apply, k n n₀ a a' ha q, h n n₀ a' a'' (q.aux_lem_408 (by
    positivity) ha) (p.right q)]

private theorem aux_sym_9908.aux_decl_130 (h : aux_sym_9908 σ u F G) (one : u * v = 1) : aux_sym_9908 σ⁻¹ v G F :=
    fun n n₀ a a' ha p => by
  rw [← h n n₀ a' a (p.aux_lem_408 (by positivity) ha) (p.aux_lem_430 one)]
  exact σ.symm_apply_apply _

private theorem AuxNs3442.mul (h : AuxNs3442 τ v) (k : AuxNs3442 σ u) :
    AuxNs3442 (τ * σ) (v * u) := by
  intro n n₀ a a'' b b'' ha hb p p'
  obtain ⟨a', q⟩ := aux_exists_lem_297 u (mul_ne_zero two_ne_zero n₀) a
  obtain ⟨b', q'⟩ := aux_exists_lem_297 u (mul_ne_zero two_ne_zero n₀) b
  rw [RingAut.mul_apply, k n n₀ a a' b b' ha hb q q', h n n₀ a' a'' b' b'' (q.aux_lem_408 (by
    positivity) ha)
    (q'.aux_lem_408 (by positivity) hb) (p.right q) (p'.right q')]

private theorem AuxNs3442.aux_decl_130 (h : AuxNs3442 σ u) (one : u * v = 1) : AuxNs3442 σ⁻¹ v := by
  intro n n₀ a a' b b' ha hb p p'
  rw [← h n n₀ a' a b' b (p.aux_lem_408 (by positivity) ha) (p'.aux_lem_408 (by
    positivity) hb) (p.aux_lem_430 one) (p'.aux_lem_430 one)]
  exact σ.symm_apply_apply _

theorem AuxNs3442.aux_lem_92 (h : AuxNs3442 σ u) : ∃ v, u * v = 1 ∧ v * u = 1 := by
  have inj : Function.Injective u := (injective_iff_map_eq_zero u).2 fun y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := aux_ne_zero_lem_182 a
    have m₀ := mul_ne_zero two_ne_zero n₀
    obtain ⟨a', p⟩ := aux_exists_lem_297 u m₀ a
    have k : ∀ x : auxDef_12653 (Fin g), (2 * n) • (((2 * n : ℕ) : ℚ)⁻¹ • x : auxDef_12653 (Fin g)) = x :=
      fun x => by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
    have mem : a' ∈ auxDef_6338 _ := by
      rw [← QuotientAddGroup.eq_zero_iff, ← k a', QuotientAddGroup.mk_nsmul, ← show _ = _ from p,
        ← map_nsmul,
        ← QuotientAddGroup.mk_nsmul, k, hy]
    have int : ∀ b ∈ auxDef_6338 _, auxDef_2073 a b ∈ AddSubgroup.zmultiples 1 :=
      fun b hb => by
      obtain ⟨b', q⟩ := aux_exists_lem_297 u m₀ b
      obtain ⟨s, -, hs, -⟩ :=
        aux_eq_lem_5918 mem (one_smul ℕ b' ▸ q.aux_lem_408 m₀
        (nsmul_mem hb 1))
      have e := h n n₀ a a' b b' hn (nsmul_mem hb n) p q
      obtain ⟨z, hz⟩ :=
        Complex.exp_eq_one_iff.1 (show complexExpDef_7 ((auxDef_2073 a b : ℚ) + (auxDef_2073 a b : ℚ)) =
        1 from σ.injective (by
        rw [eq_of_complex_lem_1045, map_mul, e, hs, ← eq_of_complex_lem_1045, ← two_mul, Rat.cast_intCast,
          aux_eq_lem_8318, map_one]))
      refine ⟨z, (zsmul_one z).trans (Rat.cast_injective (α := ℂ)
        (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_))⟩
      rw [Rat.cast_intCast]
      linear_combination -hz
    have unit : ∀ i, (Pi.single i 1 : Fin g → ℚ) ∈ AddSubgroup.pi Set.univ fun _ =>
      AddSubgroup.zmultiples 1 :=
      fun i => AddSubgroup.single_mem_pi i _ |>.2 fun _ => AddSubgroup.mem_zmultiples 1
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨fun i _ => ?_, fun i _ => ?_⟩
    · simpa [auxDef_2073] using int (0, Pi.single i 1) ⟨zero_mem _, unit i⟩
    · simpa [auxDef_2073] using int (Pi.single i 1, 0) ⟨unit i, zero_mem _⟩
  have aux_sym_1139 : Function.Surjective u := fun y => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := aux_ne_zero_lem_182 a
    exact (((aux_eq_zero_lem_1995 (g := g) n₀).1.injOn_iff_bijOn_of_mapsTo (f := u) fun y
      (hy : n • y = 0) =>
      show n • u y = 0 by rw [← map_nsmul, hy, map_zero]).1 inj.injOn).surjOn
        ((QuotientAddGroup.eq_zero_iff _).2 hn : n • (a : auxDef_6298 g) = 0) |>.imp fun _ =>
          And.right
  let e := AddEquiv.ofBijective u ⟨inj, aux_sym_1139⟩
  exact ⟨e.symm.toAddMonoidHom, AddMonoidHom.ext e.apply_symm_apply,
    AddMonoidHom.ext e.symm_apply_apply⟩

private theorem sum_prod_eq_of_finset_lem_6 {I : Type} (s : Finset I) (x : I → ℚ) :
    complexExpDef_7 (∑ i ∈ s, x i : ℚ) = ∏ i ∈ s, complexExpDef_7 (x i) := by
  simp only [complexExpDef_7, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]

private theorem le_of_matrix_complex_lem {h : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    [MulAction (RingAut ℂ) I]
    (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ} (h_step_54887 : ∀ i, AuxNs628 (Ω i))
    (m : RingAut ℂ → I → AddMonoid.End (auxDef_6298 g)) (one : ∀ i, m 1 i = 1)
    (mul : ∀ σ τ i, m (σ * τ) i = m σ i * m τ (σ⁻¹ • i)) (pair : ∀ σ i, AuxNs3442 σ (m σ i))
    {F : I → auxDef_5114 (Fin g) → ℂ} (F₀ : ∀ i, F i ≠ 0) (form : ∀ i,
      AuxNs3529 (Ω i) (auxDef_6338 _) (2 ^ 2) (F i))
    (conj : ∀ σ i, ∃ G, AuxNs3529 (Ω i) (auxDef_6338 _) (2 ^ 2) G ∧
      aux_sym_9908 σ (m σ i) (F (σ⁻¹ • i)) G) :
    ∃ Y : AuxNs3983 h 1 ⊤,
      {y : I → auxDef_6298 g | ∀ σ i, m σ i (y (σ⁻¹ • i)) = y i}.encard ≤ Y.aux_decl_66.encard := by
  obtain ⟨Q, hQ⟩ := aux_eq_lem_14074 ε
  obtain ⟨A, hA⟩ : ∃ A : RingAut ℂ → AddMonoid.End (auxDef_6298 h), ∀ σ y i,
    Q (A σ y) i = m σ i (Q y (σ⁻¹ • i)) :=
    ⟨fun σ => Q.symm.toAddMonoidHom.comp ((AddMonoidHom.pi fun i => (m σ i).comp
      (Pi.evalAddMonoidHom (fun _ => auxDef_6298 g) (σ⁻¹ • i))).comp Q.toAddMonoidHom),
      fun σ y i => congrFun (Q.apply_symm_apply _) i⟩
  have aux_sym_8187 : ∀ {σ n a a'}, AuxNs3684 (A σ) n a a' → ∀ i,
      AuxNs3684 (m σ i) n (aux_decl_374 ε (σ⁻¹ • i) a) (aux_decl_374 ε i a') := fun {σ n a a'} p i => by
    have := hA σ ((n : ℚ)⁻¹ • a : auxDef_12653 (Fin h)) i
    rw [show _ = _ from p, hQ, hQ] at this
    exact this.symm
  have mem : ∀ {n : ℕ} {a}, n • a ∈ auxDef_6338 (Fin h) → ∀ i,
    n • aux_decl_374 ε i a ∈ auxDef_6338 (Fin g) := fun k i =>
    ⟨fun _ _ => k.1 _ trivial, fun _ _ => k.2 _ trivial⟩
  choose G hG carry using conj
  refine ⟨⟨matrixComplexDef_35 ε Ω, auxDef_6338 _, ⟨⟨fun σ => A σ, AddMonoidHom.ext fun y =>
    Q.injective (funext fun i => ?_)⟩,
    fun σ τ => AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩,
      aux_lem_24725 ε h_step_54887, one_ne_zero,
    le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_, fun σ =>
      ⟨2, two_ne_zero, _, prod_ne_zero_of_complex_lem_2 ε F₀, _,
      prod_lem_97 ε form, prod_lem_97 ε (hG σ), fun a => ?_⟩⟩,
    Set.encard_le_encard_of_injOn (f := Q.symm) (fun y hy σ => Q.injective (funext fun i =>
      ?_)) Q.symm.injective.injOn⟩
  · exact (hA 1 y i).trans (by rw [one, inv_one, one_smul]; rfl)
  · refine (hA (σ * τ) y i).trans (Eq.trans ?_ (hA σ (A τ y) i).symm)
    rw [hA, mul, _root_.mul_inv_rev, mul_smul]
    rfl
  · obtain ⟨n, n₀, ha⟩ := aux_ne_zero_lem_182 a
    obtain ⟨k, k₀, hb⟩ := aux_ne_zero_lem_182 b
    refine ⟨2 * (n * k), by positivity, fun a' b' p q => ?_⟩
    rw [sum_eq_lem_785 ε, sum_eq_lem_785 ε, sum_prod_eq_of_finset_lem_6, sum_prod_eq_of_finset_lem_6, map_prod,
      ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => pair σ i _ (by positivity) _ _ _ _
      (mem (mul_nsmul a n k ▸ nsmul_mem ha k) _) (mem (mul_smul n k b ▸ nsmul_mem hb n) _)
        (aux_sym_8187 p i) (aux_sym_8187 q i)
  · obtain ⟨n, n₀, ha⟩ := aux_ne_zero_lem_182 a
    refine ⟨2 * n, by positivity, fun a' p => ?_⟩
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => carry σ i n n₀ _ _ (mem ha _) (aux_sym_8187 p i)
  · exact (hA σ _ i).trans (by rw [Q.apply_symm_apply, hy])

theorem aux_lem_14550 : auxDef_7100 := by
  classical
  rintro g Γ ⟨Ω₀, L, α, s₀, k₀, le, ge, pairing, conjugate⟩ index
  obtain rfl : L = auxDef_6338 _ := le.antisymm fun l hl => one_smul ℕ l ▸ ge l hl
  set X : AuxNs3983 g 1 Γ := ⟨Ω₀, _, α, s₀, k₀, le, ge, pairing, conjugate⟩
  have := Subgroup.fintypeOfIndexNeZero index
  choose Ω u h_step_54887 pair coord using fun i : RingAut ℂ ⧸ Γ => aux_lem_9416 s₀ i.out
  choose v right left using fun i => (pair i).aux_lem_92
  have transport : ∀ i F, AuxNs3529 Ω₀ (auxDef_6338 _) (2 ^ 2) F →
      ∃ G, AuxNs3529 (Ω i) (auxDef_6338 _) (2 ^ 2) G ∧ aux_sym_9908 i.out (u i) F G :=
        fun i F hF => by
    obtain ⟨c, -, rfl, -⟩ := X.sum_lem_116 two_ne_zero even_two hF
    choose G hG carry using fun b : auxDef_246 (Fin g) (2 * 1) =>
      coord i (auxDef_8180 b) (aux_mem_lem_1873 two_ne_zero b)
    refine ⟨∑ b, i.out (c b) • G b, (matrixSubmoduleComplexDef_3 _ _ _).sum_mem fun b _ =>
      (matrixSubmoduleComplexDef_3 _ _ _).smul_mem _ (hG b),
      fun n n₀ a a' ha p => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (carry b n n₀ a a' ha p)
  let γ (σ : RingAut ℂ) (i : RingAut ℂ ⧸ Γ) : Γ :=
    ⟨i.out⁻¹ * (σ * (σ⁻¹ • i).out), QuotientGroup.eq.1 (by
    rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_inv_smul, QuotientGroup.out_eq'])⟩
  have split : ∀ σ i, i.out * ((γ σ i).1 * (σ⁻¹ • i).out⁻¹) = σ := fun σ i => by simp [γ, mul_assoc]
  obtain ⟨ρ, hρ, -⟩ := X.complex_eq_lem_703 two_ne_zero even_two
  have base : AuxNs3529 Ω₀ (auxDef_6338 _) (2 ^ 2) (aux_sym_167 Ω₀ 2 0) :=
    X.aux_lem_9695 even_two fun l _ => ⟨0, by simp [auxDef_2073]⟩
  choose F form carry using fun i => transport i _ base
  obtain ⟨Y, hY⟩ := le_of_matrix_complex_lem (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    (Finite.equivFinOfCardEq Γ.index_eq_card.symm).symm)) h_step_54887 (fun σ i =>
      u i * (α (γ σ i) * v (σ⁻¹ • i)))
    (fun i => by rw [show γ 1 i = 1 from Subtype.ext (by simp [γ]), map_one, one_mul, inv_one,
      one_smul, right])
    (fun σ τ i => by
      rw [show γ (σ * τ) i = γ σ i * γ τ (σ⁻¹ • i) from Subtype.ext (by
        simp [γ, mul_assoc, mul_smul]), map_mul,
        mul_assoc (u i), mul_assoc (α _) (v _), ← mul_assoc (v _), left, one_mul,
          _root_.mul_inv_rev, mul_smul,
        mul_assoc])
    (fun σ i => (congrArg (AuxNs3442 · _) (split σ i)).mp ((pair i).mul (AuxNs3442.mul
      (fun _ n₀ _ _ _ _ => X.aux_eq_lem_10131 n₀) ((pair _).aux_decl_130 (right _)))))
    (fun i z => aux_ne_zero_lem_674 s₀ two_ne_zero 0 (aux_eq_zero_lem_960 s₀ base.1 fun a => by
      obtain ⟨n, n₀, ha⟩ := aux_ne_zero_lem_182 a
      obtain ⟨a', p⟩ := aux_exists_lem_297 (u i) (mul_ne_zero two_ne_zero n₀) a
      exact (map_eq_zero i.out).1 ((carry i n n₀ a a' ha p).trans (congrFun z _)))) form fun σ i =>
    (transport i _ (ρ (γ σ i) ⟨_, base⟩).2).imp fun G k =>
      ⟨k.1, (congrArg (aux_sym_9908 · _ _ _) (split σ i)).mp
      (k.2.mul (aux_sym_9908.mul (fun _ n₀ _ _ => X.aux_eq_lem_2603 (ρ (γ σ i) ⟨_, base⟩).2 (hρ _ _) n₀)
        ((carry _).aux_decl_130 (right _))))⟩
  refine ⟨Y, le_trans ?_ hY⟩
  refine Set.encard_le_encard_of_injOn (f := fun y i => u i y) (fun y hy σ i => congrArg (u i)
    ((congrArg (α _) (DFunLike.congr_fun (left _) y)).trans (hy _))) fun x _ y _ e => ?_
  exact (DFunLike.congr_fun (left default) x).symm.trans
    ((congrArg (v default) (congrFun e default)).trans
    (DFunLike.congr_fun (left default) y))

end AuxNs4304

end
