import Proofs.Matrix.MatrixDetLinearMapNeZero2
import Proofs.MvPolynomial.MvpolyMatrixLinIndepDefs2
import Proofs.NumberField.NumberFieldMvpolyMatrix70

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g k m n : ℕ} {L : AddSubgroup (auxDef_12653 (Fin g))} {a a' a'' b b' l t : auxDef_12653 (Fin g)}

theorem aux_eq_lem_8864 (a b : auxDef_12653 (Fin g)) :
    aux_sym_10426 (a + b) = aux_sym_10426 a + aux_sym_10426 b := by ext <;> simp [aux_sym_10426]

theorem aux_eq_zero_lem_1114 : aux_sym_10426 (0 : auxDef_12653 (Fin g)) = 0 := by ext <;> simp [aux_sym_10426]

theorem aux_eq_lem_10400 (c : ℚ) (a : auxDef_12653 (Fin g)) :
    aux_sym_10426 (c • a) = (c : ℝ) • aux_sym_10426 a := by ext <;> simp [aux_sym_10426]

theorem aux_eq_lem_14763 (c : ℕ) (a : auxDef_12653 (Fin g)) :
    aux_sym_10426 (c • a) = (c : ℝ) • aux_sym_10426 a := by ext <;> simp [aux_sym_10426]

theorem aux_eq_lem_7785 (b : auxDef_246 (Fin g) m) :
    aux_sym_10426 (auxDef_8180 b) = auxDef_9866 b := by
      ext <;> simp [aux_sym_10426, auxDef_8180, auxDef_9866]

theorem aux_eq_lem_6804 (a b : auxDef_12653 (Fin g)) :
    auxDef_850 (aux_sym_10426 a) (aux_sym_10426 b) = auxDef_2073 a b := by
      simp [auxDef_850, auxDef_2073, aux_sym_10426, dotProduct]

private theorem aux_eq_lem_6020 (a a' b : auxDef_12653 (Fin g)) :
    auxDef_2073 (a + a') b = auxDef_2073 a b + auxDef_2073 a' b := by
      simp [auxDef_2073]; ring

private theorem aux_eq_lem_12042 (a b b' : auxDef_12653 (Fin g)) :
    auxDef_2073 a (b + b') = auxDef_2073 a b + auxDef_2073 a b' := by
      simp [auxDef_2073]; ring

private theorem aux_eq_lem_8144 (c : ℚ) (a b : auxDef_12653 (Fin g)) :
    auxDef_2073 (c • a) b = c * auxDef_2073 a b := by simp [auxDef_2073]; ring

private theorem aux_eq_lem_5202 (c : ℚ) (a b : auxDef_12653 (Fin g)) :
    auxDef_2073 a (c • b) = c * auxDef_2073 a b := by simp [auxDef_2073]; ring

theorem aux_eq_lem_9292 (c : ℕ) (a b : auxDef_12653 (Fin g)) :
    auxDef_2073 (c • a) b = c * auxDef_2073 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, aux_eq_lem_8144]

theorem aux_eq_lem_7463 (c : ℕ) (a b : auxDef_12653 (Fin g)) :
    auxDef_2073 a (c • b) = c * auxDef_2073 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, aux_eq_lem_5202]

theorem aux_eq_lem_15781 (a b : auxDef_12653 (Fin g)) : auxDef_2073 a b = -auxDef_2073 b a := by
  simp [auxDef_2073, dotProduct_comm]

theorem aux_eq_lem_4417 (n₀ : n ≠ 0) (a : auxDef_12653 (Fin g)) : n • (n : ℚ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]

def auxDef_9362 (l : (Fin g → ℤ) × (Fin g → ℤ)) : auxDef_12653 (Fin g) :=
  (fun i => l.1 i, fun i => l.2 i)

theorem aux_eq_lem_2621 (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_sym_10426 (auxDef_9362 l) = aux_sym_1429 l := by
  ext <;> simp [aux_sym_10426, aux_sym_1429, auxDef_9362]

theorem aux_iff_lem_994 : a ∈ auxDef_6338 (Fin g) ↔ ∃ l, a = auxDef_9362 l := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), by ext <;> simp [auxDef_9362, ← hx, ← hy]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [auxDef_9362]⟩, fun i _ => ⟨l.2 i, by simp [auxDef_9362]⟩⟩

theorem aux_mem_lem_1041 (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    auxDef_9362 l ∈ auxDef_6338 (Fin g) :=
  aux_iff_lem_994.2 ⟨l, rfl⟩

theorem aux_injective_lem_113 : Function.Injective (aux_sym_10426 : auxDef_12653 (Fin g) → auxDef_5114 (Fin g)) :=
    fun a b h => by
  ext i
  exacts [Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i),
    Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i)]

theorem aux_eq_lem_5783 (ha : a ∈ auxDef_6338 (Fin g)) (hb : b ∈ auxDef_6338 (Fin g)) :
    ∃ z : ℤ, auxDef_2073 a b = z := by
  obtain ⟨l, rfl⟩ := aux_iff_lem_994.1 ha
  obtain ⟨l', rfl⟩ := aux_iff_lem_994.1 hb
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [auxDef_2073, auxDef_9362, dotProduct]⟩

theorem aux_mem_lem_899 (h : ∀ l ∈ auxDef_6338 (Fin g), ∃ z : ℤ, auxDef_2073 l a = z) :
    a ∈ auxDef_6338 (Fin g) := by
  obtain ⟨l, e⟩ :=
    aux_eq_lem_1553 (x := aux_sym_10426 a) fun l =>
    (h _ (aux_mem_lem_1041 l)).imp fun z hz => by
    rw [← aux_eq_lem_2621, aux_eq_lem_6804, hz, Rat.cast_intCast]
  exact aux_iff_lem_994.2 ⟨l, aux_injective_lem_113 (by rw [e, aux_eq_lem_2621])⟩

theorem aux_eq_lem_14071 {x : auxDef_5114 (Fin g)} (h : auxDef_3480 x) :
    ∃ a, aux_sym_10426 a = x := by
  obtain ⟨m, l, m₀, h⟩ := h
  exact ⟨(m : ℚ)⁻¹ • auxDef_9362 l, by
    rw [aux_eq_lem_10400, aux_eq_lem_2621, ← h, Rat.cast_inv, Rat.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 m₀)]⟩

theorem aux_ne_zero_lem_80 (a : auxDef_12653 (Fin g)) :
    ∃ n ≠ 0, n • a ∈ auxDef_6338 (Fin g) := by
  have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    obtain ⟨c, rfl⟩ := h
    exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by
    positivity, fun i _ => key _ _ ?_, fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem aux_mem_lem_2785 (h : m • a ∈ L) (hm : m ∣ n) : n • a ∈ L := by
  obtain ⟨c, rfl⟩ := hm
  rw [mul_comm, mul_smul]
  exact nsmul_mem h c

namespace AuxNs3684

variable {u v : AddMonoid.End (auxDef_12653 (Fin g) ⧸ L)}

theorem add (h : AuxNs3684 u n a a') (h' : AuxNs3684 u n b b') : AuxNs3684 u n (a + b) (a' + b') := by
  rw [AuxNs3684, smul_add, smul_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, map_add, h, h']

theorem aux_lem_143 (h : AuxNs3684 u n a a') (c : ℕ) : AuxNs3684 u n (c • a) (c • a') := by
  rw [AuxNs3684, smul_comm, smul_comm _ c, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul,
    map_nsmul, h]

theorem aux_lem_203 (h : AuxNs3684 u (n * m) a a') : AuxNs3684 u n ((m : ℚ)⁻¹ • a) ((m : ℚ)⁻¹ • a') := by
  rwa [AuxNs3684, smul_smul, smul_smul, ← mul_inv, ← Nat.cast_mul]

theorem mono (h : AuxNs3684 u n a a') (n₀ : n ≠ 0) (hm : m ∣ n) : AuxNs3684 u m a a' := by
  obtain ⟨c, rfl⟩ := hm
  simpa only [aux_eq_lem_4417 (right_ne_zero_of_mul n₀)] using h.aux_lem_203.aux_lem_143 c

theorem aux_lem_190 (h : AuxNs3684 u n a a') (h' : AuxNs3684 u n a a'') (n₀ : n ≠ 0) :
    ∃ l ∈ L, a'' = a' + n • l :=
  ⟨_, QuotientAddGroup.eq.1 (h.symm.trans h'), by
    rw [smul_add, smul_neg, aux_eq_lem_4417 n₀, aux_eq_lem_4417 n₀, add_neg_cancel_left]⟩

theorem aux_mem_lem_30 (h : AuxNs3684 u n a a') (n₀ : n ≠ 0) (ha : m • a ∈ L) : m • a' ∈ L := by
  have e := (h.mono n₀ (one_dvd n)).aux_lem_143 m
  rw [AuxNs3684, Nat.cast_one, inv_one, one_smul, one_smul, (QuotientAddGroup.eq_zero_iff _).2 ha,
    map_zero] at e
  exact (QuotientAddGroup.eq_zero_iff _).1 e.symm

theorem aux_lem_43 (h : AuxNs3684 (v * u) n a a'') (h' : AuxNs3684 u n a a') : AuxNs3684 v n a' a'' := by
  rw [AuxNs3684, ← h', ← h]
  rfl

end AuxNs3684

namespace AuxNs3983

variable {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {σ : Γ}

variable (X) in
theorem aux_ne_zero_lem_470 (a : auxDef_12653 (Fin g)) : ∃ n ≠ 0, n • a ∈ X.lattice := by
  obtain ⟨n, n₀, h⟩ := aux_ne_zero_lem_80 a
  exact ⟨k * n, mul_ne_zero X.ne_zero n₀, by rw [mul_smul]; exact X.exponent _ h⟩

theorem aux_eq_lem_5783 (ha : a ∈ X.lattice) (hb : b ∈ X.lattice) : ∃ z : ℤ, auxDef_2073 a b = z :=
  AuxNs4304.aux_eq_lem_5783 (X.le ha) (X.le hb)

theorem aux_lem_10226 (σ : Γ) (n₀ : n ≠ 0) (a : auxDef_12653 (Fin g)) :
    ∃ a', AuxNs3684 (X.action σ) n a a' := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (X.action σ ((n : ℚ)⁻¹ • a : auxDef_12653 (Fin g)))
  exact ⟨n • y, by rw [AuxNs3684, smul_comm, aux_eq_lem_4417 n₀, hy]⟩

theorem AuxNs3684.aux_sym_339 {m : ℕ} (n₀ : n ≠ 0) (hm : m ∣ n) (h : AuxNs3684 (X.action σ) n a a') :
    AuxNs3684 (X.action σ) m a a' :=
  h.mono n₀ hm

private theorem aux_lem_3974 (h : AuxNs3684 (X.action σ) n a a') : AuxNs3684 (X.action σ⁻¹) n a' a :=
  AuxNs3684.aux_lem_43 (by rw [← map_mul, inv_mul_cancel, map_one]; rfl) h

theorem aux_mem_lem_1015 (σ : Γ) (n₀ : n ≠ 0) (a' : auxDef_12653 (Fin g)) :
    ∃ a, AuxNs3684 (X.action σ) n a a' ∧ ∀ m : ℕ, m • a' ∈ X.lattice → m • a ∈ X.lattice :=
  (aux_lem_10226 σ⁻¹ n₀ a').imp fun _ h => ⟨by
    simpa only [inv_inv] using aux_lem_3974 h, fun _ => h.aux_mem_lem_30 n₀⟩

theorem aux_eq_lem_10131 {b b' : auxDef_12653 (Fin g)} (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (hb : n • b ∈ X.lattice)
    (h : AuxNs3684 (X.action σ) (2 * n) a a') (h' : AuxNs3684 (X.action σ) (2 * n) b b') :
    σ.1 (complexExpDef_7 (auxDef_2073 a b : ℚ)) = complexExpDef_7 (auxDef_2073 a' b' : ℚ) := by
  obtain ⟨m, m₀, e⟩ := X.pairing σ a b
  have n₁ : 2 * n ≠ 0 := by positivity
  have N₀ : 2 * n * m ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := aux_lem_10226 (X := X) σ N₀ a
  obtain ⟨y, hy⟩ := aux_lem_10226 (X := X) σ N₀ b
  rw [e x y (hx.mono N₀ (dvd_mul_left _ _)) (hy.mono N₀ (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.aux_lem_190 (hx.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨l', hl', rfl⟩ := h'.aux_lem_190 (hy.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨z₁, h₁⟩ := aux_eq_lem_5783 (h.aux_mem_lem_30 n₁ ha) hl'
  obtain ⟨z₂, h₂⟩ := aux_eq_lem_5783 hl (h'.aux_mem_lem_30 n₁ hb)
  obtain ⟨z₃, h₃⟩ := aux_eq_lem_5783 hl hl'
  refine eq_of_complex_lem_233 (z₁ + z₂ + 2 * n * n * z₃) ?_
  rw [aux_eq_lem_9292] at h₁
  rw [aux_eq_lem_7463] at h₂
  simp only [aux_eq_lem_6020, aux_eq_lem_12042, aux_eq_lem_9292, aux_eq_lem_7463, h₃]
  norm_cast
  push_cast
  linear_combination 2 * h₁ + 2 * h₂

end AuxNs3983

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g k q q' r n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (auxDef_12653 (Fin g))}
    {F F' F'' G G' : auxDef_5114 (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {σ τ : Γ} {a a' t t' : auxDef_12653 (Fin g)}

def auxDef_12758 (L : AddSubgroup (auxDef_12653 (Fin g))) (q : ℕ) (t : auxDef_12653 (Fin g)) : Prop :=
  ∀ l ∈ L, ∃ z : ℤ, q * auxDef_2073 t l = z

def matrixSubmoduleComplexDef_3 (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (auxDef_12653 (Fin g))) (q : ℕ) :
    Submodule ℂ (auxDef_5114 (Fin g) → ℂ) where
  carrier := {F | AuxNs3529 Ω L q F}
  add_mem' h h' := ⟨h.1.add h'.1, fun l hl => funext fun x =>
    (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (h.2 l hl) x) (congrFun (h'.2 l hl) x))⟩
  zero_mem' := ⟨⟨0, differentiable_const 0, fun _ => (mul_zero _).symm⟩, fun _ _ => funext fun _ =>
    mul_zero _⟩
  smul_mem' c _ h := ⟨h.1.smul c, fun l hl => funext fun x =>
    (mul_left_comm _ _ _).trans (congrArg (c * ·) (congrFun (h.2 l hl) x))⟩

theorem AuxNs3529.mul (h : AuxNs3529 Ω L q F) (h' : AuxNs3529 Ω L q' G) :
    AuxNs3529 Ω L (q + q') (F * G) := by
  obtain ⟨⟨f, hf, e⟩, p⟩ := h
  obtain ⟨⟨f', hf', e'⟩, p'⟩ := h'
  refine ⟨⟨f * f', hf.mul hf', fun x => ?_⟩, fun l hl => funext fun x => ?_⟩
  · simp only [Pi.mul_apply, e, e', Nat.cast_add, Complex.ofReal_add, add_mul, eq_of_complex_lem_1045]
    ring
  · rw [Pi.mul_apply, ← congrFun (p l hl) x, ← congrFun (p' l hl) x]
    simp only [aux_decl_655, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, eq_of_complex_lem_1045]
    ring

theorem AuxNs3529.aux_decl_183 (h_step_54887 : AuxNs628 Ω) (h : AuxNs3529 Ω L q F)
    (ht : auxDef_12758 L q t) :
    AuxNs3529 Ω L q (aux_decl_655 q (aux_sym_10426 t) F) := by
  refine ⟨h.1.aux_decl_655 h_step_54887 _, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  conv_rhs => rw [← h.2 l hl]
  rw [eq_of_complex_lem_118, eq_of_complex_lem_118, add_comm,
    aux_eq_lem_6804, aux_eq_lem_6804, aux_eq_lem_15781 l]
  refine congrArg (· • _) (eq_of_complex_lem_233 z ?_)
  have : (q : ℂ) * (auxDef_2073 t l : ℚ) = z := by exact_mod_cast hz
  push_cast
  linear_combination 2 * this

theorem aux_eq_zero_lem_960 (h_step_37430 : AuxNs628 Ω) {c : ℝ} (h : AuxNs4011 Ω c F)
    (z : ∀ a, F (aux_sym_10426 a) = 0) : F = 0 := by
  exact h.continuous_lem_6.ext_on aux_lem_19598 continuous_zero fun x hx =>
    (aux_eq_lem_14071 hx).elim fun a e => e ▸ z a

theorem aux_ne_zero_lem_674 (h_step_54887 : AuxNs628 Ω) (r₀ : r ≠ 0) (t : auxDef_12653 (Fin g)) :
    aux_sym_167 Ω r t ≠ 0 := by
  refine fun e => h_step_54887.aux_ne_zero_lem_116 (funext fun x => ?_)
  have := congrFun e ((r : ℝ)⁻¹ • (x - aux_sym_10426 t))
  rw [aux_sym_167, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀), aux_decl_655, sub_add_cancel] at this
  exact (mul_eq_zero.1 this).resolve_left (ne_zero_of_complex_lem_14 _)

theorem aux_lem_1884 {c : ℝ} (h : AuxNs4011 Ω c F) (s : ℝ) :
    AuxNs4011 Ω (s ^ 2 * c) fun x => F (s • x) := by
  obtain ⟨f, hf, e⟩ := h
  have cast (v : Fin g → ℝ) : complexDef_592 (s • v) = (s : ℂ) • complexDef_592 v :=
    funext fun i => by simp [complexDef_592]
  refine ⟨fun z => f ((s : ℂ) • z), by fun_prop, fun x => ?_⟩
  have p : matrixComplexDef_131 Ω (s • x) = (s : ℂ) • matrixComplexDef_131 Ω x := by
    simp only [matrixComplexDef_131, Prod.smul_fst, Prod.smul_snd, cast, mulVec_smul, smul_add]
  simp only [e, p, Prod.smul_fst, cast, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem eq_of_complex_lem_1029 (c s : ℝ) (b : auxDef_5114 (Fin g)) (F : auxDef_5114 (Fin g) → ℂ) :
    (aux_decl_655 (s ^ 2 * c) b fun x => F (s • x)) = fun x =>
      aux_decl_655 c (s • b) F (s • x) := by
  funext x
  rw [aux_decl_655, aux_decl_655, smul_add, aux_eq_lem_8181, aux_eq_lem_14144]
  congr 2
  push_cast
  ring

private theorem eq_of_complex_lem_234 (a : auxDef_12653 (Fin g)) (G : auxDef_5114 (Fin g) → ℂ) :
    (aux_decl_655 (r ^ 2 : ℕ) (aux_sym_10426 a) fun x => G ((r : ℝ) • x)) = fun x =>
      aux_decl_655 1 (aux_sym_10426 (r • a)) G ((r : ℝ) • x) := by
  rw [aux_eq_lem_14763, ← eq_of_complex_lem_1029, mul_one, Nat.cast_pow]

private theorem aux_eq_lem_3772 (r₀ : r ≠ 0) (h : AuxNs4011 Ω (r ^ 2 : ℕ) F) :
    ∃ G, AuxNs4011 Ω 1 G ∧ F = fun x => G ((r : ℝ) • x) := by
  have z : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨fun x => F ((r : ℝ)⁻¹ • x), ?_, funext fun x => congrArg F (inv_smul_smul₀ z x).symm⟩
  simpa [z] using aux_lem_1884 h (r : ℝ)⁻¹

private theorem aux_eq_lem_6339 (r₀ : r ≠ 0) (h : (fun x => F ((r : ℝ) • x)) = fun x =>
    G ((r : ℝ) • x)) :
    F = G :=
  funext fun x => by
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)] using congrFun h ((r : ℝ)⁻¹ • x)

theorem aux_lem_17398 (a t : auxDef_12653 (Fin g)) :
    aux_decl_655 (r ^ 2 : ℕ) (aux_sym_10426 a) (aux_sym_167 Ω r t) =
    complexExpDef_7 (auxDef_2073 t (r • a) : ℚ) • aux_sym_167 Ω r (r • a + t) := by
  refine (eq_of_complex_lem_234 a _).trans (funext fun x => ?_)
  simp [eq_of_complex_lem_118, aux_eq_lem_6804, aux_sym_167, aux_eq_lem_8864]

theorem complex_eq_lem_74 (h_step_54887 : AuxNs628 Ω) (r₀ : r ≠ 0) (h : AuxNs4011 Ω
    (r ^ 2 : ℕ) F) (e : ∀ a, r • a ∈ auxDef_6338 _ →
    aux_decl_655 (r ^ 2 : ℕ) (aux_sym_10426 a) F = complexExpDef_7 ((r • a).1 ⬝ᵥ (r • a).2 : ℚ) • F) :
      ∃ d : ℂ, F = d • aux_sym_167 Ω r 0 := by
  obtain ⟨G, hG, rfl⟩ := aux_eq_lem_3772 r₀ h
  refine (h_step_54887.complex_eq_lem_665 hG fun l => aux_eq_lem_6339 r₀ ?_).imp fun d hd =>
    funext fun x => by
    simp [hd, aux_sym_167, aux_decl_655, aux_eq_zero_lem_1114, auxDef_850, complexExpDef_7]
  have := e ((r : ℚ)⁻¹ • auxDef_9362 l) ((aux_eq_lem_4417 r₀ _).symm ▸ aux_mem_lem_1041 l)
  rw [eq_of_complex_lem_234, aux_eq_lem_4417 r₀, aux_eq_lem_2621] at this
  rw [this, ← aux_eq_lem_11303]
  exact congrArg (complexExpDef_7 · • _) (by simp [auxDef_9362, dotProduct])

theorem aux_lem_25981 (h_step_54887 : AuxNs628 Ω) (ha : r • a ∈ auxDef_6338 _)
    (t : auxDef_12653 (Fin g)) : aux_decl_655 (r ^ 2 : ℕ) (aux_sym_10426 a) (aux_sym_167 Ω r t) =
    complexExpDef_7 ((r • a).1 ⬝ᵥ (r • a).2 + 2 * auxDef_2073 t (r • a) : ℚ) • aux_sym_167 Ω r t := by
  obtain ⟨l, hl⟩ := aux_iff_lem_994.1 ha
  have := eq_of_complex_lem_118 1 (aux_sym_10426 t) (aux_sym_10426 (auxDef_9362 l))
    (matrixComplexDef_110 Ω)
  rw [aux_eq_lem_2621, h_step_54887.complex_eq_lem_72, ← aux_eq_lem_2621,
    eq_of_complex_lem_14, ← aux_eq_lem_11303, add_comm, ← aux_eq_lem_8864,
    aux_eq_lem_6804, aux_eq_lem_15781] at this
  rw [aux_lem_17398, hl]
  funext x
  have e := congrFun this ((r : ℝ) • x)
  simp only [Pi.smul_apply, smul_eq_mul, aux_sym_167] at e ⊢
  rw [Rat.cast_add, eq_of_complex_lem_1045, show (((auxDef_9362 l).1 ⬝ᵥ (auxDef_9362 l).2 : ℚ) : ℂ) =
    (l.1 ⬝ᵥ l.2 : ℤ) by
    simp [auxDef_9362, dotProduct], mul_right_comm, e, mul_right_comm, ← eq_of_complex_lem_1045]
  congr 2
  push_cast
  ring

private theorem complex_eq_lem_195 (h_step_54887 : AuxNs628 Ω) (hr : Even r)
    (ha : a ∈ auxDef_6338 _) (t : auxDef_12653 (Fin g)) :
    aux_decl_655 (r ^ 2 : ℕ) (aux_sym_10426 a) (aux_sym_167 Ω r t) = complexExpDef_7
      ((2 * (r * auxDef_2073 t a : ℚ) : ℝ) : ℂ) • aux_sym_167 Ω r t := by
  rw [aux_lem_25981 h_step_54887 (nsmul_mem ha r), aux_eq_lem_7463]
  obtain ⟨l, rfl⟩ := aux_iff_lem_994.1 ha
  obtain ⟨s, rfl⟩ := hr
  refine congrArg (· • _) (eq_of_complex_lem_233 (2 * s ^ 2 * (l.1 ⬝ᵥ l.2)) ?_)
  have : (((auxDef_9362 l).1 ⬝ᵥ (auxDef_9362 l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by
    simp [auxDef_9362, dotProduct]
  rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul,
    Int.cast_mul, ← this]
  push_cast
  ring

namespace AuxNs3983

theorem aux_lem_9695 (hr : Even r) (ht : auxDef_12758 X.lattice r t) :
    AuxNs3529 X.Ω X.lattice (r ^ 2) (aux_sym_167 X.Ω r t) := by
  have := aux_lem_1884 (X.aux_sym_5808.aux_lem_17611.aux_decl_655 X.aux_sym_5808
    (aux_sym_10426 t)) r
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  rw [complex_eq_lem_195 X.aux_sym_5808 hr (X.le hl), hz, eq_of_complex_lem_233 (t := 0) z (by simp)]
  simp [complexExpDef_7]

private theorem aux_eq_lem_15134 (r₀ : r ≠ 0) (h : AuxNs3529 X.Ω X.lattice (r ^ 2) fun x =>
    G ((r : ℝ) • x)) (l) :
    aux_decl_655 1 (((r * k : ℕ) : ℝ) • aux_sym_1429 l) G = G := aux_eq_lem_6339 r₀ (by
  rw [← h.2 _ (X.exponent _ (aux_mem_lem_1041 l)), eq_of_complex_lem_234, smul_smul, aux_eq_lem_14763,
    aux_eq_lem_2621])

theorem sum_lem_116 (r₀ : r ≠ 0) (hr : Even r) (h : AuxNs3529 X.Ω X.lattice (r ^ 2) F) :
    ∃ c : auxDef_246 (Fin g) (r * k) → ℂ, (∀ b, ¬ auxDef_12758 X.lattice r (auxDef_8180 b) →
      c b = 0) ∧
      F = ∑ b, c b • aux_sym_167 X.Ω r (auxDef_8180 b) ∧ ∀ b,
        ∃ u : auxDef_246 (Fin g) (r * k) → ℚ, ((r * k) ^ (2 * g) : ℕ) • c b •
        aux_sym_167 X.Ω r (auxDef_8180 b) = ∑ l,
          complexExpDef_7 (u l) • aux_decl_655 (r ^ 2 : ℕ) (aux_sym_10426 (k • auxDef_8180 l)) F := by
  obtain ⟨G, hG, rfl⟩ := aux_eq_lem_3772 r₀ h.1
  have := NeZero.mk (mul_ne_zero r₀ X.ne_zero)
  choose c hc using complex_eq_lem_600 X.aux_sym_5808 (hr.mul_right k) hG (aux_eq_lem_15134 r₀ h)
  have card : Fintype.card (auxDef_246 (Fin g) (r * k)) = (r * k) ^ (2 * g) := by
    simp [two_mul, pow_add]
  have z : (((r * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  have vector (l : auxDef_246 (Fin g) (r * k)) :
    r • k • auxDef_8180 l = auxDef_9362 (auxDef_12637 l) := aux_injective_lem_113 (by
    rw [smul_smul, aux_eq_lem_14763, aux_eq_lem_7785,
      aux_eq_lem_14743, smul_inv_smul₀ (NeZero.ne _), aux_eq_lem_2621])
  have part (b) :
    ∃ u : auxDef_246 (Fin g) (r * k) → ℚ, c b • aux_sym_167 X.Ω r (auxDef_8180 b) =
      ∑ l, complexExpDef_7 (u l) • aux_decl_655 (r ^ 2 : ℕ) (aux_sym_10426 (k • auxDef_8180 l))
        fun x => G ((r : ℝ) • x) := by
    refine ⟨fun l => -2 * auxDef_2073 (auxDef_8180 b) (auxDef_9362 (auxDef_12637 l)) +
      ((auxDef_12637 l).1 ⬝ᵥ (auxDef_12637 l).2 : ℤ), funext fun x =>
      (aux_eq_lem_7785 b ▸ congrFun (hc b).symm ((r : ℝ) • x) :).trans ?_⟩
    simp only [aux_sym_4475, complexDef_20, eq_of_complex_lem_234, vector, ← aux_eq_lem_2621,
      ← aux_eq_lem_7785, aux_eq_lem_6804, Finset.sum_apply,
      Pi.smul_apply,
      smul_eq_mul, Rat.cast_add, eq_of_complex_lem_1045, Rat.cast_intCast, aux_eq_lem_11303, mul_assoc]
    simp
  refine ⟨fun b => (((r * k) ^ (2 * g) : ℕ) : ℂ)⁻¹ * c b, fun b nd =>
    mul_eq_zero_of_right _ (by_contra fun c₀ =>
    nd fun l hl => ?_), funext fun x => ?_, fun b => (part b).imp fun u e => ?_⟩
  · obtain ⟨u, e⟩ := part b
    have m : aux_sym_167 X.Ω r (auxDef_8180 b) ∈ matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2) :=
      (Submodule.smul_mem_iff _ c₀).1
      (e ▸ Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (h.aux_decl_183 X.aux_sym_5808 fun y hy => by
        obtain ⟨z, hz⟩ := AuxNs4304.aux_eq_lem_5783 (aux_mem_lem_1041 (auxDef_12637 a)) (X.le hy)
        exact ⟨r * z, by rw [Int.cast_mul, ← hz, ← vector, aux_eq_lem_9292 r]; push_cast; ring⟩))
    obtain ⟨w, hw⟩ :=
      eq_of_complex_lem_823 (smul_left_injective ℂ (aux_ne_zero_lem_674 X.aux_sym_5808 r₀
      (auxDef_8180 b))
      (((complex_eq_lem_195 X.aux_sym_5808 hr (X.le hl) _).symm.trans (m.2 l hl)).trans
        (one_smul _ _).symm))
    exact ⟨w, by exact_mod_cast hw⟩
  · have := congrFun (complex_card_eq_lem_17 (m := r * k) (F := G)) ((r : ℝ) • x)
    simp only [hc, card, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aux_sym_167,
      aux_eq_lem_7785, mul_assoc, ← Finset.mul_sum, this,
      inv_mul_cancel_left₀ z]
  · rw [← e, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ z]

theorem aux_eq_zero_lem_1783 (r₀ : r ≠ 0) (hr : Even r) (h : AuxNs3529 X.Ω X.lattice (r ^ 2) F)
    (z : ∀ a, (r ^ 2 * k ^ 2) • a ∈ X.lattice → F (aux_sym_10426 a) = 0) : F = 0 := by
  obtain ⟨G, hG, rfl⟩ := aux_eq_lem_3772 r₀ h.1
  have m₀ := mul_ne_zero r₀ X.ne_zero
  obtain rfl : G = 0 := by_contra fun G₀ => by
    obtain ⟨l, hl⟩ :=
      AuxNs6166.aux_ne_zero_lem_225 (k := 1) ⟨by simpa using hG, by simpa using aux_eq_lem_15134 r₀ h⟩
      X.aux_sym_5808 (hr.mul_right k) m₀ (by simp) G₀
    have := z ((r : ℚ)⁻¹ • ((r * k : ℕ) : ℚ)⁻¹ • auxDef_9362 l) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k * r) by
        ring, mul_smul, mul_smul, aux_eq_lem_4417 r₀, aux_eq_lem_4417 m₀]
      exact X.exponent _ (aux_mem_lem_1041 l))
    beta_reduce at this
    rw [← aux_eq_lem_14763, aux_eq_lem_4417 r₀, aux_eq_lem_10400, aux_eq_lem_2621, Rat.cast_inv,
      Rat.cast_natCast] at this
    exact hl this
  rfl

end AuxNs3983

end AuxNs4304

end
