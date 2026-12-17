import Proofs.Matrix.MatrixSubgroupComplexEq3
import Proofs.Matrix.MatrixComplexFinsetDefs

namespace AuxNs4304

open AuxNs2092.K aux_sym_1701 Matrix

variable {g k q q' r n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (aux_sym_9092 (Fin g))} {F F' F'' G G' : V (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {σ τ : Γ} {a a' t t' : aux_sym_9092 (Fin g)}

def auxDef_12758 (L : AddSubgroup (aux_sym_9092 (Fin g))) (q : ℕ) (t : aux_sym_9092 (Fin g)) : Prop := ∀ l ∈ L, ∃ z : ℤ, q * aux_sym_4960 t l = z

def matrixSubmoduleComplexDef_3 (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (aux_sym_9092 (Fin g))) (q : ℕ) : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | AuxNs3529 Ω L q F}
  add_mem' h h' := ⟨h.1.add h'.1, fun l hl => funext fun x =>
    (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (h.2 l hl) x) (congrFun (h'.2 l hl) x))⟩
  zero_mem' := ⟨⟨0, differentiable_const 0, fun _ => (mul_zero _).symm⟩, fun _ _ => funext fun _ => mul_zero _⟩
  smul_mem' c _ h := ⟨h.1.smul c, fun l hl => funext fun x =>
    (mul_left_comm _ _ _).trans (congrArg (c * ·) (congrFun (h.2 l hl) x))⟩

theorem AuxNs3529.mul (h : AuxNs3529 Ω L q F) (h' : AuxNs3529 Ω L q' G) : AuxNs3529 Ω L (q + q') (F * G) := by
  obtain ⟨⟨f, hf, e⟩, p⟩ := h
  obtain ⟨⟨f', hf', e'⟩, p'⟩ := h'
  refine ⟨⟨f * f', hf.mul hf', fun x => ?_⟩, fun l hl => funext fun x => ?_⟩
  · simp only [Pi.mul_apply, e, e', Nat.cast_add, Complex.ofReal_add, add_mul, aux_sym_6445.aux_lem_32162]
    ring
  · rw [Pi.mul_apply, ← congrFun (p l hl) x, ← congrFun (p' l hl) x]
    simp only [aux_sym_79, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, aux_sym_6445.aux_lem_32162]
    ring

theorem AuxNs3529.aux_decl_183 (h_step_54887 : aux_sym_4990 Ω) (h : AuxNs3529 Ω L q F) (ht : auxDef_12758 L q t) :
    AuxNs3529 Ω L q (aux_sym_79 q (aux_sym_152 t) F) := by
  refine ⟨h.1.aux_sym_79 h_step_54887 _, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  conv_rhs => rw [← h.2 l hl]
  rw [eq_of_complex_lem_1000, eq_of_complex_lem_1000, add_comm, aux_sym_6777, aux_sym_6777, aux_eq_lem_15781 l]
  refine congrArg (· • _) (aux_sym_6445.eq_of_complex_lem_13 z ?_)
  have : (q : ℂ) * (aux_sym_4960 t l : ℚ) = z := by exact_mod_cast hz
  push_cast
  linear_combination 2 * this

theorem aux_eq_zero_lem_960 (h_step_54887 : aux_sym_4990 Ω) {c : ℝ} (h : aux_sym_8435 Ω c F) (z : ∀ a, F (aux_sym_152 a) = 0) : F = 0 := by
  exact h.continuous_lem_6.ext_on aux_lem_20540 continuous_zero fun x hx => (aux_eq_lem_14071 hx).elim fun a e => e ▸ z a

theorem aux_ne_zero_lem_674 (h_step_54887 : aux_sym_4990 Ω) (r₀ : r ≠ 0) (t : aux_sym_9092 (Fin g)) : aux_sym_167 Ω r t ≠ 0 := by
  refine fun e => h_step_54887.aux_ne_zero_lem_255 (funext fun x => ?_)
  have := congrFun e ((r : ℝ)⁻¹ • (x - aux_sym_152 t))
  rw [aux_sym_167, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀), aux_sym_79, sub_add_cancel] at this
  exact (mul_eq_zero.1 this).resolve_left (ne_zero_of_complex_lem_37 _)

theorem aux_lem_1884 {c : ℝ} (h : aux_sym_8435 Ω c F) (s : ℝ) : aux_sym_8435 Ω (s ^ 2 * c) fun x => F (s • x) := by
  obtain ⟨f, hf, e⟩ := h
  have cast (v : Fin g → ℝ) : aux_sym_822 (s • v) = (s : ℂ) • aux_sym_822 v := funext fun i => by simp [aux_sym_822]
  refine ⟨fun z => f ((s : ℂ) • z), by fun_prop, fun x => ?_⟩
  have p : aux_sym_5201 Ω (s • x) = (s : ℂ) • aux_sym_5201 Ω x := by simp only [aux_sym_5201, Prod.smul_fst, Prod.smul_snd, cast, mulVec_smul, smul_add]
  simp only [e, p, Prod.smul_fst, cast, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem eq_of_complex_lem_800 (c s : ℝ) (b : V (Fin g)) (F : V (Fin g) → ℂ) :
    (aux_sym_79 (s ^ 2 * c) b fun x => F (s • x)) = fun x => aux_sym_79 c (s • b) F (s • x) := by
  funext x
  rw [aux_sym_79, aux_sym_79, smul_add, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_9227]
  congr 2
  push_cast
  ring

theorem eq_of_complex_lem_1004 (a : aux_sym_9092 (Fin g)) (G : V (Fin g) → ℂ) :
    (aux_sym_79 (r ^ 2 : ℕ) (aux_sym_152 a) fun x => G ((r : ℝ) • x)) = fun x => aux_sym_79 1 (aux_sym_152 (r • a)) G ((r : ℝ) • x) := by
  rw [aux_eq_lem_14763, ← eq_of_complex_lem_800, mul_one, Nat.cast_pow]

theorem aux_eq_lem_3772 (r₀ : r ≠ 0) (h : aux_sym_8435 Ω (r ^ 2 : ℕ) F) : ∃ G, aux_sym_8435 Ω 1 G ∧ F = fun x => G ((r : ℝ) • x) := by
  have z : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨fun x => F ((r : ℝ)⁻¹ • x), ?_, funext fun x => congrArg F (inv_smul_smul₀ z x).symm⟩
  simpa [z] using aux_lem_1884 h (r : ℝ)⁻¹

theorem aux_eq_lem_6339 (r₀ : r ≠ 0) (h : (fun x => F ((r : ℝ) • x)) = fun x => G ((r : ℝ) • x)) : F = G :=
  funext fun x => by simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)] using congrFun h ((r : ℝ)⁻¹ • x)

theorem aux_lem_8204 (a t : aux_sym_9092 (Fin g)) : aux_sym_79 (r ^ 2 : ℕ) (aux_sym_152 a) (aux_sym_167 Ω r t) =
    ex (aux_sym_4960 t (r • a) : ℚ) • aux_sym_167 Ω r (r • a + t) := by
  refine (eq_of_complex_lem_1004 a _).trans (funext fun x => ?_)
  simp [eq_of_complex_lem_1000, aux_sym_6777, aux_sym_167, aux_eq_lem_8864]

theorem complex_eq_lem_74 (h_step_54887 : aux_sym_4990 Ω) (r₀ : r ≠ 0) (h : aux_sym_8435 Ω (r ^ 2 : ℕ) F) (e : ∀ a, r • a ∈ AuxStruct291 _ →
    aux_sym_79 (r ^ 2 : ℕ) (aux_sym_152 a) F = ex ((r • a).1 ⬝ᵥ (r • a).2 : ℚ) • F) : ∃ d : ℂ, F = d • aux_sym_167 Ω r 0 := by
  obtain ⟨G, hG, rfl⟩ := aux_eq_lem_3772 r₀ h
  refine (h_step_54887.aux_lem_392 hG fun l => aux_eq_lem_6339 r₀ ?_).imp fun d hd => funext fun x => by
    simp [hd, aux_sym_167, aux_sym_79, aux_eq_zero_lem_1114, sym, ex]
  have := e ((r : ℚ)⁻¹ • auxDef_9362 l) ((aux_eq_lem_4417 r₀ _).symm ▸ aux_mem_lem_1041 l)
  rw [eq_of_complex_lem_1004, aux_eq_lem_4417 r₀, aux_eq_lem_2621] at this
  rw [this, ← aux_sym_6445.aux_lem_5761]
  exact congrArg (ex · • _) (by simp [auxDef_9362, dotProduct])

theorem aux_lem_2483 (h_step_54887 : aux_sym_4990 Ω) (ha : r • a ∈ AuxStruct291 _) (t : aux_sym_9092 (Fin g)) : aux_sym_79 (r ^ 2 : ℕ) (aux_sym_152 a) (aux_sym_167 Ω r t) =
    ex ((r • a).1 ⬝ᵥ (r • a).2 + 2 * aux_sym_4960 t (r • a) : ℚ) • aux_sym_167 Ω r t := by
  obtain ⟨l, hl⟩ := aux_iff_lem_994.1 ha
  have := eq_of_complex_lem_1000 1 (aux_sym_152 t) (aux_sym_152 (auxDef_9362 l)) (aux_sym_4578 Ω)
  rw [aux_eq_lem_2621, h_step_54887.complex_eq_lem_402, ← aux_eq_lem_2621, aux_sym_6445.aux_eq_lem_401, ← aux_sym_6445.aux_lem_5761, add_comm, ← aux_eq_lem_8864, aux_sym_6777, aux_eq_lem_15781] at this
  rw [aux_lem_8204, hl]
  funext x
  have e := congrFun this ((r : ℝ) • x)
  simp only [Pi.smul_apply, smul_eq_mul, aux_sym_167] at e ⊢
  rw [Rat.cast_add, aux_sym_6445.aux_lem_32162, show (((auxDef_9362 l).1 ⬝ᵥ (auxDef_9362 l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) by
    simp [auxDef_9362, dotProduct], mul_right_comm, e, mul_right_comm, ← aux_sym_6445.aux_lem_32162]
  congr 2
  push_cast
  ring

theorem complex_eq_lem_400 (h_step_54887 : aux_sym_4990 Ω) (hr : Even r) (ha : a ∈ AuxStruct291 _) (t : aux_sym_9092 (Fin g)) :
    aux_sym_79 (r ^ 2 : ℕ) (aux_sym_152 a) (aux_sym_167 Ω r t) = ex ((2 * (r * aux_sym_4960 t a : ℚ) : ℝ) : ℂ) • aux_sym_167 Ω r t := by
  rw [aux_lem_2483 h_step_54887 (nsmul_mem ha r), aux_eq_lem_7463]
  obtain ⟨l, rfl⟩ := aux_iff_lem_994.1 ha
  obtain ⟨s, rfl⟩ := hr
  refine congrArg (· • _) (aux_sym_6445.eq_of_complex_lem_13 (2 * s ^ 2 * (l.1 ⬝ᵥ l.2)) ?_)
  have : (((auxDef_9362 l).1 ⬝ᵥ (auxDef_9362 l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by simp [auxDef_9362, dotProduct]
  rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, ← this]
  push_cast
  ring

namespace AuxNs3983

theorem aux_lem_9695 (hr : Even r) (ht : auxDef_12758 X.lattice r t) :
    AuxNs3529 X.Ω X.lattice (r ^ 2) (aux_sym_167 X.Ω r t) := by
  have := aux_lem_1884 (X.aux_sym_5808.aux_sym_5811.aux_sym_79 X.aux_sym_5808 (aux_sym_152 t)) r
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  rw [complex_eq_lem_400 X.aux_sym_5808 hr (X.le hl), hz, aux_sym_6445.eq_of_complex_lem_13 (t := 0) z (by simp)]
  simp [ex]

theorem aux_eq_lem_15134 (r₀ : r ≠ 0) (h : AuxNs3529 X.Ω X.lattice (r ^ 2) fun x => G ((r : ℝ) • x)) (l) :
    aux_sym_79 1 (((r * k : ℕ) : ℝ) • aux_sym_5846 l) G = G := aux_eq_lem_6339 r₀ (by
  rw [← h.2 _ (X.exponent _ (aux_mem_lem_1041 l)), eq_of_complex_lem_1004, smul_smul, aux_eq_lem_14763, aux_eq_lem_2621])

theorem sum_lem_116 (r₀ : r ≠ 0) (hr : Even r) (h : AuxNs3529 X.Ω X.lattice (r ^ 2) F) :
    ∃ c : aux_sym_6119 (Fin g) (r * k) → ℂ, (∀ b, ¬ auxDef_12758 X.lattice r (aux_sym_9366 b) → c b = 0) ∧
      F = ∑ b, c b • aux_sym_167 X.Ω r (aux_sym_9366 b) ∧ ∀ b, ∃ u : aux_sym_6119 (Fin g) (r * k) → ℚ, ((r * k) ^ (2 * g) : ℕ) • c b •
        aux_sym_167 X.Ω r (aux_sym_9366 b) = ∑ l, ex (u l) • aux_sym_79 (r ^ 2 : ℕ) (aux_sym_152 (k • aux_sym_9366 l)) F := by
  obtain ⟨G, hG, rfl⟩ := aux_eq_lem_3772 r₀ h.1
  have := NeZero.mk (mul_ne_zero r₀ X.ne_zero)
  choose c hc using aux_sym_6445.aux_sym_5281 X.aux_sym_5808 (hr.mul_right k) hG (aux_eq_lem_15134 r₀ h)
  have card : Fintype.card (aux_sym_6119 (Fin g) (r * k)) = (r * k) ^ (2 * g) := by simp [two_mul, pow_add]
  have z : (((r * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  have vector (l : aux_sym_6119 (Fin g) (r * k)) : r • k • aux_sym_9366 l = auxDef_9362 (aux_sym_6445.up l) := aux_injective_lem_113 (by
    rw [smul_smul, aux_eq_lem_14763, aux_sym_5661, aux_sym_6445.aux_sym_10726, smul_inv_smul₀ (NeZero.ne _), aux_eq_lem_2621])
  have part (b) : ∃ u : aux_sym_6119 (Fin g) (r * k) → ℚ, c b • aux_sym_167 X.Ω r (aux_sym_9366 b) =
      ∑ l, ex (u l) • aux_sym_79 (r ^ 2 : ℕ) (aux_sym_152 (k • aux_sym_9366 l)) fun x => G ((r : ℝ) • x) := by
    refine ⟨fun l => -2 * aux_sym_4960 (aux_sym_9366 b) (auxDef_9362 (aux_sym_6445.up l)) + ((aux_sym_6445.up l).1 ⬝ᵥ (aux_sym_6445.up l).2 : ℤ), funext fun x =>
      (aux_sym_5661 b ▸ congrFun (hc b).symm ((r : ℝ) • x) :).trans ?_⟩
    simp only [aux_sym_6445.P, aux_sym_6445.S, eq_of_complex_lem_1004, vector, ← aux_eq_lem_2621, ← aux_sym_5661, aux_sym_6777, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Rat.cast_add, aux_sym_6445.aux_lem_32162, Rat.cast_intCast, aux_sym_6445.aux_lem_5761, mul_assoc]
    simp
  refine ⟨fun b => (((r * k) ^ (2 * g) : ℕ) : ℂ)⁻¹ * c b, fun b nd => mul_eq_zero_of_right _ (by_contra fun c₀ =>
    nd fun l hl => ?_), funext fun x => ?_, fun b => (part b).imp fun u e => ?_⟩
  · obtain ⟨u, e⟩ := part b
    have m : aux_sym_167 X.Ω r (aux_sym_9366 b) ∈ matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2) := (Submodule.smul_mem_iff _ c₀).1
      (e ▸ Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (h.aux_decl_183 X.aux_sym_5808 fun y hy => by
        obtain ⟨z, hz⟩ := AuxNs4304.aux_eq_lem_5783 (aux_mem_lem_1041 (aux_sym_6445.up a)) (X.le hy)
        exact ⟨r * z, by rw [Int.cast_mul, ← hz, ← vector, aux_eq_lem_9292 r]; push_cast; ring⟩))
    obtain ⟨w, hw⟩ := eq_of_complex_lem_481 (smul_left_injective ℂ (aux_ne_zero_lem_674 X.aux_sym_5808 r₀ (aux_sym_9366 b))
      (((complex_eq_lem_400 X.aux_sym_5808 hr (X.le hl) _).symm.trans (m.2 l hl)).trans (one_smul _ _).symm))
    exact ⟨w, by exact_mod_cast hw⟩
  · have := congrFun (aux_sym_6445.complex_card_eq_lem_9 (m := r * k) (F := G)) ((r : ℝ) • x)
    simp only [hc, card, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aux_sym_167, aux_sym_5661, mul_assoc, ← Finset.mul_sum, this,
      inv_mul_cancel_left₀ z]
  · rw [← e, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ z]

theorem aux_eq_zero_lem_1783 (r₀ : r ≠ 0) (hr : Even r) (h : AuxNs3529 X.Ω X.lattice (r ^ 2) F)
    (z : ∀ a, (r ^ 2 * k ^ 2) • a ∈ X.lattice → F (aux_sym_152 a) = 0) : F = 0 := by
  obtain ⟨G, hG, rfl⟩ := aux_eq_lem_3772 r₀ h.1
  have m₀ := mul_ne_zero r₀ X.ne_zero
  obtain rfl : G = 0 := by_contra fun G₀ => by
    obtain ⟨l, hl⟩ := AuxNs6166.aux_ne_zero_lem_225 (k := 1) ⟨by simpa using hG, by simpa using aux_eq_lem_15134 r₀ h⟩
      X.aux_sym_5808 (hr.mul_right k) m₀ (by simp) G₀
    have := z ((r : ℚ)⁻¹ • ((r * k : ℕ) : ℚ)⁻¹ • auxDef_9362 l) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k * r) by ring, mul_smul, mul_smul, aux_eq_lem_4417 r₀, aux_eq_lem_4417 m₀]
      exact X.exponent _ (aux_mem_lem_1041 l))
    beta_reduce at this
    rw [← aux_eq_lem_14763, aux_eq_lem_4417 r₀, aux_eq_lem_10400, aux_eq_lem_2621, Rat.cast_inv, Rat.cast_natCast] at this
    exact hl this
  rfl

end AuxNs3983

end AuxNs4304
