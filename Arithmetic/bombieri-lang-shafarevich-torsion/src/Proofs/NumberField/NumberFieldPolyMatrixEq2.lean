import Proofs.NumberField.NumberFieldMvpolyPolyDefs3
import Proofs.NumberField.NumberFieldMatrixFinrankExists4

namespace AuxNs4304.AuxNs108

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module AuxNs3983 AuxNs98 aux_sym_5167.aux_sym_6953.AuxNs108
open scoped Polynomial AlgebraicGeometry

namespace NumberFieldPolyNs5

open AuxNs2092.K.aux_sym_6445

open private complex_sum_exists_lem_2 complex_sum_eq_lem_16 aux_ne_zero_lem_102 from Proofs.NumberField.NumberFieldMatrixFinrankExists4

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem eq_of_ring_hom_complex_lem_41 {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (φ : F →+* ℂ) {u : ℂ} (hu : IsOfFinOrder u) :
    ∃ ζ : F, IsIntegral ℤ ζ ∧ φ ζ = u := by
  obtain ⟨n, n₀, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
  have : NeZero n := ⟨n₀.ne'⟩
  have : NeZero (n : F) := ⟨Nat.cast_ne_zero.2 n₀.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n F)
    (Polynomial.degree_cyclotomic_pos n F n₀).ne'
  have hp : IsPrimitiveRoot z n := (Polynomial.isRoot_cyclotomic_iff).1 hz
  obtain ⟨i, -, hi⟩ := (hp.map_of_injective φ.injective).eq_pow_of_pow_eq_one hn
  refine ⟨z ^ i, IsIntegral.of_pow n₀ ?_, by rw [map_pow, hi]⟩
  rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  exact isIntegral_one

theorem finset_sum_eq_of_complex_lem_5 {δ ι R : Type} [Fintype δ] [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra R ℂ]
    (f : δ → ι) (X : δ → R) (F : ι → ℂ) :
    ∑ s, (∑ d ∈ Finset.univ.filter fun d => f d = s, X d) • F s = ∑ d, X d • F (f d) := by
  refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ f fun d => X d • F (f d))
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.1 hd).2]

noncomputable def aux_sym_8086 (g N : ℕ) : AddSubgroup (V (Fin g)) :=
  (AddMonoidHom.mk' (aux_decl_185 N) fun l l' => by rw [aux_decl_185, aux_lem_8507, smul_add, aux_decl_185, aux_decl_185]).range

theorem aux_lem_10371 (b : aux_sym_6119 (Fin g) N) : aux_sym_283 b ∈ aux_sym_8086 g N := ⟨up b, (aux_sym_10726 b).symm⟩

theorem aux_lem_11376 (N₀ : N ≠ 0) (hN : 4 ∣ N) (p : aux_sym_6119 (Fin g) 2) : (2 : ℝ)⁻¹ • aux_sym_283 p ∈ aux_sym_8086 g N := by
  obtain ⟨k, hk⟩ := hN
  refine ⟨(k : ℤ) • up p, ?_⟩
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
  rw [AddMonoidHom.mk'_apply, aux_decl_185, aux_eq_lem_10001, aux_sym_10726, smul_smul, smul_smul, hk]
  congr 1
  push_cast
  field_simp
  norm_num

theorem aux_sym_5236 (N₀ : N ≠ 0) (hN : 4 ∣ N) (p : aux_sym_6119 (Fin g) 2) : aux_sym_283 p ∈ aux_sym_8086 g N := by
  rw [show aux_sym_283 p = (2 : ℝ)⁻¹ • aux_sym_283 p + (2 : ℝ)⁻¹ • aux_sym_283 p by module]
  exact add_mem (aux_lem_11376 N₀ hN p) (aux_lem_11376 N₀ hN p)

theorem aux_sym_167 (h : aux_sym_4990 Ω) (N₀ : N ≠ 0) {β : V (Fin g)} (hβ : β ∈ aux_sym_8086 g N) :
    ∃ (u : ℂ) (r : aux_sym_6119 (Fin g) N), IsOfFinOrder u ∧ ∀ a, aux_sym_79 1 β (aux_sym_4578 Ω) a = u * aux_sym_296 N Ω a r :=
  hβ.elim fun l e => e ▸ complex_eq_lem_403 h N₀ l

theorem complex_sum_exists_lem (h : aux_sym_4990 Ω) : ∃ c : aux_sym_6119 (Fin g) 2 → ℚ, ∀ x y i j : V (Fin g),
    (2 : ℂ) ^ g * (aux_sym_79 1 i (aux_sym_4578 Ω) x ^ 2 * aux_sym_79 1 j (aux_sym_4578 Ω) y ^ 2) =
      ∑ b, ex (c b) * ex ((2 : ℤ) * sym (aux_sym_283 b) i) * (aux_sym_79 1 (i + j + aux_sym_283 b) (aux_sym_4578 Ω) (x + y) *
        aux_sym_79 1 (i - j + aux_sym_283 b) (aux_sym_4578 Ω) (x - y) * aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) 0 ^ 2) := by
  obtain ⟨c, hc⟩ := complex_sum_exists_lem_2 h
  refine ⟨c, fun x y i j => ?_⟩
  have e := hc ![x + y + (i + j), x - y + (i - j), 0, 0]
  have sum : x + y + (i + j) + (x - y + (i - j)) + 0 + 0 = (2 : ℝ) • (x + i) := by module
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val, sum,
    inv_smul_smul₀ (two_ne_zero (α := ℝ))] at e
  rw [show x + y + (i + j) - (x + i) = y + j by abel, show x - y + (i - j) - (x + i) = -(y + j) by abel,
    show (0 : V (Fin g)) - (x + i) = -(x + i) by abel, aux_eq_lem_15567, aux_eq_lem_15567] at e
  simp only [aux_sym_79, Complex.ofReal_one, one_mul]
  refine Eq.trans (b := ex (sym i x) * ex (sym i x) * (ex (sym j y) * ex (sym j y)) * _) ?_
    ((congrArg _ e).trans ?_)
  · ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have phase : ex (sym i x) * ex (sym i x) * (ex (sym j y) * ex (sym j y)) *
      ex (c b + sym (aux_sym_283 b) ((2 : ℝ) • (x + i))) = ex (c b) * ex ((2 : ℤ) * sym (aux_sym_283 b) i) *
        (ex (sym (i + j + aux_sym_283 b) (x + y)) * ex (sym (i - j + aux_sym_283 b) (x - y)) * ex (sym (aux_sym_283 b) 0) ^ 2) := by
    have minus (u v : V (Fin g)) : sym u (-v) = -sym u v := by rw [aux_eq_lem_2536, aux_eq_lem_16444, ← aux_eq_lem_2536, aux_eq_lem_2536]
    simp only [aux_eq_zero_lem_719, Complex.ofReal_zero, aux_eq_lem_5043, one_pow, mul_one, ← aux_lem_32162]
    congr 1
    simp only [sub_eq_add_neg, aux_eq_lem_12285, aux_eq_lem_11325, aux_eq_lem_16444, minus, aux_eq_lem_9227]
    push_cast
    ring
  rw [← mul_assoc, phase, zero_add, add_assoc (x + y), add_assoc (x - y)]
  ring

theorem complex_sum_ne_zero_lem_3 (h : aux_sym_4990 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : aux_sym_6119 (Fin g) N → aux_sym_6119 (Fin g) N,
    (∀ b, aux_sym_296 N Ω 0 (w b) ≠ 0) ∧ ∀ b : aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N, ∃ (u : aux_sym_6119 (Fin g) 2 → ℂ)
      (t : _ → (aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N) × aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧ ∀ x y,
      2 ^ g * (aux_sym_296 N Ω (x + y) b.1 * aux_sym_296 N Ω 0 (w b.1) * (aux_sym_296 N Ω (x - y) b.2 * aux_sym_296 N Ω 0 (w b.2))) =
        ∑ d, u d * (aux_sym_296 N Ω y (t d).1.1 * aux_sym_296 N Ω y (t d).1.2 *
          (aux_sym_296 N Ω x (t d).2.1 * aux_sym_296 N Ω x (t d).2.2)) := by
  have mem := aux_lem_10371 (g := g) (N := N)
  have aux_sym_8482 := aux_lem_11376 (g := g) N₀ hN
  have two := aux_sym_5236 (g := g) N₀ hN
  choose p hp using fun b : aux_sym_6119 (Fin g) N => aux_ne_zero_lem_102 h (aux_sym_283 b)
  choose v w aux_sym_6589 e using fun b => aux_sym_167 h N₀ (add_mem (mem b) (two (p b)))
  have null (b) : aux_sym_4578 Ω (aux_sym_283 b + aux_sym_283 (p b)) = v b * aux_sym_296 N Ω 0 (w b) := by simpa [aux_sym_79, sym, aux_eq_lem_5043] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (aux_sym_6589 b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := complex_sum_eq_lem_16 h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ aux_sym_8086 g N, aux_sym_283 b₁ + aux_sym_283 b₂ + (aux_sym_283 b₁ + aux_sym_283 (p b₁)) + (aux_sym_283 b₂ + aux_sym_283 (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (aux_sym_8482 (p b₁)) (aux_sym_8482 (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ aux_sym_8086 g N) (d : aux_sym_6119 (Fin g) 2) : β - σ + aux_sym_283 d ∈ aux_sym_8086 g N :=
    add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => aux_sym_167 h N₀ (shift (mem b₁) d)
  choose aux_sym_2424 r₂ f₂ e₂ using fun d => aux_sym_167 h N₀ (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => aux_sym_167 h N₀ (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => aux_sym_167 h N₀ (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  have rat {β} (hβ : β ∈ aux_sym_8086 g N) : IsRat β :=
    hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀) _⟩
  refine ⟨fun d => (v b₁)⁻¹ * (v b₂)⁻¹ * (ex (c d) * ex ((-2 : ℤ) * sym (aux_sym_283 d) σ)) * (u₁ d * aux_sym_2424 d * (u₃ d * u₄ d)),
    fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
      ((aux_lem_26483 (c d)).mul (aux_lem_21206 (aux_lem_7882 d) (rat hσ) (-2)))).mul
        (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))), fun x y => mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← aux_eq_lem_13289 h] at key
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

theorem complex_sum_exists_lem_3 (h : aux_sym_4990 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) (t : aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N) :
    ∃ (v : aux_sym_6119 (Fin g) 2 → ℂ) (r : aux_sym_6119 (Fin g) 2 → (aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N) × aux_sym_6119 (Fin g) N),
      (∀ d, IsOfFinOrder (v d)) ∧ ∀ x y, 2 ^ g * (aux_sym_296 N Ω x t.1 ^ 2 * aux_sym_296 N Ω y t.2 ^ 2) =
        ∑ d, v d * (aux_sym_296 N Ω (x + y) (r d).1.1 * aux_sym_296 N Ω (x - y) (r d).1.2 * aux_sym_296 N Ω 0 (r d).2 ^ 2) := by
  obtain ⟨c, hc⟩ := complex_sum_exists_lem h
  have two := aux_sym_5236 (g := g) N₀ hN
  choose u₁ r₁ f₁ e₁ using fun d => aux_sym_167 h N₀ (add_mem (add_mem (aux_lem_10371 t.1) (aux_lem_10371 t.2)) (two d))
  choose aux_sym_2424 r₂ f₂ e₂ using fun d => aux_sym_167 h N₀ (add_mem (sub_mem (aux_lem_10371 t.1) (aux_lem_10371 t.2)) (two d))
  choose u₃ r₃ f₃ e₃ using fun d => aux_sym_167 h N₀ (two d)
  refine ⟨fun d => ex (c d) * ex ((2 : ℤ) * sym (aux_sym_283 d) (aux_sym_283 t.1)) * (u₁ d * aux_sym_2424 d * u₃ d ^ 2),
    fun d => ((r₁ d, r₂ d), r₃ d), fun d => ((aux_lem_26483 (c d)).mul
      (aux_lem_21206 (aux_lem_7882 d) (aux_lem_7882 t.1) 2)).mul (((f₁ d).mul (f₂ d)).mul (f₃ d).pow), fun x y => ?_⟩
  rw [aux_eq_lem_13289 h, aux_eq_lem_13289 h, hc x y]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [e₁, e₂, e₃]
  ring

end NumberFieldPolyNs5

open NumberFieldPolyNs5 in
theorem aux_sym_9801 : matrixAlgHomComplexDef := by
  intro _ G Ω o m h ho hd
  obtain ⟨κ, -, hκ⟩ := ho
  have N₀ : (4 : ℕ) ≠ 0 := four_ne_zero
  obtain ⟨w, hw, fwd⟩ := complex_sum_ne_zero_lem_3 h N₀ dvd_rfl
  choose u t hu hut using fwd
  choose v r aux_sym_6589 h_step_714 using complex_sum_exists_lem_3 h N₀ dvd_rfl
  have val (b) : aux_sym_296 4 Ω 0 b = κ * algebraMap aux_sym_4014 ℂ (o b) := congrFun hκ b
  choose o' ho' h_step_50288 using fun b => (hd (w b)).2 fun e => hw b (by rw [val, e, map_zero, mul_zero])
  choose ζ hζ h_step_16593 using fun a d => eq_of_ring_hom_complex_lem_41 (algebraMap aux_sym_4014 ℂ) (hu a d)
  choose η hη h_step_1516 using fun s d => eq_of_ring_hom_complex_lem_41 (algebraMap aux_sym_4014 ℂ) (aux_sym_6589 s d)
  have inv (b) : algebraMap aux_sym_4014 ℂ (o (w b)) * algebraMap aux_sym_4014 ℂ (o' b) = m := by rw [← map_mul, h_step_50288, map_natCast]
  have aux_sym_9331 (b : V (Fin G)) (i) : matrixComplexDef_130 Ω b i = aux_sym_296 4 Ω (((4 : ℕ) : ℝ) • b) i := rfl
  set φ := algebraMap aux_sym_4014 ℂ
  have aux_sym_10448 (q : aux_sym_4014) (z : ℂ) : q • z = φ q * z := Algebra.smul_def q z
  refine ⟨fun a s => ∑ d ∈ Finset.univ.filter fun d => (t a d).swap = s, ζ a d * (o' a.1 * o' a.2),
    fun s a => ∑ d ∈ Finset.univ.filter fun d => (r s d).1 = a, η s d * o (r s d).2 ^ 2,
    fun a s => IsIntegral.sum _ fun d _ => (hζ a d).mul ((ho' _).mul (ho' _)),
    fun s a => IsIntegral.sum _ fun d _ => (hη s d).mul ((hd _).1.pow 2), fun b c => ?_⟩
  refine ⟨fun a => 2 ^ G * m ^ 2 * κ ^ 2 * matrixComplexDef_130 Ω (b - c) a, fun a => ?_, fun s => ?_⟩
  · rw [finset_sum_eq_of_complex_lem_5]
    have e := hut a (((4 : ℕ) : ℝ) • b) (((4 : ℕ) : ℝ) • c)
    rw [val, val] at e
    simp only [aux_sym_9331, smul_add, smul_sub, aux_sym_10448, map_mul, h_step_16593, Prod.fst_swap, Prod.snd_swap]
    set X : V (Fin G) := ((4 : ℕ) : ℝ) • b
    set Y : V (Fin G) := ((4 : ℕ) : ℝ) • c
    rw [Finset.sum_congr rfl fun d _ => show u a d * (φ (o' a.1) * φ (o' a.2)) * (aux_sym_296 4 Ω X (t a d).2.1 *
        aux_sym_296 4 Ω X (t a d).2.2 * (aux_sym_296 4 Ω Y (t a d).1.1 * aux_sym_296 4 Ω Y (t a d).1.2)) = u a d *
          (aux_sym_296 4 Ω Y (t a d).1.1 * aux_sym_296 4 Ω Y (t a d).1.2 * (aux_sym_296 4 Ω X (t a d).2.1 * aux_sym_296 4 Ω X (t a d).2.2)) *
            (φ (o' a.1) * φ (o' a.2)) by ring, ← Finset.sum_mul, ← e]
    linear_combination (-(2 ^ G * κ ^ 2 * aux_sym_296 4 Ω (X + Y) a.1 * aux_sym_296 4 Ω (X - Y) a.2) * φ (o (w a.2)) *
      φ (o' a.2)) * inv a.1 + (-(2 ^ G * κ ^ 2 * aux_sym_296 4 Ω (X + Y) a.1 * aux_sym_296 4 Ω (X - Y) a.2) * m) * inv a.2
  · rw [finset_sum_eq_of_complex_lem_5]
    have e := h_step_714 s (((4 : ℕ) : ℝ) • b) (((4 : ℕ) : ℝ) • c)
    simp only [val] at e
    simp only [aux_sym_9331, smul_add, smul_sub, aux_sym_10448, map_mul, map_pow, h_step_1516]
    set X : V (Fin G) := ((4 : ℕ) : ℝ) • b
    set Y : V (Fin G) := ((4 : ℕ) : ℝ) • c
    rw [Finset.sum_congr rfl fun d _ => show v s d * φ (o (r s d).2) ^ 2 * (aux_sym_296 4 Ω (X + Y) (r s d).1.1 *
        (2 ^ G * m ^ 2 * κ ^ 2 * aux_sym_296 4 Ω (X - Y) (r s d).1.2)) = 2 ^ G * m ^ 2 * (v s d *
          (aux_sym_296 4 Ω (X + Y) (r s d).1.1 * aux_sym_296 4 Ω (X - Y) (r s d).1.2 * (κ * φ (o (r s d).2)) ^ 2)) by ring,
      ← Finset.mul_sum, ← e]
    push_cast
    rw [show (4 : ℂ) ^ G = 2 ^ G * 2 ^ G by rw [← mul_pow]; norm_num]
    ring

end AuxNs4304.AuxNs108
