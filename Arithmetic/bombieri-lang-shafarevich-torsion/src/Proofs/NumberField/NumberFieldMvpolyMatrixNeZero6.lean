import Proofs.NumberField.NumberFieldMatrixFinrankExists4
import Proofs.NumberField.NumberFieldMvpolyMatrix27

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 aux_sym_1701 MvPolynomial Filter Topology
open private complex_sum_eq_lem_16 aux_ne_zero_lem_102 from Proofs.NumberField.NumberFieldMatrixFinrankExists4

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem complex_sum_ne_zero_lem_6 (h : aux_sym_4990 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : aux_sym_6119 (Fin g) N → aux_sym_6119 (Fin g) N,
    (∀ b, aux_sym_296 N Ω 0 (w b) ≠ 0) ∧ ∀ (b : aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N), ∃ (u : aux_sym_6119 (Fin g) 2 → ℂ)
      (t : _ → (aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N) × aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧ ∀ x y,
      2 ^ g * (aux_sym_296 N Ω (x + y) b.1 * aux_sym_296 N Ω 0 (w b.1) * (aux_sym_296 N Ω (x - y) b.2 * aux_sym_296 N Ω 0 (w b.2))) =
        ∑ d, u d * (aux_sym_296 N Ω y (t d).1.1 * aux_sym_296 N Ω y (t d).1.2 *
          (aux_sym_296 N Ω x (t d).2.1 * aux_sym_296 N Ω x (t d).2.2)) := by
  obtain ⟨k, hk⟩ := hN
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let S : AddSubgroup (V (Fin g)) :=
    (AddMonoidHom.mk' (aux_decl_185 N) fun l l' => by rw [aux_decl_185, aux_lem_8507, smul_add, aux_decl_185, aux_decl_185]).range
  have mem (b : aux_sym_6119 (Fin g) N) : aux_sym_283 b ∈ S := ⟨up b, (aux_sym_10726 b).symm⟩
  have aux_sym_8482 (p : aux_sym_6119 (Fin g) 2) : (2 : ℝ)⁻¹ • aux_sym_283 p ∈ S := ⟨(k : ℤ) • up p, by
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
    rw [AddMonoidHom.mk'_apply, aux_decl_185, aux_eq_lem_10001, aux_sym_10726, smul_smul, smul_smul, hk]
    congr 1
    push_cast
    field_simp
    norm_num⟩
  have double (p : aux_sym_6119 (Fin g) 2) : aux_sym_283 p = (2 : ℝ)⁻¹ • aux_sym_283 p + (2 : ℝ)⁻¹ • aux_sym_283 p := by module
  have two (p : aux_sym_6119 (Fin g) 2) : aux_sym_283 p ∈ S := double p ▸ add_mem (aux_sym_8482 p) (aux_sym_8482 p)
  have coordinate {β} (hβ : β ∈ S) : ∃ (u : ℂ) (r : aux_sym_6119 (Fin g) N), IsOfFinOrder u ∧
      ∀ a, aux_sym_79 1 β (aux_sym_4578 Ω) a = u * aux_sym_296 N Ω a r := hβ.elim fun l e => e ▸ complex_eq_lem_403 h N₀ l
  have rat {β} (hβ : β ∈ S) : IsRat β := hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ N₁ _⟩
  choose p hp using fun b : aux_sym_6119 (Fin g) N => aux_ne_zero_lem_102 h (aux_sym_283 b)
  choose v w aux_sym_6589 e using fun b => coordinate (add_mem (mem b) (two (p b)))
  have null (b) : aux_sym_4578 Ω (aux_sym_283 b + aux_sym_283 (p b)) = v b * aux_sym_296 N Ω 0 (w b) := by simpa [aux_sym_79, sym, aux_eq_lem_5043] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (aux_sym_6589 b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := complex_sum_eq_lem_16 h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ S, aux_sym_283 b₁ + aux_sym_283 b₂ + (aux_sym_283 b₁ + aux_sym_283 (p b₁)) + (aux_sym_283 b₂ + aux_sym_283 (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (aux_sym_8482 (p b₁)) (aux_sym_8482 (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ S) (d : aux_sym_6119 (Fin g) 2) : β - σ + aux_sym_283 d ∈ S := add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => coordinate (shift (mem b₁) d)
  choose aux_sym_2424 r₂ f₂ e₂ using fun d => coordinate (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => coordinate (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => coordinate (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  refine ⟨_, fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
    ((aux_lem_26483 (c d)).mul (aux_lem_21206 (aux_lem_7882 d) (rat hσ) (-2)))).mul
      (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))),
    fun x y => mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← aux_eq_lem_13289 h] at key
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

theorem aux_lem_3862 (h : aux_sym_4990 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) {L : Type} [Field L] [NumberField L] {i : L →+* ℂ}
    {a : V (Fin g)} {x y : aux_sym_6119 (Fin g) N → L} (hx : AuxNs352 i x (aux_sym_296 N Ω a)) (hy : AuxNs352 i y (aux_sym_296 N Ω 0)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ), ∀ n : ℕ, ∃ z, AuxNs352 j z (aux_sym_296 N Ω (n • a)) := by
  obtain ⟨w, w₀, law⟩ := complex_sum_ne_zero_lem_6 h N₀ hN
  choose u t fin law using law
  obtain ⟨K, _, _, j, f, -, v, hf, -, aux_sym_6589⟩ := aux_lem_7612 i i (x := fun s : _ × _ => u s.1 s.2) fun s =>
    let ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (fin s.1 s.2)
    .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨κ, aux_sym_6518, hx⟩ := hx
  obtain ⟨μ, μ₀, hy⟩ := hy
  refine ⟨K, _, ‹_›, j, Nat.twoStepInduction ⟨f ∘ y, μ, μ₀, by simp [hy, funext_iff, hf]⟩
    ⟨f ∘ x, κ, aux_sym_6518, by simp [hx, funext_iff, hf]⟩ ?_⟩
  rintro n - ⟨z, ν, h_step_20693, hz⟩
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 h (even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ hN)) N₀ (n • a))
  have c₀ := mul_ne_zero hc (w₀ c)
  have m₀ : 2 ^ g * μ ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) μ₀
  refine ⟨fun b => (∑ d, v ((b, c), d) * (f (x (t (b, c) d).1.1) * f (x (t (b, c) d).1.2) *
    (z (t (b, c) d).2.1 * z (t (b, c) d).2.2))) / f (y (w b)), κ ^ 2 * ν ^ 2 / (2 ^ g * μ * _),
    div_ne_zero (by positivity) (mul_ne_zero m₀ c₀), funext fun b => ?_⟩
  have e := law (b, c) ((n + 1) • a) a
  have b₀ := w₀ b
  rw [← succ_nsmul, succ_nsmul a n, add_sub_cancel_right, ← succ_nsmul, hz, hx, congrFun hy (w b)] at e
  rw [hy] at b₀
  simp only [Pi.smul_apply, Function.comp, smul_eq_mul, map_div₀, map_sum, map_mul, aux_sym_6589, hf] at e b₀ ⊢
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (mul_ne_zero m₀ c₀) (right_ne_zero_of_mul b₀)),
    Finset.mul_sum]
  exact Eq.trans (by ring) (e.trans (Finset.sum_congr rfl fun d _ => by ring))

theorem complex_deriv_lem_106 (h : aux_sym_4990 Ω) : ∃ φ : aux_sym_6119 (Fin g) N → (Fin g → ℂ) → ℂ, (∀ b, Differentiable ℂ (φ b)) ∧
    ∀ a, ∃ c : ℂ, c ≠ 0 ∧ aux_sym_296 N Ω a = c • fun b => φ b (aux_sym_5201 Ω a) := by
  choose φ d e using fun b : aux_sym_6119 (Fin g) N => h.aux_sym_5811.aux_sym_79 h (aux_sym_283 b)
  refine ⟨φ, d, fun a => ⟨_, ne_zero_of_complex_lem_37 ((1 : ℝ) * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)), funext fun b => ?_⟩⟩
  rw [aux_eq_lem_13289 h, e, Pi.smul_apply, smul_eq_mul]

theorem eval_of_mvpoly_lem_11 {ι : Type} {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) {c : ℂ} (c₀ : c ≠ 0)
    (v : ι → ℂ) : eval (c • v) Q = 0 ↔ eval v Q = 0 := by
  simpa using AuxNs352.aux_sym_8031 (i := RingHom.id ℂ) ⟨c, c₀, rfl⟩ hQ

private theorem complex_ne_zero_lem_12 (h : aux_sym_4990 Ω) (N₀ : N ≠ 0) (a : V (Fin g)) (l) :
    ∃ c : ℂ, c ≠ 0 ∧ aux_sym_296 N Ω a = c • aux_sym_296 N Ω (a + aux_sym_5846 ((N : ℤ) • l)) := by
  have n : (-1 : ℂ) ^ (((N : ℤ) • l).1 ⬝ᵥ ((N : ℤ) • l).2) ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨_, div_ne_zero (ne_zero_of_complex_lem_37 (sym (aux_sym_5846 ((N : ℤ) • l)) a)) n, funext fun b => ?_⟩
  have e := congrFun (h.complex_eq_lem_402 ((N : ℤ) • l)) (a + aux_sym_283 b)
  have s : sym (aux_sym_283 b) (aux_sym_5846 ((N : ℤ) • l)) = sym (aux_sym_5846 (up b)) (aux_sym_5846 l) := by
    rw [aux_sym_10726, aux_eq_lem_10001, aux_eq_lem_9227, aux_eq_lem_6377, Int.cast_natCast,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 N₀)]
  simp only [aux_eq_lem_13289 h, aux_sym_79, Complex.ofReal_one, one_mul, Pi.smul_apply, smul_eq_mul] at e ⊢
  rw [div_mul_eq_mul_div, eq_div_iff n, mul_assoc, mul_comm (aux_sym_4578 _ _), ← e, add_right_comm, ← mul_assoc, ← mul_assoc,
    ← aux_lem_32162, ← aux_lem_32162, eq_comm, eq_of_complex_lem_13 ((up b).1 ⬝ᵥ l.2 - (up b).2 ⬝ᵥ l.1)]
  rw [aux_eq_lem_11325, aux_eq_lem_11325, aux_eq_lem_2536 _ (aux_sym_283 b), s, aux_eq_lem_5543]
  push_cast
  ring

theorem eval_eq_zero_of_mvpoly_matrix_lem_5 {Ω : Matrix (Fin 1) (Fin 1) ℂ} (h : aux_sym_4990 Ω) (N₀ : N ≠ 0) {a : V (Fin 1)} (ha : ¬ IsRat a)
    {Q : MvPolynomial (aux_sym_6119 (Fin 1) N) ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ j : ℕ, eval (aux_sym_296 N Ω (j • a)) Q = 0) (x) : eval (aux_sym_296 N Ω x) Q = 0 := by
  obtain ⟨φ, d, e⟩ := complex_deriv_lem_106 (N := N) h
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  let G (w : ℂ) := eval (fun b => φ b fun _ => w) Q
  have hG : ∀ x, G (P x 0) = 0 ↔ eval (aux_sym_296 N Ω x) Q = 0 := fun x => by
    obtain ⟨c, c₀, k⟩ := e x
    rw [k, eval_of_mvpoly_lem_11 hQ c₀, ← hP, show P x = fun _ => P x 0 from funext fun i => by rw [Subsingleton.elim i 0]]
  have aux_sym_5420 : AnalyticOnNhd ℂ G Set.univ := by
    refine fun w _ => Differentiable.analyticAt ?_ w
    simp only [G, eval_eq']
    exact .fun_sum fun _ _ => .const_mul (.fun_finsetProd fun b _ => ((d b).comp (by fun_prop)).pow _) _
  have N₁ : (0 : ℝ) < N := by positivity
  have cut : ∀ r : ℝ, ‖r + ((N : ℤ) • -⌊r / N⌋ : ℤ)‖ ≤ N := fun r => by
    rw [smul_eq_mul, Real.norm_eq_abs, abs_le]
    push_cast
    constructor <;> linarith [Int.sub_floor_div_mul_nonneg r N₁, Int.sub_floor_div_mul_lt r N₁]
  choose l hl using fun j : ℕ => show ∃ l, j • a + aux_sym_5846 ((N : ℤ) • l) ∈ Metric.closedBall 0 (N : ℝ) from
    ⟨(fun i => -⌊(j • a).1 i / N⌋, fun i => -⌊(j • a).2 i / N⌋), mem_closedBall_zero_iff.2 (max_le
      ((pi_norm_le_iff_of_nonneg N₁.le).2 fun i => cut _) ((pi_norm_le_iff_of_nonneg N₁.le).2 fun i => cut _))⟩
  have inj : Function.Injective fun j : ℕ => P (j • a + aux_sym_5846 ((N : ℤ) • l j)) 0 :=
    Function.Injective.of_lt_imp_ne fun j k lt q => ha ⟨k - j, (N : ℤ) • l j - (N : ℤ) • l k, by omega, by
      have := P.injective (funext fun i => Subsingleton.elim 0 i ▸ q)
      rw [Nat.cast_smul_eq_nsmul, sub_nsmul _ lt.le, eq_sub_of_add_eq this, neg_sub, ← sub_sub,
        add_sub, add_sub_cancel]
      ext <;> simp [aux_sym_5846]⟩
  obtain ⟨w, -, acc⟩ := (Set.infinite_range_of_injective inj).exists_accPt_of_subset_isCompact
    ((isCompact_closedBall (0 : V (Fin 1)) N).image (f := fun x => P x 0) (by fun_prop))
    (Set.range_subset_iff.2 fun j => ⟨_, hl j, rfl⟩)
  refine (hG x).1 (aux_sym_5420.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ trivial
    ((accPt_iff_frequently_nhdsNE.1 acc).mono ?_) trivial)
  rintro _ ⟨j, rfl⟩
  obtain ⟨c, c₀, k⟩ := complex_ne_zero_lem_12 h N₀ (j • a) (l j)
  rw [hG, ← eval_of_mvpoly_lem_11 hQ c₀, ← k, zero]

end AuxNs4304
