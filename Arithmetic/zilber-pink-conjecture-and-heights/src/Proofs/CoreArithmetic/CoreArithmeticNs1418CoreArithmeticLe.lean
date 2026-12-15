import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.MatrixLinear.ArtinGaloisNs1838Poly
set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418
variable {i j k R a : ℕ} {α β : Type}
theorem core_arithmetic_le_lem_1936 (hR : ContainsSpecialLinear R) (h : Le 99 (E 0 R) a) : a ≤ absDef_436 99 R := h hR
namespace Le
theorem submoduleDef_8 (h : a ≤ R) : Le j (E k R) a := coreArithmeticDef_56 (core_arithmetic_le_lem_5026 k h)
theorem core_arithmetic_eq_lem_18 (h : a ≤ E i R) (hik : i ≤ k) : Le j (E k R) a := coreArithmeticDef_56 (up h hik)
theorem card_eq_lem_414 {x : Fintype (Fin a)} (h : Le j R a) : Le j R (@Fintype.card (Fin a) x) := h.core_arithmetic_le_lem_78 (by convert (Fintype.card_fin a).le)
theorem card_prop_lem_18 [Fintype α] [Fintype β] {x : Fintype (α ⊕ β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (@Fintype.card (α ⊕ β) x) := (h.add h').core_arithmetic_le_lem_78 (by convert Fintype.card_sum.le)
theorem card_prop_lem_76 [Fintype α] [Fintype β] {x : Fintype (α × β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (@Fintype.card (α × β) x) := (h.mul h').core_arithmetic_le_lem_78 (by convert (Fintype.card_prod α β).le)
theorem card_prop_lem_96 [Fintype α] {x : Fintype (Option α)} (h : Le j R (Fintype.card α)) :
    Le (j + 1) R (@Fintype.card (Option α) x) := (h.add (b := 1) abelian_heights_le_lem_14).core_arithmetic_le_lem_78 (by convert Fintype.card_option.le)
theorem card_prop_lem_46 [Fintype α] {p : α → Prop} {x : Fintype {y // p y}} (h : Le j R (Fintype.card α)) :
    Le j R (@Fintype.card {y // p y} x) := h.core_arithmetic_le_lem_78 (Fintype.card_subtype_le p)
theorem card_prop_lem_34 [Fintype α] [Fintype β] {x : Fintype (α → β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 2) R (@Fintype.card (α → β) x) := (h'.pow h).core_arithmetic_le_lem_78 (by classical convert (Fintype.card_fun (α := α) (β := β)).le)
end Le
theorem core_arithmetic_le_lem_3520 {b b' c y B : ℕ} {x A : ℝ} (hb : ContainsSpecialLinear b') (h1 : b ≤ b') (h2 : c ≤ b') (PolynomialRingsNs498 : 0 ≤ A) (hx : x ≤ A ^ c)
    (hy : (y : ℝ) ≤ A ^ c) (hB : B ≤ E j (b + ⌈x⌉₊)) : B + y ≤ E (j + 2) (b' + ⌈A⌉₊) := by
  have p : A ^ c ≤ (⌈A⌉₊ ^ c : ℕ) := by push_cast; exact pow_le_pow_left₀ PolynomialRingsNs498 (Nat.le_ceil A) c
  have hR : ContainsSpecialLinear (b' + ⌈A⌉₊) := hb.mono (Nat.le_add_right _ _)
  have q : b + ⌈A⌉₊ ^ c ≤ E 1 (b' + ⌈A⌉₊) := matrix_linear_prop_of_surj_lem_4 hR ((Le.coreArithmeticDef_56 (h1.trans (Nat.le_add_right _ _))).add
    ((Le.coreArithmeticDef_56 (Nat.le_add_left _ _)).pow (Le.coreArithmeticDef_56 (h2.trans (Nat.le_add_right _ _)))))
  refine matrix_linear_eq_lem_192 hR ((Le.coreArithmeticDef_56 ?_).add (Le.coreArithmeticDef_56 (up ((Nat.cast_le.1 (hy.trans p)).trans ((Nat.le_add_left _ _).trans q)) (by omega))))
  rw [← abs_le_lem_1444]
  exact hB.trans (matrix_linear_le_lem_1746 j ((Nat.add_le_add_left (Nat.ceil_le.2 (hx.trans p)) b).trans q))
end CoreArithmeticNs1418

namespace OptimalSubvarieties
def CoreArithmeticNs3538 (c : ℕ) (f : ℝ → ℝ) : Prop := ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c
namespace CoreArithmeticNs3538
variable {f f' : ℝ → ℝ} {c c' : ℕ}
theorem core_arithmetic_eq_zero_lem_8 (h : CoreArithmeticNs3538 c f) (b : c ≤ c') : ∃ c ≤ c', ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c := ⟨c, b, h⟩
theorem const (a : ℕ) : CoreArithmeticNs3538 a fun _ => a := fun A hA => ⟨Nat.cast_nonneg a,
  le_trans (show (a : ℝ) ≤ 2 ^ a by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hA a)⟩
theorem mvpoly_poly_eq_lem : CoreArithmeticNs3538 1 fun _ => 1 := by simpa using const 1
theorem IsCoreArithmeticEqPred2 : CoreArithmeticNs3538 2 fun _ => 2 := by simpa using const 2
theorem polynomial_rings_eq_lem_6 : CoreArithmeticNs3538 1 fun A => A := fun A h => ⟨by linarith, by simp⟩
theorem mul (h : CoreArithmeticNs3538 c f) (h' : CoreArithmeticNs3538 c' f') : CoreArithmeticNs3538 (c + c') fun A => f A * f' A := fun A hA =>
  ⟨mul_nonneg (h A hA).1 (h' A hA).1, by rw [pow_add]; exact mul_le_mul (h A hA).2 (h' A hA).2 (h' A hA).1 (by positivity)⟩
theorem add (h : CoreArithmeticNs3538 c f) (h' : CoreArithmeticNs3538 c' f') : CoreArithmeticNs3538 (c + c' + 1) fun A => f A + f' A := fun A hA => by
  refine ⟨add_nonneg (h A hA).1 (h' A hA).1, ?_⟩
  have a := (h A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c'))
  have b := (h' A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c' c))
  have := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ (c + c') by positivity)
  rw [pow_succ]
  show f A + f' A ≤ _
  linarith
theorem pow (h : CoreArithmeticNs3538 c f) (n : ℕ) : CoreArithmeticNs3538 (c * n) fun A => f A ^ n := fun A hA =>
  ⟨pow_nonneg (h A hA).1 n, by rw [pow_mul]; exact pow_le_pow_left₀ (h A hA).1 (h A hA).2 n⟩
end CoreArithmeticNs3538
def CoreArithmeticNs272 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ W, 2 ≤ W → f W ≤ W ^ c
namespace CoreArithmeticNs272
variable {f h : ℕ → ℕ} {a b : ℕ}
theorem core_arithmetic_eq_zero_lem_8 (x : CoreArithmeticNs272 a f) (y : a ≤ b) : ∃ c ≤ b, ∀ W, 2 ≤ W → f W ≤ W ^ c := ⟨a, y, x⟩
theorem const (k : ℕ) : CoreArithmeticNs272 k fun _ => k := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h k)
theorem polynomial_rings_eq_lem_6 : CoreArithmeticNs272 1 fun W => W := fun _ _ => by simp
theorem mul (x : CoreArithmeticNs272 a f) (y : CoreArithmeticNs272 b h) : CoreArithmeticNs272 (a + b) fun W => f W * h W := fun W w =>
  pow_add W a b ▸ Nat.mul_le_mul (x W w) (y W w)
theorem add (x : CoreArithmeticNs272 a f) (y : CoreArithmeticNs272 b h) : CoreArithmeticNs272 (a + b + 1) fun W => f W + h W := fun W w => by
  have h1 := (x W w).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h2 := (y W w).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (W ^ (a + b)) w
  rw [pow_succ]
  show f W + h W ≤ _
  omega
theorem pow (x : CoreArithmeticNs272 a f) (k : ℕ) : CoreArithmeticNs272 (a * k) fun W => f W ^ k := fun W w => pow_mul W a k ▸ Nat.pow_le_pow_left (x W w) k
end CoreArithmeticNs272
def CoreArithmeticNs2786 (e : ℕ) (f : ℕ → ℕ) : Prop := ∀ N, f N ≤ (N + 2) ^ e
namespace CoreArithmeticNs2786
variable {f h : ℕ → ℕ} {a b : ℕ}
theorem core_arithmetic_eq_zero_lem_8 (x : CoreArithmeticNs2786 a f) (y : a ≤ b) : ∃ c ≤ b, ∀ N, f N ≤ (N + 2) ^ c := ⟨a, y, x⟩
theorem mono (x : CoreArithmeticNs2786 a f) (y : a ≤ b) : CoreArithmeticNs2786 b f := fun N => (x N).trans (Nat.pow_le_pow_right (by omega) y)
theorem const (c : ℕ) : CoreArithmeticNs2786 c fun _ => c := fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)
theorem polynomial_rings_eq_lem_6 : CoreArithmeticNs2786 1 fun N => N := fun N => by simp
theorem mul (x : CoreArithmeticNs2786 a f) (y : CoreArithmeticNs2786 b h) : CoreArithmeticNs2786 (a + b) fun N => f N * h N := fun N =>
  pow_add (N + 2) a b ▸ Nat.mul_le_mul (x N) (y N)
theorem add (x : CoreArithmeticNs2786 a f) (y : CoreArithmeticNs2786 b h) : CoreArithmeticNs2786 (a + b + 1) fun N => f N + h N := fun N => by
  have h1 := (x N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h2 := (y N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ]
  show f N + h N ≤ _
  nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]
theorem pow (x : CoreArithmeticNs2786 a f) (k : ℕ) : CoreArithmeticNs2786 (a * k) fun N => f N ^ k := fun N =>
  pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (x N) k
theorem comp (x : CoreArithmeticNs2786 a f) (y : CoreArithmeticNs2786 b h) : CoreArithmeticNs2786 ((b + 2 + 1) * a) fun N => f (h N) := fun N =>
  (x _).trans ((y.add (const 2)).pow a N)
theorem IsMvpolyPolyCardExistsPred10 (κ : Type) [Fintype κ] : CoreArithmeticNs2786 ((Fintype.card κ).factorial + (1 + 1 + 1) * Fintype.card κ) (ArtinGaloisNs1838.IsMvpolyPolyCardExistsPred10 κ) :=
  (const _).mul ((polynomial_rings_eq_lem_6.add (const 1)).pow _)
theorem coreArithmeticDef_352 (κ : Type) [Fintype κ] : CoreArithmeticNs2786 ((Fintype.card κ + (1 + 1) + 2 + 1) *
    ((Fintype.card κ).factorial + (1 + 1 + 1) * Fintype.card κ)) (ArtinGaloisNs1838.coreArithmeticDef_352 κ) := (IsMvpolyPolyCardExistsPred10 κ).comp ((const _).mul (polynomial_rings_eq_lem_6.mul polynomial_rings_eq_lem_6))
end CoreArithmeticNs2786
end OptimalSubvarieties
