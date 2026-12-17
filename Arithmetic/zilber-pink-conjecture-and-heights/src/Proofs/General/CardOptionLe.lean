import Proofs.Finset.ExpFinsetCardEq2
import Proofs.Matrix.MatrixDetTrace47
set_option autoImplicit false
noncomputable section
namespace aux_sym_3620
variable {i j k R a : ℕ} {α β : Type}
theorem aux_le_lem_2886 (hR : aux_sym_6058 R) (h : Le 99 (E 0 R) a) : a ≤ aux_sym_8248 99 R := h hR
namespace Le
theorem aux_decl_227 (h : a ≤ R) : Le j (E k R) a := aux_decl_256 (aux_sym_8093 k h)
theorem aux_decl_28 (h : a ≤ E i R) (hik : i ≤ k) : Le j (E k R) a := aux_decl_256 (up h hik)
theorem card_lem_99 {x : Fintype (Fin a)} (h : Le j R a) : Le j R (@Fintype.card (Fin a) x) := h.aux_sym_224 (by convert (Fintype.card_fin a).le)
theorem card_lem_42 [Fintype α] [Fintype β] {x : Fintype (α ⊕ β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (@Fintype.card (α ⊕ β) x) := (h.add h').aux_sym_224 (by convert Fintype.card_sum.le)
theorem card_lem_123 [Fintype α] [Fintype β] {x : Fintype (α × β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (@Fintype.card (α × β) x) := (h.mul h').aux_sym_224 (by convert (Fintype.card_prod α β).le)
theorem card_option_lem_6 [Fintype α] {x : Fintype (Option α)} (h : Le j R (Fintype.card α)) :
    Le (j + 1) R (@Fintype.card (Option α) x) := (h.add (b := 1) aux_sym_373).aux_sym_224 (by convert Fintype.card_option.le)
theorem card_lem_83 [Fintype α] {p : α → Prop} {x : Fintype {y // p y}} (h : Le j R (Fintype.card α)) :
    Le j R (@Fintype.card {y // p y} x) := h.aux_sym_224 (Fintype.card_subtype_le p)
theorem card_lem_54 [Fintype α] [Fintype β] {x : Fintype (α → β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 2) R (@Fintype.card (α → β) x) := (h'.pow h).aux_sym_224 (by classical convert (Fintype.card_fun (α := α) (β := β)).le)
end Le
theorem aux_sym_5718 {b b' c y B : ℕ} {x A : ℝ} (hb : aux_sym_6058 b') (h1 : b ≤ b') (h2 : c ≤ b') (aux_sym_2105 : 0 ≤ A) (hx : x ≤ A ^ c)
    (hy : (y : ℝ) ≤ A ^ c) (hB : B ≤ E j (b + ⌈x⌉₊)) : B + y ≤ E (j + 2) (b' + ⌈A⌉₊) := by
  have p : A ^ c ≤ (⌈A⌉₊ ^ c : ℕ) := by push_cast; exact pow_le_pow_left₀ aux_sym_2105 (Nat.le_ceil A) c
  have hR : aux_sym_6058 (b' + ⌈A⌉₊) := hb.mono (Nat.le_add_right _ _)
  have q : b + ⌈A⌉₊ ^ c ≤ E 1 (b' + ⌈A⌉₊) := aux_sym_10407 hR ((Le.aux_decl_256 (h1.trans (Nat.le_add_right _ _))).add
    ((Le.aux_decl_256 (Nat.le_add_left _ _)).pow (Le.aux_decl_256 (h2.trans (Nat.le_add_right _ _)))))
  refine aux_sym_302 hR ((Le.aux_decl_256 ?_).add (Le.aux_decl_256 (up ((Nat.cast_le.1 (hy.trans p)).trans ((Nat.le_add_left _ _).trans q)) (by omega))))
  rw [← aux_eq_lem_9873]
  exact hB.trans (aux_le_lem_7464 j ((Nat.add_le_add_left (Nat.ceil_le.2 (hx.trans p)) b).trans q))
end aux_sym_3620

namespace aux_sym_2832
def AuxNs6062 (c : ℕ) (f : ℝ → ℝ) : Prop := ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c
namespace AuxNs6062
variable {f f' : ℝ → ℝ} {c c' : ℕ}
theorem aux_sym_249 (h : AuxNs6062 c f) (b : c ≤ c') : ∃ c ≤ c', ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c := ⟨c, b, h⟩
theorem const (a : ℕ) : AuxNs6062 a fun _ => a := fun A hA => ⟨Nat.cast_nonneg a,
  le_trans (show (a : ℝ) ≤ 2 ^ a by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hA a)⟩
theorem aux_sym_62 : AuxNs6062 1 fun _ => 1 := by simpa using const 1
theorem aux_sym_105 : AuxNs6062 2 fun _ => 2 := by simpa using const 2
theorem aux_decl_6 : AuxNs6062 1 fun A => A := fun A h => ⟨by linarith, by simp⟩
theorem mul (h : AuxNs6062 c f) (h' : AuxNs6062 c' f') : AuxNs6062 (c + c') fun A => f A * f' A := fun A hA =>
  ⟨mul_nonneg (h A hA).1 (h' A hA).1, by rw [pow_add]; exact mul_le_mul (h A hA).2 (h' A hA).2 (h' A hA).1 (by positivity)⟩
theorem add (h : AuxNs6062 c f) (h' : AuxNs6062 c' f') : AuxNs6062 (c + c' + 1) fun A => f A + f' A := fun A hA => by
  refine ⟨add_nonneg (h A hA).1 (h' A hA).1, ?_⟩
  have a := (h A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c'))
  have b := (h' A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c' c))
  have := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ (c + c') by positivity)
  rw [pow_succ]
  show f A + f' A ≤ _
  linarith
theorem pow (h : AuxNs6062 c f) (n : ℕ) : AuxNs6062 (c * n) fun A => f A ^ n := fun A hA =>
  ⟨pow_nonneg (h A hA).1 n, by rw [pow_mul]; exact pow_le_pow_left₀ (h A hA).1 (h A hA).2 n⟩
end AuxNs6062
def AuxNs518 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ W, 2 ≤ W → f W ≤ W ^ c
namespace AuxNs518
variable {f h : ℕ → ℕ} {a b : ℕ}
theorem aux_sym_249 (x : AuxNs518 a f) (y : a ≤ b) : ∃ c ≤ b, ∀ W, 2 ≤ W → f W ≤ W ^ c := ⟨a, y, x⟩
theorem const (k : ℕ) : AuxNs518 k fun _ => k := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h k)
theorem aux_decl_6 : AuxNs518 1 fun W => W := fun _ _ => by simp
theorem mul (x : AuxNs518 a f) (y : AuxNs518 b h) : AuxNs518 (a + b) fun W => f W * h W := fun W w =>
  pow_add W a b ▸ Nat.mul_le_mul (x W w) (y W w)
theorem add (x : AuxNs518 a f) (y : AuxNs518 b h) : AuxNs518 (a + b + 1) fun W => f W + h W := fun W w => by
  have h1 := (x W w).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h2 := (y W w).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (W ^ (a + b)) w
  rw [pow_succ]
  show f W + h W ≤ _
  omega
theorem pow (x : AuxNs518 a f) (k : ℕ) : AuxNs518 (a * k) fun W => f W ^ k := fun W w => pow_mul W a k ▸ Nat.pow_le_pow_left (x W w) k
end AuxNs518
def AuxNs4753 (e : ℕ) (f : ℕ → ℕ) : Prop := ∀ N, f N ≤ (N + 2) ^ e
namespace AuxNs4753
variable {f h : ℕ → ℕ} {a b : ℕ}
theorem aux_sym_249 (x : AuxNs4753 a f) (y : a ≤ b) : ∃ c ≤ b, ∀ N, f N ≤ (N + 2) ^ c := ⟨a, y, x⟩
theorem mono (x : AuxNs4753 a f) (y : a ≤ b) : AuxNs4753 b f := fun N => (x N).trans (Nat.pow_le_pow_right (by omega) y)
theorem const (c : ℕ) : AuxNs4753 c fun _ => c := fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)
theorem aux_decl_6 : AuxNs4753 1 fun N => N := fun N => by simp
theorem mul (x : AuxNs4753 a f) (y : AuxNs4753 b h) : AuxNs4753 (a + b) fun N => f N * h N := fun N =>
  pow_add (N + 2) a b ▸ Nat.mul_le_mul (x N) (y N)
theorem add (x : AuxNs4753 a f) (y : AuxNs4753 b h) : AuxNs4753 (a + b + 1) fun N => f N + h N := fun N => by
  have h1 := (x N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h2 := (y N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ]
  show f N + h N ≤ _
  nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]
theorem pow (x : AuxNs4753 a f) (k : ℕ) : AuxNs4753 (a * k) fun N => f N ^ k := fun N =>
  pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (x N) k
theorem comp (x : AuxNs4753 a f) (y : AuxNs4753 b h) : AuxNs4753 ((b + 2 + 1) * a) fun N => f (h N) := fun N =>
  (x _).trans ((y.add (const 2)).pow a N)
theorem aux_sym_2926 (κ : Type) [Fintype κ] : AuxNs4753 ((Fintype.card κ).factorial + (1 + 1 + 1) * Fintype.card κ) (aux_sym_6390.aux_sym_2926 κ) :=
  (const _).mul ((aux_decl_6.add (const 1)).pow _)
theorem aux_sym_1352 (κ : Type) [Fintype κ] : AuxNs4753 ((Fintype.card κ + (1 + 1) + 2 + 1) *
    ((Fintype.card κ).factorial + (1 + 1 + 1) * Fintype.card κ)) (aux_sym_6390.aux_sym_1352 κ) := (aux_sym_2926 κ).comp ((const _).mul (aux_decl_6.mul aux_decl_6))
end AuxNs4753
end aux_sym_2832
