import Mathlib

noncomputable section

open Polynomial Finset Function
open scoped Classical

namespace aux_sym_5167.AuxNs5692

structure AuxNs5212 {L : Type} [Field L] (v : AbsoluteValue L ℝ) : Prop where
  aux_sym_7520 : IsNonarchimedean v
  nat : ∀ m : ℕ, m ≠ 0 → v (m : L) = 1

section Points
variable {L ι : Type} [Field L] [Fintype ι] (v : AbsoluteValue L ℝ) (B : ι → L)

def aux_sym_308 (r : ι → L) (z : L) : L := ∑ p, r p / (z - B p)
def aux_decl_45 (z : L) : ℝ := ⨅ p, v (z - B p)
def aux_sym_270 (r : ι → L) (κ : ℝ) : Prop := ∀ z, (∀ p, z ≠ B p) → v (aux_sym_308 B r z) * aux_decl_45 v B z ^ 2 ≤ κ
def auxDef_8738 (β : ι → L) : Prop := ∀ p q, v (β p - β q) ≤ v (B p - B q)
end Points

def polyMatrixDetDef_7 {L : Type} [Field L] {e : ℕ} (f : L[X]) (g : Fin e → L[X]) : L :=
  (Matrix.of fun (i j : Fin (e + 2)) =>
    ((Fin.cons (1 - derivative f) (Fin.cons (f - X * derivative f) g : Fin (e + 1) → L[X]) :
      Fin (e + 2) → L[X]) i).coeff j).det

structure AuxNs4840 (L : Type) [Field L] (e n : ℕ) where
  f : L[X]
  x : ZMod n → L
  pos : 1 ≤ e
  two : 2 ≤ n
  deg : f.natDegree = e + 1
  inj : Injective x
  step : ∀ a, f.eval (x a) = x (a + 1)

namespace AuxNs4840
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : AuxNs4840 L e n)

def aux_sym_1508 (a : ZMod n) : L := (derivative Z.f).eval (Z.x a)
def aux_sym_199 : L := ∏ a, Z.aux_sym_1508 a
def AuxNs332 (g : L[X]) (β : ZMod n → L) : Prop :=
  g.natDegree ≤ e + 1 ∧ ∀ a, β (a + 1) = g.eval (Z.x a) + Z.aux_sym_1508 a * β a
def aux_decl_691 (S : Finset (ZMod n)) : L := ∏ a ∈ S, ∏ b ∈ S with a.val < b.val, (Z.x a - Z.x b)
def aux_sym_5108 (p : ZMod n × Finset (ZMod n)) : Finset (ZMod n) := ((univ \ p.2).erase p.1).erase (p.1 + 1)
def aux_sym_37 (p : ZMod n × Finset (ZMod n)) : L := Z.aux_decl_691 p.2 * ∏ t ∈ aux_sym_5108 p, Z.aux_sym_1508 t
end AuxNs4840

def auxDef_10059 (e n : ℕ) [NeZero n] : Finset (ZMod n × Finset (ZMod n)) :=
  {p | #p.2 = e + 1 ∧ p.1 ∉ p.2 ∧ p.1 + 1 ∉ p.2}
def auxDef_10779 (e n : ℕ) [NeZero n] (S : Finset (ZMod n)) : Prop :=
  (0, S) ∈ auxDef_10059 e n ∧ (Even n → ∃ j ∈ S, j + (n / 2 : ℕ) ∈ S)
def aux_sym_257 (e n : ℕ) [NeZero n] : ℕ := #(auxDef_10059 e n) * (n + 1)

namespace AuxNs4840
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : AuxNs4840 L e n) (v : AbsoluteValue L ℝ)

def aux_sym_153 (S : Finset (ZMod n)) : L :=
  (∏ j, Z.aux_sym_37 (j, S.image (· + j))) * (1 - Z.aux_sym_199⁻¹) ^ (n - (e + 3))
def aux_decl_26 (S : Finset (ZMod n)) : L := Z.aux_sym_153 S ^ #(auxDef_10059 e n) * ∏ p ∈ auxDef_10059 e n, Z.aux_sym_37 p
def aux_sym_6 (a : ZMod n) : ℝ := ⨅ b : {b // b ≠ a}, v (Z.x a - Z.x b)
def AuxNs2807 : Prop := (∀ k, v (Z.f.coeff k) ≤ 1) ∧ v Z.f.leadingCoeff = 1 ∧ (∀ a, v (Z.x a) ≤ 1) ∧
  ∀ a b, a ≠ b → v (Z.x a - Z.x b) = 1
end AuxNs4840

structure AuxNs1192 (L : Type) [Field L] (e n : ℕ) extends AuxNs4840 L e n where
  c : Fin e → L
  split : derivative f = C ((e + 1 : ℕ) * f.leadingCoeff) * ∏ j, (X - C (c j))
  aux_sym_6434 : Injective (Sum.elim x fun j => f.eval (c j))

namespace AuxNs1192
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : AuxNs1192 L e n) (v : AbsoluteValue L ℝ)

def B : ZMod n ⊕ Fin e → L := Sum.elim Z.x fun j => Z.f.eval (Z.c j)
def ext (g : L[X]) (β : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim β fun j => g.eval (Z.c j)
def push (r : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim (fun a => r (a - 1) / Z.aux_sym_1508 (a - 1))
  fun j => aux_sym_308 Z.x r (Z.c j) / (derivative (derivative Z.f)).eval (Z.c j)
def zmodDef_259 (r : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim r 0 - Z.push r
def prodDef_19 : L := ∏ i, ∏ j with i < j, (Z.c i - Z.c j)
def aux_sym_3679 (j : Fin e) : ℝ :=
  ⨅ p : {p : ZMod n ⊕ Fin e // ∀ i, p = Sum.inr i → i < j}, v (Z.B (Sum.inr j) - Z.B p)
def aux_sym_8048 (z : L) (s : ℝ) : ℝ := v Z.f.leadingCoeff * ∏ j, max s (v (z - Z.c j))
def aux_decl_226 (z : L) (s : ℝ) : ℝ := s * Z.aux_sym_8048 v z s
def auxDef_1921 (z : L) (s : ℝ) : ℕ := #{j | v (z - Z.c j) ≤ s}
def bound : ℝ := v Z.f.leadingCoeff ^ 2 * (∏ j, Z.aux_sym_3679 v j) / (v Z.aux_sym_199 * v Z.prodDef_19)
def aux_sym_5421 (p : ZMod n × Finset (ZMod n)) : ℝ :=
  Z.aux_sym_8048 v (Z.x p.1) (v (Z.x p.1 - Z.x (p.1 + 1))) * ∏ t ∈ AuxNs4840.aux_sym_5108 p, Z.aux_sym_8048 v (Z.x t) (Z.aux_sym_6 v t)
def AuxNs458 (S : Finset (ZMod n)) : Prop := ∀ a s, 0 < s →
  #{b ∈ S | v (Z.x a - Z.x b) ≤ s} = Z.auxDef_1921 v (Z.x a) s ∨ #{b ∈ S | v (Z.x a - Z.x b) ≤ s} = Z.auxDef_1921 v (Z.x a) s + 1
def Top (r : ZMod n → L) (M : ℝ) (a : ZMod n) (s : ℝ) : Prop :=
  0 < s ∧ ∃ z, v (z - Z.x a) = s ∧ aux_decl_45 v Z.x z = s ∧ v (aux_sym_308 Z.x r z) * s ^ 2 = M
structure aux_sym_7087 (r : ZMod n → L) (M : ℝ) : Prop where
  sum : ∑ a, r a = 0
  small : aux_sym_270 v Z.x r M
  aux_sym_10740 : ∃ κ, 0 ≤ κ ∧ κ < M ∧ aux_sym_270 v Z.B (Z.zmodDef_259 r) κ
structure AuxNs423 (aux_sym_6549 : ZMod n → ℝ) : Prop where
  val : ∀ a, ∃ s : L, s ≠ 0 ∧ v s = aux_sym_6549 a
  step : ∀ a, Z.aux_decl_226 v (Z.x a) (aux_sym_6549 a) = aux_sym_6549 (a + 1)
  aux_sym_1002 : ∃ a, 0 < Z.auxDef_1921 v (Z.x a) (aux_sym_6549 a)
structure Integral (q : ℝ) : Prop where
  pos : 0 < q
  lt : q < 1
  pair : ∀ a b, a ≠ b → ∃ z : ℤ, v (Z.x a - Z.x b) = q ^ z
  aux_sym_1508 : ∀ a, ∃ z : ℤ, v (Z.aux_sym_1508 a) = q ^ z
  aux_sym_8048 : ∀ a b, a ≠ b → ∃ z : ℤ, Z.aux_sym_8048 v (Z.x a) (v (Z.x a - Z.x b)) = q ^ z
structure aux_sym_9762 (q W : ℝ) : Prop where
  aux_sym_939 : AuxNs5212 v
  three : 2 ≤ e
  long : e + 3 ≤ n
  zero : Z.x 0 = 0
  one : Z.x 1 = 1
  int : Z.Integral v q
  aux_sym_4795 : ∃ t : L, v t = q
  pow : ∃ z : ℤ, W = q ^ z
  le : W ≤ Z.bound v
  good : Z.AuxNs2807 v → W ≤ q
def size (W : ℝ) (p : ZMod n × Finset (ZMod n)) : ℝ :=
  W * v (Z.aux_decl_691 p.2) * ∏ t ∈ AuxNs4840.aux_sym_5108 p, Z.aux_sym_8048 v (Z.x t) (Z.aux_sym_6 v t)
def auxDef_2282 (q : ℝ) (m : ℕ) : Prop := m ∣ n ∧ e + 1 ≤ m ∧ m < n ∧ (∀ a, v (Z.x a) ≤ 1) ∧ (∀ a, v (Z.aux_sym_1508 a) = 1) ∧
  (∀ a b, v (Z.x a - Z.x b) < 1 ↔ ∃ k : ℕ, b = a + (k * m : ℕ)) ∧ v (Z.aux_sym_199 - 1) ≤ q ^ (n / m)
end AuxNs1192

end aux_sym_5167.AuxNs5692
