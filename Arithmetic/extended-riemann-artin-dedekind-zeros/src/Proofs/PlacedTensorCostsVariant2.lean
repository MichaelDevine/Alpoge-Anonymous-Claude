module

public import Mathlib

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

variable {V V' : Type} {X Y : V → Type}

def aux_decl_727 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (A : ∀ v, X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ :=
  ∑ y : ∀ v, Y v, (∏ v, A v (x v) (y v)) * T y

def AuxNs451 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℚ, ∀ x, S x = aux_decl_727 A T x

def AuxNs2818 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℤ, ∀ x, S x = aux_decl_727 (fun v a b => (A v a b : ℚ)) T x

def aux_sym_6806 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, X v × Y v) : ℚ :=
  S (fun v => (z v).1) * T fun v => (z v).2

def aux_decl_529 {ι : Type} [Fintype ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ)
    (z : ∀ v, ∀ i, X i v) : ℚ :=
  ∏ i, T i fun v => z v i

def aux_sym_9569 (n : ℕ) (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin n → X v) : ℚ :=
  ∏ i, T fun v => z v i

def push (h : V → V') (T : (∀ v, X v) → ℚ) (z : V' → ∀ v, X v) : ℚ :=
  T fun v => z (h v) v

def finset_aux {A : Type} [DecidableEq A] (S : Finset V) (z : V → A) : ℚ :=
  if ∀ u ∈ S, ∀ v ∈ S, z u = z v then 1 else 0

def aux_sym_8914 {A : Type} (u : V) (G : A → (∀ v, X v) → ℚ) (z : ∀ v, X v × A) : ℚ :=
  G (z u).2 fun v => (z v).1

def Integral (T : (∀ v, X v) → ℚ) : Prop := ∀ x, ∃ n : ℤ, T x = n

def aux_decl_897 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)]
    (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) : (∀ v, X v) → ℚ :=
  aux_decl_727 (fun v a b => (A v a b : ℚ)) T

def AuxNs1756 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (θ acc : ℝ) (J : ℕ)
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (A : Fin J → ∀ v, X v → Y v → SignType) (h : Fin J → ℕ) (Z : (∀ v, X v) → ℤ),
    ∀ x, |θ * S x - ∑ j, (aux_decl_897 (A j) T x : ℝ) / 2 ^ h j - Z x| ≤ acc

structure AuxNs5159 where
  mem : Set (ℝ → ℝ)
  const : ∀ n₀ : ℝ, (fun _ => n₀) ∈ mem
  max : ∀ f ∈ mem, ∀ g ∈ mem, ∃ h ∈ mem, ∀ C ≥ 1, f C ≤ h C ∧ g C ≤ h C
  lin : ∀ f ∈ mem, ∀ K ≥ (1 : ℝ), ∃ h ∈ mem, ∀ C ≥ 1,
    K * f (K * C) + K * C ≤ h C

def AuxNs5159.aux_decl_103 : AuxNs5159 where
  mem := Set.univ
  const _ := trivial
  max f _ g _ :=
    ⟨fun C => Max.max (f C) (g C), trivial, fun _ _ => ⟨le_max_left .., le_max_right ..⟩⟩
  lin f _ K _ := ⟨fun C => K * f (K * C) + K * C, trivial, fun _ _ => le_rfl⟩

def AuxNs5159.powerBounded (A : ℕ) (hA : 1 ≤ A) : AuxNs5159 where
  mem := {f | ∃ n₀ : ℝ, ∀ C ≥ 1, f C ≤ n₀ * C ^ A}
  const n₀ := ⟨|n₀|, fun C hC =>
    (le_abs_self n₀).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hC))⟩
  max := by
    rintro f ⟨a, ha⟩ g ⟨b, hb⟩
    refine ⟨fun C => Max.max a b * C ^ A, ⟨_, fun _ _ => le_rfl⟩, fun C hC => ?_⟩
    have hp : 0 ≤ C ^ A := by positivity
    exact ⟨(ha C hC).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp),
      (hb C hC).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp)⟩
  lin := by
    rintro f ⟨a, ha⟩ K hK
    refine ⟨fun C => (K * (a * K ^ A) + K) * C ^ A, ⟨_, fun _ _ => le_rfl⟩, fun C hC => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left
      (ha (K * C) (one_le_mul_of_one_le_of_one_le hK hC)) (zero_le_one.trans hK)
    have h2 := mul_le_mul_of_nonneg_left
      (le_self_pow₀ hC (by omega : A ≠ 0)) (zero_le_one.trans hK)
    rw [mul_pow] at h1
    show _ ≤ (K * (a * K ^ A) + K) * C ^ A
    linarith

def AuxNs3436 (O : AuxNs5159) [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
    ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      AuxNs1756 θ (Real.exp (-C * n)) J (aux_sym_9569 n S) (aux_sym_9569 n T)

def IsTensorDegenerationAt [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)]
    (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    Prop :=
  ∀ x, ∀ i ≤ e, (∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * Polynomial.C (T z)).coeff i =
    if i = e then S x else 0

structure AuxNs835 (P : Type) : Type 1 where
  V : Type
  X : V → Type
  [fld_298 : Fintype V]
  [fld_386 : DecidableEq V]
  [h_step_24426 : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → P

attribute [instance] AuxNs835.fld_298 AuxNs835.fld_386 AuxNs835.h_step_24426

abbrev aux_sym_2072 {P : Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P) : AuxNs835 P :=
  ⟨V, X, T, y⟩

noncomputable def AuxNs835.sumLogIndexCard {P : Type} (x : AuxNs835 P) : ℝ :=
  ∑ v, Real.log (Fintype.card (x.X v))

def AuxNs835.AuxNs1751 {P : Type} (x : AuxNs835 P) (N : ℝ) : Prop :=
  ∃ A : ∀ v, Finset (x.X v), (∀ z, x.T z ≠ 0 → ∀ v, z v ∈ A v) ∧
    ∑ v, Real.log (A v).card ≤ N

structure AuxStruct18 (P : Type) where
  val : AuxNs835 P → ℝ
  zero : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (y : V → P), val (aux_sym_2072 (0 : (∀ v, X v) → ℚ) y) = 0
  mono : ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), AuxNs451 S T →
    S ≠ 0 → val (aux_sym_2072 S y) ≤ val (aux_sym_2072 T y)
  mul : ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), S ≠ 0 → T ≠ 0 →
    val (aux_sym_2072 (aux_sym_6806 S T) y) = val (aux_sym_2072 S y) + val (aux_sym_2072 T y)
  push : ∀ {V V' : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X v)] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P),
    T ≠ 0 → val (aux_sym_2072 (push h T) y) = val (aux_sym_2072 T (y ∘ h))
  add : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (S T : (∀ v, X v) → ℚ) (y : V → P), S ≠ 0 → T ≠ 0 → S + T ≠ 0 →
    val (aux_sym_2072 (S + T) y) ≤ max (val (aux_sym_2072 S y)) (val (aux_sym_2072 T y)) +
      val (aux_sym_2072 (finset_aux (A := Bool) (univ : Finset V)) y)
  aux_sym_10984 : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (y : V → P), (∀ u v, y u = y v) → val (aux_sym_2072 T y) = 0

namespace AuxStruct18
variable {P : Type} (F : AuxStruct18 P)

noncomputable def g [Fintype V] [DecidableEq V] (y : V → P) : ℝ :=
  F.val (aux_sym_2072 (finset_aux (A := Bool) (univ : Finset V)) y) / Real.log 2

noncomputable def d (p q : P) : ℝ := F.g ![p, q]

def AuxNs462 (O : AuxNs5159) : Prop :=
  ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), Integral S →
    Integral T → S ≠ 0 → T ≠ 0 → AuxNs3436 O S T → F.val (aux_sym_2072 S y) ≤ F.val (aux_sym_2072 T y)

abbrev IsMonotoneForDyadicRestriction : Prop := F.AuxNs462 AuxNs5159.aux_decl_103

def AuxNs1162 (F G : AuxStruct18 P) : Prop := ∀ x, F.val x ≤ G.val x

end AuxStruct18

structure AuxNs4435 (P : Type) extends AuxStruct18 P where
  aux_sym_3431 : P → P → ℝ → P
  d_interpolate_eq : ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1, toAuxStruct18.d p (aux_sym_3431 p q r) = r * toAuxStruct18.d p q ∧
    toAuxStruct18.d (aux_sym_3431 p q r) q = (1 - r) * toAuxStruct18.d p q

def HasStrictFourCycleDiagonalCost (O : AuxNs5159) : Prop :=
  ∃ F : AuxStruct18 (Fin 4), F.AuxNs462 O ∧
    max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) < F.d 0 2 + F.d 1 3

end aux_sym_4249
