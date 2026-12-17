import Proofs.General.AuxLemmas772

noncomputable section

open Set Filter Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs102
open Order

variable {d : ℕ} {V : Type} [DecidableEq V]

def aux_sym_159 (e : Sym2 V) : Perm V := Sym2.lift ⟨fun p q => swap p q, swap_comm⟩ e

def aux_sym_7360 (ε : Fin d → Sym2 V) : V → List (Fin d) → V × List (Fin d)
  | v, [] => (v, [])
  | v, i :: l => if v ∈ ε i then ((aux_sym_7360 ε (aux_sym_159 (ε i) v) l).1, i :: (aux_sym_7360 ε (aux_sym_159 (ε i) v) l).2) else aux_sym_7360 ε v l

def aux_sym_1319 (g : Order.aux_sym_348 d) : List (Fin d) := Classical.epsilon fun l => aux_sym_22 l ∧ aux_sym_133 l = g

def auxDef_106 (ε : Fin d → Sym2 V) (v : V) (g : Order.aux_sym_348 d) : V := (aux_sym_7360 ε v (aux_sym_1319 g)).1

def aux_sym_310 (ε : Fin d → Sym2 V) (v : V) (g : Order.aux_sym_348 d) : Order.aux_sym_348 d := aux_sym_133 (aux_sym_7360 ε v (aux_sym_1319 g)).2

def aux_sym_60 (S : Finset (Fin d)) : Subgroup (Order.aux_sym_348 d) := Subgroup.closure (gen '' S)

def aux_sym_10349 (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) (g : Order.aux_sym_348 d) : Prop :=
  ∀ n : ℤ, aux_sym_310 ε v g ≠ aux_sym_310 ε v (aux_sym_160 S ^ n)

def aux_sym_223 (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) : Prop := ∃ n : ℕ, 0 < n ∧ aux_sym_310 ε v (aux_sym_160 S ^ n) = 1

def finsetCardDef_55 (ε : Fin d → Sym2 V) (S : Finset (Fin d)) : ℕ := Nat.card (Quot fun v w => auxDef_106 ε v (aux_sym_160 S) = w)

def aux_sym_9908 (φ : MulAut (Order.aux_sym_348 d)) (ε ε' : Fin d → Sym2 V) : Prop := φ (aux_sym_160 .univ) = aux_sym_160 .univ ∧ ∀ v g,
  auxDef_106 ε' v (φ g) = auxDef_106 ε v g ∧ (aux_sym_310 ε' v (φ g) = 1 ↔ aux_sym_310 ε v g = 1) ∧
    ∀ h, aux_decl_989 aux_decl_501 (aux_sym_310 ε' v (φ g)) (aux_sym_310 ε' v (φ h)) = aux_decl_989 aux_decl_501 (aux_sym_310 ε v g) (aux_sym_310 ε v h)

def AuxNs5938 (φ : MulAut (Order.aux_sym_348 d)) (ε : Fin d → Sym2 V) : Prop := ∀ v g, aux_sym_310 ε v (φ g) = aux_sym_310 ε v g

def aux_sym_55 (col : Fin d → ℕ) (i : Fin d) : Finset (Fin d) := {j | col j = col i}

def auxDef_9720 (col : Fin d → ℕ) (m : ℕ) (φ : MulAut (Order.aux_sym_348 d)) : Prop :=
  ∀ i, φ (gen i) = (aux_sym_160 (aux_sym_55 col i) ^ m)⁻¹ * gen i * aux_sym_160 (aux_sym_55 col i) ^ m

def auxDef_2301 (ε : Fin d → Sym2 V) : Prop := (∀ i, ¬(ε i).IsDiag) ∧ ∀ v w, ∃ n : ℕ, auxDef_106 ε v (aux_sym_160 .univ ^ n) = w

def AuxNs366 (P : ∀ {d : ℕ} {V : Type} [DecidableEq V] [Fintype V], (Fin (d + 2) → Sym2 V) → Prop) : Prop :=
  ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V), P ε

def cardDef_3 : Prop := AuxNs366 fun {_ V} _ _ ε => ∀ v,
  (∀ l, auxDef_106 ε v (aux_sym_133 l) = (aux_sym_7360 ε v l).1 ∧ aux_sym_310 ε v (aux_sym_133 l) = aux_sym_133 (aux_sym_7360 ε v l).2) ∧
  auxDef_106 ε v 1 = v ∧ aux_sym_310 ε v 1 = 1 ∧
  (∀ i, auxDef_106 ε v (gen i) = aux_sym_159 (ε i) v ∧ aux_sym_310 ε v (gen i) = if v ∈ ε i then gen i else 1) ∧ ∀ g,
    (∀ h, auxDef_106 ε v (g * h) = auxDef_106 ε (auxDef_106 ε v g) h ∧ aux_sym_310 ε v (g * h) = aux_sym_310 ε v g * aux_sym_310 ε (auxDef_106 ε v g) h) ∧
    auxDef_106 ε v (aux_sym_310 ε v g) = auxDef_106 ε v g ∧ aux_sym_310 ε v (aux_sym_310 ε v g) = aux_sym_310 ε v g ∧
    (aux_sym_7360 ε v (aux_sym_1319 (aux_sym_310 ε v g))).2 = aux_sym_1319 (aux_sym_310 ε v g) ∧ auxDef_106 ε v (g ^ (Fintype.card V).factorial) = v ∧
    ∀ S, g ∈ aux_sym_60 S → aux_sym_310 ε v g ∈ aux_sym_60 S ∧ ∀ i ∈ aux_sym_1319 g, i ∈ S

def auxDef_1842 : Prop := AuxNs366 fun ε => aux_sym_9908 1 ε ε ∧
  (∀ φ ε', aux_sym_9908 φ ε ε' → aux_sym_9908 φ⁻¹ ε' ε ∧ (∀ ψ ε'', aux_sym_9908 ψ ε' ε'' → aux_sym_9908 (ψ * φ) ε ε'') ∧
    ∀ v g, (∀ h, aux_sym_310 ε' v (φ g) = aux_sym_310 ε' v (φ h) ↔ aux_sym_310 ε v g = aux_sym_310 ε v h) ∧ (aux_sym_10349 ε' .univ v (φ g) ↔ aux_sym_10349 ε .univ v g)) ∧
  ∀ ε', (∀ i, ¬(ε i).IsDiag) → (∀ i, aux_sym_159 (ε' i) = aux_sym_159 (ε i)) → ε' = ε

def AuxNs1540 : Prop := AuxNs366 fun ε => ∀ a b φ ε', auxDef_2442 a b φ → ε' b = ε a → ε' a = (ε b).map (aux_sym_159 (ε a)) →
  ∃ u : _ → ℤ, ∀ v, ∀ g ∈ aux_sym_60 {a, b}, auxDef_106 ε' v (φ g) = auxDef_106 ε v g ∧ (aux_sym_310 ε' v (φ g) = 1 ↔ aux_sym_310 ε v g = 1) ∧
    aux_decl_501 (aux_sym_310 ε' v (φ g)) = aux_decl_501 (aux_sym_310 ε v g) + u (auxDef_106 ε v g) - u v

def auxDef_5619 : Prop := AuxNs366 fun ε => ∀ a b φ ε', auxDef_2442 a b φ → ε' b = ε a → ε' a = (ε b).map (aux_sym_159 (ε a)) →
  (∀ i, i ≠ a → i ≠ b → ε' i = ε i) → aux_sym_9908 φ ε ε'

def auxDef_6052 : Prop := AuxNs366 fun ε => ∀ π φ ε', AuxNs1031 π φ → (∀ i, ¬(ε i).IsDiag) →
  (∀ v i, auxDef_106 ε' v (φ (gen i)) = aux_sym_159 (ε i) v) → aux_sym_9908 φ ε ε'

def AuxNs3908 : Prop := AuxNs366 fun ε => ∀ S v, ∀ h ∈ aux_sym_60 S, aux_sym_310 ε v h ≠ 1 → aux_sym_310 ε v h ≠ aux_sym_310 ε v (aux_sym_160 S) →
  aux_decl_989 aux_decl_501 (aux_sym_310 ε v (aux_sym_160 S)) (aux_sym_310 ε v h) = 1

def AuxNs423 : Prop := AuxNs366 fun ε => ∀ S v,
  (¬aux_sym_223 ε S v → (Function.Injective fun n : ℤ => aux_sym_310 ε v (aux_sym_160 S ^ n)) ∧ ∀ m n : ℤ, m < n → 0 < m ∨ n < 0 →
    aux_decl_989 aux_decl_501 (aux_sym_310 ε v (aux_sym_160 S ^ m)) (aux_sym_310 ε v (aux_sym_160 S ^ n)) = 1) ∧
  ∀ h ∈ aux_sym_60 S, aux_sym_10349 ε S v h → ¬aux_sym_223 ε S v ∧ ¬aux_sym_223 ε S (auxDef_106 ε v h) ∧
    (∀ n : ℕ, 0 < n → aux_decl_989 aux_decl_501 (aux_sym_310 ε v (aux_sym_160 S ^ n)) (aux_sym_310 ε v h) = 1 ∧
      aux_decl_989 aux_decl_501 (aux_sym_310 ε v h) (aux_sym_310 ε v (h * aux_sym_160 S ^ n)) = 1) ∧
    (∀ g, ∀ᶠ n : ℕ in atTop, aux_decl_989 aux_decl_501 (aux_sym_310 ε v (aux_sym_160 S ^ n * g)) (aux_sym_310 ε v h) = 1) ∧
    ∀ g ∈ aux_sym_60 S, aux_sym_10349 ε S v g → ∀ (n : ℤ) w, auxDef_106 ε w (aux_sym_160 S ^ n) = v →
      aux_decl_989 aux_decl_501 (aux_sym_310 ε w (aux_sym_160 S ^ n * g)) (aux_sym_310 ε w (aux_sym_160 S ^ n * h)) = aux_decl_989 aux_decl_501 (aux_sym_310 ε v g) (aux_sym_310 ε v h)

def auxDef_1006 : Prop := AuxNs366 fun ε => ∀ S v, ∀ h ∈ aux_sym_60 S, aux_sym_10349 ε S v h → ∀ r r' : ℕ, 0 < r → auxDef_106 ε v (aux_sym_160 S ^ r) = v →
  aux_sym_310 ε v (aux_sym_160 S ^ r * h) ≠ aux_sym_310 ε v (h * aux_sym_160 S ^ r')

def AuxNs704 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V)
  (S : Finset (Fin (d + 2))), (∀ i, ¬(ε i).IsDiag) → (S.card + finsetCardDef_55 ε S = Fintype.card V ↔ ∀ v, aux_sym_223 ε S v)

def auxDef_7602 : Prop := AuxNs366 fun ε => ∀ φ col, aux_sym_9908 φ ε ε →
  (∀ i, φ (aux_sym_160 (aux_sym_55 col i)) = aux_sym_160 (aux_sym_55 col i) ∧ ∀ v, aux_sym_223 ε (aux_sym_55 col i) v) → AuxNs5938 φ ε

def finsetCardSumDef_19 : Prop := AuxNs366 fun ε => ∀ S, (∀ v (n : ℕ), (∀ j ∈ Icc 1 (n + 1), aux_sym_310 ε v (aux_sym_160 S ^ j) ≠ 1) →
    aux_decl_501 (aux_sym_310 ε v (aux_sym_160 S ^ (n + 1))) = ∑ j ∈ Finset.range (n + 1),
      ((aux_sym_1319 (aux_sym_310 ε (auxDef_106 ε v (aux_sym_160 S ^ j)) (aux_sym_160 S))).length : ℤ) - 2 * n - 1) ∧
  ((∀ i, ¬(ε i).IsDiag) → ∀ A : Finset _, (∀ i ∈ S, ∀ v ∈ A, aux_sym_159 (ε i) v ∈ A) →
    ∑ v ∈ A, (aux_sym_1319 (aux_sym_310 ε v (aux_sym_160 S))).length = 2 * Finset.card {i ∈ S | ∃ v ∈ A, v ∈ ε i})

def aux_sym_34 : Prop := AuxNs366 fun {d _} _ _ ε => ∀ col v, auxDef_2301 ε → Monotone col → ¬aux_sym_223 ε .univ v →
  (∃ n t : ℕ, aux_sym_10349 ε .univ v (aux_sym_160 .univ ^ n * aux_sym_160 {j | col j ≤ t})) ∨ ∃ i,
    (∀ j, col j ≠ col i → ∀ w, aux_sym_223 ε (aux_sym_55 col j) w) ∧ (aux_sym_55 col i).card + finsetCardDef_55 ε (aux_sym_55 col i) = d + 3 ∧
      ∀ w, ∀ g ∈ aux_sym_60 (aux_sym_55 col i), ∃ n : ℕ, auxDef_106 ε w g = auxDef_106 ε w (aux_sym_160 (aux_sym_55 col i) ^ n)

def auxDef_13338 : Prop := AuxNs366 fun ε => ∀ S v, (∀ i, ¬(ε i).IsDiag) → ¬aux_sym_223 ε S v → ∃ g ∈ aux_sym_60 S, aux_sym_10349 ε S v g

def cardDef_138 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.aux_sym_348 (d + 2))), (Fintype.card V).factorial ∣ m → Monotone col →
  auxDef_9720 col m φ → ∀ v g, (aux_sym_310 ε v (φ g) = 1 ↔ aux_sym_310 ε v g = 1) ∧
    (aux_sym_310 ε v (φ g) = aux_sym_310 ε v g ∨ aux_decl_989 aux_decl_501 (aux_sym_310 ε v g) (aux_sym_310 ε v (φ g)) = 1)

def AuxNs3 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.aux_sym_348 (d + 2))) (l : List (MulAut (Order.aux_sym_348 (d + 2)))), (∀ i, ¬(ε i).IsDiag) →
  0 < m → (Fintype.card V).factorial ∣ m → Monotone col → auxDef_9720 col m φ →
  (∀ ψ ∈ l, ∃ col', Monotone col' ∧ auxDef_9720 col' m ψ) → AuxNs5938 (l.prod * φ) ε → ∀ i v, aux_sym_223 ε (aux_sym_55 col i) v

structure SubgroupCardStruct [Fintype V] (ε₀ : Fin d → Sym2 V) (v : V) : Type 1 where
  G : Type
  [grp : Group G]
  N : ℕ → Subgroup G
  residual : subgroupEventuallyFilterDef N
  anti : Antitone N
  free : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1
  T : Type
  [act : MulAction G T]
  c : T → T → ℝ
  fld_912 : AuxStruct220 c
  aux_sym_5559 : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  κ : (Fin d → Sym2 V) → MulAut (Order.aux_sym_348 d) → (Fin d → Sym2 V) → G
  pt : (Fin d → Sym2 V) → Order.aux_sym_348 d → T
  aux_sym_8186 : ∀ ε, (∃ β, aux_sym_9908 β ε ε₀) →
    (∀ φ ε', aux_sym_9908 φ ε ε' → (∀ ψ ε'', aux_sym_9908 ψ ε' ε'' → κ ε (ψ * φ) ε'' = κ ε' ψ ε'' * κ ε φ ε') ∧
      ∀ g, aux_sym_10349 ε .univ v g → κ ε φ ε' • pt ε g = pt ε' (φ g)) ∧
    (∀ φ, aux_sym_9908 φ ε ε → (κ ε φ ε = 1 ↔ AuxNs5938 φ ε)) ∧ ∀ g, aux_sym_10349 ε .univ v g → ∀ (n : ℤ) s,
      c s (pt ε ((aux_sym_160 .univ ^ (Fintype.card V * n))⁻¹ * g * aux_sym_160 .univ ^ (Fintype.card V * n))) = c s (pt ε g) + n

attribute [instance] SubgroupCardStruct.grp SubgroupCardStruct.act

def cardDef_4 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  auxDef_2301 ε → ∃ c : {t // aux_sym_310 ε v t = t ∧ aux_sym_10349 ε .univ v t} → {t // aux_sym_310 ε v t = t ∧ aux_sym_10349 ε .univ v t} → ℝ, AuxStruct220 c ∧
    (∀ s t t', t'.1 = aux_sym_310 ε v ((aux_sym_160 .univ ^ Fintype.card V)⁻¹ * t.1 * aux_sym_160 .univ ^ Fintype.card V) →
      c s t' = c s t + 1) ∧
    ∀ φ, aux_sym_9908 φ ε ε → ∀ s t s' t', s'.1 = aux_sym_310 ε v (φ s.1) → t'.1 = aux_sym_310 ε v (φ t.1) → c s' t' = c s t

def subgroupDef_40 : Prop := AuxNs366 fun {d _} _ _ ε => ∀ H : Subgroup (MulAut (Order.aux_sym_348 (d + 2))), (∀ φ ∈ H, aux_sym_9908 φ ε ε) →
  ∃ N : ℕ → Subgroup H, Antitone N ∧ (∀ j, (N j).Normal ∧ (N j).FiniteIndex) ∧ ∀ φ : H, AuxNs5938 φ.1 ε ↔ ∀ j, φ ∈ N j

def auxDef_9024 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  auxDef_2301 ε → ¬aux_sym_223 ε .univ v → Nonempty (SubgroupCardStruct ε v)

end aux_sym_5167.aux_sym_7962.AuxNs102
