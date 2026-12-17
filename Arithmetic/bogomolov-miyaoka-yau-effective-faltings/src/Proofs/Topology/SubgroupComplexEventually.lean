import Mathlib

noncomputable section

open Set Filter Topology Equiv

namespace aux_sym_5167.aux_sym_7962.Order

def aux_sym_10413 {T : Type} (c : T → T → ℝ) (r s t : T) : ℝ := c r s + c s t + c t r

def complexNormSumDef_4 {T : Type} (c : T → T → ℝ) : Prop := ∀ (k : ℕ) (x : Fin k → T) (v : Fin k → ℂ), ∑ i, v i = 0 →
  4 * Real.pi * |∑ i, ∑ j, c (x i) (x j) * (v i).re * (v j).im| ≤ (∑ i, ‖v i‖) ^ 2

structure AuxStruct220 {T : Type} (c : T → T → ℝ) : Prop where
  anti : ∀ s t, c s t = -c t s
  bound : ∀ r s t, |aux_sym_10413 c r s t| ≤ 1 / 2
  aux_sym_8827 : complexNormSumDef_4 c

def aux_sym_239 : Prop := ∀ (k : ℕ) (v : Fin k → ℂ), ∑ i, v i = 0 →
  2 * Real.pi * |∑ j, ∑ i with i < j, (star (v i) * v j).im| ≤ (∑ i, ‖v i‖) ^ 2

def auxDef_6424 : Prop := ∀ (T : Type) [LinearOrder T] (z : T ≃o T), (∀ s t, ∃ n : ℕ, t < z^[n] s) →
  ∃ c : T → T → ℝ, AuxStruct220 c ∧ (∀ s t, c s (z t) = c s t + 1) ∧
    ∀ g : T → T, StrictMono g → (∀ t, g (z t) = z (g t)) → ∀ s t, c (g s) (g t) = c s t

def aux_decl_989 {Γ : Type} [Group Γ] (W : Γ → ℤ) (g h : Γ) : ℤ := W g + W (g⁻¹ * h) - W h

structure SubgroupStruct {Γ : Type} [Group Γ] (W : Γ → ℤ) (δ : Γ) : Prop where
  inv : ∀ g, W g⁻¹ = -W g
  unit : ∀ g h, g ≠ 1 → h ≠ 1 → g ≠ h → aux_decl_989 W g h = 1 ∨ aux_decl_989 W g h = -1
  least : ∀ g, g ≠ 1 → g ≠ δ → aux_decl_989 W δ g = 1
  aux_sym_9499 : ∀ g ∉ Subgroup.zpowers δ, ∀ h ∉ Subgroup.zpowers δ, ∃ n : ℕ, aux_decl_989 W (δ ^ n * g) h = 1

def subgroupDef_22 : Prop := ∀ (Γ : Type) [Group Γ] (W : Γ → ℤ) (δ : Γ), SubgroupStruct W δ →
  ∃ c : {g // g ∉ Subgroup.zpowers δ} → {g // g ∉ Subgroup.zpowers δ} → ℝ, AuxStruct220 c ∧
    (∀ s t t', t'.1 = δ⁻¹ * t.1 * δ → c s t' = c s t + 1) ∧ ∀ φ : MulAut Γ, φ δ = δ → (∀ g, W (φ g) = W g) →
      ∀ s t s' t', s'.1 = φ s.1 → t'.1 = φ t.1 → c s' t' = c s t

abbrev aux_sym_348 (d : ℕ) : Type := PresentedGroup (range fun i : Fin d => FreeGroup.of i * FreeGroup.of i)

variable {d : ℕ}

def gen (i : Fin d) : aux_sym_348 d := PresentedGroup.of i

def aux_sym_133 (l : List (Fin d)) : aux_sym_348 d := (l.map gen).prod

def aux_sym_22 (l : List (Fin d)) : Prop := l.IsChain (· ≠ ·)

def aux_sym_302 : Option (Fin d) → Option (Fin d) → ℤ
  | some a, some b => Int.sign (((b : ℕ) : ℤ) - (a : ℕ))
  | _, _ => 0

def aux_sym_7863 : List (Fin d) → ℤ
  | a :: b :: l => aux_sym_302 (some a) (some b) + aux_sym_7863 (b :: l)
  | _ => 0

def aux_decl_501 (g : aux_sym_348 d) : ℤ := aux_sym_7863 (Classical.epsilon fun l => aux_sym_22 l ∧ aux_sym_133 l = g)

def aux_sym_160 (P : Finset (Fin d)) : aux_sym_348 d := aux_sym_133 ((List.finRange d).filter (· ∈ P))

def AuxNs40 : Prop := ∀ (d : ℕ) (g : aux_sym_348 d), ∃! l, aux_sym_22 l ∧ aux_sym_133 l = g

def AuxNs364 : Prop := ∀ d : ℕ, (∀ l : List (Fin d), aux_sym_22 l → aux_decl_501 (aux_sym_133 l) = aux_sym_7863 l) ∧
  (∀ u v : List (Fin d), aux_sym_7863 (u ++ v) = aux_sym_7863 u + aux_sym_302 u.getLast? v.head? + aux_sym_7863 v) ∧
  (∀ g : aux_sym_348 d, aux_decl_501 g⁻¹ = -aux_decl_501 g) ∧
  (∀ l l' : List (Fin d), ∃ u v w, l = u ++ v ∧ l' = u ++ w ∧ ∀ a, v.head? = some a → w.head? ≠ some a) ∧
  ∀ u v w : List (Fin d), aux_sym_22 (u ++ v) → aux_sym_22 (u ++ w) → (∀ a, v.head? = some a → w.head? ≠ some a) →
    aux_decl_989 aux_decl_501 (aux_sym_133 (u ++ v)) (aux_sym_133 (u ++ w)) =
      aux_sym_302 u.getLast? v.head? + aux_sym_302 v.head? w.head? - aux_sym_302 u.getLast? w.head?

def subgroupFinsetDef : Prop := ∀ (d : ℕ) (g : aux_sym_348 (d + 2)), ∀ h ∉ Subgroup.zpowers (aux_sym_160 (d := d + 2) Finset.univ),
  ∃ n : ℕ, aux_decl_989 aux_decl_501 (aux_sym_160 Finset.univ ^ n * g) h = 1

def finsetDef_7 : Prop := ∀ d : ℕ, SubgroupStruct (aux_decl_501 (d := d + 2)) (aux_sym_160 Finset.univ)

def subgroupFinsetDef_6 : Prop := ∀ (d : ℕ) (P : Finset (Fin d)),
  (P.Nonempty → P ≠ Finset.univ → aux_sym_160 P ∉ Subgroup.zpowers (aux_sym_160 (d := d) Finset.univ)) ∧
  ((∀ p ∈ P, ∀ q ∉ P, p < q) → aux_sym_160 Finset.univ = aux_sym_160 P * aux_sym_160 Pᶜ)

def auxDef_2442 (a b : Fin d) (φ : MulAut (aux_sym_348 d)) : Prop := (b : ℕ) = a + 1 ∧ φ (gen a) = gen b ∧
  φ (gen b) = gen b * gen a * gen b ∧ ∀ i, i ≠ a → i ≠ b → φ (gen i) = gen i

def AuxNs1031 (π : Perm (Fin d)) (φ : MulAut (aux_sym_348 d)) : Prop := ∀ p, φ (gen p) =
  (aux_sym_160 {q | π p < q ∧ π⁻¹ q < p})⁻¹ * gen (π p) * aux_sym_160 {q | π p < q ∧ π⁻¹ q < p}

def auxDef_9091 : Prop := ∀ (d : ℕ) (a b : Fin d), ((b : ℕ) = a + 1 → ∃ φ, auxDef_2442 a b φ) ∧ ∀ φ, auxDef_2442 a b φ →
  (∀ P : Finset (Fin d), (b ∈ P → a ∈ P) → φ (aux_sym_160 P) = aux_sym_160 (P.map (swap a b).toEmbedding)) ∧
  ∀ π ψ, π⁻¹ a < π⁻¹ b → AuxNs1031 π ψ → AuxNs1031 (swap a b * π) (φ * ψ)

def auxDef_9463 : Prop := ∀ (d : ℕ) (a b : Fin d) (φ : MulAut (aux_sym_348 d)), auxDef_2442 a b φ → ∀ g, aux_decl_501 (φ g) = aux_decl_501 g

def auxDef_13358 : Prop := ∀ (d : ℕ) (P : Perm (Fin d) → Prop), P 1 →
  (∀ (π : Perm (Fin d)) (a b : Fin d), (b : ℕ) = a + 1 → π⁻¹ a < π⁻¹ b → P π → P (swap a b * π)) → ∀ π, P π

def auxDef_8143 (π π' : Perm (Fin d)) : Prop := ∀ p q, p < q → π q < π p → π' (π q) < π' (π p)

def auxDef_10626 : Prop := ∀ d : ℕ, ∃ lift : Perm (Fin d) → MulAut (aux_sym_348 d),
  (∀ π π', auxDef_8143 π π' → lift (π' * π) = lift π' * lift π) ∧ (∀ π g, aux_decl_501 (lift π g) = aux_decl_501 g) ∧
  ∀ (π : Perm (Fin d)) (P : Finset (Fin d)), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
    lift π (aux_sym_160 P) = aux_sym_160 (P.map π.toEmbedding)

def subgroupEventuallyFilterDef {G : Type} [Group G] (N : ℕ → Subgroup G) : Prop :=
  (∀ j, (N j).Normal ∧ (N j).FiniteIndex) ∧ ∀ g ≠ (1 : G), ∀ᶠ j in atTop, g ∉ N j

def subgroupDef_2 : Prop := ∀ d : ℕ, ∃ N : ℕ → Subgroup (MulAut (aux_sym_348 d)), subgroupEventuallyFilterDef N

structure SubgroupFinsetStruct (d : ℕ) : Type 1 where
  G : Type
  [grp : Group G]
  N : ℕ → Subgroup G
  residual : subgroupEventuallyFilterDef N
  T : Type
  [act : MulAction G T]
  c : T → T → ℝ
  fld_912 : AuxStruct220 c
  aux_sym_5559 : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  z : Perm T
  aux_sym_2165 : ∀ (g : G) t, z (g • t) = g • z t
  fld_305 : ∀ s t, c s (z t) = c s t + 1
  lift : Perm (Fin d) → G
  lift_mul : ∀ π π', auxDef_8143 π π' → lift (π' * π) = lift π' * lift π
  low : Finset (Fin d) → T
  high : Finset (Fin d) → T
  aux_sym_10507 : ∀ P : Finset (Fin d), P.Nonempty → P ≠ Finset.univ →
    (∀ π : Perm (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) → lift π • low P = low (P.map π.toEmbedding)) ∧
    (∀ π : Perm (Fin d), (∀ p ∈ P, ∀ q ∉ P, p < q → π p < π q) → lift π • high P = high (P.map π.toEmbedding)) ∧
    ((∀ p ∈ P, ∀ q ∉ P, q < p) → high P = low P) ∧ ((∀ p ∈ P, ∀ q ∉ P, p < q) → high P = z (low P))

attribute [instance] SubgroupFinsetStruct.grp SubgroupFinsetStruct.act

def auxDef_4790 : Prop := ∀ d : ℕ, Nonempty (SubgroupFinsetStruct (d + 2))

def auxDef_7880 {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G) : Prop :=
  (∀ x, K x x = 1) ∧ ∀ x, ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x', K x x'' = K x' x'' * K x x'

def nhdsDef_3 : Prop := ∀ (B G F : Type) [TopologicalSpace B] [Group G] [MulAction G F] [Nonempty F]
  (K : B → B → G), auxDef_7880 K → ∃ t : TopologicalSpace (B × F), @IsCoveringMap (B × F) B t _ Prod.fst ∧
    ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x)

end aux_sym_5167.aux_sym_7962.Order
