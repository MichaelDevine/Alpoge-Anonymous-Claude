module

public import Proofs.ZMod.ZmodPrimeNnreal42

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs4096
open AuxNs1028

abbrev zmodPrimeDef_10 := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ℝ →
  aux_sym_7815 (AuxNs4792 (aux_sym_3628 (ZMod (p ^ n)))) → aux_sym_7815 (AuxNs4792 (aux_sym_3628 (ZMod (p ^ n)))) → ℝ
abbrev aux_sym_2678 := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ), AuxNs5297 W n → ℝ → Prop

def aux_sym_62 : Finset (Fin 7) := {0, 1, 4, 5, 6}
def sig {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → A) : aux_sym_3628 A :=
  ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v, ![z 0, z 1 ^ e * z 2, z 0] v, 0, 0, z 1, z 2, z 1]
def auxDef_9556 {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → A) : aux_sym_3628 A :=
  ![z 0, z 1, z 0, z 1, 0, 0, ![z 0, z 1, z 0 + z 1] v]
def aux_sym_7090 (d B : ℕ) : List (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Fin (B + 1))).toList.map fun z i => ((z i : ℕ) : ℤ)
def up (A : Type) [IntCast A] (x : aux_sym_7815 (AuxNs4792 (aux_sym_3628 ℤ))) : aux_sym_7815 (AuxNs4792 (aux_sym_3628 A)) :=
  x.map (AuxNs4792.map fun z l => (z l : A))

structure aux_sym_584 where
  n : ℕ
  r₀ : ℕ
  B : ℕ
  θ : ℝ
  g : ℕ → ℝ
  aux_sym_2856 : ℝ≥0
  aux_sym_7745 : ℝ≥0
  γ₁ : ℝ
  g₂ : ℝ
  γ₂ : ℝ
  aux_sym_4184 : ℝ

namespace aux_sym_584
variable (c : aux_sym_584)
def aux_sym_7367 : Fin 7 → ℝ≥0 := ![0, 0, 0, 0, 1, 1, 1]
def w₁ : Fin 7 → ℝ≥0 := ![c.aux_sym_2856, c.aux_sym_7745, 0, 0, 0, 0, 0]
def w₂ : Fin 7 → ℝ≥0 := ![c.aux_sym_2856, c.aux_sym_7745, c.aux_sym_2856, c.aux_sym_7745, 0, 0, 0]
def h {V : Type} : aux_sym_7815 (AuxNs4792 V) := .atom (.c aux_sym_7367 c.θ)
def o (γ : ℝ) : aux_sym_7815 (AuxNs4792 (aux_sym_3628 ℤ)) := .atom (.t 0 {6} γ)
def a (v : Fin 3) (e : ℕ) : aux_sym_7815 (AuxNs4792 (aux_sym_3628 ℤ)) :=
  .listDef_3 (.atom (.t (sig v e 0) aux_sym_62 (5 * c.θ))) ((aux_sym_7090 3 c.B).map fun z => .atom (.t (sig v e z) aux_sym_62 (5 * c.θ)))
def d (v : Fin 3) : aux_sym_7815 (AuxNs4792 (aux_sym_3628 ℤ)) :=
  .listDef_3 (.atom (.t (auxDef_9556 v 0) Finset.univ (3 * c.θ)))
    ((aux_sym_7090 2 c.B).map fun z => .atom (.t (auxDef_9556 v z) Finset.univ (3 * c.θ)))
open Classical in
def types : Finset (Fin 3 × ℕ) := (Finset.univ ×ˢ Finset.Icc 1 (c.r₀ ^ 2)).filter fun q => 0 < c.g q.2
def k₁ : aux_sym_7815 (AuxNs4792 (aux_sym_3628 ℤ)) :=
  .listDef_3 (c.h ⊔ .atom (.c c.w₁ c.γ₁)) (c.types.toList.map fun q => c.a q.1 q.2 ⊓ o (c.g q.2 + 4 * c.θ))
def k₂ : aux_sym_7815 (AuxNs4792 (aux_sym_3628 ℤ)) :=
  .listDef_3 (c.h ⊔ .atom (.c c.w₂ c.γ₂)) ([1, 2].map fun v => c.k₁ ⊓ c.d v ⊓ o (c.g₂ + 2 * c.θ))

structure AuxStruct299 (D : zmodPrimeDef_10) (p : ℕ) [Fact p.Prime] (N : ℝ) : Prop where
  free : ∀ (z z' : aux_sym_3628 (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, z l = z' l) → 0 ≤ θ' →
    D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T θ')) = 0
  zmod_finset_fld_3 : ∀ (z z' : aux_sym_3628 (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) →
    0 ≤ θ' → D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T (θ' + c.θ)) ⊔ c.h) = 0
  aux_sym_3587 : ∀ q ∈ c.types, ∀ z, D p c.n N (.atom (.t (sig q.1 q.2 z) aux_sym_62 (4 * c.θ))) (up _ (c.a q.1 q.2)) = 0
  finset_fld_2 : ∀ v z, D p c.n N (.atom (.t (auxDef_9556 v z) Finset.univ (2 * c.θ))) (up _ (c.d v)) = 0
  zmod_fld_10 : ∀ x y : ZMod (p ^ c.n), IsUnit y → IsUnit (x + y) →
    c.aux_sym_4184 ≤ D p c.n N (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ c.θ)) (up _ c.k₂)
end aux_sym_584

def primeNnrealDef (D : zmodPrimeDef_10) : Prop :=
  ∃ C : ℝ, ∀ (r₀ : ℕ) (L : ℝ) (aux_sym_2856 aux_sym_7745 : ℝ≥0), 1 ≤ r₀ → aux_sym_2856 ≤ 3 / 5 → 1 / 2 ≤ aux_sym_7745 → aux_sym_7745 ≤ 3 / 5 →
    ∃ (c : aux_sym_584) (T Λ N₀ P₀ : ℝ), c.r₀ = r₀ ∧ c.aux_sym_2856 = aux_sym_2856 ∧ c.aux_sym_7745 = aux_sym_7745 ∧ 0 < c.n ∧ 0 < T ∧ L ≤ Λ ∧ 0 < c.θ ∧ 0 < c.aux_sym_4184 ∧
      (∀ e : ℕ, 1 ≤ e → e ≤ r₀ ^ 2 → T * ((e - 1) * Λ - C * e) ≤ c.g e) ∧
      0 ≤ c.γ₁ ∧ c.γ₁ ≤ T * ((aux_sym_2856 + aux_sym_7745) * Λ + C) ∧ 0 ≤ c.γ₂ ∧ c.γ₂ < c.g₂ ∧
      ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), P₀ ≤ p → N₀ ≤ N → N ^ 3 ≤ p → c.AuxStruct299 D p N

def zmodPrimeListDef_2 (X : aux_sym_2678) (D : zmodPrimeDef_10) : Prop :=
  ∀ (n : ℕ) {V : Type} (𝒲 : List (aux_sym_7815 (AuxNs4792 V) × aux_sym_7815 (AuxNs4792 V))) (η : ℝ), 0 < n →
    (∀ q ∈ 𝒲, q.1.AuxNs366 AuxNs4792.AuxNs149 ∧ q.2.AuxNs366 AuxNs4792.AuxNs149) → 0 < η →
    ∃ (s : AuxStruct286) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (ζ : AuxNs5297 W n) (σ : ℝ)
      (E : AuxStruct196 n → aux_sym_1797 → ZMod (p ^ n)) (y : V → aux_sym_3628 (ZMod (p ^ n))),
      X p W n ζ (σ ^ 2) → AuxNs2909 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      let val := fun x : aux_sym_7815 (AuxNs470 (aux_sym_3628 (ZMod (p ^ n))) n) => x.eval (aux_sym_7011 ζ E σ)
      let h_step_2559 := AuxStruct315.rel (val (s.M n)) (val (s.AuxStruct4 n))
      v₀ ≤ h_step_2559 ∧ ∀ q ∈ 𝒲,
        |AuxStruct315.rel (val ((q.1.map (AuxNs4792.map y)).aux_decl_5 (s.S n))) (val ((q.2.map (AuxNs4792.map y)).aux_decl_5 (s.S n))) -
          h_step_2559 * D p n (s.N * σ) (q.1.map (AuxNs4792.map y)) (q.2.map (AuxNs4792.map y))| ≤ η * h_step_2559

def aux_sym_7570 (R : AuxNs6363) (τ : Fin 7 → ℝ≥0) (x : aux_sym_3628 auxDef_283) : Prop :=
  ∀ l, R.AuxNs408 (x l) ∧ R.aux_decl_53 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l

def aux_sym_81 (i m : ℕ) (x : aux_sym_3628 auxDef_283) : aux_sym_3628 (ZMod m) := fun l => (x l i : ZMod m)

structure aux_sym_4504 (X : aux_sym_2678) (R : AuxNs6363) (τ : Fin 7 → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : aux_sym_7861 𝔏]
  val : AuxNs470 (aux_sym_3628 auxDef_283) R.n → 𝔏
  Tight : aux_sym_3628 auxDef_283 → Set 𝔏
  aux_sym_9982 : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, aux_sym_7570 R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : aux_sym_788 R.n → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  aux_sym_1162 : ∀ x : AuxNs470 (aux_sym_3628 auxDef_283) R.n, aux_sym_7570 R τ x.y → x.AuxNs11 → val x ∈ Tight x.y
  fld_2105 : ∀ z, aux_sym_7570 R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  fld_1161 : ∀ z, aux_sym_7570 R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  aux_sym_10708 : ∀ y : aux_sym_3628 ℤ, Tight (fun l => (y l : auxDef_283)) = Tight 0
  aux_sym_1447 : ∀ u g S S', (aux_sym_360.fin u).AuxNs149 R → 0 ≤ g → aux_sym_9982 u g S S' ≤ (aux_sym_360.fin u).depth R * g * AuxStruct315.rel S S'
  aux_sym_7907 : ∀ u g S S' S'', (aux_sym_360.fin u).AuxNs149 R → 0 ≤ g → aux_sym_9982 u g S S'' ≤ aux_sym_9982 u g S S' + aux_sym_9982 u g S' S''
  aux_sym_3769 : ∀ u g z S', (aux_sym_360.fin u).AuxNs149 R → 0 ≤ g → aux_sym_7570 R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    aux_sym_9982 u g (S₁ ⊔ S₂) S' ≤ aux_sym_9982 u g S₁ S' + aux_sym_9982 u g S₂ S'
  aux_sym_1935 : ∀ u g z S, (aux_sym_360.fin u).AuxNs149 R → 0 ≤ g → aux_sym_7570 R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    aux_sym_9982 u g S (S₁ ⊓ S₂) ≤ aux_sym_9982 u g S S₁ + aux_sym_9982 u g S S₂
  con : ∀ u g z s β, (aux_sym_360.fin u).AuxNs149 R → 0 < (aux_sym_360.fin u).depth R → 2 * (aux_sym_360.fin u).depth R < τ 6 → 0 ≤ g → aux_sym_7570 R τ z →
    z 6 = aux_sym_2745 u → (∀ b, s b = if aux_sym_788.aux_sym_73 b = 6 then 1 else 0) → aux_sym_9982 u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  aux_sym_8576 : ∀ {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) z (ω : Fin 7 → ℝ≥0) (γ : ℝ) S K,
    (∀ f, (aux_sym_360.fin (u f)).AuxNs149 R ∧ 0 ≤ g f) → Pairwise (fun f f' => (aux_sym_360.fin (u f)).AuxNs5081 R (.fin (u f'))) →
    aux_sym_7570 R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z → K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω β.aux_sym_73, 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω β.aux_sym_73, γ⟩ ≤ K →
    (∑ f, (aux_sym_360.fin (u f)).depth R * g f - γ) * AuxStruct315.rel S K ≤ ∑ f, aux_sym_9982 (u f) (g f) S K
  W : ∀ P : Nat.Primes, aux_sym_1256.zmodPrimeDef_17 P
  ζ : ∀ p : ℕ × Nat.Primes, AuxNs5297 (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, AuxStruct196 R.n → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.filterComapDef, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ AuxNs2909 fun ω α => E p α ω
  aux_sym_7269 : Tendsto σ R.filterComapDef atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.filterComapDef, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : aux_sym_7815 (AuxNs470 (aux_sym_3628 auxDef_283) R.n), x.AuxNs366 (fun a => aux_sym_7570 R τ a.y ∧ a.AuxNs11) →
    x'.AuxNs366 (fun a => aux_sym_7570 R τ a.y ∧ a.AuxNs11) →
    Tendsto (fun p : ℕ × Nat.Primes => AuxStruct315.rel ((x.map (AuxNs470.map (aux_sym_81 p.1 _))).eval (aux_sym_7011 (ζ p) (E p) (σ p)))
      ((x'.map (AuxNs470.map (aux_sym_81 p.1 _))).eval (aux_sym_7011 (ζ p) (E p) (σ p)))) R.filterComapDef (𝓝 (AuxStruct315.rel (x.eval val) (x'.eval val)))

attribute [instance] aux_sym_4504.rk

def nnrealDef_64 (X : aux_sym_2678) : Prop :=
  ∀ (R : AuxNs6363) (τ : Fin 7 → ℝ≥0), 0 < R.n → (∀ l, 0 < τ l ∧ τ l < 2 ∧ ∃ q : ℚ, (τ l : ℝ) = q) → Nonempty (aux_sym_4504 X R τ)

end aux_sym_4249.AuxNs4096
