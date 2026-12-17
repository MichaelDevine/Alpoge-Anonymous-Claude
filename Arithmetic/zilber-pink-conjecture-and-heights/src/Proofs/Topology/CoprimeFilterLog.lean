module

public import Proofs.Topology.ZmodPrimeTendsto2
public import Proofs.Topology.FrequentlyFilterFinset2
public import Proofs.Prime.Coprime

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs4096
open AuxNs1028

abbrev auxDef_6434 (R : AuxNs6363) (n : ℕ) : AuxNs6363 := { R with n := n }

structure aux_sym_9380 (R : AuxNs6363) (δ : ℝ) (a b c : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < a i ∧ a i < b i
  add : ∀ i, a i + b i = c i
  aux_sym_1175 : ∀ i, Nat.Coprime (a i) (b i)
  scale : ∀ i, R.J i = 2 * Real.log (c i)
  aux_sym_6549 : ∀ i, Real.log (UniqueFactorizationMonoid.radical (a i * b i * c i) : ℕ) ≤ (1 - δ) * Real.log (c i)

structure AuxNs1455 (R : AuxNs6363) (r₀ : ℕ) (a b c : ℕ → ℕ) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  v : ι → Fin 3
  e : ι → ℕ
  u : ι → ℕ → ℕ
  u' : ι → ℕ → ℕ
  he : ∀ f, 1 ≤ e f ∧ e f ≤ r₀ ^ 2
  eq : ∀ f i, ![a, b, c] (v f) i = u f i ^ e f * u' f i
  ok : ∀ f, (aux_sym_360.fin (u f)).AuxNs149 R ∧ 0 < (aux_sym_360.fin (u f)).depth R
  aux_sym_9193 : Pairwise fun f f' => (aux_sym_360.fin (u f)).AuxNs5081 R (.fin (u f'))

attribute [instance] AuxNs1455.fin

def aux_sym_584.τ (k : aux_sym_584) : Fin 7 → ℝ≥0 := ![k.aux_sym_2856, k.aux_sym_7745, k.aux_sym_2856, k.aux_sym_7745, 1, 1, 3 / 2]

section Points
variable (a b c : ℕ → ℕ)
def z₁ : aux_sym_3628 auxDef_283 := ![aux_sym_2745 a, aux_sym_2745 b, 0, 0, 0, 0, 0]
def z₂ : aux_sym_3628 auxDef_283 := ![aux_sym_2745 a, aux_sym_2745 b, aux_sym_2745 a, aux_sym_2745 b, 0, 0, 0]
def aux_sym_8275 (u u' : ℕ → ℕ) : aux_sym_3628 auxDef_283 := ![aux_sym_2745 a, aux_sym_2745 b, 0, 0, aux_sym_2745 u, aux_sym_2745 u', aux_sym_2745 u]
def aux_sym_529 (u : ℕ → ℕ) : aux_sym_3628 auxDef_283 := ![aux_sym_2745 a, aux_sym_2745 b, aux_sym_2745 a, aux_sym_2745 b, 0, 0, aux_sym_2745 u]
end Points

abbrev auxDef_1038 (V : Type) := aux_sym_7815 (AuxNs4792 V) × aux_sym_7815 (AuxNs4792 V)

namespace aux_sym_584
variable (k : aux_sym_584) {R : AuxNs6363} {a b c : ℕ → ℕ}
def S₁ (a b : ℕ → ℕ) : aux_sym_7815 (AuxNs4792 (aux_sym_3628 auxDef_283)) := .atom (.t (z₁ a b) aux_sym_62 (3 * k.θ))
def S₂ (a b : ℕ → ℕ) : aux_sym_7815 (AuxNs4792 (aux_sym_3628 auxDef_283)) := .atom (.t (z₂ a b) Finset.univ k.θ)
def listDef_13 (F : AuxNs1455 R k.r₀ a b c) (f : F.ι) : List (auxDef_1038 (aux_sym_3628 auxDef_283)) :=
  let z := aux_sym_8275 a b (F.u f) (F.u' f)
  [(k.S₁ a b, .atom (.t z aux_sym_62 (3 * k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z aux_sym_62 (3 * k.θ + k.θ)), up _ (k.a (F.v f) (F.e f))),
    (.atom (.t z aux_sym_62 (3 * k.θ + k.θ)), .atom (.t z {6} (3 * k.θ + k.θ)))]
def finsetListDef_4 (a b c : ℕ → ℕ) (v : Fin 3) : List (auxDef_1038 (aux_sym_3628 auxDef_283)) :=
  let z := aux_sym_529 a b (![a, b, c] v)
  [(k.S₂ a b, .atom (.t z Finset.univ (k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z Finset.univ (k.θ + k.θ)), .atom (.t (z₁ a b) aux_sym_62 (k.θ + k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z Finset.univ (k.θ + k.θ)), up _ (k.d v)),
    (.atom (.t z Finset.univ (k.θ + k.θ)), .atom (.t z {6} (k.θ + k.θ)))]
open Classical in
def aux_sym_1882 (F : AuxNs1455 R k.r₀ a b c) : List (auxDef_1038 (aux_sym_3628 auxDef_283)) :=
  ((Finset.univ.filter fun f => 0 < k.g (F.e f)).toList.flatMap (k.listDef_13 F)) ++ k.finsetListDef_4 a b c 1 ++ k.finsetListDef_4 a b c 2
def aux_decl_348 (a b : ℕ → ℕ) : auxDef_1038 (aux_sym_3628 auxDef_283) := (k.S₂ a b, up _ k.k₂)
structure AuxNs2103 : Prop where
  θ : 0 < k.θ
  aux_sym_2856 : 0 < k.aux_sym_2856 ∧ k.aux_sym_2856 ≤ 1
  aux_sym_7745 : 1 / 2 < k.aux_sym_7745 ∧ k.aux_sym_7745 ≤ 1
  γ₁ : 0 ≤ k.γ₁
  γ₂ : 0 ≤ k.γ₂ ∧ k.γ₂ < k.g₂
end aux_sym_584

def AuxNs4792.aux_sym_7570 (R : AuxNs6363) (τ : Fin 7 → ℝ≥0) : AuxNs4792 (aux_sym_3628 auxDef_283) → Prop
  | .t z _ _ => AuxNs4096.aux_sym_7570 R τ z
  | .c _ _ => True

def aux_sym_4504.ev {X : aux_sym_2678} {R : AuxNs6363} {τ} (W : aux_sym_4504 X R τ) (s : AuxStruct286) (x : aux_sym_7815 (AuxNs4792 (aux_sym_3628 auxDef_283))) : W.𝔏 :=
  (x.aux_decl_5 (s.S R.n)).eval W.val

end aux_sym_4249.AuxNs4096
