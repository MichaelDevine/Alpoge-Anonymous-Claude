import Mathlib

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5183
open Matrix Finset
abbrev aux_sym_8101 (r : ℕ) := Fin r → ℤ
abbrev aux_sym_9930 (ι : Type) := Matrix ι ι ℂ

section
variable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (aux_sym_8101 r)) (ϖ : aux_sym_8101 r)
def aux_sym_9152 (I : Finset (Fin r)) (v : aux_sym_8101 r) : Prop := v ⬝ᵥ A *ᵥ v = 2 ∧ ∀ i ∉ I, v i = 0
def aux_sym_9748 (I : Finset (Fin r)) (v : aux_sym_8101 r) : ℤ := ∑ i ∈ Iᶜ, v i
def auxDef_157 (I : Finset (Fin r)) : Prop := 2 ≤ #I ∧ ∀ S ⊆ I, S.Nonempty → (∀ i ∈ S, ∀ j ∈ I, A i j ≠ 0 → j ∈ S) → S = I
def wt (m : aux_sym_8101 r) : aux_sym_8101 r := ϖ - m ᵥ* A
structure aux_sym_9729 (I : Finset (Fin r)) (I' : Fin 2 → Finset (Fin r)) (β : Finset (aux_sym_8101 r)) : Prop where
  sub : ∀ i, I' i ⊆ I ∧ auxDef_157 A (I' i)
  aux_sym_7321 : ∀ b ∈ β, aux_sym_9152 A I b ∧ (∀ μ ∈ 𝓜, b ⬝ᵥ μ = 0) ∧ (∀ i, Odd (aux_sym_9748 (I' i) b)) ∧ ∀ b' ∈ β, b ≠ b' → b ⬝ᵥ A *ᵥ b' = 0
  aux_sym_5807 : ∀ i v, ∀ μ ∈ 𝓜, aux_sym_9152 A I v → v ⬝ᵥ μ ≠ 0 → Even (aux_sym_9748 (I' i) v) → aux_sym_9152 A (I' i) v
  tr : ∀ v, ∀ μ ∈ 𝓜, aux_sym_9152 A I v → v ⬝ᵥ μ ≠ 0 → (∀ b ∈ β, v ⬝ᵥ A *ᵥ b = 0) → ∃ i, Even (aux_sym_9748 (I' i) v)
  nd : ∀ i, ∃ μ ∈ 𝓜, (∃ j ∈ I' i, μ j ≠ 0) ∧ ∀ u u', u = 0 ∨ aux_sym_9152 A I u → u' = 0 ∨ aux_sym_9152 A I u' →
    (∀ j ∈ I' i, (A *ᵥ u) j = (A *ᵥ u') j) → u ⬝ᵥ μ = u' ⬝ᵥ μ
structure aux_sym_10804 (s : Finset (aux_sym_8101 r)) (col : Finset (Fin r)) : Prop where
  sym : Aᵀ = A
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∀ v : aux_sym_8101 r, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v
  con : auxDef_157 A univ
  z : 0 ∈ s ∧ ϖ ≠ 0
  aux_sym_8801 : ∀ m ∈ s, ∀ i, m + Pi.single i (wt A ϖ m i) ∈ s
  aux_sym_2926 : ∀ m ∈ s, ∀ i, |wt A ϖ m i| ≤ 1
  aux_sym_9054 : ∀ m ∈ s, m ≠ 0 → ∃ i, wt A ϖ m i = -1
  col : ∀ i j, i ≠ j → A i j ≠ 0 → (i ∈ col ↔ j ∉ col)
def Std {n : ℕ} (g : Fin n → Fin r) (k : Fin (n + 1)) (m : aux_sym_8101 r) : Prop :=
  ∀ i, wt A ϖ m (g i) = (if i.castSucc = k then 1 else 0) - if i.succ = k then 1 else 0
structure AuxStruct76 (s : Finset (aux_sym_8101 r)) (I' : Finset (Fin r)) (π : ℤ) {n : ℕ} (g : Fin n → Fin r) : Prop where
  aux_sym_1814 : A.submatrix g g = CartanMatrix.A n ∧ 2 ≤ n ∧ ∀ i, g i ∈ I'
  ex : ∃ m ∈ s, Even (aux_sym_9748 I' m + π) ∧ Std A ϖ g 0 m
  sep : ∀ m ∈ s, ∀ m' ∈ s, (∀ j ∈ I', wt A ϖ m j = wt A ϖ m' j) → Even (aux_sym_9748 I' m + aux_sym_9748 I' m')
  iso : ∀ μ ∈ 𝓜, ∀ m ∈ s, ∀ m' ∈ s, Even (aux_sym_9748 I' m + π) → Even (aux_sym_9748 I' m' + π) → Std A ϖ g 0 m → Std A ϖ g 0 m' →
    m ⬝ᵥ μ = m' ⬝ᵥ μ
structure aux_sym_2849 (s : Finset (aux_sym_8101 r)) (col : Finset (Fin r)) (I' : Fin 2 → Finset (Fin r)) (β : Finset (aux_sym_8101 r)) (π : Fin 2 → ℤ) :
    Prop where
  ws : aux_sym_10804 A ϖ s col
  aux_sym_1771 : aux_sym_9729 A 𝓜 univ I' β
  mu : ∀ μ ∈ 𝓜, (∀ v, aux_sym_9152 A univ v → |v ⬝ᵥ μ| ≤ 1) ∧ ∃ n, ∀ i, ∀ m ∈ s, Even (aux_sym_9748 (I' i) m + π i) → m ⬝ᵥ μ = n ∨ m ⬝ᵥ μ = n + 1
  cd : #{m ∈ s | Even (aux_sym_9748 (I' 0) m + π 0)} = #{m ∈ s | Even (aux_sym_9748 (I' 1) m + π 1)}
  pr : ∃ o N, 0 < N ∧ ∀ i, o ∈ I' i ∧ #{m ∈ s | Even (aux_sym_9748 (I' i) m + π i) ∧ wt A ϖ m o = 1} = N
  cr : (I' 0 = I' 1 ∧ π 0 = π 1 ∧ 2 * #{m ∈ s | Even (aux_sym_9748 (I' 0) m + π 0)} ≠ #s) ∨ ∀ m ∈ s, ∀ m' ∈ s,
    (∀ b ∈ β, b ⬝ᵥ wt A ϖ m = 0 ∧ b ⬝ᵥ wt A ϖ m' = 0) → (∀ i, Even (aux_sym_9748 (I' i) m + aux_sym_9748 (I' i) m')) → m = m'
  aux_sym_9570 : ∀ i, ∃ (n : ℕ) (g : Fin n → Fin r) (β' : Finset (aux_sym_8101 r)), aux_sym_9729 A 𝓜 (I' i) (fun _ => univ.image g) β' ∧
    AuxStruct76 A 𝓜 ϖ s (I' i) (π i) g
def aux_sym_2427 : Prop := ∃ ϖ s col I' β π, aux_sym_2849 A 𝓜 ϖ s col I' β π

variable (s : Finset (aux_sym_8101 r)) (col : Finset (Fin r))
def aux_sym_178 (v m : aux_sym_8101 r) : ℂ := (-1) ^ ∑ i ∈ col, v i * (wt A ϖ m i - 1)
def aux_sym_3073 (v : aux_sym_8101 r) : aux_sym_9930 s := of fun p q => if q.1 = p.1 + v then aux_sym_178 A ϖ col v p else 0
def aux_decl_370 (I : Finset (Fin r)) : Submodule ℂ (aux_sym_9930 s) :=
  Submodule.span ℂ (aux_sym_3073 A ϖ s col '' {v | aux_sym_9152 A I v} ∪ (fun i => diagonal fun p : s => (wt A ϖ p i : ℂ)) '' I)
def aux_sym_10408 (I : Finset (Fin r)) (π : ℤ) : Finset s := {p | Even (aux_sym_9748 I p.1 + π)}
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (E : IntermediateField ℚ ℂ) (h : ι → ℂ) {T : Type} (ν : T → ι → ℤ)
  (𝔪 h_step_6904 : Submodule ℂ (aux_sym_9930 ι))
def matrixDef_318 {a b : Type} (X : Matrix a b ℂ) : Prop := ∀ p q, X p q ∈ E
def aux_sym_92 (ν : ι → ℤ) : aux_sym_9930 ι := diagonal fun p => (ν p : ℂ)
def aux_decl_188 (U : Finset ι) : aux_sym_9930 ι := diagonal fun p => if p ∈ U then 1 else 0
def aux_sym_5955 (U : Finset ι) : aux_sym_9930 ι := diagonal fun p => if p ∈ U then -1 else 1
def AuxStruct23 (X : aux_sym_9930 ι) (W : Submodule ℂ (aux_sym_9930 ι)) : Prop := ∀ Z ∈ W, X * Z - Z * X ∈ W
def aux_sym_8204 (ν : ι → ℤ) (X : aux_sym_9930 ι) : Prop := ∀ p q, X p q ≠ 0 → (ν q - ν p) ^ 2 = 1
def aux_sym_1951 (C : aux_sym_9930 ι) : Prop := ∀ X ∈ 𝔪, C * X = X * C
structure aux_sym_10453 : Prop where
  lie : ∀ X ∈ 𝔪, AuxStruct23 X 𝔪
  ne : ∃ X ∈ 𝔪, ¬ aux_sym_1951 𝔪 X
  min : ∀ W ≤ 𝔪, (∀ X ∈ 𝔪, AuxStruct23 X W) → W = ⊥ ∨ W = 𝔪
structure aux_decl_474 (K K' : aux_sym_9930 ι) : Prop where
  inv : K * K' = 1 ∧ matrixDef_318 E K ∧ matrixDef_318 E K' ∧ Kᴴ * diagonal h * K = diagonal h
  aux_sym_1126 : ∀ σ, K * aux_sym_92 (ν σ) = aux_sym_92 (ν σ) * K
  aux_sym_9307 : ∀ X ∈ 𝔪, K * X * K' ∈ 𝔪 ∧ K' * X * K ∈ 𝔪
structure AuxNs34 (U : Finset ι) : Prop where
  aux_sym_8154 : aux_decl_474 E h ν 𝔪 (aux_sym_5955 U) (aux_sym_5955 U)
  aux_sym_10448 : aux_sym_10453 h_step_6904 ∧ h_step_6904 ≤ 𝔪 ∧ aux_sym_1951 h_step_6904 (aux_decl_188 U)
  aux_sym_5807 : ∀ σ, ∀ X ∈ 𝔪, aux_sym_8204 (ν σ) X → aux_decl_188 U * X = X * aux_decl_188 U → X ∈ h_step_6904
  nd : ∃ σ, ∀ W ≤ 𝔪, (∀ X ∈ h_step_6904, aux_sym_8204 (ν σ) X → AuxStruct23 X W) → AuxStruct23 (aux_sym_92 (ν σ)) W
  gen : ∃ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℤ) (e : Fin k → aux_sym_9930 ι) (c : Fin k → ℂ) (μ : T → Fin k → ℤ), 2 ≤ k ∧ Bᵀ = B ∧
    B.PosDef ∧ (∀ S : Set (Fin k), S.Nonempty → (∀ i ∈ S, ∀ j, B i j ≠ 0 → j ∈ S) → S = Set.univ) ∧ (∃ σ, μ σ ≠ 0) ∧
    (∀ i, B i i = 2 ∧ e i ≠ 0 ∧ matrixDef_318 E (e i) ∧ (e i)ᴴ * diagonal h + c i • (diagonal h * (e i)ᵀ) = 0 ∧
      (∀ σ, e i * aux_sym_92 (ν σ) - aux_sym_92 (ν σ) * e i = μ σ i • e i) ∧ ∀ j, (i ≠ j → B i j ≤ 0 ∧ e i * (e j)ᵀ = (e j)ᵀ * e i) ∧
        (e j * (e j)ᵀ - (e j)ᵀ * e j) * e i - e i * (e j * (e j)ᵀ - (e j)ᵀ * e j) = B i j • e i) ∧
    IsLeast {W : Submodule ℂ (aux_sym_9930 ι) | (∀ X ∈ W, AuxStruct23 X W) ∧ ∀ i, e i ∈ W ∧ (e i)ᵀ ∈ W} h_step_6904
def aux_sym_10369 (U : Fin 2 → Finset ι) (K K' : aux_sym_9930 ι) : Prop := ∀ σ, ∀ X ∈ 𝔪, aux_sym_8204 (ν σ) X → aux_sym_5955 (U 0) * X = -(X * aux_sym_5955 (U 0)) →
  aux_sym_5955 (U 1) * (K' * X * K) = -(K' * X * K * aux_sym_5955 (U 1)) → X = 0
def aux_sym_2857 (U : Fin 2 → Finset ι) (K' : aux_sym_9930 ι) : Prop := #(U 0) = #(U 1) ∧ ∀ V : Fin 2 → Finset ι,
  (∀ i, V i = U i ∨ (V i = (U i)ᶜ ∧ #(V i) = #(U i))) → #(U 0) ≤ (aux_decl_188 (V 1) * K' * aux_decl_188 (V 0)).rank + 1
structure aux_sym_3254 (h_step_21934 : Submodule ℂ (aux_sym_9930 ι)) (U U' : Finset ι) : Prop where
  sub : U' ⊆ U ∧ aux_sym_1951 h_step_21934 (aux_decl_188 U') ∧ (∀ C, aux_sym_1951 h_step_6904 C → C * aux_decl_188 U' = aux_decl_188 U' * C) ∧ ∀ X ∈ h_step_21934, X * aux_decl_188 U' = 0 → X = 0
  iso : ∀ σ C, aux_sym_1951 h_step_21934 C → aux_decl_188 U' * C * aux_decl_188 U' * aux_sym_92 (ν σ) = aux_sym_92 (ν σ) * (aux_decl_188 U' * C * aux_decl_188 U')
  ext : ∃ Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ), let G := fun g : aux_sym_9930 ι => Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)
    G 1 = 1 ∧ ∀ g : aux_sym_9930 ι, g * (1 - aux_decl_188 U') = 1 - aux_decl_188 U' → (∀ C, aux_sym_1951 h_step_21934 C → aux_decl_188 U' * C * aux_decl_188 U' * g = g * (aux_decl_188 U' * C * aux_decl_188 U')) →
      g.det = 1 → (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → G g * aux_decl_188 U' = g * aux_decl_188 U' ∧
        (∀ C, aux_sym_1951 h_step_21934 C → C * G g = G g * C) ∧ (∀ W : Submodule ℂ (aux_sym_9930 ι), (∀ X ∈ h_step_21934, AuxStruct23 X W) → ∃ G', G' * G g = 1 ∧
          ∀ X ∈ W, G g * X * G' ∈ W) ∧ ∀ g', g'ᵀ * diagonal h * g = diagonal h → (G g')ᵀ * diagonal h * G g = diagonal h
end

def auxDef_13530 (P : ∀ {r : ℕ} (_ : Matrix (Fin r) (Fin r) ℤ) (_ : Set (aux_sym_8101 r)) (_ : aux_sym_8101 r) (s : Finset (aux_sym_8101 r)),
    IntermediateField ℚ ℂ → (s → ℂ) → ((ℂ ≃+* ℂ) → s → ℤ) → (Finset (Fin r) → Submodule ℂ (aux_sym_9930 s)) → Prop) : Prop :=
  ∀ r A ϖ s col (E : IntermediateField ℚ ℂ) (η : Fin r → ℝ) (μ : (ℂ ≃+* ℂ) → aux_sym_8101 r), aux_sym_10804 A ϖ s col →
    (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ μ (.refl ℂ) i) → (∀ σ v, aux_sym_9152 A univ v → |v ⬝ᵥ μ σ| ≤ 1) →
    P A (Set.range μ) ϖ s E (fun p => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ μ σ) (aux_decl_370 A ϖ s col)
def aux_sym_3085 : Prop := auxDef_13530 fun A 𝓜 ϖ s E h ν 𝔪 => aux_sym_10453 (𝔪 univ) ∧ (∀ C, aux_sym_1951 (𝔪 univ) C → ∃ c : ℂ, C = c • 1) ∧
  (∀ (U : Finset s) C, (∀ X ∈ 𝔪 univ, X * aux_decl_188 U = aux_decl_188 U * X → C * X = X * C) → C * aux_decl_188 U = aux_decl_188 U * C) ∧ ∀ I I' β, aux_sym_9729 A 𝓜 I I' β →
    ∀ i π, AuxNs34 E h ν (𝔪 I) (𝔪 (I' i)) (aux_sym_10408 s (I' i) π) ∧ ∀ o ∈ I' i, ∀ X ∈ 𝔪 (I' i),
      (X * X * aux_decl_188 (aux_sym_10408 s (I' i) π)).trace * #{m ∈ s | wt A ϖ m o = 1} =
        (X * X).trace * #{m ∈ s | Even (aux_sym_9748 (I' i) m + π) ∧ wt A ϖ m o = 1}
def auxDef_11884 : Prop := auxDef_13530 fun A 𝓜 ϖ s E h ν 𝔪 => ∀ I I' β π, aux_sym_9729 A 𝓜 I I' β → ∃ K K', (∀ I₁, I ⊆ I₁ → aux_decl_474 E h ν (𝔪 I₁) K K') ∧
  (∀ C, aux_sym_1951 (𝔪 I) C → C * K = K * C) ∧ aux_sym_10369 ν (𝔪 I) (fun i => aux_sym_10408 s (I' i) (π i)) K K' ∧
  ∀ col, aux_sym_2849 A 𝓜 ϖ s col I' β π → aux_sym_2857 (fun i => aux_sym_10408 s (I' i) (π i)) K'
def auxDef_8735 : Prop := auxDef_13530 fun A 𝓜 ϖ s _ h ν 𝔪 => ∀ I' π n (g : Fin n → _), AuxStruct76 A 𝓜 ϖ s I' π g → auxDef_157 A (univ.image g) →
  ∃ U', aux_sym_3254 h ν (𝔪 I') (𝔪 (univ.image g)) (aux_sym_10408 s I' π) U'

end aux_sym_6671.aux_sym_5183
