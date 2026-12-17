import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716
open Matrix Module
open aux_sym_9078 (aux_sym_3628 aux_sym_7418)
open aux_sym_9078.aux_sym_7320 (AuxStruct297)
open aux_sym_3620 (aux_sym_6058)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : aux_sym_10109 Γ ι) (L' : aux_sym_10109 Γ κ)
def aux_sym_3136 (X : ℕ) : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ a ∈ Hom L L' ⊤, AuxNs2553 a 1 → ∃ a' ∈ Hom L' L ⊤, a' * a = N • 1
def aux_decl_1001 (Δ : Subgroup Γ) : Prop := ∃ n, ∀ s, aux_sym_3555 n (L.ρ s) = 1 → s ∈ Δ
def AuxNs4866 (c D : ℕ) : Prop := ∀ Δ, aux_decl_1001 L Δ → ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ (D * Δ.index + 2) ^ c ∧
  ∀ φ : Matrix ι ι (ZMod n), ∃ l : List Δ, N • φ = (l.map fun s => aux_sym_3555 n (L.ρ s)).sum
def AuxNs5727 (M : ℕ) : Prop := ∀ (n : ℕ+) (a : Matrix ι ι (ZMod n)), a.det = 1 → (∃ Y : Matrix ι ι (ZMod n), a = 1 + M • Y) →
  ∃ s ∈ commutator Γ, aux_sym_3555 n (L.ρ s) = a
def detCardDef_2 (D : ℕ) : Prop := ∀ n : ℕ+, (n : ℕ).totient ≤ D * Nat.card (Set.range fun s => (aux_sym_3555 n (L.ρ s)).det)
def AuxStruct7 (X : ℕ) : Prop := ∀ n : ℕ+, Nat.card (GL ι (ZMod n)) ≤ X * Nat.card (Set.range fun s => aux_sym_3555 n (L.ρ s))
end

def auxDef_13510 : Prop := AuxNs21 fun L L' => ∀ χ N, aux_sym_7951 χ L → Proj (Hom (L.aux_sym_39 L') (L.aux_sym_39 L') ⊤) N → aux_sym_3136 L L' N
def auxDef_11856 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (a : Matrix κ ι ℤ),
  (∀ (n : ℕ+) p, aux_sym_364 (ZMod n) a *ᵥ p = 0 → p = 0) → AuxNs2553 a 1
def matrixDef_159 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (j j' : Matrix ι ι ℝ) E, j * j = -1 → j' * j' = -1 →
  auxDef_65 j E → auxDef_65 j' E → aux_sym_5093 j = aux_sym_5093 j' → IsLieAbelian (aux_sym_5093 j) → j = j'
def matrixComplexDef_191 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] g Λ (P P' : Matrix (Fin g) ι ℂ) j j', AuxNs146 Λ P j →
  AuxNs146 Λ P' j' → j * j = -1 ∧ (IsLieAbelian (aux_sym_5093 j) → IsLieAbelian (aux_sym_5093 j'))
def auxDef_7500 : Prop := One fun {Γ ι} _ _ _ L => ∀ χ E, AuxNs262 χ L E → ∃ (L' : aux_sym_10109 Γ ι) (E' : _) (t : ℕ), L'.j = -L.jᵀ ∧
  (∀ s, (L.ρ s)ᵀ * L'.ρ s = χ s • 1) ∧ AuxNs262 χ L' E' ∧ E ∈ Hom L L' ⊤ ∧ E' ∈ Hom L' L ⊤ ∧ 0 < t ∧ -E' * E = t • 1 ∧
    L'.jᵀ * aux_sym_364 ℝ E' = (t : ℝ) • (L.jᵀ * aux_sym_364 ℝ E)⁻¹
def auxDef_2938 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q b c : Matrix ι ι ℝ), Q.PosDef → (Q * b).PosDef →
  (Q * c).IsSymm → (∀ k : ℕ, (c * c ^ k).trace = (b * c ^ k).trace) → (Q * c).PosDef
def cardDef_30 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ) (U : AddSubgroup (Matrix ι ι ℤ)) (x : Matrix ι ι ℤ),
  aux_sym_6058 R → card ι ≤ R → aux_sym_270 X (U : Set (Matrix ι ι ℤ)) → (∀ y ∈ U, (∀ z ∈ U, (y * z).trace = 0) → y = 0) →
    (∀ i j, |x i j| ≤ X) → ∃ N : ℕ, ∃ y ∈ U, 0 < N ∧ (∀ i j, |y i j| ≤ aux_sym_9569 1 R X) ∧ ∀ z ∈ U, ((N • x - y) * z).trace = 0
def matrixCardDef : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : aux_sym_3628 h) (j : Matrix ι ι ℝ) E w, Sc h R → aux_sym_1505 j τ →
  Core τ X → auxDef_65 j E → aux_sym_7418 (1 / (card ι + 1).factorial) (jᵀ * aux_sym_364 ℝ E) w →
    ∃ E₀, auxDef_65 j E₀ ∧ ∀ a b, |E₀ a b| ≤ aux_sym_9569 24 R X
def auxDef_3024 : Prop := One fun L => ∀ h R X (τ : aux_sym_3628 h) χ, Sc h R → aux_sym_1505 L.j τ → Core τ X → aux_sym_7951 χ L → aux_sym_142 (L.aux_sym_39 L) ⊤ X →
  ∃ E, AuxNs262 χ L E ∧ E.det ≤ aux_sym_9569 30 R X
def auxDef_3486 : Prop := ∀ (k : AuxStruct297) (ι : Type) [Fintype ι] [DecidableEq ι] (L : aux_sym_10109 (aux_sym_4831 k) ι), card ι = 2 →
  FiniteDimensional ℚ k → aux_sym_7954 k L → detCardDef_2 L (finrank ℚ k)
def auxDef_13616 : Prop := One fun {_ ι} _ _ _ L => ∀ M D, card ι = 2 → 0 < M → AuxNs5727 L M → detCardDef_2 L D → AuxStruct7 L (D * M ^ 4)
def auxDef_13823 : Prop := One fun {_ ι} _ _ _ L => ∀ R k D, card ι = 2 → aux_sym_6058 R → AuxNs4866 L (aux_sym_3620.E k R) D →
  ∃ M, 0 < M ∧ M ≤ aux_sym_9569 (k + 5) R D ∧ AuxNs5727 L M

end aux_sym_9716
