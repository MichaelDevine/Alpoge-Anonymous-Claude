import Proofs.Matrix.MatrixDetTrace5
import Proofs.Finset.ExpFinsetCardEq2
import Proofs.MvPolynomial.MvpolyMatrixTrace5
import Proofs.Matrix.MatrixTraceFinrank4

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716
open Matrix
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 AuxNs1714 aux_sym_7418)
open aux_sym_9078.aux_sym_7320 (AuxStruct297)
open aux_sym_3620 (aux_sym_6058)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def aux_sym_6885 : Subring (∀ N : ℕ+, ZMod N) := ⨅ (N : ℕ+) (N' : ℕ+) (h : (N : ℕ) ∣ N'),
  RingHom.eqLocus ((ZMod.castHom h (ZMod N)).comp (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N'))
    (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
def aux_sym_9569 (k R X : ℕ) : ℕ := (X + 2) ^ aux_sym_3620.E k R

section
variable {ι κ : Type}
abbrev aux_sym_364 (R : Type) [Ring R] (a : Matrix κ ι ℤ) : Matrix κ ι R := a.map (Int.cast : ℤ → R)
def aux_sym_3555 (n : ℕ+) (u : Matrix κ ι aux_sym_6885) : Matrix κ ι (ZMod n) := u.map fun x => x.1 n
variable {R : Type} [Ring R]
theorem eq_of_matrix_lem_185 (a b : Matrix κ ι ℤ) : aux_sym_364 R (a + b) = aux_sym_364 R a + aux_sym_364 R b := by ext; simp
theorem eq_of_matrix_lem_858 (a : Matrix κ ι ℤ) : aux_sym_364 R (-a) = -aux_sym_364 R a := by ext; simp
theorem aux_sym_1428 {μ : Type} [Fintype ι] (a : Matrix κ ι ℤ) (b : Matrix ι μ ℤ) : aux_sym_364 R (a * b) = aux_sym_364 R a * aux_sym_364 R b := by
  ext; simp [mul_apply]
end

structure aux_sym_10109 (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] where
  j : Matrix ι ι ℝ
  ρ : Γ →* Matrix ι ι aux_sym_6885

variable {Γ Γ' ι κ : Type} [Group Γ] [Group Γ'] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (L : aux_sym_10109 Γ ι) (L' : aux_sym_10109 Γ κ)

def aux_sym_10109.aux_sym_39 : aux_sym_10109 Γ (ι ⊕ κ) := ⟨fromBlocks L.j 0 0 L'.j, ⟨⟨fun s => fromBlocks (L.ρ s) 0 0 (L'.ρ s), by
  simp only [map_one, fromBlocks_one]⟩, fun s t => by simp [fromBlocks_multiply]⟩⟩
def aux_sym_10109.pow (μ : Type) [Fintype μ] [DecidableEq μ] : aux_sym_10109 Γ (ι × μ) := ⟨blockDiagonal fun _ => L.j,
  ⟨⟨fun s => blockDiagonal fun _ => L.ρ s, by simp only [map_one]; exact blockDiagonal_one⟩, fun s t => by
    simp only [map_mul]; exact blockDiagonal_mul _ _⟩⟩
def aux_sym_10109.aux_sym_254 (r : Γ' →* Γ) : aux_sym_10109 Γ' ι := ⟨L.j, L.ρ.comp r⟩
def aux_sym_10109.aux_sym_2528 (c : Γ →* Γ) : aux_sym_10109 Γ ι := ⟨-L.j, L.ρ.comp c⟩
def aux_sym_10109.matrixDef_266 (j : Matrix ι ι ℝ) : aux_sym_10109 Unit ι := ⟨j, 1⟩

def Hom (Δ : Subgroup Γ) : AddSubgroup (Matrix κ ι ℤ) where
  carrier := {a | aux_sym_364 ℝ a * L.j = L'.j * aux_sym_364 ℝ a ∧ ∀ s ∈ Δ, aux_sym_364 aux_sym_6885 a * L.ρ s = L'.ρ s * aux_sym_364 aux_sym_6885 a}
  zero_mem' := by simp [aux_sym_364]
  add_mem' h k := ⟨by rw [eq_of_matrix_lem_185, Matrix.add_mul, Matrix.mul_add, h.1, k.1], fun s m => by
    rw [eq_of_matrix_lem_185, Matrix.add_mul, Matrix.mul_add, h.2 s m, k.2 s m]⟩
  neg_mem' h := ⟨by rw [eq_of_matrix_lem_858, Matrix.neg_mul, Matrix.mul_neg, h.1], fun s m => by
    rw [eq_of_matrix_lem_858, Matrix.neg_mul, Matrix.mul_neg, h.2 s m]⟩

def AuxNs2553 (a : Matrix κ ι ℤ) (δ : ℕ) : Prop := 0 < δ ∧ ∃ a' : Matrix ι κ ℤ, a' * a = δ • 1
def AuxNs4167 : Prop := Fintype.card ι = Fintype.card κ ∧ ∃ T ∈ Hom L L' ⊤, ∃ δ, AuxNs2553 T δ
def AuxNs262 (χ : Γ → aux_sym_6885) (L : aux_sym_10109 Γ ι) (E : Matrix ι ι ℤ) : Prop :=
  L.j * L.j = -1 ∧ auxDef_65 L.j E ∧ ∀ s, (L.ρ s)ᵀ * aux_sym_364 aux_sym_6885 E * L.ρ s = χ s • aux_sym_364 aux_sym_6885 E
def aux_sym_7951 (χ : Γ → aux_sym_6885) (L : aux_sym_10109 Γ ι) : Prop := ∃ E, AuxNs262 χ L E
def aux_sym_5787 : Prop := ∀ s, ∀ a ∈ Hom L L' ⊥, ∃ a' ∈ Hom L L' ⊥, L'.ρ s * aux_sym_364 aux_sym_6885 a = aux_sym_364 aux_sym_6885 a' * L.ρ s
def Proj (U : AddSubgroup (Matrix ι ι ℤ)) (N : ℕ) : Prop := 0 < N ∧ ∀ x, ∃ y ∈ U, ∀ z ∈ U, ((N • x - y) * z).trace = 0
def aux_sym_142 (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ L₁ : aux_sym_10109 Γ ι, AuxNs4167 L₁ L → ∃ N ≤ X, Proj (Hom L₁ L₁ Δ) N
def AuxStruct17 (Q : Matrix ι ι ℝ) (U : AddSubgroup (Matrix ι ι ℤ)) : Prop :=
  ∀ a ∈ U, ∃ (m : ℕ) (b : _), 0 < m ∧ b ∈ U ∧ Q * aux_sym_364 ℝ b = m • ((aux_sym_364 ℝ a)ᵀ * Q)
def aux_sym_305 (U : AddSubgroup (Matrix κ ι ℤ)) : Prop := ∀ (m : ℕ) a, 0 < m → m • a ∈ U → a ∈ U
def Stab (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) : Prop := ∀ s, ∀ p ∈ H, aux_sym_3555 n (L.ρ s) *ᵥ p ∈ H
def aux_sym_7328 (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) (x : Matrix ι ι ℤ) : Prop := ∀ m : ι → ℤ,
  (fun i => (m i : ZMod n)) ∈ H → ∃ m' : ι → ℤ, (fun i => (m' i : ZMod n)) ∈ H ∧ x *ᵥ m = (n : ℕ) • m'
def AuxNs4428 (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, 0 < N ∧ N ≤ X ∧ ∀ x, aux_sym_7328 n H x →
  ∃ y ∈ Hom L L Δ, aux_sym_7328 n H y ∧ ∀ z ∈ Hom L L Δ, ((N • x - y) * z).trace = 0

def aux_sym_83 (Δ : Subgroup Γ) (X : ℕ) : Prop := ∃ (γ : GL ι ℤ) (R : Subring (Matrix ι ι ℤ)), Order X R ∧ aux_sym_305 R.toAddSubgroup ∧
  ∀ a, a ∈ R ↔ γ.1 * a * γ⁻¹.1 ∈ Hom L L Δ
def AuxStruct228 (j : Matrix ι ι ℝ) (X : ℕ) : Prop := ∃ (γ : GL ι ℤ) (j₁ : Matrix ι ι ℝ) (E : Matrix ι ι ℤ),
  aux_sym_364 ℝ γ.1 * j₁ = j * aux_sym_364 ℝ γ.1 ∧ auxDef_65 j₁ E ∧ aux_sym_2482 X (aux_sym_5093 j₁, E)
def AuxNs199 (Δ : Subgroup Γ) (X : ℕ) : Prop := (∃ a ∈ Hom L L' Δ, ∃ δ, AuxNs2553 a δ) → ∃ a ∈ Hom L L' Δ, ∃ δ ≤ X, AuxNs2553 a δ
def AuxNs3319 (X : ℕ) : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ (n : ℕ+) (φ : Matrix κ ι (ZMod n)),
  (∀ s, φ * aux_sym_3555 n (L.ρ s) = aux_sym_3555 n (L'.ρ s) * φ) → ∃ a ∈ Hom L L' ⊤, aux_sym_364 (ZMod n) a = N • φ
def Sub (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, ∃ u ∈ Hom L L ⊤, 0 < N ∧ N ≤ X ∧ (∀ p, aux_sym_364 (ZMod n) u *ᵥ p ∈ H) ∧
  ∀ p ∈ H, ∃ q, aux_sym_364 (ZMod n) u *ᵥ q = N • p
def AuxNs5902 (X : ℕ) : Prop := ∀ n H, Stab L n H → (n : ℕ).Prime → X < n → ∃ u ∈ Hom L L ⊤,
  (∀ p, aux_sym_364 (ZMod n) u *ᵥ p ∈ H) ∧ ∀ p ∈ H, aux_sym_364 (ZMod n) u *ᵥ p = p
def aux_sym_7606 (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : Matrix ι ι (ZMod n),
  (∀ u ∈ Hom L L ⊤, φ * aux_sym_364 (ZMod n) u = aux_sym_364 (ZMod n) u * φ) → ∃ l : List Γ, N • φ = (l.map fun s => aux_sym_3555 n (L.ρ s)).sum
def AuxNs104 (c : Γ →* Γ) (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ p : ι → ZMod n,
  (∀ s, aux_sym_3555 n (L.ρ (c s)) *ᵥ p = aux_sym_3555 n (L.ρ s) *ᵥ p) → N • p = 0

def aux_sym_4831 (k : AuxStruct297) : Subgroup (RingAut ℂ) := fixingSubgroup (RingAut ℂ) (k : Set ℂ)
def ringHomZmodComplexDef_2 {h : ℕ} (σ : ℂ ≃+* ℂ) (τ : aux_sym_3628 h) (u : AuxNs196 h aux_sym_6885) : Prop :=
  ∃ u', AuxNs1714 σ τ τ u' ∧ ∀ N : ℕ+, aux_sym_3555 N u = aux_sym_364 (ZMod N) (u' N)
def aux_sym_7954 (k : AuxStruct297) (L : aux_sym_10109 (aux_sym_4831 k) ι) : Prop := ∃ (h : ℕ) (τ : aux_sym_3628 h) (E : Matrix ι ι ℚ) (φ : Fin 8 → Matrix ι (aux_sym_6975 h) ℤ),
  h = 4 * Fintype.card ι ∧ τ ∈ aux_sym_5808 h ∧ Eᵀ = -E ∧ ∑ i, (aux_sym_364 ℚ (φ i))ᵀ * E * aux_sym_364 ℚ (φ i) = J (Fin h) ℚ ∧
    (∀ i, aux_sym_364 ℝ (φ i) * -aux_sym_822 τ = L.j * aux_sym_364 ℝ (φ i)) ∧
    ∀ σ : aux_sym_4831 k, ∃ u, ringHomZmodComplexDef_2 σ.1 τ u ∧ ∀ i, aux_sym_364 aux_sym_6885 (φ i) * u = L.ρ σ * aux_sym_364 aux_sym_6885 (φ i)
def aux_sym_1505 {h : ℕ} (j : Matrix ι ι ℝ) (τ : aux_sym_3628 h) : Prop := ∃ (a : Matrix (aux_sym_6975 h) ι ℤ) (b : Matrix ι (aux_sym_6975 h) ℤ),
  b * a = 1 ∧ aux_sym_364 ℝ a * j = -aux_sym_822 τ * aux_sym_364 ℝ a ∧ aux_sym_364 ℝ b * -aux_sym_822 τ = j * aux_sym_364 ℝ b
def Over {h : ℕ} (k : AuxStruct297) (τ : aux_sym_3628 h) : Prop := τ ∈ aux_sym_5808 h ∧
  ∀ σ, aux_sym_9078.aux_sym_7320.aux_sym_34 k σ → ∃ (τ' : aux_sym_3628 h) (u : _) (γ : aux_sym_9078.aux_sym_5458 h), AuxNs1714 σ τ τ' u ∧ aux_sym_9078.aux_sym_47 γ.1 τ' = τ
def Core {h : ℕ} (τ : aux_sym_3628 h) (X : ℕ) : Prop := aux_sym_9078.AuxNs143 (1 / aux_sym_9078.N.aux_sym_27 h) τ ∧ aux_sym_2859.aux_sym_270 (aux_sym_9078.aux_sym_7320.aux_sym_212 (aux_sym_9078.aux_decl_364 τ)) X
def complexDef_236 {k : AuxStruct297} (c : aux_sym_4831 k →* aux_sym_4831 k) : Prop := ∀ σ z, (c σ).1 z = starRingEnd ℂ (σ.1 (starRingEnd ℂ z))
def Sc (h R : ℕ) : Prop := aux_sym_6058 R ∧ ∀ h' ≤ h, aux_sym_3620.aux_sym_10288 (aux_sym_3620.aux_sym_5807 h') ≤ R ∧ aux_sym_9078.N.aux_sym_27 h' ≤ R ∧ 4 * h' ≤ R

structure aux_sym_8606 (k : AuxStruct297) (r : aux_sym_4831 k →* Γ) (χ : Γ → aux_sym_6885) (L : aux_sym_10109 Γ ι) : Prop where
  aux_sym_5331 : aux_sym_7951 χ L
  aux_sym_9307 : aux_sym_5787 L L
  aux_sym_1274 : aux_sym_7954 k (L.aux_sym_254 r)
structure AuxNs118 {k : AuxStruct297} (r : aux_sym_4831 k →* Γ) (c : aux_sym_4831 k →* aux_sym_4831 k) (X : ℕ) : Prop where
  ord : ∀ Δ, aux_sym_83 L Δ X
  aux_sym_4448 : AuxStruct228 L.j X
  iso : ∀ Δ, AuxNs199 L L' Δ X
  aux_sym_8081 : AuxNs3319 L L' X
  sub : Sub L X
  aux_sym_9431 : AuxNs5902 L X
  aux_sym_4418 : aux_sym_7606 L X
  tor : AuxNs104 (L.aux_sym_254 r) c X

def One (P : ∀ {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι], aux_sym_10109 Γ ι → Prop) : Prop :=
  ∀ (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] (L : aux_sym_10109 Γ ι), P L
def AuxNs21 (P : ∀ {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ],
    aux_sym_10109 Γ ι → aux_sym_10109 Γ κ → Prop) : Prop :=
  ∀ (Γ ι κ : Type) [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : aux_sym_10109 Γ ι) (L' : aux_sym_10109 Γ κ), P L L'

end aux_sym_9716
