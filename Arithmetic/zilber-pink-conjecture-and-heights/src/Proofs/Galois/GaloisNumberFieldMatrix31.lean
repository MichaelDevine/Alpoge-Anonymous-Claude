import Proofs.Galois.GaloisNumberFieldMatrix2
import Proofs.Convex.ConvexMatrixDet2

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_2832.aux_sym_7288
open aux_sym_2859 (aux_sym_2758 aux_sym_165 aux_sym_1914 aux_sym_529 aux_sym_53 aux_sym_1065 aux_sym_4578 aux_sym_7951 Std auxDef_13887 aux_sym_8482 IsRat aux_sym_3395 aux_sym_4062 aux_decl_845 aux_sym_270)

def AuxNs5604 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (t : Γ) : Prop :=
  1 ≤ t ∧ ∀ a b, ν (a + b) ≤ t * max (ν a) (ν b)
def aux_sym_225 {Γ κ : Type} [LinearOrderedCommGroupWithZero Γ] [Fintype κ] (ν : ℂ →*₀ Γ) (x : κ → ℂ) : Γ :=
  Finset.univ.sup fun i => ν (x i)
def aux_sym_1701 {κ : Type} (x : κ → ℂ) : Prop := ∀ i, IsAlgebraic ℚ (x i)
def Le {κ κ' : Type} [Fintype κ] [Fintype κ'] (e : ℕ) (x : κ → ℂ) (y : κ' → ℂ) : Prop :=
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, AuxNs5604 ν t → aux_sym_225 ν x ≤ t ^ e * aux_sym_225 ν y
def aux_sym_9152 {κ : Type} (k : AuxStruct297) (x : κ → ℂ) : Prop := ∀ i j, x i / x j ∈ k
def aux_sym_4831 (k : AuxStruct297) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ k, σ a = a

def AuxNs474 : Prop := (∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ) (y : κ' → ℂ) (e : ℕ), Le e x y →
    (aux_sym_1701 y → aux_sym_1701 x) ∧ (aux_sym_9507 y → x ≠ 0 → aux_sym_9507 x ∧ complexDef_631 x ≤ complexDef_631 y + e)) ∧
  (∀ (κ : Type) [Fintype κ] (x : κ → ℂ), aux_sym_9507 x → (∀ s : ℂ, s ≠ 0 → aux_sym_9507 (s • x) ∧ complexDef_631 (s • x) = complexDef_631 x) ∧
    ∀ n : ℕ, aux_sym_9507 (x ^ n) ∧ complexDef_631 (x ^ n) = n * complexDef_631 x) ∧
  ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ) (y : κ' → ℂ), aux_sym_9507 x → aux_sym_9507 y →
    aux_sym_9507 (fun p : κ × κ' => x p.1 * y p.2) ∧ complexDef_631 (fun p : κ × κ' => x p.1 * y p.2) = complexDef_631 x + complexDef_631 y

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def aux_sym_1148 (θ : (ι → ℝ) → ℂ) : Prop := ∀ P, ∃ c, θ (P + aux_sym_8482 c) ≠ 0
def aux_decl_79 {r : ℕ} (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (v : Matrix ι (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℂ)
    (a : (ι → ℤ) × (Fin r → ℤ)) : ℂ :=
  aux_sym_1065 E (aux_sym_53 N a.1) θ (v *ᵥ aux_sym_529 a.2) * exp ((fun j => (a.2 j : ℂ)) ⬝ᵥ S *ᵥ fun j => (a.2 j : ℂ))
def auxDef_5618 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g (H n r : ℕ) v S c₀,
  aux_sym_4578 E J θ → auxDef_13887 g E θ → aux_sym_1148 θ → 0 < H → 0 < n → aux_decl_224 E θ (4 * H) 0 c₀ ≠ 0 →
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, AuxNs5604 ν t →
    let ψ := fun a => aux_sym_225 ν fun c : ι → Fin (4 * H) =>
      aux_decl_79 E θ (4 * H * n) v S (a + (fun i => ((n * c i : ℕ) : ℤ), 0)) / aux_decl_224 E θ (4 * H) 0 c₀
    aux_sym_9112 (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) (2 * H) (t ^ 2 ^ Fintype.card ι * aux_sym_225 ν ![1, 1 / 2] ^ g)
      (aux_sym_225 ν (aux_sym_638 (aux_decl_224 E θ (4 * H) 0))) (fun a => ν (aux_decl_79 E θ (4 * H * n) v S a / aux_decl_224 E θ (4 * H) 0 c₀)) ψ ∧ ∀ a, ψ a ≠ 0
def matrixDef_173 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g, aux_sym_4578 E J θ → auxDef_13887 g E θ → aux_sym_1148 θ
def auxDef_1139 : Prop := auxDef_6 → AuxNs474 → aux_sym_10769 → auxDef_5618 → matrixDef_173 → aux_sym_10678

def aux_sym_4884 : Prop := ∀ (K : AuxStruct297) [NumberField K] [IsGalois ℚ K] (T G R C : Type) [AddCommGroup T] [Finite T] [Group G]
  [Finite G] [Fintype R] [DistribMulAction G T] (s : G →* (K ≃ₐ[ℚ] K)) (S₀ : AddSubgroup T) (w : T) (n ν d ρ : ℕ)
  (π : C → T) (Φ : R → C → K) (η ε : ℝ) (y : Fin (2 * ρ + 1) → R),
  (∀ γ : G, ∀ x ∈ S₀, γ • x ∈ S₀) → 2 ^ n • w ∈ S₀ → Nat.card {x : T // 2 • x = 0} ≤ ν →
  Module.finrank ℚ K ≤ d * Nat.card s.range → 0 ≤ η → 0 < ε → (∀ b, complexDef_631 (fun a => (Φ a b : ℂ)) ≤ η) →
  (∀ γ : G, ∃ (p : R ≃ R) (f : C ≃ C) (c : C → ℂ), ∀ b, c b ≠ 0 ∧ π (f b) = γ • π b ∧
    ∀ a, (s γ (Φ a b) : ℂ) = c b * Φ (p a) (f b)) →
  (∀ (a : Fin (2 * ρ + 1) → R) (ξ : Fin (2 * ρ + 1) → ℂ) (b : C) (j : ℤ),
    (∀ b', π b' - (π b - j • w) ∈ S₀ → ∑ i, ξ i * Φ (a i) b' = 0) →
      ‖∑ i, ξ i * Φ (a i) b‖ ≤ ε * ((∑ i, ‖ξ i‖) * ⨆ a, ‖(Φ a b : ℂ)‖)) →
  (∃ P : Finset C, P.card ≤ ρ ∧ ∀ b, π b ∈ S₀ → ∃ p ∈ P, ∃ c : ℂ, ∀ i, (Φ (y i) b : ℂ) = c * Φ (y i) p) →
  2 * ν * d * (η + Real.log (2 * ρ + 1)) < -Real.log ε →
  ∃ ξ : Fin (2 * ρ + 1) → ℂ, ξ ≠ 0 ∧ ∀ b (j : ℤ), π b - j • w ∈ S₀ → ∑ i, ξ i * Φ (y i) b = 0
def aux_sym_6486 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : AuxStruct297) [NumberField k]
  (η : ℝ) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℤ), aux_sym_4578 E J θ → 0 < N' → 1 ≤ η → 60 * R * aux_sym_1914 E J w ≤ 1 →
  (∀ σ, aux_sym_4831 k σ → ∀ N, 0 < N → ∃ (u : _) (b : ι → ℤ), matrixComplexDef_29 E θ N σ u w (N' • b)) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → aux_sym_9507 (aux_decl_224 E θ N ((t : ℝ) • w)) ∧ complexDef_631 (aux_decl_224 E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp η * ‖aux_sym_1065 E (aux_sym_53 N' a) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a : ι → ℤ, ∑ i, ξ i * aux_sym_1065 E (aux_sym_53 N' (y i)) θ (((j : ℝ) / 2 ^ n) • w + aux_sym_529 (N' • a)) = 0
def aux_sym_10036 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ, aux_sym_4578 E J θ →
  (∀ N (σ : ℂ ≃+* ℂ) u w c, 0 < N → matrixComplexDef_29 E θ N σ u w c → ∀ (q : ℤ) (l : ι → ℤ),
    matrixComplexDef_29 E θ N σ u ((q : ℝ) • w + aux_sym_529 l) (q • c + (u *ᵥ l - l))) ∧
  (aux_sym_1148 θ → ∀ (W : Submodule ℝ (ι → ℝ)) (L : ℕ), IsRat W → W ≠ ⊥ → ∃ y : Fin L → ι → ℤ, ∀ ξ : Fin L → ℂ,
    (∀ x ∈ W, ∑ i, ξ i * aux_sym_1065 E (aux_sym_53 (2 * L) (y i)) θ x = 0) → ξ = 0) ∧
  ∀ w, ∃ W, IsLeast (aux_sym_2859.aux_sym_5497 J w) W
def matrixComplexDef_193 {r : ℕ} (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (k : AuxStruct297) (v : Matrix ι (Fin r) ℝ) : Prop :=
  ∀ σ, aux_sym_4831 k σ → ∀ N, 0 < N → ∀ n, ∃ u c, matrixComplexDef_29 E θ N σ u (v *ᵥ aux_sym_529 n) c
def AuxNs297 {r : ℕ} {κ : Type} {R : Type} [Ring R] (v : Matrix κ (Fin r) R) (Y : ℝ) : Prop := ∀ n : Fin r → ℤ,
  (∃ (e : ℕ) (a : κ → ℤ), 0 < e ∧ e • (v *ᵥ fun j => (n j : R)) = fun i => (a i : R)) → ∃ q : ℤ, q ≠ 0 ∧
    q • n ∈ Submodule.span ℤ {b : Fin r → ℤ | (∀ j, |(b j : ℝ)| ≤ Y) ∧ ∃ (e : ℕ) (a : κ → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
      e • (v *ᵥ fun j => (b j : R)) = fun i => (a i : R)}
def aux_sym_10087 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M r : ℕ), 4 ∣ M → 0 < M → ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ g
  (k : AuxStruct297) [NumberField k] (X : ℝ) (v : Matrix ι (Fin r) ℝ), aux_sym_4578 E J θ → auxDef_13887 g E θ → g ≤ Fintype.card ι → Std E →
  Module.finrank ℚ k ≤ X → (∀ i j, |J i j| ≤ X) → aux_sym_9507 (aux_decl_224 E θ M 0) → complexDef_631 (aux_decl_224 E θ M 0) ≤ X →
  (∀ j, aux_sym_9507 (aux_decl_224 E θ M (vᵀ j)) ∧ complexDef_631 (aux_decl_224 E θ M (vᵀ j)) ≤ X) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp X * ‖aux_decl_224 E θ M P a‖) → matrixComplexDef_193 E θ k v → AuxNs297 v ((X + 2) ^ c)
def numberFieldFinrankComplexDef_7 : Prop := ∀ r : ℕ, ∃ c : ℕ, ∀ (k : AuxStruct297) [NumberField k] (X : ℝ) (z : Fin r → ℂ), Module.finrank ℚ k ≤ X →
  (∀ j, aux_sym_9078.ex (z j) ∈ k ∧ complexDef_631 ![1, aux_sym_9078.ex (z j)] ≤ X) → AuxNs297 (replicateRow Unit z) ((X + 2) ^ c)

def aux_sym_2926 (κ : Type) [DecidableEq κ] {R : Type} [Zero R] (A : Matrix ι ι R) : Matrix (ι × κ) (ι × κ) R :=
  blockDiagonal fun _ => A
def AuxNs199 {κ : Type} [Fintype κ] [DecidableEq κ] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (A : Matrix (ι × κ) (ι × κ) ℤ)
    (D : ℕ) : Prop := 0 < D ∧ Aᵀ * aux_sym_2926 κ E * A = ((D : ℤ) ^ 2) • aux_sym_2926 κ E ∧ aux_sym_3395 A ∈ aux_decl_845 (aux_sym_2926 κ J)
def AuxNs411 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
  (A : Matrix (ι × κ) (ι × κ) ℤ) (D : ℕ), AuxNs199 E J A D → ∃ s : ℂ, s ≠ 0 ∧ ∀ M : ℕ, 0 < M → ∀ c : ι × κ → ℤ,
    ∃ (ζ : (ι × κ → Fin (2 * D)) → ℂ) (x : (ι × κ → Fin (2 * D)) → ι × κ → ℤ),
      (∀ m, ζ m ^ (2 * (2 * D ^ 2 * M) ^ 2) = 1) ∧ ∀ y : ι × κ → ℝ,
      s * ∏ j, aux_sym_1065 E (aux_sym_53 M fun i => c (i, j)) θ (fun i => ((D : ℝ)⁻¹ • aux_sym_4062 (aux_sym_3395 A) *ᵥ y) (i, j)) =
        ∑ m, ζ m * ∏ j, aux_sym_1065 E (aux_sym_53 (2 * D ^ 2 * M) fun i => x m (i, j)) θ fun i => y (i, j)
def aux_sym_6067 : Prop := aux_sym_5246 ∧ ∀ g, ∀ τ ∈ aux_sym_9078.aux_sym_5808 g, AuxNs411 (-J (Fin g) ℤ) (-aux_sym_9078.aux_sym_822 τ) (aux_sym_9078.aux_sym_7320.auxDef_4665 τ)
def aux_sym_4933 {R : Type} (A : Matrix (ι × Fin 2) (ι × Fin 2) R) : Matrix ι ι R := of fun i j => A (i, 0) (j, 1)
def AuxNs4059 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ m c : ℕ, ∀ (E : Matrix ι ι ℤ) J (X : ℝ), aux_sym_7951 E J → Std E →
  0 ≤ X → aux_sym_270 (aux_decl_845 J) X → ∃ (A : Fin m → Matrix (ι × Fin 2) (ι × Fin 2) ℤ) (D : Fin m → ℕ),
    (∀ l, AuxNs199 E J (A l) (D l) ∧ (D l : ℝ) ≤ (X + 2) ^ c ∧ aux_sym_3395 (aux_sym_4933 (A l)) ∈ aux_decl_845 J ∧ ∀ p q, |(A l p q : ℝ)| ≤ (X + 2) ^ c) ∧
      aux_decl_845 J ⊆ Submodule.span ℚ (Set.range fun l => aux_sym_3395 (aux_sym_4933 (A l)))
def AuxNs189 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ A (D M : ℕ) (p : ι → ℝ) (k : AuxStruct297),
  aux_sym_4578 E J θ → aux_sym_1148 θ → AuxNs411 E J θ → AuxNs199 E J A D → 0 < M → 2 ∣ M → let N := 2 * D ^ 2 * M
  let p' := (D : ℝ)⁻¹ • aux_sym_4062 (aux_sym_3395 (aux_sym_4933 A)) *ᵥ p
  (aux_sym_9507 (aux_decl_224 E θ N p) → aux_sym_9507 (aux_decl_224 E θ N 0) → aux_sym_9507 (aux_decl_224 E θ M p') ∧
    complexDef_631 (aux_decl_224 E θ M p') ≤ complexDef_631 (aux_decl_224 E θ N p) + complexDef_631 (aux_decl_224 E θ N 0) + (2 * D) ^ (2 * Fintype.card ι)) ∧
  (aux_sym_9078.ex (1 / (2 * N ^ 2 : ℕ)) ∈ k → aux_sym_9152 k (aux_decl_224 E θ N p) → aux_sym_9152 k (aux_decl_224 E θ N 0) → aux_sym_9152 k (aux_decl_224 E θ M p'))
def finrankDef_59 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : AuxStruct297) [NumberField k]
  (w : ι → ℝ) (N : ℕ), aux_sym_4578 E J θ → 0 < N → (∀ σ, aux_sym_4831 k σ → ∃ u b, matrixComplexDef_29 E θ N σ u w b) → ∃ k' : AuxStruct297,
    FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ aux_sym_9152 k' (aux_decl_224 E θ N w)
def auxDef_9991 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (r : ℕ), ∃ c : ℕ,
  ∀ (E : Matrix ι ι ℤ) J (U : Submodule ℚ (Matrix ι (Fin r) ℚ)) (D₁ D₂ : Matrix (Fin r) κ ℤ) (X : ℕ), aux_sym_7951 E J → Std E →
  AuxNs4273 U X → (∀ w ∈ U, J * aux_sym_2832.aux_sym_4062 w ∈ aux_sym_9204 ℝ U) → (∀ i j, |D₁ i j| ≤ X ∧ |D₂ i j| ≤ X) → D₂ * D₁ᵀ = 0 →
  (∀ w ∈ U, ∀ w' ∈ U, (wᵀ * aux_sym_3395 E * w' * (D₁ * D₁ᵀ - D₂ * D₂ᵀ).map Int.cast).trace = 0) →
  ∃ A D, AuxNs199 E J A D ∧ D ≤ (X + 2) ^ c ∧ ∀ w ∈ aux_sym_9204 ℝ U,
    (D : ℝ)⁻¹ • aux_sym_4062 (aux_sym_3395 A) *ᵥ (fun p => (w * D₁.map (Int.cast : ℤ → ℝ)) p.1 p.2) =
      fun p => (w * D₂.map (Int.cast : ℤ → ℝ)) p.1 p.2
def auxDef_3277 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∃ c : ℕ, ∀ (X : ℕ) (𝒮 : Set (Matrix m n ℤ)) (x : Matrix m n ℂ),
  (∀ i j, |(x i j).re| ≤ X) → (∀ a ∈ 𝒮, (∀ i j, |a i j| ≤ X) ∧ ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X ∧
    e * ∑ i, ∑ j, a i j * x i j = z) →
  ∃ (q : ℕ) (z : Matrix m n ℤ) (U : Submodule ℚ (Matrix m n ℚ)), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |z i j| ≤ (X + 2) ^ c) ∧
    AuxNs4273 U ((X + 2) ^ c) ∧ (∀ w, w ∈ U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0) ∧
    (∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * (x i j + z i j / q) = 0) ∧
    ∀ (K : Type) [Field K] [CharZero K] (w : Matrix m n K), w ∈ aux_sym_9204 K U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0

end aux_sym_2832.aux_sym_2594
