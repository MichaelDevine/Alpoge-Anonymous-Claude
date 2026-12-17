import Proofs.Scheme.SchemeIntermediateFieldNumberField5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.W
open Matrix Complex
open aux_sym_9078 (aux_sym_5591)

def aux_sym_1830 (B : ℝ) (d : ℂ) : Prop := IsIntegral ℤ d ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ d‖ ≤ Real.exp B
def AuxNs188 {A κ : Type} [Fintype κ] (X : Set A) (B : ℝ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop :=
  ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k) ∧ ∀ μ, IsIntegral ℤ ((P.coeff m).coeff μ)) ∧
    (∀ y ∈ X, P.eval₂ (MvPolynomial.eval (b y)) (a y) = 0) ∧ ∀ (σ : ℂ ≃+* ℂ) x t,
      P.eval₂ (MvPolynomial.eval₂Hom σ.toRingHom x) t = 0 → ‖t‖ ≤ Real.exp B * ‖x‖ ^ k
def aux_sym_816 {m n : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) (y : aux_sym_3583 n ℝ) : aux_sym_3583 m ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def matrixDef_334 {m n : ℕ} (N : ℕ) (α : Matrix (Fin m) (Fin n) ℚ) : Prop := ∃ q, 0 < q ∧ q ≤ N ∧ ∀ i j, (α i j).den ∣ q
def aux_sym_8415 (D₀ D : AuxStruct54) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (N X : ℕ) : Prop := matrixDef_334 N ι ∧ ι.rank = D₀.n ∧
  (∀ x, ι * ad D₀.L ℚ x = ad D.L ℚ (ι *ᵥ x) * ι) ∧ (∀ y ∈ D₀.X, aux_sym_816 ι y ∈ D.X) ∧ |(aux_sym_9261 D.L ℤ).det| ≤ X ∧
  ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : aux_sym_5046 D.n ℚ) (x : aux_sym_3583 D₀.n ℚ), (∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω) ∧ v = ω *ᵥ ι *ᵥ x}
def aux_sym_1372 {m : ℕ} (A : aux_sym_5046 m ℚ) : aux_sym_5046 m ℝ := A.map (Rat.cast : ℚ → ℝ)
def auxDef_2239 (D : AuxStruct54) : Set (aux_sym_5046 D.n ℚ) := {ω | ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω}
structure Pair (D : AuxStruct54) (m : ℕ) (ρ : Fin D.n → aux_sym_5046 m ℚ) (ψ a : aux_sym_5046 m ℚ) (z : aux_sym_5046 m ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ)
    (e : Fin 2 → aux_sym_5046 m ℚ) : Prop where
  lie : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, (D.L.c i k j : ℚ) • ρ k ∧ (ρ i)ᵀ * ψ + ψ * ρ i = 0 ∧ a * ρ i = ρ i * a
  cm : ψᵀ = -ψ ∧ ψ.det ≠ 0 ∧ aᵀ * ψ + ψ * a = 0 ∧ Irreducible (minpoly ℚ a) ∧ zᵀ * aux_sym_1372 ψ + aux_sym_1372 ψ * z = 0 ∧
    z ∈ Algebra.adjoin ℝ {aux_sym_1372 a} ∧ ∃ ω ∈ auxDef_2239 D, (∀ i, ∑ k, ω k i • ρ k = a * a * ρ i) ∧ auxDef_2239 D ⊆ Algebra.adjoin ℚ {ω}
  inv : ∀ i, D.AuxNs199 D (t i) ∧ t i * t i = 1 ∧ (∀ ω ∈ auxDef_2239 D, ω * t i = t i * ω) ∧ e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧
    a * e i = e i * a ∧ ∀ x, t i *ᵥ x = x ↔ (∑ k, x k • ρ k) * e i = e i * ∑ k, x k • ρ k
  two : ∀ i, ∀ y ∈ D.X, aux_sym_816 (t i) y = y → ((2 : ℝ) • ∑ k, y k • aux_sym_1372 (ρ k) + z) ^ 2 * aux_sym_1372 (e i) = -aux_sym_1372 (e i) ∧
    ∀ v, aux_sym_1372 (e i) *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (aux_sym_1372 ψ * ((2 : ℝ) • ∑ k, y k • aux_sym_1372 (ρ k) + z)) *ᵥ v
  prop : ∃ q : ℝ, 0 < q ∧ ∀ i, ∀ y ∈ D.X, aux_sym_816 (t i) y = y → ∀ v ∈ D.pp y, aux_sym_816 (t i) v = v →
    ((∑ k, v k • aux_sym_1372 (ρ k)) ^ 2 * aux_sym_1372 (e i)).trace = q * (v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v)
  cross : (e 0).rank = (e 1).rank ∧ (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree ∧ ∃ y ∈ D.X,
    (∀ i, aux_sym_816 (t i) y = y) ∧ ∀ v ∈ D.pp y, (∀ i, aux_sym_816 (t i) v = -v) → v = 0
def AuxNs363 (D : AuxStruct54) : Prop := ∃ m ρ ψ a z t e, Pair D m ρ ψ a z t e
def auxDef_194 (D : AuxStruct54) : Prop := D.y₀ ≠ 0 ∧ ∀ U : aux_sym_5898 D.n, (∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → U = ⊥ ∨ U = ⊤
def auxDef_5371 : Prop := ∀ D : AuxStruct54, auxDef_194 D → ∃ D₀ ι X, auxDef_194 D₀ ∧ aux_sym_8415 D D₀ ι 1 X ∧ AuxNs363 D₀
def AuxNs5263 (D : AuxStruct54) (Z : ℕ) (y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧ ∀ a, a ≠ 0 → 1 ≤ Z * (aux_sym_8218 (aux_sym_7755 a) ⬝ᵥ D.aux_sym_6532 y *ᵥ aux_sym_8218 (aux_sym_7755 a))
def auxDef_1415 (D₀ : AuxStruct54) : Prop := ∀ n, ∃ c : ℕ, ∀ D ι X, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → ∀ Z y, AuxNs5263 D Z y →
  ∃ α N, D.AuxNs199 D α ∧ matrixDef_334 N α ∧ N ≤ (X + Z + 2) ^ c ∧
    Z * ((aux_sym_816 α (aux_sym_816 ι D₀.y₀) - y) ⬝ᵥ D.aux_sym_6532 y *ᵥ (aux_sym_816 α (aux_sym_816 ι D₀.y₀) - y)) ≤ 1
def AuxStruct121 (D : AuxStruct54) {κ : Type} [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (Ξ : Finset (aux_sym_3583 D.n ℝ)) (B : ℝ)
    (s : aux_sym_3583 D.n ℝ → Fin (aux_sym_3558 D.L D.y₀ + 1) → ℂ) (𝔇 : MvPolynomial (Fin (aux_sym_3558 D.L D.y₀ + 1)) ℂ) : Prop :=
  (∃ A : Matrix _ κ ℤ, (∀ i j, |(A i j : ℝ)| ≤ Real.exp B) ∧ ∀ y, s y = A.map (Int.cast : ℤ → ℂ) *ᵥ θ y) ∧
  (∃ d, d ≠ 0 ∧ aux_sym_1830 B d ∧ ∀ i, AuxNs188 D.X B 1 (fun y => d * θ y i) s) ∧ (𝔇.totalDegree : ℝ) ≤ B ∧
  𝔇.IsHomogeneous 𝔇.totalDegree ∧ (∀ μ, aux_sym_1830 B (𝔇.coeff μ)) ∧ (∀ y ∈ Ξ, MvPolynomial.eval (s y) 𝔇 ≠ 0) ∧
  IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) {x | MvPolynomial.eval x 𝔇 ≠ 0}
def AuxNs21 {A κ κ' : Type} [Fintype κ] [Fintype κ'] (X : Set A) (B : ℝ) (d : ℂ) (w w' : ℕ) (a : A → κ → ℂ) (b : A → κ' → ℂ) :
    Prop := (∀ i, AuxNs188 X B w' (fun y => d * a y i ^ w) b) ∧ ∀ i, AuxNs188 X B w (fun y => d * b y i ^ w') a
def aux_sym_4529 (D : AuxStruct54) (M w : ℕ) {κ κ' : Type} (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (z : aux_sym_3583 D.n ℝ → κ' → ℂ) : Prop := 0 < w ∧
  (∀ f, D.AuxStruct153 M w f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X) ∧
  ∃ (e : ℕ) (P : κ' → MvPolynomial κ ℂ), (∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ)) ∧
    (∃ y ∈ D.X, ∃ i, MvPolynomial.eval (θ y) (P i) ≠ 0) ∧
    ∀ y ∈ D.X, ∃ s : ℂ, (fun i => MvPolynomial.eval (θ y) (P i)) = s • z y
def complexLogFinsetDef_2 (S : aux_sym_10109) : Prop := ∀ D₀, auxDef_194 D₀ → AuxNs363 D₀ → auxDef_1415 D₀ → ∀ n, ∃ (c : ℕ) (r : AuxStruct54 → ℕ → ℕ)
  (z : ∀ D M, aux_sym_3583 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, w + r D M ≤ (X + 2) ^ c ∧ aux_sym_4529 D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, AuxStruct121 D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', auxDef_194 D' → aux_sym_8415 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ aux_sym_1830 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, aux_sym_8415 D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.aux_sym_8435 j ∧ AuxNs21 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (aux_sym_816 α y)) (z D' M')
abbrev AuxNs133 (e κ : ℕ) := {ν : Fin e → Fin κ // ∑ i, (ν i : ℕ) < κ}
def complexNormSumDef_8 : Prop := ∀ e, ∃ c : ℕ, ∀ κ, 2 ≤ κ → ∃ a : AuxNs133 e κ → Fin e → ℂ, (∀ j i, ‖a j i‖ = 1) ∧ ∀ a' : AuxNs133 e κ → Fin e → ℂ,
  (κ : ℝ) ^ c * ‖a' - a‖ ≤ 1 → ∀ p : AuxNs133 e κ → ℂ, ‖p‖ ≤ κ ^ c * ‖fun j => ∑ ν, p ν * ∏ i, a' j i ^ (ν.1 i : ℕ)‖
def AuxNs5779 {A B ι : Type} [Fintype A] [Fintype B] (ρ : ℝ) (α : ι → (B → ℂ) → A → ℂ) (f : ι → (B → ℂ) → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (α i) (Metric.ball 0 100) ∧ DifferentiableOn ℂ (f i) (Metric.ball 0 100) ∧
    ∀ x ∈ Metric.ball 0 100, ‖α i x - α i 0‖ ≤ ρ ∧ ‖f i x‖ ≤ 1) ∧ ∀ a : A → ℂ, ‖a‖ ≤ 10 → ∃ i, ‖α i 0 - a‖ ≤ ρ
def aux_sym_672 : Prop := ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C], ∃ c : ℕ, ∀ (κ : ℕ) (ρ : ℝ) (ι ι' : Type)
  (α : ι → (B ⊕ C → ℂ) → A → ℂ) f (β : ι' → (A ⊕ C → ℂ) → B → ℂ) f', c ≤ κ → 0 < ρ → (κ : ℝ) ^ c * ρ ≤ 1 →
  AuxNs5779 ρ α f → AuxNs5779 ρ β f' → (∀ i j, ‖α i 0‖ ≤ 11 → ‖β j 0‖ ≤ 11 → ∀ z : C → ℂ, ‖z‖ ≤ 1 → ∃ a b z', ‖z' - z‖ ≤ ρ ∧
    ‖a‖ ≤ 12 ∧ ‖b‖ ≤ 12 ∧ α i (Sum.elim b z') = a ∧ β j (Sum.elim a z') = b ∧ f i (Sum.elim b z') = f' j (Sum.elim a z')) →
  ∃ Φ : (A → ℂ) × (B → ℂ) × (C → ℂ) → ℂ, DifferentiableOn ℂ Φ (Metric.ball 0 1) ∧ (∀ p ∈ Metric.ball 0 1, ‖Φ p‖ ≤ κ ^ c) ∧
    ∀ a b z, ‖(a, b, z)‖ ≤ 1 / 8 → (∀ i, α i (Sum.elim b z) = a → ‖Φ (a, b, z) - f i (Sum.elim b z)‖ ≤ κ ^ c / 8 ^ κ) ∧
      ∀ j, β j (Sum.elim a z) = b → ‖Φ (a, b, z) - f' j (Sum.elim a z)‖ ≤ κ ^ c / 8 ^ κ
def galoisDerivationFinrankDef : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  (O : ValuationSubring L) [IsDiscreteValuationRing O] (δ : Derivation ℤ L L),
  (∀ a : K, δ (algebraMap K L a) / algebraMap K L a ∈ O) → ∀ f : L, Module.finrank K L * (δ f / f) ∈ O
def complexInnerProdNormDef_4 : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (P : Fin 3 → H →L[ℂ] H)
  (Q : Fin 3 → Fin 3 → H →L[ℂ] H), (∀ i, IsStarProjection (P i)) → (∀ i j, i ≠ j → IsStarProjection (Q i j) ∧
    P i * Q i j = Q i j ∧ P j * Q i j = Q i j ∧ ‖P i * P j - Q i j‖ ≤ 1 / 4) → (∀ v, (∀ i, P i v = v) → v = 0) →
      ‖P 0 + P 1 + P 2‖ ≤ 5 / 2

end aux_sym_6671.W
