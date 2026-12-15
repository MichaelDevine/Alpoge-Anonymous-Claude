import Proofs.CoreArithmetic.ParshinAbsExistsPred282

noncomputable section

namespace Arithmetic2.Parshin

open Module CoreArithmeticNs3662 IntermediateField Polynomial
open scoped NNReal Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k)

def mvpoly_poly_eq_lem_4 (φ : K) : k[X] := Classical.epsilon fun p => aeval (AdjoinSimple.gen k X.x) p = Algebra.trace k⟮X.x⟯ K φ

def deg_ne_lem : ℕ := finrank k⟮X.x⟯ K

def derivDef_8 : K := ∏ i, (X.x - algebraMap k K (b i))

structure MatrixLinearNs118 : Prop where
  inj : Function.Injective b
  two : 2 ≤ s
  matrix_linear_ne_zero_lem_412 : ∀ y : Place k K, y.suppSumProdDef 0 X.x → X.K y ≠ 0 → y.val X.x ∈ Set.range b
  inf : ∀ y : Place k K, y.suppSumProdDef (-1) X.x

def matrix_linear_dvd_of_ideal_prime_lem (p : k[X]) (c : k) (ρ : ℝ) : ℝ := ⨆ j, v ((taylor c p).coeff j) * ρ ^ j

def subsetLogPrice (w : ℕ) (φ : K) (c : k) (ρ : ℝ) : ℝ :=
  (⨆ i : Fin (deg_ne_lem X), matrix_linear_dvd_of_ideal_prime_lem v (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) *
    (ρ / ∏ j, max ρ (v (c - b j))) ^ w

def mkPlacedTensor (w : ℕ) (φ : K) : ℝ := ⨆ π : Fin s × Fin s, subsetLogPrice v X b w φ (b π.1) (v (b π.1 - b π.2))

def mvpoly_poly_eq_lem_28 (u : Fin s → k) (φ : K) : k :=
  ∑ i, u i * (mvpoly_poly_eq_lem_4 X (φ * derivDef_8 X b)).eval (b i) / ∏ j ∈ Finset.univ.erase i, (b i - b j)

def convex_measure_le_lem_54 (u : Fin s → k) (π : Fin s × Fin s) : k := (u π.1 - u π.2) / (b π.1 - b π.2)

def artin_galois_exists_lem_16 (u : Fin r → Fin s → k) (n : ℕ) : ℝ := Real.log (⨆ (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
  v (Matrix.of fun i j => convex_measure_le_lem_54 b (u (σ.1 i)) (σ.2 j)).det)

abbrev dim (g w : ℕ) : ℕ := (2 * w - 1) * (g - 1)

def MatrixLinearExpansionNs (w : ℕ) {n : ℕ} (e : Fin n → K) (δ : ℝ) : Prop := Submodule.span k (.range e) = X.R w 0 ∧ ∀ a : Fin n → k,
  (⨆ i, v (a i)) ≤ Real.exp δ * mkPlacedTensor v X b w (∑ i, a i • e i) ∧ mkPlacedTensor v X b w (∑ i, a i • e i) ≤ Real.exp δ * ⨆ i, v (a i)

def polynomial_rings_mem_lem_2 (A : Set K) : Set K :=
  {φ | ∃ (n : ℕ) (c : Fin n → k) (q : Fin n → K), (∀ i, q i ∈ A ∧ v (c i) ≤ 1) ∧ φ = ∑ i, c i • q i}

def tau_2 (q : k) : ℝ := max 0 (-Real.log (v q))

section

variable {g : ℕ} (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k) (ν : ℕ)

def artin_galois_prop_of_mvpoly_poly_lem_6 : Set K := {η | η ∈ polynomial_rings_mem_lem_2 v (.range (G 2)) ∧ ∀ j, η * G (2 * n₀ + n₁ - 1) j ∈ polynomial_rings_mem_lem_2 v
  ({φ | ∃ i i' l, φ = (G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l} ∪
    {φ | ∃ (i : Fin (dim g 2)) (l : _), ν ≤ i ∧ φ = G 2 i * G (2 * n₀ + n₁ - 1) l} ∪
    .range fun i => q • G (2 * n₀ + n₁ + 1) i)}

structure CoreArithmeticNs156 (u : Fin r → Fin s → k) (δ θ : ℝ) : Prop where
  ne : q ≠ 0
  sum_ne_zero_of_abs_lem : ∀ w ∈ ({2, n₀, n₁, 2 * n₀ + n₁ - 1, 2 * n₀ + n₁ + 1} : Finset ℕ), MatrixLinearExpansionNs v X b w (G w) δ
  op : ∀ η ∈ artin_galois_prop_of_mvpoly_poly_lem_6 v X n₀ n₁ G q ν, ∀ a, v (mvpoly_poly_eq_lem_28 X b (u a) η) ≤ Real.exp θ

end

def IsArtinGaloisPropPred4 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (_ : Frame Ω F)
    (_ : Valuation Ω ℝ≥0) (s : ℕ), (Fin s → Ω) → Prop) : Prop :=
  IsCoreArithmeticPropPred44 fun L Ω F _ _ _ _ _ _ X β => 2 ≤ genus Ω F → ∀ (s : ℕ) (b : Fin s → Ω), MatrixLinearNs118 X b → p L Ω F X β s b

def ArtinGaloisStruct60 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (X : Frame k K) (s : ℕ)
  (b : Fin s → k), MatrixLinearNs118 X b → (∀ u, ∃ ξ : K →ₗ[k] k, ∀ η ∈ X.R 2 0, ξ η = mvpoly_poly_eq_lem_28 X b u η) ∧
    ∀ (d : Derivation ℤ k k) a, ConvexMeasureNs256 d a → ∀ η ∈ X.R 2 0, sumDef_80 X a η = -mvpoly_poly_eq_lem_28 X b (fun i => d (b i)) η

def IsArtinGaloisLtPred68 : Prop := IsArtinGaloisPropPred4 fun _ _ _ _ _ _ _ _ X β _ b => ∀ w : ℕ, 0 < w → ∀ φ ∈ X.R w 0,
  mkPlacedTensor (fun a => β a) X b w φ = IsAbsExistsPred188 X w β φ

def IsArtinGaloisMemPred26 : Prop := IsArtinGaloisPropPred4 fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω), (∀ a, ∀ η ∈ X.R 2 0, ξ a η = mvpoly_poly_eq_lem_28 X b (u a) η) →
    ConvexMeasureNs1734 L X β ξ ((2 * genus Ω F - 2) * artin_galois_exists_lem_16 (fun a => β a) b u r)

def IsArtinGaloisExistsPred94 : Prop := ∀ g : ℕ, ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℝ,
  IsArtinGaloisPropPred4 fun L Ω F _ _ _ _ _ X β s b => genus Ω F = g → ∀ (r ν : ℕ) (u : Fin r → Fin s → Ω)
    (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (δ θ : ℝ), 0 ≤ δ → 0 ≤ θ →
    (∀ a, ∀ η ∈ X.R 2 0, ξ a η = mvpoly_poly_eq_lem_28 X b (u a) η) → CoreArithmeticNs156 (fun a => β a) X b n₀ n₁ G q ν u δ θ →
      ConvexMeasureNs1734 L X β ξ ((2 * g - 2) * (θ + artin_galois_exists_lem_16 (fun a => β a) b u r - artin_galois_exists_lem_16 (fun a => β a) b u 1) +
        3 * ν * tau_2 (fun a => β a) q + A * δ)

def Local2 : Prop := ArtinGaloisStruct60 ∧ IsArtinGaloisLtPred68 ∧ IsArtinGaloisMemPred26 ∧ IsArtinGaloisExistsPred94

end Arithmetic2.Parshin
