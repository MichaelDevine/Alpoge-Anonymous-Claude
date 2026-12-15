import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2
import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt
import Proofs.WittSubspace.ParshinWittSubspaceExists

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 MvPolynomial
open scoped Classical

variable {k k' K K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']

def val_prod_le_lem {r M : ℕ} (Q : Fin M → Place k K) (f : Fin r → K) : Matrix (Fin r) (Fin M) k := .of fun i j => (Q j).val (f i)

def wt (v : k → ℝ) {s M : ℕ} (b : Fin s → k) (ξ : Fin M → k) (w : ℕ) (j : Fin M) : ℝ := (⨅ l, v (ξ j - b l)) ^ w

def ConvexMeasureNs1206 (X : Frame k K) (s w L : ℕ) : Prop := s * w * deg_ne_lem X + s + deg_ne_lem X ≤ L

def IsMvpolyPolyLinIndepIffPred4 {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → k) (u : Fin r → Fin s → k) : Prop :=
  n' + r = s ∧ LinearIndependent k u ∧ LinearIndependent k (fun j i => aeval b (pderiv i (p j))) ∧
    ∀ j, aeval b (p j) = 0 ∧ ∀ a, ∑ i, u a i * aeval b (pderiv i (p j)) = 0

theorem artin_galois_iff_of_mvpoly_poly_lem_22 {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → DynamicalSetting.ArtinGaloisStruct462)
    (u : Fin r → Fin s → DynamicalSetting.ArtinGaloisStruct462) : CoreArithmeticNs2844 p b u ↔ IsMvpolyPolyLinIndepIffPred4 p b u := Iff.rfl

structure WittSubspaceNs8 where
  (g n₀ n₁ A m s r M M' M₁ L L' L₁ : ℕ)
  σ : Fin (dim g (2 * n₀ + n₁ + 1)) → Fin M
  σ' : Fin (dim g m) → Fin M'
  σ₁ : Fin g → Fin M₁

variable (S : WittSubspaceNs8)

variable (k) in
structure PolynomialRingsNs50 where
  q : k
  A : Matrix (Fin (dim S.g 2)) (Fin S.M) k
  (B B' : Matrix (Fin (dim S.g S.n₀)) (Fin S.M) k)
  C : Matrix (Fin (dim S.g S.n₁)) (Fin S.M) k
  D : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ - 1))) (Fin S.M) k
  E : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) (Fin S.M) k
  p : Matrix (Fin S.r) (Fin (dim S.g 2)) k

abbrev CoreArithmeticNs3794 : Type := (Fin (dim S.g S.n₀) × Fin (dim S.g S.n₀) × Fin (dim S.g S.n₁)) ⊕
  (Fin (dim S.g 2) × Fin (dim S.g (2 * S.n₀ + S.n₁ - 1))) ⊕ Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))

abbrev ArtinGaloisStruct574 : Type := Fin (dim S.g 2) ⊕ (Fin (dim S.g (2 * S.n₀ + S.n₁ - 1)) ×
  (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) → CoreArithmeticNs3794 S) × Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)))

variable (k) in
structure CombinatoricsGraphNs where
  b : Fin S.s → k
  u : Fin S.r → Fin S.s → k
  ξ : Fin S.M → k
  val_fld_48 : Fin S.M' → k
  ξ₁ : Fin S.M₁ → k
  V : Matrix (Fin (dim S.g S.m)) (Fin S.M') k
  V₁ : Matrix (Fin S.g) (Fin S.M₁) k
  c : Fin S.g → PolynomialRingsNs50 k S

variable (k K) in
structure SchemesCurvesNs262 where
  X : Frame k K
  b : Fin S.s → k
  u : Fin S.r → Fin S.s → k
  q : Fin S.g → k
  G : Fin S.g → ∀ w, Fin (dim S.g w) → K
  f : Fin (dim S.g S.m) → K
  f₁ : Fin S.g → K
  Q : Fin S.M → Place k K
  Q' : Fin S.M' → Place k K
  Q₁ : Fin S.M₁ → Place k K

variable {S}

namespace PolynomialRingsNs50

variable (z : PolynomialRingsNs50 k S) (v : k → ℝ) (ν : ℕ)

def map (φ : k → k') : PolynomialRingsNs50 k' S :=
  ⟨φ z.q, z.A.map φ, z.B.map φ, z.B'.map φ, z.C.map φ, z.D.map φ, z.E.map φ, z.p.map φ⟩

def IsSumExistsPred2 (T : Set k) : Prop := z.q ∈ T ∧ (∀ i j, z.A i j ∈ T) ∧ (∀ i j, z.B i j ∈ T ∧ z.B' i j ∈ T) ∧
  (∀ i j, z.C i j ∈ T) ∧ (∀ i j, z.D i j ∈ T) ∧ (∀ i j, z.E i j ∈ T) ∧ ∀ i j, z.p i j ∈ T

def complex_analytic_eq_lem_98 : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) (CoreArithmeticNs3794 S) k := .of fun j => Sum.elim
  (fun t => (z.B t.1 (S.σ j) * z.B' t.2.1 (S.σ j) - z.B t.2.1 (S.σ j) * z.B' t.1 (S.σ j)) * z.C t.2.2 (S.σ j))
  (Sum.elim (fun t => if ν ≤ t.1 then z.A t.1 (S.σ j) * z.D t.2 (S.σ j) else 0) fun t => z.q * z.E t (S.σ j))

def IsSubmoduleAbsExistsPred66 : Matrix (Fin (dim S.g 2)) (ArtinGaloisStruct574 S) k := .of fun a => Sum.elim (fun j => if a = j then 1 else 0)
  fun t => (((z.complex_analytic_eq_lem_98 ν).submatrix id t.2.1).updateCol t.2.2 fun j => z.A a (S.σ j) * z.D t.1 (S.σ j)).det

def artinGaloisDef_1142 : ArtinGaloisStruct574 S → ℝ := Sum.elim (fun _ => 1) fun _ => (detProdDef v (z.complex_analytic_eq_lem_98 ν) 1)⁻¹

def matrixLinearDef_20 : ℝ := Real.log (max 1 (⨆ a, val_lt_lem_294 v (z.IsSubmoduleAbsExistsPred66 ν) (z.artinGaloisDef_1142 v ν) (z.p a)))

def delta (ω : ℕ → Fin S.M → ℝ) : ℝ := Real.log (coreArithmeticDef_98 v z.A (ω 2) * coreArithmeticDef_98 v z.B (ω S.n₀) * coreArithmeticDef_98 v z.C (ω S.n₁) *
  coreArithmeticDef_98 v z.D (ω (2 * S.n₀ + S.n₁ - 1)) * coreArithmeticDef_98 v z.E (ω (2 * S.n₀ + S.n₁ + 1)))

end PolynomialRingsNs50

namespace CombinatoricsGraphNs

variable (z : CombinatoricsGraphNs k S) (v : k → ℝ)

def map (φ : k → k') : CombinatoricsGraphNs k' S := ⟨fun i => φ (z.b i), fun a i => φ (z.u a i), fun j => φ (z.ξ j), fun j => φ (z.val_fld_48 j),
  fun j => φ (z.ξ₁ j), z.V.map φ, z.V₁.map φ, fun ν => (z.c ν).map φ⟩

def IsSumExistsPred2 (T : Set k) : Prop := (∀ i, z.b i ∈ T) ∧ (∀ a i, z.u a i ∈ T) ∧ (∀ j, z.ξ j ∈ T) ∧ (∀ j, z.val_fld_48 j ∈ T) ∧
  (∀ j, z.ξ₁ j ∈ T) ∧ (∀ i j, z.V i j ∈ T) ∧ (∀ i j, z.V₁ i j ∈ T) ∧ ∀ ν, (z.c ν).IsSumExistsPred2 T

def coreArithmeticDef_22 (ν : Fin S.g) : ℝ := (2 * S.g - 2) * ((z.c ν).matrixLinearDef_20 v ν + artin_galois_exists_lem_16 v z.b z.u S.r - artin_galois_exists_lem_16 v z.b z.u 1) +
  3 * ν * tau_2 v (z.c ν).q + S.A * (z.c ν).delta v (wt v z.b z.ξ)

def sumDef_256 : ℝ := min ((2 * S.g - 2) * artin_galois_exists_lem_16 v z.b z.u S.r) (⨅ ν, z.coreArithmeticDef_22 v ν)

def convex_measure_eq_lem_7024 : ℝ := Real.log (detProdDef v z.V (wt v z.b z.val_fld_48 S.m))

def logDef_36 : ℝ := Real.log (detProdDef v z.V₁ (wt v z.b z.ξ₁ 1))

def wittSubspaceDef_534 : ℝ := S.m * (S.m - 1) / 2 * z.sumDef_256 v + z.convex_measure_eq_lem_7024 v - z.logDef_36 v

end CombinatoricsGraphNs

namespace SchemesCurvesNs262

variable (D : SchemesCurvesNs262 k K S)

def abelianHeightsDef_4 (ν : Fin S.g) : PolynomialRingsNs50 k S := ⟨D.q ν, val_prod_le_lem D.Q (D.G ν _), val_prod_le_lem D.Q (D.G ν _),
  val_prod_le_lem D.Q fun i => D.X.D (D.G ν _ i), val_prod_le_lem D.Q (D.G ν _), val_prod_le_lem D.Q (D.G ν _), val_prod_le_lem D.Q (D.G ν _),
  .of fun a i => mvpoly_poly_eq_lem_28 D.X D.b (D.u a) (D.G ν 2 i)⟩

def abelian_heights_le_lem_14 : CombinatoricsGraphNs k S := ⟨D.b, D.u, fun j => (D.Q j).val D.X.x, fun j => (D.Q' j).val D.X.x,
  fun j => (D.Q₁ j).val D.X.x, val_prod_le_lem D.Q' D.f, val_prod_le_lem D.Q₁ D.f₁, D.abelianHeightsDef_4⟩

def push (X : Frame k' K') (φ : k → k') (Φ : K → K') (sp : Place k K → Place k' K') : SchemesCurvesNs262 k' K' S :=
  ⟨X, fun i => φ (D.b i), fun a i => φ (D.u a i), fun ν => φ (D.q ν), fun ν w i => Φ (D.G ν w i), fun i => Φ (D.f i),
    fun i => Φ (D.f₁ i), fun j => sp (D.Q j), fun j => sp (D.Q' j), fun j => sp (D.Q₁ j)⟩

structure MatrixLinearNs1792 : Prop where
  low : 2 ≤ S.g ∧ 2 ≤ S.n₀ ∧ 2 ≤ S.n₁ ∧ 2 ≤ S.m
  genus : genus k K = S.g
  branch : MatrixLinearNs118 D.X D.b
  measurableDef_6 : Set.range D.Q = measurableDef_6 D.X D.b S.L ∧ Set.range D.Q' = measurableDef_6 D.X D.b S.L' ∧
    Set.range D.Q₁ = measurableDef_6 D.X D.b S.L₁
  coreArithmeticDef_826 : ConvexMeasureNs1206 D.X S.s (2 * S.n₀ + S.n₁ + 1) S.L ∧ ConvexMeasureNs1206 D.X S.s S.m S.L' ∧ ConvexMeasureNs1206 D.X S.s 1 S.L₁
  cell : ∀ ν, D.q ν ≠ 0 ∧ ((D.abelianHeightsDef_4 ν).E.submatrix id S.σ).det ≠ 0 ∧ ∀ w ∈ convex_measure_le_of_zmod_lem S.n₀ S.n₁, LinearRecurrenceNs4 D.X w (D.G ν w)
  basis : LinearRecurrenceNs4 D.X S.m D.f ∧ LinearRecurrenceNs4 D.X 1 D.f₁
  unit : D.abelian_heights_le_lem_14.V.submatrix id S.σ' = 1 ∧ D.abelian_heights_le_lem_14.V₁.submatrix id S.σ₁ = 1

end SchemesCurvesNs262

structure ArtinGaloisNs22 (g n₀ n₁ N L : ℕ) (z : Fin 2 → K) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (e : ∀ w, Fin (dim g w) → K) : Prop where
  low : 2 ≤ g ∧ 2 ≤ n₀ ∧ 2 ≤ n₁
  genus : genus k K = g
  x : ∃ (j : Fin 2) (l l' : ℕ), l ≤ N ∧ l' ≤ N ∧ X.x = l' + (z j - l)⁻¹
  branch : MatrixLinearNs118 X b
  ne : ∀ i, b i ≠ 0
  coreArithmeticDef_826 : ConvexMeasureNs1206 X s (2 * n₀ + n₁ + 1) L ∧ L ≤ N
  basis : ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, LinearRecurrenceNs4 X w (e w) ∧ ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ,
    (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧ ∀ i j, core_arithmetic_iff_lem_726 X z (J j) (e w i) = if i = j then 1 else 0

def IsArtinGaloisLePred116 (g n₀ n₁ A : ℕ) : Prop := IsArtinGaloisPropPred4 fun L Ω F _ _ _ _ _ X β s b => genus Ω F = g →
  ∀ (r ν : ℕ) (u : Fin r → Fin s → Ω) (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (δ θ : ℝ),
    0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = mvpoly_poly_eq_lem_28 X b (u a) η) → CoreArithmeticNs156 (fun a => β a) X b n₀ n₁ G q ν u δ θ →
      ConvexMeasureNs1734 L X β ξ ((2 * g - 2) * (θ + artin_galois_exists_lem_16 (fun a => β a) b u r - artin_galois_exists_lem_16 (fun a => β a) b u 1) +
        3 * ν * tau_2 (fun a => β a) q + A * δ)

end Arithmetic2.Parshin.Data2
