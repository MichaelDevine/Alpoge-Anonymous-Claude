import Proofs.MatrixLinear.AbelianHeightsNs112MatrixLinearLe
import Proofs.ArtinGalois.Data2SumProdStruct

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs112.MatrixLinearNs28

open Module CoreArithmeticNs3662 LinearRecurrenceNs8 CoreArithmeticNs48 Data2

variable {k k' K K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K'] {g s M r : ℕ}

abbrev MatrixLinearNs1254 (r M : ℕ) : Type := (Fin r → Fin M) × Fin r

def sumDef (A A' : Matrix (Fin r) (Fin M) k) (x : MatrixLinearNs1254 r M) (j : Fin M) : k :=
  ((A.submatrix id x.1).updateCol x.2 fun l => A' l j).det

def matrix_linear_eventually_lem_2 (A : Matrix (Fin r) (Fin M) k) (x : MatrixLinearNs1254 r M) : Fin r → k := (A.submatrix id x.1).adjugate x.2

def subsetEqualIndicator (v : k → ℝ) (A : Matrix (Fin r) (Fin M) k) (ω : Fin M → ℝ) (x : MatrixLinearNs1254 r M) : ℝ := (⨆ j, v (sumDef A A x j) * ω j)⁻¹

abbrev CoreArithmeticNs1322 (g M : ℕ) : Type := MatrixLinearNs1254 (dim g 7) M × MatrixLinearNs1254 (dim g 7) M × MatrixLinearNs1254 (dim g 17) M

variable (k g s M) in
structure AbelianHeightsNs136 where
  b : Fin s → k
  ξ : Fin M → k
  V₁ : Matrix (Fin g) (Fin M) k
  V₂ : Matrix (Fin (dim g 2)) (Fin M) k
  (B B' : Matrix (Fin (dim g 7)) (Fin M) k)
  C : Matrix (Fin (dim g 17)) (Fin M) k

namespace AbelianHeightsNs136

variable (z : AbelianHeightsNs136 k g s M) (v : k → ℝ)

def map (φ : k → k') : AbelianHeightsNs136 k' g s M :=
  ⟨fun i => φ (z.b i), fun j => φ (z.ξ j), z.V₁.map φ, z.V₂.map φ, z.B.map φ, z.B'.map φ, z.C.map φ⟩

def row : Matrix (CoreArithmeticNs1322 g M) (Fin M) k := .of fun t j =>
  (sumDef z.B z.B t.1 j * sumDef z.B z.B' t.2.1 j - sumDef z.B z.B t.2.1 j * sumDef z.B z.B' t.1 j) * sumDef z.C z.C t.2.2 j

def tensorLiouvilleDef_24 (t : CoreArithmeticNs1322 g M) : ℝ :=
  subsetEqualIndicator v z.B (wt v z.b z.ξ 7) t.1 * subsetEqualIndicator v z.B (wt v z.b z.ξ 7) t.2.1 * subsetEqualIndicator v z.C (wt v z.b z.ξ 17) t.2.2

def matrix_linear_mem_of_mvpoly_poly_lem_134 : ℝ := ⨆ a : Fin (dim g 32) → CoreArithmeticNs1322 g M, detProdDef v (z.row.submatrix a id) (wt v z.b z.ξ 32) * ∏ i, z.tensorLiouvilleDef_24 v (a i)

def IsArtinGaloisLtPred2 : ℝ := max 0 (-Real.log (z.matrix_linear_mem_of_mvpoly_poly_lem_134 v))

def logDef_28 : ℝ := -Real.log (detProdDef v z.V₁ (wt v z.b z.ξ 1))

def logDef_44 : ℝ := -Real.log (detProdDef v z.V₂ (wt v z.b z.ξ 2))

end AbelianHeightsNs136

variable (k K g s M) in
structure ArtinGaloisNs2840 where
  X : Frame k K
  b : Fin s → k
  Q : Fin M → Place k K
  f₁ : Fin g → K
  f₂ : Fin (dim g 2) → K
  p : Fin (dim g 7) → K
  q : Fin (dim g 17) → K

namespace ArtinGaloisNs2840

variable (D : ArtinGaloisNs2840 k K g s M)

def tensor_liouville_eq_lem_910 : AbelianHeightsNs136 k g s M := ⟨D.b, fun j => (D.Q j).val D.X.x, val_prod_le_lem D.Q D.f₁, val_prod_le_lem D.Q D.f₂, val_prod_le_lem D.Q D.p,
  val_prod_le_lem D.Q fun i => D.X.D (D.p i), val_prod_le_lem D.Q D.q⟩

def push (X : Frame k' K') (φ : k → k') (Φ : K → K') (sp : Place k K → Place k' K') : ArtinGaloisNs2840 k' K' g s M :=
  ⟨X, fun i => φ (D.b i), fun j => sp (D.Q j), fun i => Φ (D.f₁ i), fun i => Φ (D.f₂ i), fun i => Φ (D.p i),
    fun i => Φ (D.q i)⟩

structure MatrixLinearNs1792 (N : ℕ) : Prop where
  two : 2 ≤ g
  genus : genus k K = g
  branch : MatrixLinearNs118 D.X D.b
  measurableDef_6 : Set.range D.Q = measurableDef_6 D.X D.b N
  coreArithmeticDef_826 : ConvexMeasureNs1206 D.X s 32 N
  one : LinearRecurrenceNs4 D.X 1 D.f₁
  convexMeasureDef_116 : LinearRecurrenceNs4 D.X 2 D.f₂
  p : LinearRecurrenceNs4 D.X 7 D.p
  q : LinearRecurrenceNs4 D.X 17 D.q

def deriv_dvd_lem (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) : K :=
  ((∑ i, a i • D.p i) * D.X.D (∑ i, a' i • D.p i) - (∑ i, a' i • D.p i) * D.X.D (∑ i, a i • D.p i)) * ∑ i, c i • D.q i

def gen (t : CoreArithmeticNs1322 g M) : K := D.deriv_dvd_lem (matrix_linear_eventually_lem_2 D.tensor_liouville_eq_lem_910.B t.1) (matrix_linear_eventually_lem_2 D.tensor_liouville_eq_lem_910.B t.2.1) (matrix_linear_eventually_lem_2 D.tensor_liouville_eq_lem_910.C t.2.2)

end ArtinGaloisNs2840

end Arithmetic2.Parshin.AbelianHeightsNs112.MatrixLinearNs28
