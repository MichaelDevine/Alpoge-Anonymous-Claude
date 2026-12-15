import Proofs.MatrixLinear.OptimalSubvarietiesClosed2
import Proofs.ArtinGalois.MatrixLinearNs2372Closed2

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev Sub (r : ℕ) := Submodule ℚ (Matrix (Fin r) (Fin r) ℚ)
def tau_2 (T : ArtinGaloisNs1088 (g + r)) : ArtinGaloisNs1088 g := T.submatrix (Fin.castAdd r) (Fin.castAdd r)
def artin_galois_mem_lem_1100 {R : Type} (A : AbelianHeightsNs14 (g + r) R) : AbelianHeightsNs14 g R :=
  A.submatrix (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r))
def matrixLinearDef_1116 (T : ArtinGaloisNs1088 (g + r)) : AbelianHeightsNs14 (g + r) ℂ := fromCols (matrixDef_106 T) (Matrix.of fun a =>
  Fin.addCases (fun i => star (matrixDef_106 T a (Fin.castAdd r i))) fun j => low ℂ g j a)
def matrixLinearDef_1292 (T : ArtinGaloisNs1088 (g + r)) : AbelianHeightsNs14 (g + r) ℂ := matrixLinearDef_1116 T * fromBlocks (I • 1) 0 0 (-I • 1) * (matrixLinearDef_1116 T)⁻¹
def toC {G : ℕ} (A : AbelianHeightsNs14 G ℚ) : AbelianHeightsNs14 G ℂ := A.map (Rat.cast : ℚ → ℂ)
def core_arithmetic_le_lem {G : ℕ} (𝔩 : Lie G) : Submodule ℂ (AbelianHeightsNs14 G ℂ) := Submodule.span ℂ (toC '' (𝔩 : Set (AbelianHeightsNs14 G ℚ)))
def IsTensorLiouvilleExistsPred10 (A : AbelianHeightsNs14 (g + r) ℚ) : Prop := PolynomialRingsNs660 A ∧ ∃ c : ℚ, ∀ j, A *ᵥ low ℚ g j = c • low ℚ g j
def ArtinGaloisNs1668 (𝔩 : Lie (g + r)) (T : ArtinGaloisNs1088 (g + r)) : Prop :=
  T ∈ absDef_574 g r ∧ (∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) ∧ ∀ A ∈ 𝔩, matrixLinearDef_1292 T * toC A - toC A * matrixLinearDef_1292 T ∈ core_arithmetic_le_lem 𝔩
def ConvexMeasureNs1540 (𝔥 : Lie (g + r)) (T : ArtinGaloisNs1088 (g + r)) : Prop := T ∈ absDef_574 g r ∧ (∀ A ∈ 𝔥, IsTensorLiouvilleExistsPred10 A) ∧ matrixLinearDef_1292 T ∈ core_arithmetic_le_lem 𝔥
def submoduleAbsDef (𝔩 : Lie (g + r)) (T₀ : ArtinGaloisNs1088 (g + r)) : Set (ArtinGaloisNs1088 (g + r)) := {T ∈ absDef_574 g r | matrixLinearDef_1292 T - matrixLinearDef_1292 T₀ ∈ core_arithmetic_le_lem 𝔩}
def finrankDef_12 {G : ℕ} (𝔩 : Lie G) (T : ArtinGaloisNs1088 G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => matrixDef_792 T * toC A * matrixDef_106 T) '' (𝔩 : Set (AbelianHeightsNs14 G ℚ))))
def submoduleDef_14 (T : ArtinGaloisNs1088 (g + r)) : Lie (g + r) := sInf {𝔥 | matrixLinearDef_1292 T ∈ core_arithmetic_le_lem 𝔥}
def subsetEqualIndicator (g : ℕ) (𝔲 : Sub r) : Lie (g + r) := LieSubalgebra.lieSpan ℚ _
  {A | ∃ S ∈ 𝔲, A = fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0}
def tensorLiouvilleDef_70 (𝔲 : Sub r) (T : ArtinGaloisNs1088 (g + r)) : Lie (g + r) := submoduleDef_14 T ⊔ subsetEqualIndicator g 𝔲
def matrix_linear_prop_of_matrix_lem (𝔥 : Lie (g + r)) : Set (AbelianHeightsNs14 (g + r) ℚ) :=
  {A ∈ 𝔥 | artin_galois_mem_lem_1100 A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = artin_galois_mem_lem_1100 (A * B - B * A)}}
def MatrixLinearNs466 (𝔥 : Lie (g + r)) (N : ℕ) : Prop := ∃ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ ∧ 𝔥.toSubmodule ≤ Submodule.span ℚ
  {A ∈ 𝔥 | ∃ B : AbelianHeightsNs14 (g + r) ℤ, (∀ i j, |B i j| ≤ N) ∧ combinatoricsGraphDef_32 B = combinatoricsGraphDef_32 γ.1 * A * combinatoricsGraphDef_32 γ⁻¹.1}

def matrix_linear_ne_zero_lem_22 (T : ArtinGaloisNs1088 (g + r)) (y : artinGaloisDef_1040 (g + r) → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin (g + r) → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin (g + r) → ℂ := fun j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + a j
    let b : Fin (g + r) → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
abbrev tensorLiouvilleDef_74 (g r M : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2} × MatrixLinearNs1568 g M
def co (M : ℕ) (T : ArtinGaloisNs1088 (g + r)) (k : tensorLiouvilleDef_74 g r M) : ℂ := matrix_linear_ne_zero_lem_22 T (Sum.elim
  (Fin.addCases (fun i => ((k.2 (.inl i) : ℕ) : ℚ) / M) fun _ => 0)
  (Fin.addCases (fun i => ((k.2 (.inr i) : ℕ) : ℚ) / M) fun j =>
    k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -1 else 0))
def artin_galois_eq_lem_4852 (g r M : ℕ) : Subgroup (IsMultiplicativeSpectrumPoint (g + r)) :=
  Subgroup.closure {γ | MatrixLinearNs1276 γ ∧ ∀ T ∈ absDef_574 g r, ConvexMeasureNs1122 (co M T) (co M (arithmeticAction γ.1 T))}
def prod_eq_lem_2 {κ κ' : Type} (α : κ' → κ →₀ ℕ) (x : κ → ℂ) (i : κ') : ℂ := (α i).prod fun k e => x k ^ e
def suppCoeffDef (o : Option {p : Fin r × Fin r // p.1 ≤ p.2}) (j : Fin r) : ℚ :=
  o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def IsDegMemPred {M : ℕ} (𝔲 : Sub r) (β β' : tensorLiouvilleDef_74 g r M →₀ ℕ) : Prop := β.degree = β'.degree ∧ ∀ S ∈ 𝔲,
  (β.sum fun k e => (e : ℚ) * (suppCoeffDef k.1 ⬝ᵥ S *ᵥ suppCoeffDef k.1)) = β'.sum fun k e => (e : ℚ) * (suppCoeffDef k.1 ⬝ᵥ S *ᵥ suppCoeffDef k.1)
structure TensorLiouvilleNs16 (g r M : ℕ) (𝔲 : Sub r) where
  n : ℕ
  α : Fin n → tensorLiouvilleDef_74 g r M →₀ ℕ
  𝒯 : Finset (Finset (Fin n))
  symm : ∀ S ∈ 𝔲, S.IsSymm
  model : F.ArtinGaloisNs80 (absDef_574 g r) (fun T => prod_eq_lem_2 α (co M T)) 𝒯
  sep : ∀ T ∈ absDef_574 g r, ∀ T' ∈ absDef_574 g r,
    ConvexMeasureNs1122 (prod_eq_lem_2 α (co M T)) (prod_eq_lem_2 α (co M T')) ↔ T' ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef (subsetEqualIndicator g 𝔲) T)
  perm : ∀ π : MatrixLinearNs1568 g M ≃ MatrixLinearNs1568 g M, ∀ i, ∃ i', α i' = (α i).mapDomain (Prod.map id π)
  hom : ∀ i i', IsDegMemPred 𝔲 (α i) (α i')
  gen : ∀ T ∈ absDef_574 g r, ∀ s : Finset (tensorLiouvilleDef_74 g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, IsDegMemPred 𝔲 β β') →
    ∃ (γ : tensorLiouvilleDef_74 g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
      ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l)
namespace TensorLiouvilleNs16
variable {M : ℕ} {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲)
def θ (T : ArtinGaloisNs1088 (g + r)) : Fin D.n → ℂ := prod_eq_lem_2 D.α (co M T)
abbrev polynomial_rings_iff_lem_218 := F.polynomial_rings_iff_lem_218 D.θ
def PolynomialRingsNs272 (_ : TensorLiouvilleNs16 g r M 𝔲) (S : Set (ArtinGaloisNs1088 (g + r))) : Prop :=
  ∃ 𝔥 T, ConvexMeasureNs1540 𝔥 T ∧ subsetEqualIndicator g 𝔲 ≤ 𝔥 ∧ S = abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T)
def coreArithmeticDef_62 (_ : TensorLiouvilleNs16 g r M 𝔲) (T : ArtinGaloisNs1088 (g + r)) : Set (ArtinGaloisNs1088 (g + r)) := abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T) T)
def CoreArithmeticNs2664 (_ : TensorLiouvilleNs16 g r M 𝔲) (S : Set (ArtinGaloisNs1088 (g + r))) (N : ℕ) : Prop :=
  ∃ 𝔥 T, ConvexMeasureNs1540 𝔥 T ∧ MatrixLinearNs466 𝔥 N ∧ S = abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T)
def core_arithmetic_eq_lem_236 (K : Subfield ℂ) (T : ArtinGaloisNs1088 (g + r)) := F.core_arithmetic_eq_lem_236 (absDef_574 g r) D.θ K T
def mvpolyPolyIdealDef_142 (T : ArtinGaloisNs1088 (g + r)) : ℕ := F.dim (absDef_574 g r) D.polynomial_rings_iff_lem_218 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers T)
def tensorLiouvilleDef_90 (W : Set (ArtinGaloisNs1088 (g + r))) : ℤ := F.defect (absDef_574 g r) D.polynomial_rings_iff_lem_218 D.PolynomialRingsNs272 W
def CoreArithmeticNs78 (V : Set (ArtinGaloisNs1088 (g + r))) (T : ArtinGaloisNs1088 (g + r)) : Prop := F.CoreArithmeticNs78 (absDef_574 g r) D.θ D.coreArithmeticDef_62 V T
def MatrixLinearNs2860 (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → ArtinGaloisNs1088 (g + r)) (q : ArtinGaloisNs1088 (g + r)) : Prop :=
  q ∈ absDef_574 g r ∧ ∀ f ∈ F.IsMvpolyPolyCoeffExistsPred32 D.θ K, f q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (p m) = 0
end TensorLiouvilleNs16
structure TensorLiouvilleStruct16 (σ : ℂ ≃+* ℂ) (T T' : ArtinGaloisNs1088 (g + r)) (u : ℕ → AbelianHeightsNs14 (g + r) ℤ) : Prop where
  src : T ∈ absDef_574 g r
  tgt : T' ∈ absDef_574 g r
  pure : SchemesCurvesNs244 σ (tau_2 T) (tau_2 T') fun N => artin_galois_mem_lem_1100 (u N)
  core_arithmetic_ne_zero_lem_468 : ∀ N N', 0 < N' → N ∣ N' → TensorLiouvilleNs68 N (u N) (u N')
  row : ∀ N j, u N (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    TensorLiouvilleNs68 N ((u N)ᵀ * J (Fin (g + r)) ℤ * u N) (k • J (Fin (g + r)) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : artinGaloisDef_1040 (g + r) → ℤ,
    σ (matrix_linear_ne_zero_lem_22 T fun i => (y i : ℚ) / N) = κ * matrix_linear_ne_zero_lem_22 T' fun i => ((u N' *ᵥ y) i : ℚ) / N
structure ConvexMeasureNs80 (𝔮 𝔟 val_fld_1926 : Lie (g + r)) (𝔲 : Sub r) : Prop where
  le : 𝔟 ≤ 𝔮 ∧ 𝔮 ≤ 𝔟.normalizer ∧ val_fld_1926 ≤ 𝔮 ∧ subsetEqualIndicator g 𝔲 ≤ val_fld_1926 ⊓ 𝔟
  ex : ∀ T, ConvexMeasureNs1540 𝔮 T → ∃ T' ∈ submoduleAbsDef 𝔟 T, ConvexMeasureNs1540 val_fld_1926 T' ∧ finrankDef_12 (val_fld_1926 ⊓ 𝔟) T' = Module.finrank ℚ 𝔲
def convex_measure_eq_lem_4402 (g₁ r₁ g r : ℕ) : Fin (g₁ + r₁) ⊕ Fin (g + r) ≃ Fin ((g₁ + g) + (r₁ + r)) :=
  ((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)).trans
    ((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv)
def zmodDef_96 {g₁ r₁ : ℕ} (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) : ArtinGaloisNs1088 ((g₁ + g) + (r₁ + r)) :=
  reindex (convex_measure_eq_lem_4402 g₁ r₁ g r) (convex_measure_eq_lem_4402 g₁ r₁ g r) (fromBlocks s 0 0 T)
def IsTensorLiouvilleMemPred8 (T : ℂ → ArtinGaloisNs1088 (g + r)) : Prop := ComplexAnalyticNs154 (artinGaloisDef_934 T) ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ absDef_574 g r
def IsSubmoduleAbsExistsPred16 (g r M : ℕ) (𝔲 : Sub r) (V : Set (ArtinGaloisNs1088 (g + r))) : Prop := ∃ j₀ : Fin r,
  𝔲 = Submodule.span ℚ {single j₀ j₀ 1} ∧
    V ⊆ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) {T ∈ absDef_574 g r | ∀ j ≠ j₀, ∀ a ≠ Fin.natAdd g j, T a (Fin.natAdd g j) = 0}
abbrev ArtinGaloisNs950 := ∀ g r _M : ℕ, Sub r → Set (ArtinGaloisNs1088 (g + r)) → Prop
def CoreArithmeticNs186 : ArtinGaloisNs950 := fun _ _ _ _ _ => True
def PolynomialRingsNs1928 (P : ∀ (g r M : ℕ) (𝔲 : Sub r), TensorLiouvilleNs16 g r M 𝔲 → Prop) : Prop :=
  ∀ g, ConvexMeasureNs412 fun M => ∀ r 𝔲 D, P g r M 𝔲 D

def IsTensorLiouvilleMemPred10 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (TensorLiouvilleNs16 g r M 𝔲)
def IsTensorLiouvilleExistsPred28 : Prop := ∀ g r σ (T : ArtinGaloisNs1088 (g + r)) τ' u₀, T ∈ absDef_574 g r → SchemesCurvesNs244 σ (tau_2 T) τ' u₀ → ∀ L, 0 < L →
  ∃ T' u, TensorLiouvilleStruct16 σ T T' u ∧ tau_2 T' = τ' ∧ (∀ N, artin_galois_mem_lem_1100 (u N) = u₀ N) ∧
    ∀ j, u L *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = Pi.single (.inr (Fin.natAdd g j)) 1
def IsTensorLiouvilleMemPred4 : Prop := ∀ g r σ (T T' : ArtinGaloisNs1088 (g + r)) u (𝔲 : Sub r), TensorLiouvilleStruct16 σ T T' u → (∀ S ∈ 𝔲, S.IsSymm) →
  finrankDef_12 (tensorLiouvilleDef_70 𝔲 T') T' = finrankDef_12 (tensorLiouvilleDef_70 𝔲 T) T ∧ CombinatoricsGraphNs26 u (matrix_linear_prop_of_matrix_lem (tensorLiouvilleDef_70 𝔲 T)) (matrix_linear_prop_of_matrix_lem (tensorLiouvilleDef_70 𝔲 T'))
def IsFinrankLePred20 : Prop := PolynomialRingsNs1928 fun g r M 𝔲 D => F.Spec (absDef_574 g r) D.θ D.PolynomialRingsNs272 D.coreArithmeticDef_62 D.CoreArithmeticNs2664 (ex (1 / (2 * M ^ 2))) ∧
  ∀ 𝔥 T, ConvexMeasureNs1540 𝔥 T → subsetEqualIndicator g 𝔲 ≤ 𝔥 →
    F.dim (absDef_574 g r) D.polynomial_rings_iff_lem_218 (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T)) + Module.finrank ℚ 𝔲 = finrankDef_12 𝔥 T
def IsTensorLiouvilleExistsPred50 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ r (T : ℂ → ArtinGaloisNs1088 (g + r)) (c₀ : tensorLiouvilleDef_74 g r M), IsTensorLiouvilleMemPred8 T →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, co M (T t) c₀ ≠ 0) →
  ∃ 𝔩, ArtinGaloisNs1668 𝔩 (T 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ submoduleAbsDef 𝔩 (T 0)) ∧
    ∀ a b, IsMvpolyPolyMatrixExistsPred142 a (artinGaloisDef_934 T) → IsMvpolyPolyMatrixExistsPred142 b (fun t => F.linear_recurrence_le_lem (co M) c₀ (T t)) → finrankDef_12 𝔩 (T 0) + 1 ≤ a + b
def IsTensorLiouvilleExistsPred44 : Prop := PolynomialRingsNs1928 fun g r _ 𝔲 D => ∀ V (T : ℂ → ArtinGaloisNs1088 (g + r)), F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 V → IsTensorLiouvilleMemPred8 T →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 T) →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ∉ submoduleAbsDef (subsetEqualIndicator g 𝔲) (T 0)) → D.CoreArithmeticNs78 V (T 0)
def IsTensorLiouvilleExistsPred4 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ r (W : Set (ArtinGaloisNs1088 (g + r))), F.Subvariety (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) W →
  ∃ (B : Set (ArtinGaloisNs1088 (g + r))) (h : ArtinGaloisNs1088 (g + r) → ℂ) (𝔩 : Lie (g + r)), B ⊆ W ∧ h ∈ F.polynomial_rings_iff_lem_218 (co M) ∧ (∃ T ∈ W, h T ≠ 0) ∧
    (∀ T ∈ W, h T ≠ 0 → T ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) B) ∧
    (∀ T ∈ B, ArtinGaloisNs1668 𝔩 T ∧ B ⊆ submoduleAbsDef 𝔩 T ∧ ∀ h_step_hyp_27536, B ⊆ submoduleAbsDef h_step_hyp_27536 T → 𝔩 ≤ h_step_hyp_27536) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → IsMultiplicativeSpectrumPoint (g + r)),
      (∀ i, γ i ∈ artin_galois_eq_lem_4852 g r M ∧ ∀ T ∈ B, arithmeticAction (γ i).1 T ∈ B) ∧ ∀ Y, IsTensorLiouvilleExistsPred10 Y →
        A * Y - Y * A = ∑ i, c i • (combinatoricsGraphDef_32 (γ i).1 * Y * combinatoricsGraphDef_32 (γ i)⁻¹.1 - Y)
def IsCardExistsPred34 : Prop := PolynomialRingsNs1928 fun g r _ _ D => ∀ (g₁ r₁ : ℕ) V (ε : ℝ), F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ absDef_574 g₁ r₁, ∀ (k N : ℕ) (S : Finset (ArtinGaloisNs1088 (g + r))), 1 ≤ N →
    (∀ p ∈ S, p ∈ V ∧ F.dim (absDef_574 g r) D.polynomial_rings_iff_lem_218 (D.coreArithmeticDef_62 p) = k ∧ ∃ 𝔥, ConvexMeasureNs1540 𝔥 (zmodDef_96 s p) ∧ MatrixLinearNs466 𝔥 N ∧
      ∀ T ∈ absDef_574 g r, ConvexMeasureNs1540 𝔥 (zmodDef_96 s T) → T ∈ D.coreArithmeticDef_62 p) →
    (∀ p ∈ S, ∀ q ∈ S, ConvexMeasureNs1122 (D.θ p) (D.θ q) → p = q) → C * (N : ℝ) ^ ε < S.card → ∃ p ∈ S, D.CoreArithmeticNs78 V p

def SL : Prop := ∀ g r (𝔮 𝔟 : Lie (g + r)) (𝔲 : Sub r) T, ConvexMeasureNs1540 𝔮 T → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → subsetEqualIndicator g 𝔲 ≤ 𝔟 →
  ∃ val_fld_1926 val_fld_1400, 𝔲 ≤ val_fld_1400 ∧ ConvexMeasureNs80 𝔮 𝔟 val_fld_1926 val_fld_1400 ∧ ((∀ A ∈ 𝔮, ∀ B ∈ 𝔮, IsNilpotent A → IsNilpotent B → artin_galois_mem_lem_1100 A = 0 →
    artin_galois_mem_lem_1100 B = 0 → A * B - B * A ∈ subsetEqualIndicator g 𝔲) → val_fld_1400 = 𝔲)
def IsDisjointCardExistsPred : Prop := PolynomialRingsNs1928 fun g r M 𝔲 D => ∀ (𝔮 : Lie (g + r)) (𝒰 : Ultrafilter ℕ) (p : ℕ → ArtinGaloisNs1088 (g + r)) (z : ℕ),
  subsetEqualIndicator g 𝔲 ≤ 𝔮 → 0 < z → (∀ m, ConvexMeasureNs1540 𝔮 (p m) ∧ D.mvpolyPolyIdealDef_142 (p m) = z) → ∃ 𝔟 q, subsetEqualIndicator g 𝔲 ≤ 𝔟 ∧ 𝔟 ≤ 𝔮 ∧
    ConvexMeasureNs1540 (𝔮 ⊓ 𝔟.normalizer) q ∧ D.MatrixLinearNs2860 F.AlgebraicNumbers 𝒰 p q ∧ Module.finrank ℚ 𝔲 < finrankDef_12 𝔟 q ∧
    ∀ val_fld_1926 val_fld_1400 (D₁ : TensorLiouvilleNs16 g r M val_fld_1400), ConvexMeasureNs80 (𝔮 ⊓ 𝔟.normalizer) 𝔟 val_fld_1926 val_fld_1400 → ∃ (a a' : ℕ → ArtinGaloisNs1088 (g + r)), ∃ q' ∈ submoduleAbsDef 𝔟 q,
      ConvexMeasureNs1540 val_fld_1926 q' ∧ D₁.MatrixLinearNs2860 F.AlgebraicNumbers 𝒰 a' q' ∧ ∀ᶠ m in (𝒰 : Filter ℕ), D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (a m) = D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (p m) ∧
        a' m ∈ submoduleAbsDef 𝔟 (a m) ∧ ArtinGaloisNs1668 𝔟 (a m) ∧ ConvexMeasureNs1540 val_fld_1926 (a' m) ∧ D₁.mvpolyPolyIdealDef_142 (a' m) = 0 ∧
        finrankDef_12 𝔟 q + D₁.mvpolyPolyIdealDef_142 q' + z ≤ finrankDef_12 (𝔟 ⊓ tensorLiouvilleDef_70 𝔲 (a m)) (a m) + D.mvpolyPolyIdealDef_142 q
def IsPolynomialRingsLePred174 (cls : ArtinGaloisNs950) : Prop := PolynomialRingsNs1928 fun g r M 𝔲 D => ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → ArtinGaloisNs1088 (g + r)) q,
  (∀ m, p m ∈ absDef_574 g r) → D.MatrixLinearNs2860 F.AlgebraicNumbers 𝒰 p q → cls g r M 𝔲 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers q) →
    ∀ᶠ m in (𝒰 : Filter ℕ), D.tensorLiouvilleDef_90 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers q) ≤ D.tensorLiouvilleDef_90 (D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (p m))
def IsArtinGaloisEqPred1498 (cls : ArtinGaloisNs950) : Prop := PolynomialRingsNs1928 fun g r M 𝔲 D => ∀ V, F.Subvariety (absDef_574 g r) D.polynomial_rings_iff_lem_218 V → cls g r M 𝔲 V →
  {W | F.Optimal (absDef_574 g r) D.polynomial_rings_iff_lem_218 D.PolynomialRingsNs272 V W}.Finite

def IsMvpolyPolyFinrankExistsPred62 (cls : ArtinGaloisNs950) : Prop := PolynomialRingsNs1928 fun g r M 𝔲 D => ∀ (E : Subfield ℂ) V, FiniteDimensional ℚ E →
  ex (1 / (2 * M ^ 2)) ∈ E → F.Closed2 (absDef_574 g r) (F.IsMvpolyPolyCoeffExistsPred32 D.θ E) V → cls g r M 𝔲 V → ∃ c k : ℕ,
    ∀ d, ∀ p ∈ V, F.PolynomialRingsDegreesNs E d (D.θ p) → ¬ D.CoreArithmeticNs78 V p → D.CoreArithmeticNs2664 (D.coreArithmeticDef_62 p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : ArtinGaloisNs1088 (g + r)) (𝔫 : Lie (g + r)), (∀ y ∈ E, σ y = y) ∧ F.ArtinGaloisNs4 (absDef_574 g r) D.θ σ p p' ∧
        ArtinGaloisNs1668 𝔫 p' ∧ subsetEqualIndicator g 𝔲 ≤ 𝔫 ∧ submoduleAbsDef 𝔫 p' ⊆ submoduleAbsDef (tensorLiouvilleDef_70 𝔲 p') p' ∧ Module.finrank ℚ 𝔲 < finrankDef_12 𝔫 p' ∧ MatrixLinearNs466 𝔫 c
def IsMvpolyPolyTotDegExistsPred28 : Prop := (IsMvpolyPolyFinrankExistsPred62 IsSubmoduleAbsExistsPred16 → IsMatrixLinearEqPred374) ∧ (IsMvpolyPolyFinrankExistsPred62 CoreArithmeticNs186 → IsMatrixLinearEqPred1270 ∧ IsMatrixLinearEqPred374)

theorem artin_galois_eq_lem_2050 {A : Type} : @OptimalSubvarieties.Closed2 A = @F.Closed2 A := rfl
theorem artin_galois_eq_lem_10142 {A : Type} : @OptimalSubvarieties.IsAbsEqPred30 A = @F.IsAbsEqPred30 A := rfl
theorem artin_galois_eq_lem_9892 {A : Type} : @OptimalSubvarieties.AtypFinite A = @F.AtypFinite A := rfl
end OptimalSubvarieties
