import Proofs.ComplexAnalytic.OptimalSubvarietiesComplexAnalytic96
import Proofs.PolynomialRings.Count2PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev EuclideanPlaneR2 (G : ℕ) := Fin G × Fin G
def matrix_linear_eq_lem_166 {G : ℕ} (T : ArtinGaloisNs1088 G) (p : EuclideanPlaneR2 G) : ℂ := T p.1 p.2
def Over {σ : Type} (K : Subfield ℂ) (P : MvPolynomial σ ℂ) : Prop := ∀ m, P.coeff m ∈ K
def IsAbsExistsPred332 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ := sSup {n | ∃ j : Fin n → κ, AlgebraicIndependent K (x ∘ j)}
def ArtinGaloisNs3122 {κ : Type} (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (x : ℕ → κ → ℂ) (ξ : κ → ℂ) : Prop :=
  ∀ P, Over K P → (eval ξ P = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P = 0)
def derivDef_6 {κ : Type} {G : ℕ} (η : ArtinGaloisNs1088 G → κ → ℂ) (T Δ : ArtinGaloisNs1088 G) (k : κ) : ℂ := deriv (fun t : ℂ => η (T + t • Δ) k) 0
structure MatrixLinearNs166 (g r M : ℕ) where
  n : ℕ
  c₀ : tensorLiouvilleDef_74 g r M
  Ω : Set (ArtinGaloisNs1088 (g + r))
  φ : ArtinGaloisNs1088 (g + r) → Fin n → ℂ
  k₀ : Subfield ℂ
  card_le_of_mvpoly_poly_lem_20 : Countable k₀ ∧ F.AlgebraicNumbers ≤ k₀
  op : ∀ T ∈ Ω, T ∈ absDef_574 g r ∧ co M T c₀ ≠ 0 ∧ (∀ᶠ T' in 𝓝[absDef_574 g r] T, T' ∈ Ω) ∧
    ∃ ψ : (Fin (g + r) → Fin (g + r) → ℂ) → Fin n → ℂ, AnalyticAt ℂ ψ T ∧ ∀ᶠ T' : ArtinGaloisNs1088 (g + r) in 𝓝[absDef_574 g r] T, φ T' = ψ T'
def MatrixLinearNs166.η {M : ℕ} (𝒥 : MatrixLinearNs166 g r M) (T : ArtinGaloisNs1088 (g + r)) : EuclideanPlaneR2 (g + r) ⊕ tensorLiouvilleDef_74 g r M ⊕ Fin 𝒥.n → ℂ :=
  Sum.elim (matrix_linear_eq_lem_166 T) (Sum.elim (F.linear_recurrence_le_lem (co M) 𝒥.c₀ T) (𝒥.φ T))
def MatrixLinearNs166.MatrixLinearNs1428 {M : ℕ} (𝒥 : MatrixLinearNs166 g r M) : Prop :=
  ∀ (z : ℕ) (ξ : EuclideanPlaneR2 (g + r) ⊕ tensorLiouvilleDef_74 g r M ⊕ Fin 𝒥.n → ℂ) (D : Fin z → Derivation ℚ ℂ ℂ) (C : Subfield ℂ),
    (∀ t, t ∈ C ↔ ∀ j, D j t = 0) → 𝒥.k₀ ≤ C → 0 < z →
    (∀ P, Over 𝒥.k₀ P → (∀ T ∈ 𝒥.Ω, ∀ Δ : ArtinGaloisNs1088 (g + r), Δ.IsSymm → eval (Sum.elim (𝒥.η T) (derivDef_6 𝒥.η T Δ)) P = 0) →
      ∀ j, eval (Sum.elim ξ fun k => D j (ξ k)) P = 0) →
    LinearIndependent ℂ (fun j k => D j (ξ (.inr (.inl k)))) →
    ∃ T ∈ 𝒥.Ω, F.linear_recurrence_le_lem (co M) 𝒥.c₀ T = (fun k => ξ (.inr (.inl k))) ∧ ∃ 𝔫, ArtinGaloisNs1668 𝔫 T ∧
      (∀ j, ∃ Δ ∈ submodule_abs_mem_lem_20 𝔫 T, derivDef_6 (F.linear_recurrence_le_lem (co M) 𝒥.c₀) T Δ = fun k => D j (ξ (.inr (.inl k)))) ∧
      finrankDef_12 𝔫 T + z ≤ IsAbsExistsPred332 C (fun p => ξ (.inl p)) + artinGaloisDef_56 C (co M T) ∧
      (∃ T₀ ∈ submoduleAbsDef 𝔫 T, ∀ c k, co M T₀ k / co M T₀ c ∈ C) ∧
      ∀ 𝔮 T₁, ConvexMeasureNs1540 𝔮 T₁ → F.core_arithmetic_eq_lem_236 (absDef_574 g r) (co M) C T ⊆ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔮 T₁) →
        ∃ γ ∈ artin_galois_eq_lem_4852 g r M, ∃ h_step_hyp_35684, CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔫 h_step_hyp_35684 ∧ h_step_hyp_35684 ≤ 𝔮 ∧ ConvexMeasureNs1540 𝔮 (arithmeticAction γ.1 T)
def IsMatrixLinearExistsPred96 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ r, ∃ 𝒮 : Set (MatrixLinearNs166 g r M), 𝒮.Finite ∧ (∀ 𝒥 ∈ 𝒮, 𝒥.MatrixLinearNs1428) ∧
  ∀ T ∈ absDef_574 g r, ∃ 𝒥 ∈ 𝒮, T ∈ 𝒥.Ω

def CombinatoricsGraphNs804 : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (x : ℕ → κ → ℂ), Countable K →
  (∃ ξ, ArtinGaloisNs3122 K 𝒰 x ξ) ∧ ∀ ξ, ArtinGaloisNs3122 K 𝒰 x ξ → (∀ᶠ m in (𝒰 : Filter ℕ), ∀ P, Over K P → eval ξ P = 0 → eval (x m) P = 0) ∧
    ∀ (κ' : Type) [Fintype κ'] (υ : κ' → ℂ), (∀ k, IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range ξ)) (υ k)) →
      ∃ y : ℕ → κ' → ℂ, ArtinGaloisNs3122 K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ υ)
def IsMvpolyPolyAbsExistsPred4 : Prop := (∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (ξ val_fld_48 : κ → ℂ),
    (∀ P, Over K P → eval ξ P = 0 → ∑ k, eval ξ (pderiv k P) * val_fld_48 k = 0) →
      ∃ D : Derivation ℚ ℂ ℂ, (∀ t ∈ K, D t = 0) ∧ ∀ k, D (ξ k) = val_fld_48 k) ∧
  ∀ (z : ℕ) (D : Fin z → Derivation ℚ ℂ ℂ), ∃ C : Subfield ℂ, (∀ t, t ∈ C ↔ ∀ j, D j t = 0) ∧ IsAlgClosed C ∧
    (∀ (κ : Type) [Fintype κ] (P : MvPolynomial κ ℂ) (x : κ → ℂ), Over C P → ∀ j,
      D j (eval x P) = ∑ k, eval x (pderiv k P) * D j (x k)) ∧
    ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), LinearIndependent ℂ (fun j k => D j (x k)) → z ≤ IsAbsExistsPred332 C x
def IsMatrixLinearExistsPred488 : Prop := ∀ g r M c 𝒯, CoreArithmeticNs3170 g M c 𝒯 → ∀ (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → ArtinGaloisNs1088 (g + r)),
  Countable K → F.AlgebraicNumbers ≤ K → (∀ m, p m ∈ absDef_574 g r) →
  (∀ p' : ℕ → ArtinGaloisNs1088 (g + r), (∀ m, p' m ∈ absDef_574 g r) → ∃ q ∈ absDef_574 g r, ∃ q' ∈ absDef_574 g r, ∃ c₀ h_step_hyp_55408, co M q c₀ ≠ 0 ∧
    co M q' h_step_hyp_55408 ≠ 0 ∧ ArtinGaloisNs3122 K 𝒰 (fun m => Sum.elim (F.linear_recurrence_le_lem (co M) c₀ (p m)) (F.linear_recurrence_le_lem (co M) h_step_hyp_55408 (p' m)))
      (Sum.elim (F.linear_recurrence_le_lem (co M) c₀ q) (F.linear_recurrence_le_lem (co M) h_step_hyp_55408 q'))) ∧
  ∀ 𝔲 (D : TensorLiouvilleNs16 g r M 𝔲), (∀ q ∈ absDef_574 g r, ∀ c₀, co M q c₀ ≠ 0 →
      ArtinGaloisNs3122 K 𝒰 (fun m => F.linear_recurrence_le_lem (co M) c₀ (p m)) (F.linear_recurrence_le_lem (co M) c₀ q) → D.MatrixLinearNs2860 K 𝒰 p q) ∧
    ∀ q, D.MatrixLinearNs2860 K 𝒰 p q → (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ D.core_arithmetic_eq_lem_236 K q) ∧ ∀ q', D.MatrixLinearNs2860 K 𝒰 p q' → D.core_arithmetic_eq_lem_236 K q' = D.core_arithmetic_eq_lem_236 K q
def IsAnalyticMatrixDerivExistsPred : Prop := ∀ g r M c 𝒯, CoreArithmeticNs3170 g M c 𝒯 → ∀ 𝔲 (D : TensorLiouvilleNs16 g r M 𝔲) 𝔮,
  subsetEqualIndicator g 𝔲 ≤ 𝔮 → ∀ p, ConvexMeasureNs1540 𝔮 p →
  ∃ (β : (Fin (D.mvpolyPolyIdealDef_142 p) → ℂ) → ArtinGaloisNs1088 (g + r)) (ρ : ℝ), 0 < ρ ∧ (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) (Metric.ball 0 ρ)) ∧
    ∀ w ∈ Metric.ball (0 : Fin (D.mvpolyPolyIdealDef_142 p) → ℂ) ρ, ConvexMeasureNs1540 𝔮 (β w) ∧ β w ∈ D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers p ∧
      ∀ y, Matrix.of (fderiv ℂ (fun w i j => β w i j) w y) ∈ submodule_abs_mem_lem_20 (subsetEqualIndicator g 𝔲) (β w) → y = 0

def IsMvpolyPolyTotDegExistsPred12 : Prop := ∀ (g r M δ : ℕ) (c ε : ℝ) (ι L κ β : Type) [Fintype ι] [Fintype L] [Fintype κ] [Fintype β],
  0 < M → 0 < c → 0 < ε → ∃ C : ℝ, ∀ (X : ℝ) (S : Finset (ArtinGaloisNs1088 (g + r))) (v : ArtinGaloisNs1088 (g + r) → ι → ℤ)
    (f : β → MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ) (R : L → MvPolynomial (ι ⊕ EuclideanPlaneR2 (g + r)) ℂ), 1 ≤ X →
    (∀ k, (f k).totalDegree ≤ δ) → (∀ l, (R l).totalDegree ≤ δ) →
    (∀ p ∈ S, IsSubmoduleMatrixAbsLePred c p ∧ (∀ k, eval (co M p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun e => (v p e : ℂ)) (matrix_linear_eq_lem_166 p)) (R l) = 0) ∧ ∀ e, |(v p e : ℝ)| ≤ X) →
    (∀ p' ∈ S, ∃ A : κ → EuclideanPlaneR2 (g + r) → ℤ, (∀ k j, |(A k j : ℝ)| ≤ X) ∧
      (∀ Δ T : ArtinGaloisNs1088 (g + r), Δ.IsSymm → T.IsSymm → (∀ k, ∑ j, (A k j : ℂ) * matrix_linear_eq_lem_166 Δ j = 0) →
        (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (matrix_linear_eq_lem_166 T)) (R l) = 0) →
          ∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (matrix_linear_eq_lem_166 (T + Δ))) (R l) = 0) ∧
      ∀ p ∈ S, (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (matrix_linear_eq_lem_166 p)) (R l) = 0) → ∀ k, ‖∑ j, (A k j : ℂ) * matrix_linear_eq_lem_166 p j‖ ≤ X) →
    C * X ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → ArtinGaloisNs1088 (g + r)) (d : ℂ → ι → ℂ), IsTensorLiouvilleMemPred8 T ∧ ComplexAnalyticNs154 d ∧ T 0 = p ∧
      (d 0 = fun e => (v p' e : ℂ)) ∧ IsMvpolyPolyMatrixExistsPred142 1 d ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (matrix_linear_eq_lem_166 (T t))) (R l) = 0
def finrankSubmoduleDef_2 {G : ℕ} (U : Set (AbelianHeightsNs14 G ℂ)) (T : ArtinGaloisNs1088 G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => matrixDef_792 T * A * matrixDef_106 T) '' U))
def finrankSubmoduleDef_8 {G : ℕ} (U : Set (AbelianHeightsNs14 G ℂ)) (T : ArtinGaloisNs1088 G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => (matrixDef_792 T * A, A * matrixDef_106 T)) '' U))
def IsDiffLePred : Prop := ∀ g r, (∀ (𝔥 : Lie (g + r)) T₀, ConvexMeasureNs1540 𝔥 T₀ →
    (∀ T ∈ absDef_574 g r, ConvexMeasureNs1540 𝔥 T ↔ finrankSubmoduleDef_2 (core_arithmetic_le_lem 𝔥) T ≤ finrankSubmoduleDef_2 (core_arithmetic_le_lem 𝔥) T₀ ∧ finrankSubmoduleDef_8 (core_arithmetic_le_lem 𝔥) T ≤ finrankSubmoduleDef_8 (core_arithmetic_le_lem 𝔥) T₀) ∧
    (∀ T Δ : ArtinGaloisNs1088 (g + r), fromBlocks 0 Δ 0 0 ∈ core_arithmetic_le_lem 𝔥 →
      finrankSubmoduleDef_2 (core_arithmetic_le_lem 𝔥) (T + Δ) = finrankSubmoduleDef_2 (core_arithmetic_le_lem 𝔥) T ∧ finrankSubmoduleDef_8 (core_arithmetic_le_lem 𝔥) (T + Δ) = finrankSubmoduleDef_8 (core_arithmetic_le_lem 𝔥) T) ∧
    matrixDef_792 T₀ * matrixLinearDef_1292 T₀ * matrixDef_106 T₀ = 0 ∧ ∀ Δ : ArtinGaloisNs1088 (g + r),
      (matrixDef_792 Δ - matrixDef_792 0) * matrixLinearDef_1292 T₀ * matrixDef_106 T₀ + matrixDef_792 T₀ * matrixLinearDef_1292 T₀ * (matrixDef_106 Δ - matrixDef_106 0) = (-2 * I) • Δ) ∧
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ (𝔥 : Lie (g + r)) T, IsSubmoduleMatrixAbsLePred c T → ConvexMeasureNs1540 𝔥 T →
    ∃ Y ∈ core_arithmetic_le_lem 𝔥, ∀ i j, ‖(fromBlocks 0 T 0 0 : AbelianHeightsNs14 (g + r) ℂ) i j - Y i j‖ ≤ C
def MvpolyPolyFinrankStruct14 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (μ : ℕ), ∃ (n : ℕ) (P : Fin n → MvPolynomial (ι × κ) ℂ),
  ∀ x : ι → κ → ℂ, ((∀ l, eval (fun e => x e.1 e.2) (P l) = 0) ↔ (Set.range x).finrank ℂ ≤ μ) ∧
    ((Set.range x).finrank ℂ = μ → ∀ y : ι → κ → ℂ,
      (∀ l, ∑ e, eval (fun e => x e.1 e.2) (pderiv e (P l)) * y e.1 e.2 = 0) →
        ∀ a : ι → ℂ, ∑ i, a i • x i = 0 → ∑ i, a i • y i ∈ Submodule.span ℂ (Set.range x))
def IsMvpolyPolyDerivExistsPred24 : Prop := ∀ g r (𝔩 : Lie (g + r)) T₀, ArtinGaloisNs1668 𝔩 T₀ → ∃ 𝒬 : Set (MvPolynomial (EuclideanPlaneR2 (g + r)) ℂ),
  (∀ P ∈ 𝒬, ∀ T ∈ submoduleAbsDef 𝔩 T₀, eval (matrix_linear_eq_lem_166 T) P = 0) ∧
    ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => eval (matrix_linear_eq_lem_166 (T₀ + t • Δ)) P) 0 = 0) → Δ ∈ submodule_abs_mem_lem_20 𝔩 T₀
def IsSubmoduleAbsIffPred : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔥 : Lie (g + r)) T N, IsSubmoduleMatrixAbsLePred c T → ConvexMeasureNs1540 𝔥 T → MatrixLinearNs466 𝔥 N →
  ∃ (h l : artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) → AbelianHeightsNs14 (g + r) ℤ), (∀ k i j, |h k i j| ≤ (N + 2) ^ e ∧ |l k i j| ≤ (N + 2) ^ e) ∧
    core_arithmetic_le_lem 𝔥 = Submodule.span ℂ (Set.range fun k => toC (combinatoricsGraphDef_32 (h k))) ∧
    ∀ Y, Y ∈ core_arithmetic_le_lem 𝔥 ↔ ∀ k, (toC (combinatoricsGraphDef_32 (l k)) * Y).trace = 0
def IsMatrixLinearExistsPred444 : Prop := PolynomialRingsNs1928 fun g r M 𝔲 D => ∀ V (Z : CoreArithmeticStepNs2 g r M 𝔲) (T : ℂ → ArtinGaloisNs1088 (g + r)), F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 V →
  IsTensorLiouvilleMemPred8 T → T 0 ∈ Z.CoreArithmeticNs16 → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) → (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) →
  (∀ 𝔩, ArtinGaloisNs1668 𝔩 (T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ submoduleAbsDef 𝔩 (T 0)) →
    IsMvpolyPolyMatrixExistsPred142 (1 + finrankDef_12 (𝔩 ⊓ tensorLiouvilleDef_70 𝔲 (T 0)) (T 0)) (artinGaloisDef_934 T)) → D.CoreArithmeticNs78 V (T 0)
def IsComplexAnalyticEqPred252 : Prop := PolynomialRingsNs1928 fun g r _ _ D => ∀ V, F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 V → ∀ p ∈ absDef_574 g r,
  (∀ p' ∈ absDef_574 g r, ConvexMeasureNs1122 (D.θ p) (D.θ p') → D.coreArithmeticDef_62 p' = D.coreArithmeticDef_62 p ∧ (D.CoreArithmeticNs78 V p' → D.CoreArithmeticNs78 V p)) ∧
  ∀ γ, MatrixLinearNs1276 γ → F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 (arithmeticAction γ.1 '' V) ∧ D.coreArithmeticDef_62 (arithmeticAction γ.1 p) = arithmeticAction γ.1 '' D.coreArithmeticDef_62 p ∧
    (D.CoreArithmeticNs78 (arithmeticAction γ.1 '' V) (arithmeticAction γ.1 p) → D.CoreArithmeticNs78 V p)
def IsAbsExistsPred366 : Prop := PolynomialRingsNs1928 fun g r _ _ D => F.AbelianHeightsNs6 (absDef_574 g r) D.θ D.coreArithmeticDef_62 D.CoreArithmeticNs2664

def AbsStruct22 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ,
  F.ArtinGaloisNs80 X θ 𝒯 → F.Spec X θ PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ → F.AbelianHeightsNs6 X θ sp CoreArithmeticNs2664 → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  ∀ V, F.Closed2 X (F.IsMvpolyPolyCoeffExistsPred32 θ E) V → ∀ c k : ℕ,
    {S | ∃ p ∈ V, (∀ c₀ i, IsAlgebraic E (F.linear_recurrence_le_lem θ c₀ p i)) ∧ ¬ F.CoreArithmeticNs78 X θ sp V p ∧ S = sp p ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ p', F.ArtinGaloisNs4 X θ σ p p' → ∀ d, F.PolynomialRingsDegreesNs E d (θ p') →
        CoreArithmeticNs2664 (sp p') (c * d ^ k)}.Finite
def convex_measure_eq_zero_lem_18 (r n : ℕ) : Matrix (Fin r) (Fin (r + n)) ℚ := Matrix.of fun i j => if Fin.castAdd n i = j then 1 else 0
def IsCoreArithmeticEqPred10 {n : ℕ} (T : ArtinGaloisNs1088 (g + r)) (w : Fin n → ℂ) : ArtinGaloisNs1088 (g + (r + n)) :=
  pull (convex_measure_eq_zero_lem_18 r n) T + IsMatrixCoeffMatrixEqZeroPred g (diagonal (Fin.addCases (fun _ => 0) w))
def CoreArithmeticNs50 (cls : ArtinGaloisNs950) : Prop := ∀ g r M 𝔲 V, cls g r M 𝔲 V → (∀ S ∈ 𝔲, S.IsSymm) → (∀ V' ⊆ V, cls g r M 𝔲 V') ∧
  (∃ 𝔮 T, ConvexMeasureNs1540 𝔮 T ∧ subsetEqualIndicator g 𝔲 ≤ 𝔮 ∧ V ∩ absDef_574 g r ⊆ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔮 T) ∧ cls g r M 𝔲 (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔮 T))) ∧
  (∀ 𝔮 h_ideal_hyp_114 𝔟 T, ConvexMeasureNs1540 h_ideal_hyp_114 T → h_ideal_hyp_114 ≤ 𝔮 → ConvexMeasureNs1540 𝔮 T → V = abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔮 T) → 𝔟 ≤ h_ideal_hyp_114 → h_ideal_hyp_114 ≤ 𝔟.normalizer →
    subsetEqualIndicator g 𝔲 ≤ 𝔟 → ∃ val_fld_1926 val_fld_1400, ConvexMeasureNs80 h_ideal_hyp_114 𝔟 val_fld_1926 val_fld_1400 ∧ cls g r M val_fld_1400 V) ∧
  ∀ n (h_step_hyp_2372 : Sub (r + n)), (∀ S', S' ∈ h_step_hyp_2372 ↔ ∃ S ∈ 𝔲, S' = (convex_measure_eq_zero_lem_18 r n)ᵀ * S * convex_measure_eq_zero_lem_18 r n) →
    ∃ 𝔮 T₀, ConvexMeasureNs1540 𝔮 T₀ ∧ subsetEqualIndicator g h_step_hyp_2372 ≤ 𝔮 ∧ cls g (r + n) M h_step_hyp_2372 (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g (r + n) M) (submoduleAbsDef 𝔮 T₀)) ∧
      ∀ T ∈ V ∩ absDef_574 g r, ∃ γ ∈ artin_galois_eq_lem_4852 g r M, ∀ w : Fin n → ℂ, ConvexMeasureNs1540 𝔮 (IsCoreArithmeticEqPred10 (arithmeticAction γ.1 T) w)
def MatrixLinearStruct122 : Prop := CoreArithmeticNs50 CoreArithmeticNs186
def ComplexAnalyticStruct : Prop := ∀ cls, CoreArithmeticNs50 cls → IsMvpolyPolyFinrankExistsPred62 cls → IsPolynomialRingsLePred174 cls
def ArtinGaloisStruct224 : Prop := PolynomialRingsNs1928 fun g r M 𝔲 D => ∀ (n : ℕ) (h_step_hyp_2372 : Sub (r + n)) (D' : TensorLiouvilleNs16 g (r + n) M h_step_hyp_2372) (κ : Fin n → ℂ),
  (∀ S', S' ∈ h_step_hyp_2372 ↔ ∃ S ∈ 𝔲, S' = (convex_measure_eq_zero_lem_18 r n)ᵀ * S * convex_measure_eq_zero_lem_18 r n) →
  AlgebraicIndependent ℚ κ → ∀ (K : Subfield ℂ) (w : ℕ → Fin n → ℂ), IsAlgClosed K → (∀ j, κ j ∈ K) →
  (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) → (∀ k j, ex (w k j / 2) = κ j + k) →
  (∀ k, ∃ (π : tensorLiouvilleDef_74 g (r + n) M → tensorLiouvilleDef_74 g r M) (t : tensorLiouvilleDef_74 g (r + n) M → ℂ), (∀ i, t i ∈ K) ∧
    ∀ T ∈ absDef_574 g r, IsCoreArithmeticEqPred10 T (w k) ∈ absDef_574 g (r + n) ∧ ∀ i, co M (IsCoreArithmeticEqPred10 T (w k)) i = co M T (π i) * t i) ∧
  ∀ T ∈ absDef_574 g r, (∀ k, D'.mvpolyPolyIdealDef_142 (IsCoreArithmeticEqPred10 T (w k)) = artinGaloisDef_56 K (D.θ T) + n ∧
      finrankDef_12 (tensorLiouvilleDef_70 h_step_hyp_2372 (IsCoreArithmeticEqPred10 T (w k))) (IsCoreArithmeticEqPred10 T (w k)) ≤ finrankDef_12 (tensorLiouvilleDef_70 𝔲 T) T + n) ∧
    ∃ k, finrankDef_12 (tensorLiouvilleDef_70 𝔲 T) T + n ≤ finrankDef_12 (tensorLiouvilleDef_70 h_step_hyp_2372 (IsCoreArithmeticEqPred10 T (w k))) (IsCoreArithmeticEqPred10 T (w k))
def IsMatrixLinearEqPred322 : Prop := ∀ cls, CoreArithmeticNs50 cls → IsPolynomialRingsLePred174 cls → IsArtinGaloisEqPred1498 cls

def IsDiffOnDiffMatrixLePred : Prop := ∀ g r M c 𝒯, CoreArithmeticNs3170 g M c 𝒯 → ∀ (f : ArtinGaloisNs1088 (g + r) → ℂ) (e N : ℕ) (C : ℝ),
  DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T)) {T | Matrix.of T ∈ absDef_574 g r} →
  (∀ T ∈ absDef_574 g r, ∀ T' ∈ absDef_574 g r, ∀ s : ℂ, co M T' = s • co M T → f T' = s ^ e * f T) →
  (∀ T ∈ absDef_574 g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ‖f T‖ ≤ C * X ^ N * ‖co M T‖ ^ e) →
  F.Closed2 (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) {T ∈ absDef_574 g r | f T = 0}
def AbsStruct106 : Prop := ∀ (A A' : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (PolynomialRingsNs272 : Set A → Prop) (X' : Set A') (𝓕' : Set (A' → ℂ))
  (h_step_hyp_12926 : Set A' → Prop) (φ : Set A → Set A'), F.ArtinGaloisStruct628 X' 𝓕' → F.IsAbsExistsPred300 X' 𝓕' h_step_hyp_12926 → PolynomialRingsNs272 X →
  (∀ W W₁, φ (W ∪ W₁) = φ W ∪ φ W₁) → φ ∅ = ∅ →
  Set.BijOn φ {W | F.Closed2 X 𝓕 W} {W' | F.Closed2 X' 𝓕' W' ∧ W' ⊆ φ X} →
  (∀ W W₁, F.Closed2 X 𝓕 W → F.Closed2 X 𝓕 W₁ → F.Closed2 X 𝓕 (W ∪ W₁)) → F.Closed2 X 𝓕 ∅ →
  (∀ S, PolynomialRingsNs272 S ↔ F.Closed2 X 𝓕 S ∧ h_step_hyp_12926 (φ S)) →
  F.ArtinGaloisStruct628 X 𝓕 ∧ F.IsAbsExistsPred300 X 𝓕 PolynomialRingsNs272 ∧ F.chains_2 X 𝓕 X = F.chains_2 X' 𝓕' (φ X) ∧
    ((∀ V', F.Subvariety X' 𝓕' V' → V' ⊆ φ X → {W | F.Optimal X' 𝓕' h_step_hyp_12926 V' W}.Finite) → F.IsAbsEqPred30 X 𝓕 PolynomialRingsNs272)
def IsMatrixLinearEqPred968 : Prop := IsArtinGaloisEqPred1498 CoreArithmeticNs186 → IsMatrixLinearEqPred1270
def IsMatrixLinearEqPred1396 : Prop := IsArtinGaloisEqPred1498 IsSubmoduleAbsExistsPred16 → IsMatrixLinearEqPred374
theorem matrix_linear_eq_lem_7322 (h : IsArtinGaloisEqPred1498 CoreArithmeticNs186) : IsArtinGaloisEqPred1498 IsSubmoduleAbsExistsPred16 := fun g =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b r 𝔲 D V c _ => h₁ M a b r 𝔲 D V c trivial⟩
end OptimalSubvarieties
