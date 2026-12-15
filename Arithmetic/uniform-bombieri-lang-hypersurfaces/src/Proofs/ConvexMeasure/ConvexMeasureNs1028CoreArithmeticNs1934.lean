import Proofs.ConvexMeasure.ADynMatrixLinearNs34
import Proofs.ArtinGalois.DynamicalSettingDynClosed2

set_option autoImplicit false
noncomputable section
namespace ConvexMeasureNs208.ConvexMeasureNs1028
open MvPolynomial MeasureTheory Filter Topology DynamicalSetting PolynomialRingsNs2250.A
open scoped ENNReal
section
variable {k ι κ α : Type} [Field k]
def CoreArithmeticNs1934 (T : Set (ι → k)) : Set (ι → k) := {x | ∀ P : MvPolynomial ι k, (∀ y ∈ T, eval y P = 0) → eval x P = 0}
def PolynomialRingsNs988 (q : α → MvPolynomial ι k) (w : MvPolynomial ι k) : Set (ι → k) := {x | (∀ a, eval x (q a) = 0) ∧ eval x w ≠ 0}
def MatrixLinearNs98 (s : κ → MvPolynomial ι k) (x : ι → k) : κ → k := fun j => eval x (s j)
def AbelianHeightsNs314 (C : ℕ) (T : Set (ι → k)) : Prop := ∀ x, (∀ A : MvPolynomial ι k, A.totalDegree ≤ C → (∀ y ∈ T, eval y A = 0) → eval x A = 0) → x ∈ CoreArithmeticNs1934 T
def IsMvpolyPolyEqZeroPred22 (T : Set (ι → k)) : Prop := T.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ T, eval x (A * B) = 0) → (∀ x ∈ T, eval x A = 0) ∨ ∀ x ∈ T, eval x B = 0
def IsMvpolyPolyExistsPred160 (q : α → MvPolynomial ι k) : Prop := ∀ a, ∃ e, (q a).IsHomogeneous e
end
def MvpolyPolyIdealStruct198 : Prop := ∀ (O k σ : Type) [CommRing O] [IsNoetherianRing O] [Field k] [Finite σ] (m : MonomialOrder.{0, 0} σ) (J : Ideal (MvPolynomial σ O)), ∃ G : Finset (MvPolynomial σ O),
  ∀ (φ : O →+* k), ∀ p ∈ J, map φ p ≠ 0 → ∃ g ∈ G, g ∈ J ∧ map φ g ≠ 0 ∧ m.degree (map φ g) ≤ m.degree (map φ p)
def MvpolyPolyTotDegStruct32 : Prop := ∀ (k ι κ : Type) [Field k] [IsAlgClosed k] [Fintype ι] [Fintype κ] (D : ℕ), ∃ C, ∀ (α : Type) (π : κ → ι) (q : α → MvPolynomial ι k) w,
  (∀ a, (q a).totalDegree ≤ D) → w.totalDegree ≤ D → AbelianHeightsNs314 C ((· ∘ π) '' PolynomialRingsNs988 q w)
def MeasurableIntegralStruct : Prop := ∀ (X : Type) [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] (U : Ultrafilter ℕ), ↑U ≤ (atTop : Filter ℕ) →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (τ : Ω → ℕ → X), IsProbabilityMeasure μ ∧ ∀ f : ℕ → X → ℝ≥0∞, (∀ i, Measurable (f i)) →
    Measurable (fun ω => liminf (fun i => f i (τ ω i)) U) ∧ ∫⁻ ω, liminf (fun i => f i (τ ω i)) U ∂μ ≤ liminf (fun i => ∫⁻ x, f i x ∂P) U
def IsLogSumNeZeroPred6 : Prop := ∀ (A : ConvexMeasureDynNs2) n (c : Fin (n + 1) → ℂ) (a : ℂ), c ≠ 0 → ∑ j, c j * a ^ (j : ℕ) = 0 → A.h ![1, a] ≤ A.h c + Real.log (n + 1)
def PolynomialRingsStruct318 : Prop := ∃ (A : ConvexMeasureDynNs2) (j : ArtinGaloisStruct462 →+* ℂ), ∀ (κ : Type) [Fintype κ] (x : κ → ArtinGaloisStruct462), x ≠ 0 → height_2 x = A.h (j ∘ x)
structure ConvexMeasureNs2140 where
  U : Ultrafilter ℕ
  r : ℕ → ℂ → ArtinGaloisStruct462
  top : ↑U ≤ (atTop : Filter ℕ)
  hom : (∀ i, r i 0 = 0 ∧ r i 1 = 1) ∧ ∀ a b, ∀ᶠ i in U, r i (a + b) = r i a + r i b ∧ r i (a * b) = r i a * r i b
structure CoreArithmeticNs2402 extends ConvexMeasureNs2140 where
  combinatorics_graph_eq_lem_462 : ∀ y : ℕ → ArtinGaloisStruct462, (∃ B, ∀ᶠ i in U, height_2 ![1, y i] ≤ B) ↔ ∃ a, ∀ᶠ i in U, r i a = y i
structure MatrixLinearNs2860 extends CoreArithmeticNs2402 where
  A : ConvexMeasureDynNs2
  ht : ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), x ≠ 0 → Tendsto (fun i => height_2 (r i ∘ x)) U (𝓝 (A.h x))
def ConvexMeasureNs2140.convex_measure_le_lem_54 (L : ConvexMeasureNs2140) (i : ℕ) {ι : Type} (P : CoreArithmeticNs226 ι) : MvPolynomial ι ArtinGaloisStruct462 := ∑ m ∈ P.support, monomial m (L.r i (P.coeff m))
def IsPolyDiscrFinrankExistsPred2 : Prop := Nonempty CoreArithmeticNs2402
def IsConvexMeasureEqPred66 : Prop := Nonempty MatrixLinearNs2860
def IsConvexMeasureEqPred60 : Prop := PolynomialRingsStruct318 → IsIntegrableMatrixLogNeZeroPred → MeasurableStruct4 → MeasurableIntegralStruct → IsPolyDiscrFinrankExistsPred2 → IsConvexMeasureEqPred66
def IsCardAbsIffPred8 : Prop := ∀ L : ConvexMeasureNs2140, (∀ a ≠ 0, ∀ᶠ i in L.U, L.r i a ≠ 0) ∧ ∀ (ι : Type) (P : CoreArithmeticNs226 ι), (∀ i, (∀ m, (L.convex_measure_le_lem_54 i P).coeff m = L.r i (P.coeff m)) ∧ (L.convex_measure_le_lem_54 i P).totalDegree ≤ P.totalDegree ∧
    (∀ e, P.IsHomogeneous e → (L.convex_measure_le_lem_54 i P).IsHomogeneous e) ∧ (∀ a, L.convex_measure_le_lem_54 i (C a : CoreArithmeticNs226 ι) = C (L.r i a)) ∧ ∀ j, L.convex_measure_le_lem_54 i (X j : CoreArithmeticNs226 ι) = X j) ∧
  (∀ Q, ∀ᶠ i in L.U, L.convex_measure_le_lem_54 i (P + Q) = L.convex_measure_le_lem_54 i P + L.convex_measure_le_lem_54 i Q ∧ L.convex_measure_le_lem_54 i (P - Q) = L.convex_measure_le_lem_54 i P - L.convex_measure_le_lem_54 i Q ∧ L.convex_measure_le_lem_54 i (P * Q) = L.convex_measure_le_lem_54 i P * L.convex_measure_le_lem_54 i Q) ∧
  (∀ x, ∀ᶠ i in L.U, eval (L.r i ∘ x) (L.convex_measure_le_lem_54 i P) = L.r i (eval x P)) ∧ ∀ (κ : Type) (s : ι → CoreArithmeticNs226 κ), ∀ᶠ i in L.U, L.convex_measure_le_lem_54 i (bind₁ s P) = bind₁ (L.convex_measure_le_lem_54 i ∘ s) (L.convex_measure_le_lem_54 i P)
def CardStruct2 : Prop := ∀ (L : ConvexMeasureNs2140) (c : Finset ℂ), ∃ e : ℂ ≃+* Germ (L.U : Filter ℕ) ArtinGaloisStruct462, ∀ a ∈ c, e a = (↑fun i => L.r i a : Germ (L.U : Filter ℕ) ArtinGaloisStruct462)
def IsConvexMeasureEventuallyPred32 : Prop := ∀ (L : ConvexMeasureNs2140) (ι α γ : Type) (κ β : γ → Type) [Finite ι] [Finite α] [Finite γ] [∀ c, Finite (κ c)] [∀ c, Finite (β c)] (P : α → CoreArithmeticNs226 ι) w (π : ∀ c, ι → κ c)
  (Q : ∀ c, β c → CoreArithmeticNs226 (κ c)) (v : ∀ c, CoreArithmeticNs226 (κ c)), PolynomialRingsNs988 P w ⊆ ⋃ c, (· ∘ π c) '' PolynomialRingsNs988 (Q c) (v c) →
    ∀ᶠ i in L.U, PolynomialRingsNs988 (L.convex_measure_le_lem_54 i ∘ P) (L.convex_measure_le_lem_54 i w) ⊆ ⋃ c, (· ∘ π c) '' PolynomialRingsNs988 (L.convex_measure_le_lem_54 i ∘ Q c) (L.convex_measure_le_lem_54 i (v c))
def IsAbsEventuallyPred4 : Prop := ∀ (L : ConvexMeasureNs2140) (ι κ α β μ ν : Type) [Fintype ι] [Fintype κ] [Finite α] [Finite β] [Fintype μ] [Finite ν] (P : α → CoreArithmeticNs226 ι) w (Q : β → CoreArithmeticNs226 κ) v
  (a : μ → ι) (b : ν → ι) (a' : μ → κ) (b' : ν → κ), (∀ x ∈ PolynomialRingsNs988 P w, x ∘ a ∈ CoreArithmeticNs1934 ((· ∘ a') '' {z ∈ PolynomialRingsNs988 Q v | z ∘ b' = x ∘ b})) →
    ∀ᶠ i in L.U, ∀ x ∈ PolynomialRingsNs988 (L.convex_measure_le_lem_54 i ∘ P) (L.convex_measure_le_lem_54 i w), x ∘ a ∈ CoreArithmeticNs1934 ((· ∘ a') '' {z ∈ PolynomialRingsNs988 (L.convex_measure_le_lem_54 i ∘ Q) (L.convex_measure_le_lem_54 i v) | z ∘ b' = x ∘ b})
def IsMvpolyPolyTotDegExistsPred32 : Prop := ∀ (L : ConvexMeasureNs2140) (ι α : Type) [Fintype ι] [Finite α] (q : α → CoreArithmeticNs226 ι) w, IsMvpolyPolyEqZeroPred22 (PolynomialRingsNs988 q w) → ∀ᶠ i in L.U, IsMvpolyPolyEqZeroPred22 (PolynomialRingsNs988 (L.convex_measure_le_lem_54 i ∘ q) (L.convex_measure_le_lem_54 i w))
def IsCardExistsPred108 : Prop := ∀ (L : ConvexMeasureNs2140) (ι α : Type) [Fintype ι] [Finite α] (q : α → CoreArithmeticNs226 ι) w, ∀ᶠ i in L.U, dim (PolynomialRingsNs988 (L.convex_measure_le_lem_54 i ∘ q) (L.convex_measure_le_lem_54 i w)) = dim (PolynomialRingsNs988 q w)
def IsLinIndepExistsPred20 : Prop := ∀ (L : ConvexMeasureNs2140) (ι α : Type) [Fintype ι] [Finite α] (q : α → CoreArithmeticNs226 ι) w (T : Set (ι → ℂ)) D, PolynomialRingsNs988 q w ⊆ CoreArithmeticNs1934 T → ∃ S : Finset (ι → ℂ), ↑S ⊆ T ∧
  ∀ᶠ i in L.U, ∀ A : MvPolynomial ι ArtinGaloisStruct462, A.totalDegree ≤ D → (∀ y ∈ S, eval (L.r i ∘ y) A = 0) → ∀ x ∈ PolynomialRingsNs988 (L.convex_measure_le_lem_54 i ∘ q) (L.convex_measure_le_lem_54 i w), eval x A = 0
def MatrixLinearNs796 : Prop := ∀ (L : CoreArithmeticNs2402) (ι κ α : Type) [Fintype ι] [Fintype κ] [Finite α] (q : α → CoreArithmeticNs226 ι) (s : κ → CoreArithmeticNs226 ι) (e : ℕ), (∀ j, (s j).IsHomogeneous e) → ∃ c : ℝ, ∀ᶠ i in L.U,
  ∀ x : ι → ArtinGaloisStruct462, x ≠ 0 → (MatrixLinearNs98 (L.convex_measure_le_lem_54 i ∘ s) x ≠ 0 → height_2 (MatrixLinearNs98 (L.convex_measure_le_lem_54 i ∘ s) x) ≤ e * height_2 x + c) ∧ (IsMvpolyPolyExistsPred160 q → (∀ y ∈ PolynomialRingsNs988 q 1, MatrixLinearNs98 s y = 0 → y = 0) → x ∈ PolynomialRingsNs988 (L.convex_measure_le_lem_54 i ∘ q) 1 →
    MatrixLinearNs98 (L.convex_measure_le_lem_54 i ∘ s) x ≠ 0 ∧ e * height_2 x ≤ height_2 (MatrixLinearNs98 (L.convex_measure_le_lem_54 i ∘ s) x) + c)
def complexAnalyticDef {κ : Type} [Finite κ] (F : κ → MvPolynomial κ ArtinGaloisStruct462) (d : ℕ) (x : κ → ArtinGaloisStruct462) : ℝ := limUnder atTop fun l : ℕ => height_2 ((MatrixLinearNs98 F)^[l] x) / (d : ℝ) ^ l
def IsConvexMeasureEventuallyPred8 : Prop := ∀ (L : CoreArithmeticNs2402) (κ α : Type) [Fintype κ] [Finite α] d (q : α → CoreArithmeticNs226 κ) (F : κ → CoreArithmeticNs226 κ), 2 ≤ d → (∀ j, (F j).IsHomogeneous d) → IsMvpolyPolyExistsPred160 q →
  (∀ y ∈ PolynomialRingsNs988 q 1, MatrixLinearNs98 F y ∈ PolynomialRingsNs988 q 1 ∧ (MatrixLinearNs98 F y = 0 → y = 0)) → ∃ c : ℝ, ∀ᶠ i in L.U, let G := L.convex_measure_le_lem_54 i ∘ F; ∀ x ∈ PolynomialRingsNs988 (L.convex_measure_le_lem_54 i ∘ q) 1, x ≠ 0 → MatrixLinearNs98 G x ∈ PolynomialRingsNs988 (L.convex_measure_le_lem_54 i ∘ q) 1 ∧ MatrixLinearNs98 G x ≠ 0 ∧
    Tendsto (fun l : ℕ => height_2 ((MatrixLinearNs98 G)^[l] x) / (d : ℝ) ^ l) atTop (𝓝 (complexAnalyticDef G d x)) ∧ |height_2 x - complexAnalyticDef G d x| ≤ c ∧ 0 ≤ complexAnalyticDef G d x ∧ complexAnalyticDef G d (MatrixLinearNs98 G x) = d * complexAnalyticDef G d x ∧
      ∀ t : ArtinGaloisStruct462, t ≠ 0 → complexAnalyticDef G d (t • x) = complexAnalyticDef G d x
def IsConvexMeasureEventuallyPred14 : Prop := ∀ (L : ConvexMeasureNs2140) (ι κ α : Type) [Fintype ι] [Fintype κ] [Finite α] (q : α → CoreArithmeticNs226 ι) (s : κ → CoreArithmeticNs226 ι) (e : ℕ), (∀ j, (s j).IsHomogeneous e) → ∀ᶠ i in L.U, ∃ c : ℝ,
  ∀ x : ι → ArtinGaloisStruct462, x ≠ 0 → (MatrixLinearNs98 (L.convex_measure_le_lem_54 i ∘ s) x ≠ 0 → height_2 (MatrixLinearNs98 (L.convex_measure_le_lem_54 i ∘ s) x) ≤ e * height_2 x + c) ∧ (IsMvpolyPolyExistsPred160 q → (∀ y ∈ PolynomialRingsNs988 q 1, MatrixLinearNs98 s y = 0 → y = 0) → x ∈ PolynomialRingsNs988 (L.convex_measure_le_lem_54 i ∘ q) 1 →
    MatrixLinearNs98 (L.convex_measure_le_lem_54 i ∘ s) x ≠ 0 ∧ e * height_2 x ≤ height_2 (MatrixLinearNs98 (L.convex_measure_le_lem_54 i ∘ s) x) + c)
def IsConvexMeasureEventuallyPred6 : Prop := ∀ (L : ConvexMeasureNs2140) (κ α : Type) [Fintype κ] [Finite α] d (q : α → CoreArithmeticNs226 κ) (F : κ → CoreArithmeticNs226 κ), 2 ≤ d → (∀ j, (F j).IsHomogeneous d) → IsMvpolyPolyExistsPred160 q →
  (∀ y ∈ PolynomialRingsNs988 q 1, MatrixLinearNs98 F y ∈ PolynomialRingsNs988 q 1 ∧ (MatrixLinearNs98 F y = 0 → y = 0)) → ∀ᶠ i in L.U, ∃ c : ℝ, let G := L.convex_measure_le_lem_54 i ∘ F; ∀ x ∈ PolynomialRingsNs988 (L.convex_measure_le_lem_54 i ∘ q) 1, x ≠ 0 → MatrixLinearNs98 G x ∈ PolynomialRingsNs988 (L.convex_measure_le_lem_54 i ∘ q) 1 ∧ MatrixLinearNs98 G x ≠ 0 ∧
    Tendsto (fun l : ℕ => height_2 ((MatrixLinearNs98 G)^[l] x) / (d : ℝ) ^ l) atTop (𝓝 (complexAnalyticDef G d x)) ∧ |height_2 x - complexAnalyticDef G d x| ≤ c ∧ 0 ≤ complexAnalyticDef G d x ∧ complexAnalyticDef G d (MatrixLinearNs98 G x) = d * complexAnalyticDef G d x ∧
      ∀ t : ArtinGaloisStruct462, t ≠ 0 → complexAnalyticDef G d (t • x) = complexAnalyticDef G d x
def CoreArithmeticNs3798 (A : ConvexMeasureDynNs2) {N d : ℕ} (f : PolynomialRingsNs582 ℂ N d) (Z : Set (Fin (N + 1) → ℂ)) : Prop := ∀ ε > (0 : ℝ), IsMvpolyPolyEqZeroPred34 {x | ∀ᶠ l in atTop, A.h (f.matrix_linear_exists_lem_20^[l] x) ≤ ε * d ^ l} Z
def InjStruct50 : Prop := ∀ (L : ConvexMeasureNs2140) (A : ConvexMeasureDynNs2) N d (f : PolynomialRingsNs582 ℂ N d) n (q : Fin n → CoreArithmeticNs226 (Fin (N + 1))), 2 ≤ d → IsMvpolyPolyExistsPred160 q → SchemesCurvesPointsNs (PolynomialRingsNs988 q 1 \ {0}) →
  CoreArithmeticNs3798 A f (PolynomialRingsNs988 q 1 \ {0}) → ∃ (w : _) (e : ℕ), 0 < e ∧ w.IsHomogeneous e ∧ (PolynomialRingsNs988 q w).Nonempty ∧ ∀ y ∈ PolynomialRingsNs988 q w, ∃ C : ℝ,
    ∀ᶠ i in L.U, ∀ δ > 0, PolynomialRingsNs988 (L.convex_measure_le_lem_54 i ∘ q) (L.convex_measure_le_lem_54 i w) ⊆ CoreArithmeticNs1934 {z ∈ PolynomialRingsNs988 (L.convex_measure_le_lem_54 i ∘ q) (L.convex_measure_le_lem_54 i w) | complexAnalyticDef (L.convex_measure_le_lem_54 i ∘ f.F) d z ≤ C * complexAnalyticDef (L.convex_measure_le_lem_54 i ∘ f.F) d (L.r i ∘ y) + δ}
end ConvexMeasureNs208.ConvexMeasureNs1028
