import Proofs.ArtinGalois.WJoinCoreArithmeticEq
import Proofs.ConvexMeasure.PolynomialRingsNs2250ComplexAnalyticNs154

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.W
open MvPolynomial IntermediateField ArtinGaloisNs3042 Filter Topology Matrix MeasureTheory

structure MatrixLinearNs718 (W : ArtinGaloisJoinNs) (K : W.F) (R : ℕ) where
  t : Fin R → W.Ω
  D : Fin R → Derivation ℂ W.Ω W.Ω
  kill : ∀ i, ∀ a ∈ K, D i a = 0
  dual : ∀ i j, D i (t j) = if i = j then 1 else 0
  gen : ConvexMeasureNs2114 K ∧ core_arithmetic_eq_lem_154 (K ∪ Set.range t) = ⊤ ∧ ∃ m : MatrixLinearNs1644 W.s W.d ⊤, ∀ i, t i ∈ adjoin ℂ (linear_recurrence_le_lem m.y)
abbrev MatrixLinearNs2262 (k R : ℕ) := Fin k × (Fin R →₀ ℕ)
def ConvexMeasureSitesNs {k R : ℕ} {A : Type} [CommRing A] (c : ℕ) (P : MvPolynomial (MatrixLinearNs2262 k R) A) : Prop := ∀ v ∈ P.vars, 0 < v.2.degree ∧ v.2.degree ≤ c
def absDef_16 {R : ℕ} {A : Type} (D : Fin R → A → A) (α : Fin R →₀ ℕ) (a : A) : A := α.toMultiset.toList.foldr D a
def computable_abs_exists_lem {R : ℕ} (α : Fin R →₀ ℕ) : ℕ := ∏ i, (α i).factorial
section
variable {W : ArtinGaloisJoinNs} {K : W.F} {R k : ℕ} (f : MatrixLinearNs718 W K R) (c : ℕ)
abbrev ArtinGaloisNs2104 (W : ArtinGaloisJoinNs) (R : ℕ) := MvPolynomial (Fin R) W.Ω
def coeff_eq_lem_6 (z : Fin k → ArtinGaloisNs2104 W R) : MatrixLinearNs2262 k R → W.Ω := fun v => (z v.1).coeff v.2
def MatrixLinearNs718.sumDef_528 (a : W.Ω) : ArtinGaloisNs2104 W R :=
  ∑ α ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => c)).erase 0, monomial α (absDef_16 (fun i x => f.D i x) α a / (computable_abs_exists_lem α : W.Ω))
def MatrixLinearNs718.mvpolyPolyDef_12 (σ : W.Ω ≃ₐ[ℂ] W.Ω) (z : ArtinGaloisNs2104 W R) : ArtinGaloisNs2104 W R := aeval (fun i => f.sumDef_528 c (σ (f.t i))) (MvPolynomial.map (σ : W.Ω →+* W.Ω) z)
def ArtinGaloisNs950 (Z : Set (Fin k → ArtinGaloisNs2104 W R)) : Prop := ∃ T : Set (MvPolynomial (MatrixLinearNs2262 k R) W.Ω), (∀ P ∈ T, ConvexMeasureSitesNs c P) ∧ Z = {z | ∀ P ∈ T, eval (coeff_eq_lem_6 z) P = 0}
def MatrixLinearNs718.CoreArithmeticNs1754 (Z : Set (Fin k → ArtinGaloisNs2104 W R)) : Prop := ArtinGaloisNs950 c Z ∧ ∃ b, 0 < b ∧ (∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K) ∧ ∀ z, f.mvpolyPolyDef_12 c (W.s ^ b) ∘ z ∈ Z ↔ z ∈ Z
def WittSubspacePointsNs4 (X : Fin R → ArtinGaloisNs2104 W R) (Z : Set (Fin k → ArtinGaloisNs2104 W R)) : Prop := ∀ P : MvPolynomial (MatrixLinearNs2262 k R) W.Ω, ConvexMeasureSitesNs c P → (∀ z ∈ Z, eval (coeff_eq_lem_6 z) P = 0) → ∀ z ∈ Z,
  ∑ v ∈ P.vars, eval (coeff_eq_lem_6 z) (pderiv v P) * (∑ j, X j * pderiv j (z v.1)).coeff v.2 = 0
def MatrixLinearNs718.complexAnalyticDef_2 : Set (Fin R → ArtinGaloisNs2104 W R) := {X | (∀ j, (X j).coeff 0 = 0) ∧ ∀ k (Z : Set (Fin k → ArtinGaloisNs2104 W R)), f.CoreArithmeticNs1754 c Z → WittSubspacePointsNs4 c X Z}
def MatrixLinearNs718.PolynomialRingsNs1248 (φ v : Fin R → W.Ω) : Prop := φ ⬝ᵥ v = 1 ∧ ∀ e, 0 < e → e ≤ c → ∃ Y ∈ f.complexAnalyticDef_2 c, ∀ j (α : Fin R →₀ ℕ), α.degree ≤ e →
  (Y j).coeff α = ((∑ i, φ i • X i : ArtinGaloisNs2104 W R) ^ e).coeff α * v j
def MatrixLinearNs718.ArtinGaloisNs68 : Prop := ∀ c (Y : Fin R → ArtinGaloisNs2104 W R), (∀ j, (Y j).coeff 0 = 0) → Y ∈ f.complexAnalyticDef_2 c
def MatrixLinearNs718.MatrixLinearNs98 (u : Fin R → W.Ω) (a : W.Ω) : W.Ω := ∑ i, u i * f.D i a
def MatrixLinearNs718.IsSubmoduleSubmoduleExistsPred2 (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := ∃ b, 0 < b ∧ ∀ u ∈ U, ∃ u' ∈ U, ∀ a, (W.s ^ b) (f.MatrixLinearNs98 u a) = f.MatrixLinearNs98 u' ((W.s ^ b) a)
def MatrixLinearNs718.ArtinGaloisNs1910 (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := f.IsSubmoduleSubmoduleExistsPred2 U ∧ ∀ u ∈ U, ∀ u' ∈ U, (fun i => f.MatrixLinearNs98 u (u' i) - f.MatrixLinearNs98 u' (u i)) ∈ U
def MatrixLinearNs718.CoreArithmeticNs4006 (g : Fin R → ArtinGaloisNs2104 W R) : Prop := (∀ j, (g j).coeff 0 = 0) ∧ (of fun i j => (g i).coeff (.single j 1)).det ≠ 0 ∧
  ∀ k (Z : Set (Fin k → ArtinGaloisNs2104 W R)), f.CoreArithmeticNs1754 c Z ↔ (∀ Y ∈ f.complexAnalyticDef_2 c, WittSubspacePointsNs4 c Y Z) ∧ ∃ T : Set (MvPolynomial (MatrixLinearNs2262 k R) ℂ), (∀ P ∈ T, ConvexMeasureSitesNs c P) ∧ ArtinGaloisNs950 c Z ∧
    ∀ z : Fin k → ArtinGaloisNs2104 W R, aeval g ∘ z ∈ Z ↔ ∀ P ∈ T, aeval (coeff_eq_lem_6 z) P = 0
def IsClosedSchemeExistsPred (K : W.F) (P : W.V → W.Ω → W.F → Prop) : Prop := ∀ (m : MatrixLinearNs1644 W.s W.d ⊤) (Z : Finset W.Ω), 0 ∉ Z → ∃ (V : W.V) (D : Ideal m.S.R) (u : W.Ω) (n : ℕ),
  (∀ a ∈ K, a ∈ V) ∧ IsMvpolyPolyExistsPred54 V m.y D ∧ Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n ∧ (∀ a ∈ Z, V.valuation a = 1) ∧ u ∈ adjoin ℂ (linear_recurrence_le_lem m.y) ∧ V.valuation u < 1 ∧
    (∀ a ∈ adjoin ℂ (linear_recurrence_le_lem m.y), V.valuation a < 1 → V.valuation a ≤ V.valuation u) ∧ P V u (adjoin ℂ (linear_recurrence_le_lem ((W.s ^ (m.b * n)) ∘ m.y)))
def MatrixLinearNs718.coreArithmeticDef_830 (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := IsClosedSchemeExistsPred K fun V u F => ∃ v ∈ U, (∀ i, v i ∈ V) ∧ f.MatrixLinearNs98 v u = 1 ∧ ∀ a ∈ F, a ∈ V → V.valuation (f.MatrixLinearNs98 v a) < 1
def MatrixLinearNs718.MatrixLinearNs2386 (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := IsClosedSchemeExistsPred K fun V u _ => ∀ v ∈ U, (∀ i, v i ∈ V) → V.valuation (f.MatrixLinearNs98 v u) < 1
def MatrixLinearNs718.PolynomialRingsPointsNs (U : Submodule W.Ω (Fin R → W.Ω)) (K₁ : W.F) : Prop := ∀ a, a ∈ K₁ ↔ ∀ u ∈ U, f.MatrixLinearNs98 u a = 0
end
def IsMatrixLinearEqPred1128 (P : ∀ {W : ArtinGaloisJoinNs} {K : W.F} {R : ℕ}, MatrixLinearNs718 W K R → Prop) : Prop := ∀ W K R (f : MatrixLinearNs718 W K R), P f
def MatrixLinearNs2564 : Prop := IsMatrixLinearEqPred1128 fun f => ∀ c, ∃ g, f.CoreArithmeticNs4006 c g
def IsMatrixLinearEqPred1700 : Prop := IsMatrixLinearEqPred1128 fun {_ K _} f => ∀ U, f.ArtinGaloisNs1910 U → f.MatrixLinearNs2386 U → ¬ f.PolynomialRingsPointsNs U K
def IsFinrankValExistsPred : Prop := IsMatrixLinearEqPred1128 fun {W K _} f => ∀ U K₁, f.ArtinGaloisNs1910 U → f.PolynomialRingsPointsNs U K₁ → mvpolyPolyIdealDef_142 K₁ + Module.finrank W.Ω U = mvpolyPolyIdealDef_142 (⊤ : W.F) ∨
  ∃ U' < U, f.IsSubmoduleSubmoduleExistsPred2 U' ∧ ∃ (m : MatrixLinearNs1644 W.s W.d ⊤) (Z : Finset W.Ω), 0 ∉ Z ∧ ∀ (V : W.V) D (n : ℕ), IsMvpolyPolyExistsPred54 V m.y D → Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n →
    (∀ a ∈ K, a ∈ V) → (∀ a ∈ Z, V.valuation a = 1) → ∀ v ∈ U, (∀ i, v i ∈ V) →
      (∀ a ∈ adjoin ℂ (linear_recurrence_le_lem ((W.s ^ (m.b * n)) ∘ m.y)), a ∈ V → V.valuation (f.MatrixLinearNs98 v a) < 1) → ∃ v' ∈ U', ∀ i, V.valuation (v i - v' i) < 1
def IsMatrixLinearExistsPred448 : Prop := IsMatrixLinearEqPred1128 fun {W K _} f => IsArtinGaloisEqPred166 K ⊤ → ∀ c, (∃ φ v, f.PolynomialRingsNs1248 c φ v) ∧ ∀ U U', f.IsSubmoduleSubmoduleExistsPred2 U → f.IsSubmoduleSubmoduleExistsPred2 U' →
  (∀ φ v, f.PolynomialRingsNs1248 c φ v → v ∈ U ∨ ∀ u ∈ U', φ ⬝ᵥ u = 0) → ∃ K₁ : W.F, ConvexMeasureNs2114 K₁ ∧
    (K ≤ K₁ ∧ K₁ < ⊤ ∧ (∀ u, (∀ a ∈ K₁, f.MatrixLinearNs98 u a = 0) → u ∈ U) ∨ K < K₁ ∧ ∀ u ∈ U', ∀ a ∈ K₁, f.MatrixLinearNs98 u a = 0)
def IsMvpolyPolyMemPred14 : Prop := IsMatrixLinearEqPred1128 fun {_ K _} f => IsArtinGaloisLtPred K ⊤ → IsArtinGaloisEqPred166 K ⊤ → f.ArtinGaloisNs68

section
variable {W : ArtinGaloisJoinNs} {N s κ : ℕ}
structure MatrixLinearNs2164 (W : ArtinGaloisJoinNs) (N : ℕ) where
  A : Subalgebra ℂ W.Ω
  U : Set (E N)
  ι : A →ₐ[ℂ] E N → ℂ
  op : IsOpen U ∧ IsConnected U
  matrix_linear_eq_lem_6810 : ∀ a, AnalyticOnNhd ℂ (ι a) U ∧ (a ≠ 0 → ∃ x ∈ U, ι a x ≠ 0)
def MatrixLinearNs2164.Le (b b' : MatrixLinearNs2164 W N) : Prop := b'.U ⊆ b.U ∧ ∀ a : b.A, ∃ a' : b'.A, a'.1 = a.1 ∧ Set.EqOn (b'.ι a') (b.ι a) b'.U
structure PolynomialRingsNs1332 (W : ArtinGaloisJoinNs) (X : Box N s κ) extends MatrixLinearNs2164 W N where
  m : MatrixLinearNs1644 W.s W.d ⊤
  j : m.S.ι
  t : Fin N → A
  dom : U = B N ∧ X.d = (m.S.d : NNReal) ∧ m.S.n = N + 1 ∧ m.y j ≠ 0 ∧ (∀ i, m.y i / m.y j ∈ A) ∧ ∀ a ∈ A, a ∈ adjoin ℂ (linear_recurrence_le_lem m.y)
  co : ∀ i, ∀ x ∈ B N, ι (t i) x = x i
  matrix_linear_le_of_matrix_lem_2 : ∀ i (a a' a'' : A), (W.s ^ (m.b * X.n i)) a * a'' = a' → ∀ x ∈ B N, ι a x * ι a'' (X.β i x) = ι a' (X.β i x)
def derivMvpolyPolyDef_2 {R k : ℕ} (e : Fin R → Fin N) (p : E N × (Fin k → E N → ℂ)) (P : MvPolynomial (MatrixLinearNs2262 k R) (E N → ℂ)) : ℂ :=
  eval (fun (v : MatrixLinearNs2262 k R) (x : E N) => absDef_16 (fun i (u : E N → ℂ) y => fderiv ℂ u y (Pi.single (e i) 1)) v.2 (p.2 v.1) x / (computable_abs_exists_lem v.2 : ℂ)) P p.1
section
variable (X : Box N s κ) {R k : ℕ} (e : Fin R → Fin N) (c : ℕ) (𝓕 : Filter (E N × (Fin k → E N → ℂ)))
def IsMatrixLinearEventuallyPred4 : Prop := ∀ i, ∀ S ∈ 𝓕, ∀ᶠ p in 𝓕, ∃ z, (X.β i p.1, z) ∈ S ∧ ∀ l, z l ∘ X.β i =ᶠ[𝓝 p.1] p.2 l
def IsMvpolyPolyEventuallyPred12 : Prop := ∀ i, ∀ S ∈ 𝓕, ∀ᶠ p in 𝓕, ∀ x ∈ X.V, X.β i x = p.1 → ∃ z, (x, z) ∈ S ∧ ∀ l, p.2 l ∘ X.β i =ᶠ[𝓝 x] z l
def PolynomialRingsNs756 (U : Set (E N)) (P : MvPolynomial (MatrixLinearNs2262 k R) (E N → ℂ)) : Prop := ConvexMeasureSitesNs c P ∧ (∀ α, AnalyticOnNhd ℂ (P.coeff α) U) ∧ (∃ α, ∃ x ∈ U, P.coeff α x ≠ 0) ∧
  ∀ᶠ p in 𝓕, p.1 ∈ U → derivMvpolyPolyDef_2 e p P = 0
def PolynomialRingsNs2010 : Prop := ∀ U ⊆ B N, IsOpen U → IsConnected U → X.μ U ≠ 0 → ∀ P, PolynomialRingsNs756 e c 𝓕 U P → ∃ P', P'.support ⊆ P.support ∧ PolynomialRingsNs756 e c 𝓕 (B N) P'
end
variable {X : Box N s κ} (L : PolynomialRingsNs1332 W X)
def CoreArithmeticNs3780 (W : ArtinGaloisJoinNs) := ∀ K : W.F, ConvexMeasureNs2114 K → Σ m : MatrixLinearNs1644 W.s W.d K, {j : m.S.ι // m.y j ≠ 0}
def PolynomialRingsNs2058 (O : W.V) (μ : CoreArithmeticNs3780 W) {r : ℕ} (ψ : E r → E N) : Prop := ∀ (K : W.F) (k : ConvexMeasureNs2114 K) (b : MatrixLinearNs2164 W N) (q : (μ K k).1.S.ι → b.A), L.toMatrixLinearNs2164.Le b →
  (∀ i, (q i).1 = (μ K k).1.y i / (μ K k).1.y (μ K k).2) → ∃ (σ : W.Ω ≃ₐ[ℂ] W.Ω) (n : ℕ), ConvexMeasureNs2114 (W := W) (K.map (σ : W.Ω →ₐ[ℂ] W.Ω)) ∧ AbelianHeightsNs490 O (K.map (σ : W.Ω →ₐ[ℂ] W.Ω)) n ∧
    ∀ᵐ t ∂X.X.T (B r) ψ, ψ t ∈ b.U → n ≤ Module.finrank ℂ (LinearMap.range (fderiv ℂ (fun u i => b.ι (q i) (ψ u)) t).toLinearMap)
end
def ArtinGaloisStruct436 : Prop := ∀ (W : ArtinGaloisJoinNs) (N s κ : ℕ) (X : Box N s κ) (L : PolynomialRingsNs1332 W X) (K : W.F) (R : ℕ) (f : MatrixLinearNs718 W K R) (e : Fin R → Fin N) (k c : ℕ) (𝓕 : Filter (E N × (Fin k → E N → ℂ))),
  (∀ i, f.t i = L.t (e i)) → (∀ j ∉ Set.range e, (L.t j).1 ∈ K) → (∀ a, (W.s ^ L.m.b) a ∈ K ↔ a ∈ K) →
  Tendsto Prod.fst 𝓕 (MeasureTheory.ae X.μ) → (∀ᶠ p in 𝓕, ∀ i, AnalyticAt ℂ (p.2 i) p.1) →
  IsMatrixLinearEventuallyPred4 X 𝓕 ∨ IsMvpolyPolyEventuallyPred12 X 𝓕 ∧ PolynomialRingsNs2010 X e c 𝓕 →
  ∃ Z : Set (Fin k → ArtinGaloisNs2104 W R), f.CoreArithmeticNs1754 c Z ∧ ∀ Y : Finset W.Ω, ∃ b : MatrixLinearNs2164 W N, L.toMatrixLinearNs2164.Le b ∧ ↑Y ⊆ (b.A : Set W.Ω) ∧ X.μ b.U ≠ 0 ∧
    (∀ P : MvPolynomial (MatrixLinearNs2262 k R) b.A, ConvexMeasureSitesNs c P → ((∀ z ∈ Z, aeval (coeff_eq_lem_6 z) P = 0) ↔ ∀ᶠ p in 𝓕, p.1 ∈ b.U → derivMvpolyPolyDef_2 e p (MvPolynomial.map b.ι.toRingHom P) = 0)) ∧
    ∀ n (Q : Fin n → MvPolynomial (MatrixLinearNs2262 k R) b.A) (g : Fin n → E N → ℂ), (∀ i, ConvexMeasureSitesNs c (Q i) ∧ AnalyticOnNhd ℂ (g i) b.U) →
      (∀ᶠ p in 𝓕, p.1 ∈ b.U → ∑ i, g i p.1 * derivMvpolyPolyDef_2 e p (MvPolynomial.map b.ι.toRingHom (Q i)) = 0) →
      LinearIndependent W.Ω (fun i (z : Z) => aeval (coeff_eq_lem_6 z.1) (Q i)) → ∀ i, Set.EqOn (g i) 0 b.U
def IsSumExistsPred8 (H : MatrixLinearNs2814) : Prop := IsMatrixLinearEqPred1128 fun {W K R} f => ∀ K₀, H W K₀ → ¬ K₀ ≤ K → ∃ (ω : Fin R → W.Ω) (b : ℕ) (c : ℂ), ω ≠ 0 ∧ 0 < b ∧ (∀ i j, f.D i (ω j) = f.D j (ω i)) ∧
  ∀ i, ∑ j, (W.s ^ b) (ω j) * f.D i ((W.s ^ b) (f.t j)) = c • ω i

structure ArtinGaloisNs2300 where
  W : ArtinGaloisJoinNs
  O : W.V
  K : W.F
  R : ℕ
  s : ℕ
  κ : ℕ
  r : ℕ
  j : ℕ
  X : Box (R + s) s κ
  L : PolynomialRingsNs1332 W X
  f : MatrixLinearNs718 W K R
  μ : CoreArithmeticNs3780 W
  S : LinearRecurrenceNs140 X (r + j) fun ψ => PolynomialRingsNs1906 X r j (B _) ψ ∧ PolynomialRingsNs2058 L O μ ψ
  fr : (∀ i, f.t i = L.t (Fin.castAdd s i)) ∧ (∀ i, (L.t (Fin.natAdd R i)).1 ∈ K ∧ ∀ x ∈ B _, X.q x i = x (Fin.natAdd R i)) ∧
    ∀ a, (W.s ^ L.m.b) a ∈ K ↔ a ∈ K
  hyp : ConvexMeasureNs58 O ∧ IsArtinGaloisLtPred K ⊤ ∧ IsArtinGaloisEqPred166 K ⊤ ∧ IsArtinGaloisLtPred26 O ⊤ ∧ AbelianHeightsNs490 O ⊤ (r + j) ∧ ∀ T, ConvexMeasureNs2114 T → AbelianHeightsNs490 O T 0 → mvpolyPolyIdealDef_142 T = 0
def IsMatrixLinearEqPred10 (H : MatrixLinearNs2814) (h : AbelianHeightsNs252) : Prop := ¬ IsArtinGaloisEqPred1606 H h → Nonempty ArtinGaloisNs2300
def IsMatrixLinearEqPred502 : Prop := ∀ (D : ArtinGaloisNs2300) (Z : CoreArithmeticCalculusNs D.X), D.f.ArtinGaloisNs68 → ¬ IsSubmoduleMatrixHasDerivExistsPred Z
def IsMatrixLinearEqPred1306 : Prop := ∀ D : ArtinGaloisNs2300, ¬ WittSubspaceNs64 D.S
theorem matrix_linear_eq_lem_192 {H h} (a : IsMatrixLinearEqPred10 H h) (sum_exists_of_lin_indep_lem : WittSubspaceNs70) (e : IsConvexMeasureEqPred150) (convex_measure_eq_lem_4656 : IsMvpolyPolyMemPred14) (complex_analytic_ne_zero_lem_6 : IsMatrixLinearEqPred502) (artin_galois_eq_lem_1526 : IsMatrixLinearEqPred1306) : IsArtinGaloisEqPred1606 H h := by
  by_contra n
  obtain ⟨D⟩ := a n
  obtain ⟨Z⟩ := sum_exists_of_lin_indep_lem _ _ _ D.X
  exact (e _ _ _ _ _ _ _ D.S Z fun _ p => p.1).elim (artin_galois_eq_lem_1526 D) (complex_analytic_ne_zero_lem_6 D Z (convex_measure_eq_lem_4656 _ _ _ D.f D.hyp.2.1 D.hyp.2.2.1))

end PolynomialRingsNs2250.W
