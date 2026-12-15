import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214

variable {n : ℕ}

def detDef_6 (a : ℕ) {Z : MatrixLinearNs2890 n} (Γ : Z.M → ℂ) (c : ComplexAnalyticNs64 n Z.M) (y : E n) : ℂ := (matrix_linear_eq_lem_128 (toP c y)).det ^ a * Γ (c.symm y)

def IsTensorLiouvilleExistsPred8 (a : ℕ) (Z : MatrixLinearNs2890 n) (Γ : Z.M → ℂ) : Prop :=
  0 < a ∧ ∀ x, Γ x ≠ 0 ∧ ∃ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c ∧ x ∈ c.source ∧ IsMatrixLinearEventuallyPred26 (detDef_6 a Γ c) (c x)

def CoreArithmeticNs3786 {Y Z : MatrixLinearNs2890 n} (π : Y.M → Z.M) (c' : ComplexAnalyticNs64 n Y.M) (c : ComplexAnalyticNs64 n Z.M) : Prop :=
  ∀ y ∈ c'.source, π y ∈ c.source ∧ c' y = c (π y)

structure AbelianHeightsNs8 (a : ℕ) (Z : MatrixLinearNs2890 n) (Γ : Z.M → ℂ) (Y : MatrixLinearNs2890 n) (π : Y.M → Z.M) (Ω : Y.M → ℂ) : Prop where
  idealMatrixDetDef : IsTensorLiouvilleExistsPred8 a Z Γ
  artin_galois_eq_lem_7100 : ∀ y : Y.M, CoreArithmeticNs3786 π (chartAt (E n) y) (chartAt (E n) (π y))
  g : ∀ y, Y.g y = Z.g (π y)
  top : CoreArithmeticNs54 (n := n) Ω
  pow : ∀ y, Ω y ^ a = Γ (π y)
  bij : ∀ x ζ, ζ ^ a = Γ x → ∃! y, π y = x ∧ Ω y = ζ

def IsContDetExistsPred (a : ℕ) {Z₀ Z : MatrixLinearNs2890 n} (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ ρ : Z₀.M → ℂ, ∀ x,
  ρ x ^ a * Γ₀ x = Γ (Φ x) ∧ ∃ (c₀ : ComplexAnalyticNs64 n Z₀.M) (c : ComplexAnalyticNs64 n Z.M), IsDiffMemPred c₀ ∧ IsDiffMemPred c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    ContinuousAt (fun x' => (matrix_linear_eq_lem_128 (toP c (c (Φ x')))).det * ρ x' / (matrix_linear_eq_lem_128 (toP c₀ (c₀ x'))).det) x

def IsSumEventuallyPred10 (Z : MatrixLinearNs2890 n) (μ : Z.M → E n →L[ℝ] E n) : Prop := ∀ x, ∃ c W θ, ∃ φ : E n → ℂ, ConvexMeasureNs16 μ c W x ∧
  IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 Z.g c) θ (c x) ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, polynomialRingsDef_2 k φ y = ∑ j, W y j * convexMeasureDef_610 Z.g c y j k
def ArtinGaloisNs356 (Z : MatrixLinearNs2890 n) (μ : Z.M → E n →L[ℝ] E n) : Prop := ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, IsDiffMemPred c → x ∈ c.source →
  ConvexMeasureNs16 μ c (convexMeasureDef_910 w c) x ∧ ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧
    ∀ k, polynomialRingsDef_2 k (f ∘ c.symm) (c x) = ∑ j, convexMeasureDef_910 w c (c x) j * convexMeasureDef_610 Z.g c (c x) j k

def IsTensorLiouvilleEqPred48 (p : ∀ (n _a : ℕ) (Z : MatrixLinearNs2890 n) (h_step_hyp_27688 : Z.M → ℂ) (Y : MatrixLinearNs2890 n) (h_step_hyp_26946 : Y.M → Z.M) (h_step_hyp_53072 : Y.M → ℂ), Prop) : Prop :=
  ∀ (n a : ℕ) (Z : MatrixLinearNs2890 n) (Γ : Z.M → ℂ) (Y : MatrixLinearNs2890 n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), AbelianHeightsNs8 a Z Γ Y π Ω → p n a Z Γ Y π Ω

def IsDetExistsPred36 : Prop := ∀ (n a : ℕ) (Z : MatrixLinearNs2890 n) (Γ : Z.M → ℂ), IsTensorLiouvilleExistsPred8 a Z Γ →
  (∀ (c : ComplexAnalyticNs64 n Z.M) x, IsDiffMemPred c → x ∈ c.source → IsMatrixLinearEventuallyPred26 (detDef_6 a Γ c) (c x) ∧ detDef_6 a Γ c (c x) ≠ 0 ∧
    (∀ c' : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c' → x ∈ c'.source → (matrix_linear_eq_lem_128 (toP c (c x))).det = (matrix_linear_eq_lem_128 (toP c' (c' x))).det *
      (matrix_linear_eq_lem_128 (mvpoly_poly_eq_lem_4 c c' (c x))).det ∧ IsMatrixLinearEventuallyPred26 (fun y => (matrix_linear_eq_lem_128 (mvpoly_poly_eq_lem_4 c c' y)).det) (c x)) ∧
    ∀ ζ, ζ ^ a = detDef_6 a Γ c (c x) → ∃ r : E n → ℂ, r (c x) = ζ ∧ IsMatrixLinearEventuallyPred26 r (c x) ∧ ∀ᶠ y in 𝓝 (c x), r y ^ a = detDef_6 a Γ c y) ∧
  ∀ Γ', IsTensorLiouvilleExistsPred8 a Z Γ' → IsLocallyConstant fun x => Γ' x / Γ x

def IsTensorLiouvilleExistsPred : Prop := ∀ (n a : ℕ) (Z : MatrixLinearNs2890 n) (Γ : Z.M → ℂ), IsTensorLiouvilleExistsPred8 a Z Γ →
  ∃ (Y : MatrixLinearNs2890 n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), AbelianHeightsNs8 a Z Γ Y π Ω

def CoreArithmeticNs3562 : Prop := IsTensorLiouvilleEqPred48 fun n a Z _ Y π _ => Continuous π ∧ Function.Surjective π ∧
  (∀ (c : ComplexAnalyticNs64 n Z.M) y, π y ∈ c.source → ∃ c', y ∈ c'.source ∧ CoreArithmeticNs3786 π c' c) ∧
  (∀ c' (c : ComplexAnalyticNs64 n Z.M), CoreArithmeticNs3786 π c' c → (IsDiffMemPred c → IsDiffMemPred c') ∧
    (∀ z ∈ c'.target, z ∈ c.target ∧ π (c'.symm z) = c.symm z ∧ toP c' z = toP c z ∧ convexMeasureDef_260 c' z = convexMeasureDef_260 c z) ∧
    ∀ μ W, ∀ y ∈ c'.source, ConvexMeasureNs16 μ c W (π y) → ConvexMeasureNs16 (μ ∘ π) c' W y) ∧
  (∀ μ : Z.M → E n →L[ℝ] E n, (IsConvexMeasureExistsPred108 μ → IsConvexMeasureExistsPred108 (μ ∘ π)) ∧ (IsConvexMeasureExistsPred22 μ → IsConvexMeasureExistsPred22 (μ ∘ π)) ∧ (IsSumEventuallyPred10 Z μ → IsSumEventuallyPred10 Y (μ ∘ π))) ∧
  ∀ (c : ComplexAnalyticNs64 n Z.M), ∀ x ∈ c.source, ∃ c' : Fin a → ComplexAnalyticNs64 n Y.M, (∀ i, CoreArithmeticNs3786 π (c' i) c) ∧ ∀ᶠ z in 𝓝 (c x),
    (∀ i, z ∈ (c' i).target) ∧ Set.BijOn (fun i => (c' i).symm z) Set.univ (π ⁻¹' {c.symm z})

def IsTensorLiouvilleExistsPred26 : Prop := IsTensorLiouvilleEqPred48 fun n a Z Γ Y π _ => ∀ (Z₀ : MatrixLinearNs2890 n) Γ₀ (Y₀ : MatrixLinearNs2890 n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Φ : Z₀.M ≃ₜ Z.M),
  AbelianHeightsNs8 a Z₀ Γ₀ Y₀ π₀ Ω₀ → IsContDetExistsPred a Γ₀ Γ Φ → ∃ Ψ : Y₀.M ≃ₜ Y.M, ∀ y, π (Ψ y) = Φ (π₀ y)
def IsTensorLiouvilleExistsPred58 : Prop := IsTensorLiouvilleEqPred48 fun n a Z _ Y π _ => ∀ (Z₀ : MatrixLinearNs2890 n) Γ₀ (Y₀ : MatrixLinearNs2890 n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M),
  AbelianHeightsNs8 a Z₀ Γ₀ Y₀ π₀ Ω₀ → (∀ y, π (Ψ y) = Φ (π₀ y)) → (IsConvexMeasureEqPred214 Φ → IsConvexMeasureEqPred214 Ψ) ∧ (IsMatrixLinearDvdPred2 Φ → IsMatrixLinearDvdPred2 Ψ) ∧
    ∀ μ μ₀, (∀ x, ∃ c W, ConvexMeasureNs16 μ c W (Φ x) ∧ ConvexMeasureNs16 μ₀ (abs_le_of_sum_lem Φ c) W x) →
      ∀ y, ∃ c W, ConvexMeasureNs16 (μ ∘ π) c W (Ψ y) ∧ ConvexMeasureNs16 (μ₀ ∘ π₀) (abs_le_of_sum_lem Ψ c) W y

def IsTensorLiouvilleEqPred62 : Prop := ∀ (n a : ℕ) (Z₀ Z : MatrixLinearNs2890 n) (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M), IsTensorLiouvilleExistsPred8 a Z₀ Γ₀ →
  IsTensorLiouvilleExistsPred8 a Z Γ → (IsConvexMeasureEqPred214 Φ → IsContDetExistsPred a Γ₀ Γ Φ) ∧
    ∀ Γ₀' Γ', IsTensorLiouvilleExistsPred8 a Z₀ Γ₀' → IsTensorLiouvilleExistsPred8 a Z Γ' → IsContDetExistsPred a Γ₀' Γ' Φ → IsContDetExistsPred a Γ₀ Γ Φ

def IsContExistsPred4 : Prop := ∀ n a : ℕ, TensorLiouvilleStruct46 fun B _ _ _ => ∀ (O : Set B) (Z : B → MatrixLinearNs2890 n) (s : O)
  (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (Γ : ∀ t, (Z t).M → ℂ), Φ s = Homeomorph.refl _ → (∀ t ∈ O, IsTensorLiouvilleExistsPred8 a (Z t) (Γ t)) →
  (∀ x, ∃ (D : Set (E n × B)) (c₀ : ComplexAnalyticNs64 n (Z s).M) (c : ∀ t : O, ComplexAnalyticNs64 n (Z t).M) (φ : E n × B → E n) (F : E n × B → ℂ),
    IsOpen D ∧ D ⊆ c₀.target ×ˢ O ∧ IsDiffMemPred c₀ ∧ (∀ t, IsDiffMemPred (c t)) ∧ ContDiffOn ℝ ∞ φ D ∧ ContinuousOn F D ∧
    x ∈ c₀.source ∧ (c₀ x, s.1) ∈ D ∧ ∀ (t : O) y, (y, t.1) ∈ D → Φ t (c₀.symm y) ∈ (c t).source ∧
      c t (Φ t (c₀.symm y)) = φ (y, t) ∧ detDef_6 a (Γ t) (c t) (φ (y, t)) = F (y, t)) →
    ∀ᶠ t in 𝓝 s.1, ∀ ht : t ∈ O, IsContDetExistsPred a (Γ s) (Γ t) (Φ ⟨t, ht⟩)

def IsTensorLiouvilleMemPred6 : Prop := ∀ (n : ℕ) (Z₀ : MatrixLinearNs2890 n), TensorLiouvilleStruct46 fun B _ _ _ => ∀ (O : Set B) (Z : B → MatrixLinearNs2890 n) Φ μ,
  ConvexMeasureStruct24 O Z Z₀ Φ μ ∅ → (∀ (O' : Set B) (h : O' ⊆ O), IsOpen O' → ConvexMeasureStruct24 O' Z Z₀ (fun t => Φ ⟨t.1, h t.2⟩) μ ∅) ∧
    ∀ (a : ℕ) Γ₀ (Y₀ : MatrixLinearNs2890 n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Γ : ∀ t, (Z t).M → ℂ) (Y : B → MatrixLinearNs2890 n) (π : ∀ t, (Y t).M → (Z t).M) (Ω : ∀ t, (Y t).M → ℂ)
      (Ψ : ∀ t : O, Y₀.M ≃ₜ (Y t).M), AbelianHeightsNs8 a Z₀ Γ₀ Y₀ π₀ Ω₀ → (∀ t ∈ O, AbelianHeightsNs8 a (Z t) (Γ t) (Y t) (π t) (Ω t)) →
      (∀ (t : O) y, π t (Ψ t y) = Φ t (π₀ y)) → ConvexMeasureStruct24 O Y Y₀ Ψ (fun t v => μ t v ∘ π t) ∅

def IsTensorLiouvilleEqPred12 : Prop := IsTensorLiouvilleEqPred48 fun _ _ Z _ Y π _ => ∀ μ, ArtinGaloisNs356 Y (μ ∘ π) → ArtinGaloisNs356 Z μ

variable {N : ℕ} {J : Type}

def IsTensorLiouvillePropPred2 (a e : ℕ) (G : J → MatrixLinearNs2040 N) (γ : Fin N → (Fin a → Fin (n + 1) → Fin N) → MatrixLinearNs2040 N) {Z : MatrixLinearNs2890 n} (ε : Z.M → CoreArithmeticNs1920 N)
    (Γ : Z.M → ℂ) : Prop := ∀ (c : ComplexAnalyticNs64 n Z.M) p x, IsDiffMemPred c → ConvexMeasureNs1122 G ε c p x →
  (∃ l S, eval (p (c x)) (γ l S) ≠ 0) ∧ ∀ l S, detDef_6 a Γ c (c x) * eval (p (c x)) (γ l S) = p (c x) l ^ e *
    ∏ t, (Matrix.of fun i j => (Fin.cons (p (c x)) (derivDef p (c x)) : Fin (n + 1) → E N) i (S t j)).det

def IsIdealExistsPred14 : Prop := ∀ (n N d a e : ℕ) (J : Type) (G : J → MatrixLinearNs2040 N) (Z : MatrixLinearNs2890 n) (ε : Z.M → CoreArithmeticNs1920 N) γ, 0 < a → MatrixLinearNs80 d G Z ε →
  WittSubspaceNs614 n a 0 e (Ideal.span (Set.range G)) γ → ∃ Γ : Z.M → ℂ, IsTensorLiouvilleExistsPred8 a Z Γ ∧ IsTensorLiouvillePropPred2 a e G γ ε Γ

def IsTensorLiouvilleExistsPred22 : Prop := IsTensorLiouvillePropPred6 fun _ _ k _ _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ (O : Set (E k)) (hs : s ∈ O), IsOpen O ∧ O ⊆ U ∧
  ∃ Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M, Φ ⟨s, hs⟩ = Homeomorph.refl _ ∧
    ∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, TensorLiouvilleStruct32 G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D
def IsTensorLiouvilleExistsPred6 : Prop := IsTensorLiouvillePropPred6 fun n _ k d _ _ _ _ U G Z ε => ∀ (s : E k) (O : Set (E k)) Φ, IsOpen O → s ∈ O → O ⊆ U →
  (∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, TensorLiouvilleStruct32 G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D) →
    ∃ μ', ConvexMeasureStruct24 O Z (Z s) Φ μ' ∅ ∧ ∀ t ∈ O, ∀ v μ, IsTensorLiouvilleExistsPred34 (n := n) d (G t) (derivCoeffSumDef d G t v) (ε t) μ → IsConvexMeasureExistsPred22 (μ' t v - μ)

def IsTensorLiouvilleExistsPred32 : Prop := IsTensorLiouvillePropPred6 fun n _ k d a b _ _ U G Z ε => b = 0 → ∀ Γ : ∀ t, (Z t).M → ℂ,
  (∀ t ∈ U, IsTensorLiouvilleExistsPred8 a (Z t) (Γ t)) → ∀ s ∈ U, ∃ O : Set (E k), s ∈ O ∧ O ⊆ U ∧ ∃ Φ μ', ConvexMeasureStruct24 O Z (Z s) Φ μ' ∅ ∧
    (∀ t ∈ O, ∀ v μ, IsTensorLiouvilleExistsPred34 (n := n) d (G t) (derivCoeffSumDef d G t v) (ε t) μ → IsConvexMeasureExistsPred22 (μ' t v - μ)) ∧
      ∀ t : O, IsContDetExistsPred a (Γ s) (Γ t) (Φ t)

def IsEuclidExistsPred2 (n d a : ℕ) (θ : ConvexMeasureNs86 N J) : Prop := ∃ (m : ℕ) (𝒢 : ConvexMeasureNs1070 n (Fin m → ℂ)) (Z Y : (J → MatrixLinearNs2040 N) → MatrixLinearNs2890 n)
  (ε : ∀ G, (Z G).M → CoreArithmeticNs1920 N) (Γ : ∀ G, (Z G).M → ℂ) (π : ∀ G, (Y G).M → (Z G).M) (Ω : ∀ G, (Y G).M → ℂ)
  (K : ∀ G, ArtinGaloisNs80 𝒢 (Y G)), ∀ G, (∃ (Z' : MatrixLinearNs2890 n) (ε' : Z'.M → CoreArithmeticNs1920 N) (Γ' : Z'.M → ℂ), MatrixLinearNs80 d G Z' ε' ∧ IsTensorLiouvilleExistsPred8 a Z' Γ') →
    MatrixLinearNs80 d G (Z G) (ε G) ∧ AbelianHeightsNs8 a (Z G) (Γ G) (Y G) (π G) (Ω G) ∧ ∀ r, (K G).artinGaloisDef_56 = r →
      ∃ (b : Fin r → Completion (K G).S) (ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] ComplexAnalyticStruct16), (K G).P.IsFrame b ∧
        ∀ ξ μ, IsTensorLiouvilleExistsPred34 d G ξ (ε G) μ → θ G ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (suppCoeffDef (matrixLinearDef_1188 b ((K G).sumDef_80 (μ ∘ π G))))

def IsTensorLiouvilleLtPred8 (q : ∀ (_n N _d _a : ℕ) (J : Type) [Fintype J] (h_step_hyp_13814 : ConvexMeasureNs86 N J), Prop) : Prop :=
  ∀ (n N d a : ℕ) (J : Type) [Fintype J] (θ : ConvexMeasureNs86 N J), 0 < a → IsEuclidExistsPred2 n d a θ → q n N d a J θ

def IsTensorLiouvilleExistsPred42 : Prop := ∀ (n N d a : ℕ) (J : Type), ∃ θ : ConvexMeasureNs86 N J, IsEuclidExistsPred2 n d a θ
def IsMatrixExistsPred258 : Prop := IsTensorLiouvilleLtPred8 fun n _ d a _ _ θ => ∀ (k : ℕ) (U : Set (E k)) G, ProjectiveVarieties.ComplexAnalyticStruct8 n d a 0 U G → ∀ s ∈ U,
  ∃ (r : ℕ) (O : Set (E k)) (θ' : E k → E k →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : _), s ∈ O ∧ MatrixStruct64 n r O θ' 𝓗 ∧
    ∀ t ∈ O, ∀ v w, ⟪mvpolyPolyDef_720 d θ G t v, mvpolyPolyDef_720 d θ G t w⟫_ℂ = (r : ℂ)⁻¹ * ⟪suppCoeffDef (θ' t v), suppCoeffDef (θ' t w)⟫_ℂ
def IsTensorLiouvilleExistsPred66 : Prop := IsTensorLiouvilleLtPred8 fun n _ d a _ _ θ => ∃ c, ProjectiveVarieties.ContSuppStruct n d a 0 c θ
def IsTensorLiouvilleEqPred64 : Prop := IsTensorLiouvilleLtPred8 fun n _ d a _ _ θ => IsDerivSumExistsPred n d a 0 θ

structure TensorLiouvilleStruct18 : Prop extends CoreArithmeticNs96 where
  (MatrixLinearNs766 : IsDerivSumIffPred2) (PolynomialRingsNs1846 : IsTensorLiouvilleEventuallyPred8) (PolynomialRingsNs1210 : IsTensorLiouvilleExistsPred14) (PolynomialRingsNs1130 : IsContExistsPred24) (PolynomialRingsNs1896 : IsTensorLiouvilleExistsPred68) (SchemesCurvesNs568 : IsTensorLiouvilleEventuallyPred) (MatrixLinearNs2568 : IsTensorLiouvilleExistsPred46)
  (PolynomialRingsNs2004 : IsDiffDerivInjEventuallyPred2) (MatrixLinearNs150 : CompactStruct) (CoreArithmeticNs1658 : IsTensorLiouvilleEventuallyPred6) (PolynomialRingsNs1272 : IsAnalyticDetIffPred2) (MatrixLinearNs924 : IsCoeffNormExistsPred2) (PolynomialRingsNs804 : matrixLinearDef_1530) (CoreArithmeticNs3034 : IsTensorLiouvilleEqPred4)

structure TensorLiouvilleStruct12 : Prop extends TensorLiouvilleStruct18 where
  (CoreArithmeticNs1616 : IsTensorLiouvilleExistsPred) (CoreArithmeticNs3740 : CoreArithmeticNs3562) (MatrixLinearNs1676 : IsTensorLiouvilleExistsPred26) (PolynomialRingsNs1568 : IsTensorLiouvilleExistsPred58) (MatrixLinearNs2614 : IsTensorLiouvilleEqPred62) (CoreArithmeticNs416 : IsTensorLiouvilleMemPred6) (CoreArithmeticNs3146 : IsTensorLiouvilleEqPred12)
  (MatrixLinearNs1718 : IsIdealExistsPred14) (MatrixLinearNs988 : IsTensorLiouvilleExistsPred32)

structure TensorLiouvilleNs70 : Prop where
  CoreArithmeticNs2152 : PolynomialRingsNs32 → IsDetExistsPred36
  CoreArithmeticNs1616 : PolynomialRingsNs32 → IsDetExistsPred36 → IsTensorLiouvilleExistsPred
  CoreArithmeticNs3740 : PolynomialRingsNs32 → CoreArithmeticNs3562
  MatrixLinearNs1676 : PolynomialRingsNs32 → IsDetExistsPred36 → CoreArithmeticNs3562 → IsTensorLiouvilleExistsPred26
  PolynomialRingsNs1568 : PolynomialRingsNs32 → CoreArithmeticNs3562 → IsTensorLiouvilleExistsPred58
  MatrixLinearNs2614 : PolynomialRingsNs32 → IsDetExistsPred36 → IsTensorLiouvilleEqPred62
  MatrixLinearNs1368 : PolynomialRingsNs32 → IsDetExistsPred36 → IsContExistsPred4
  CoreArithmeticNs416 : PolynomialRingsNs32 → CoreArithmeticNs3562 → IsTensorLiouvilleExistsPred58 → IsTensorLiouvilleMemPred6
  CoreArithmeticNs3146 : PolynomialRingsNs32 → CoreArithmeticNs3562 → IsTensorLiouvilleEqPred12
  MatrixLinearNs1718 : TensorLiouvilleStruct18 → IsIdealExistsPred14
  WittSubspaceNs1126 : TensorLiouvilleStruct18 → IsTensorLiouvilleExistsPred22
  ComplexAnalyticNs164 : TensorLiouvilleStruct18 → IsTensorLiouvilleExistsPred6
  MatrixLinearNs988 : TensorLiouvilleStruct18 → IsIdealExistsPred14 → IsTensorLiouvilleExistsPred22 → IsTensorLiouvilleExistsPred6 → IsTensorLiouvilleEqPred62 → IsContExistsPred4 → IsTensorLiouvilleMemPred6 → IsTensorLiouvilleExistsPred32
  MatrixLinearNs2394 : TensorLiouvilleStruct12 → IsTensorLiouvilleExistsPred42
  CoreArithmeticNs3344 : TensorLiouvilleStruct12 → IsMatrixExistsPred258
  ArtinGaloisNs372 : TensorLiouvilleStruct12 → IsMatrixExistsPred258 → IsTensorLiouvilleExistsPred66
  ArtinGaloisNs472 : TensorLiouvilleStruct12 → IsTensorLiouvilleEqPred64

theorem TensorLiouvilleNs78.tensor_liouville_eq_lem_914 (R : TensorLiouvilleNs78) (o : CoreArithmeticNs96) : TensorLiouvilleStruct18 :=
  have co := R.SchemesCurvesNs568 R.CoreArithmeticNs3034
  have polynomial_rings_eq_lem_1228 := R.MatrixLinearNs2568 R.MatrixLinearNs766 R.PolynomialRingsNs1846 R.PolynomialRingsNs1210 R.PolynomialRingsNs1130 co
  have cl := R.CoreArithmeticNs1658 R.MatrixLinearNs766 R.PolynomialRingsNs1846
  ⟨o, R.MatrixLinearNs766, R.PolynomialRingsNs1846, R.PolynomialRingsNs1210, R.PolynomialRingsNs1130, R.PolynomialRingsNs1896 R.CoreArithmeticNs3034 R.MatrixLinearNs766 R.PolynomialRingsNs1846 R.PolynomialRingsNs1210 R.PolynomialRingsNs1130, co, polynomial_rings_eq_lem_1228, R.PolynomialRingsNs2004, R.MatrixLinearNs150, cl,
    R.PolynomialRingsNs1272 R.MatrixLinearNs766 R.PolynomialRingsNs1846 R.PolynomialRingsNs1210 R.PolynomialRingsNs1130 co polynomial_rings_eq_lem_1228 (R.CoreArithmeticNs560 R.PolynomialRingsNs1846 cl), R.MatrixLinearNs924 R.MatrixLinearNs766 (R.CoreArithmeticNs3178 R.MatrixLinearNs766), R.PolynomialRingsNs804 R.CoreArithmeticNs3034 R.MatrixLinearNs766 R.PolynomialRingsNs1846 R.PolynomialRingsNs1210 R.PolynomialRingsNs1130, R.CoreArithmeticNs3034⟩

theorem TensorLiouvilleNs70.artinGaloisDef_8 (R : TensorLiouvilleNs70) (o : TensorLiouvilleStruct18) (a : ℕ) (ha : 0 < a) : ProjectiveVarieties.MatrixLinearNs206 a 0 := by
  intro N n d J _
  have c : PolynomialRingsNs32 := o.toCoreArithmeticNs96.toCoreArithmeticNs2628.toPolynomialRingsNs32
  have polynomial_rings_lt_lem_158 := R.CoreArithmeticNs2152 c
  have complexAnalyticDef_38 := R.CoreArithmeticNs3740 c
  have core_arithmetic_eq_lem_9966 := R.CoreArithmeticNs416 c complexAnalyticDef_38 (R.PolynomialRingsNs1568 c complexAnalyticDef_38)
  have w : TensorLiouvilleStruct12 := ⟨o, R.CoreArithmeticNs1616 c polynomial_rings_lt_lem_158, complexAnalyticDef_38, R.MatrixLinearNs1676 c polynomial_rings_lt_lem_158 complexAnalyticDef_38, R.PolynomialRingsNs1568 c complexAnalyticDef_38, R.MatrixLinearNs2614 c polynomial_rings_lt_lem_158, core_arithmetic_eq_lem_9966, R.CoreArithmeticNs3146 c complexAnalyticDef_38, R.MatrixLinearNs1718 o,
    R.MatrixLinearNs988 o (R.MatrixLinearNs1718 o) (R.WittSubspaceNs1126 o) (R.ComplexAnalyticNs164 o) (R.MatrixLinearNs2614 c polynomial_rings_lt_lem_158) (R.MatrixLinearNs1368 c polynomial_rings_lt_lem_158) core_arithmetic_eq_lem_9966⟩
  obtain ⟨θ, hθ⟩ := R.MatrixLinearNs2394 w n N d a J
  obtain ⟨κ, hκ⟩ := R.ArtinGaloisNs372 w (R.CoreArithmeticNs3344 w) n N d a J θ ha hθ
  exact ⟨κ, θ, hκ, R.ArtinGaloisNs472 w n N d a J θ ha hθ⟩

end ProjectiveVarieties.CoreArithmeticNs3214
