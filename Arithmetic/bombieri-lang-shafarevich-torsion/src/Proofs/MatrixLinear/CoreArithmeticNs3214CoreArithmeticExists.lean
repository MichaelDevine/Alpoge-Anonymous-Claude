import Proofs.TensorLiouville.CoreArithmeticNs3214Det6
import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticEqPart5
import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped InnerProductSpace ContDiff ComplexOrder

namespace ProjectiveVarieties.CoreArithmeticNs3214
open SmoothHypersurfaces.CoreArithmeticNs3214

variable {n m r N : ℕ}

def core_arithmetic_exists_of_log_surj_lem (y : Fin r → E n) : E (r * n) := fun a => y (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
def poly_tot_deg_mem_of_mvpoly_lem (y : E (r * n)) (i : Fin r) : E n := fun j => y (finProdFinEquiv (i, j))

def IsAbsMemPred26 {X : MatrixLinearNs2890 n} {Y : MatrixLinearNs2890 (r * n)} (π : Y.M ≃ₜ (Fin r → X.M)) (c : Fin r → ComplexAnalyticNs64 n X.M) (c' : ComplexAnalyticNs64 (r * n) Y.M) : Prop :=
  c'.source = {y | ∀ i, π y i ∈ (c i).source} ∧ ∀ y ∈ c'.source, c' y = core_arithmetic_exists_of_log_surj_lem fun i => c i (π y i)

structure SumStruct10 (X : MatrixLinearNs2890 n) (Y : MatrixLinearNs2890 (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)) : Prop where
  matrix_linear_mem_lem_1498 : ∀ y, IsAbsMemPred26 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)
  g : ∀ y w, convexMeasureDef_628 (Y.g y) w = ∑ i, convexMeasureDef_628 (X.g (π y i)) (poly_tot_deg_mem_of_mvpoly_lem w i)

def matrixLinearDef_1486 {Z : MatrixLinearNs2890 m} {X : MatrixLinearNs2890 n} (ψ : Z.M → X.M) (c : ComplexAnalyticNs64 m Z.M) (c' : ComplexAnalyticNs64 n X.M) : E m → E n := c' ∘ ψ ∘ c.symm

def IsContDetDerivEventuallyPred2 {Z : MatrixLinearNs2890 (r * n)} {X : MatrixLinearNs2890 n} (ψ : Fin r → Z.M → X.M) (Ω : Z.M → ℂ) : Prop := (∀ i, Continuous (ψ i)) ∧ ∀ z,
  ∃ (c : ComplexAnalyticNs64 (r * n) Z.M) (c' : Fin r → ComplexAnalyticNs64 n X.M) (f : E (r * n) → ℂ), IsDiffMemPred c ∧ z ∈ c.source ∧ IsMatrixLinearEventuallyPred26 f (c z) ∧
    (∀ i, IsDiffMemPred (c' i) ∧ ψ i z ∈ (c' i).source ∧ IsMatrixLinearEventuallyPred26 (matrixLinearDef_1486 (ψ i) c (c' i)) (c z)) ∧
    ∀ᶠ y in 𝓝 (c z), detDef_4 Ω c y = f y * (matrix_linear_eq_lem_128 (fderiv ℝ (fun y => core_arithmetic_exists_of_log_surj_lem fun i => matrixLinearDef_1486 (ψ i) c (c' i) y) y)).det

def IsDerivExistsPred4 {Z : MatrixLinearNs2890 m} {X : MatrixLinearNs2890 n} (ψ : Fin r → Z.M → X.M) (μ : Z.M → E m →L[ℝ] E m) (ν : X.M → E n →L[ℝ] E n) : Prop :=
  IsConvexMeasureExistsPred108 ν ∧ ∃ w : Fin r → Z.M → E n, ∀ z, ∃ c W, ConvexMeasureNs16 μ c W z ∧ ∀ i, ∃ c' W', ConvexMeasureNs16 ν c' W' (ψ i z) ∧
    IsMatrixLinearEventuallyPred26 (fun y => convexMeasureDef_260 c' (matrixLinearDef_1486 (ψ i) c c' y) (w i (c.symm y)) - fderiv ℝ (matrixLinearDef_1486 (ψ i) c c') y (W y) +
      W' (matrixLinearDef_1486 (ψ i) c c' y)) (c z)

def IsMatrixLinearExistsPred646 (Z : MatrixLinearNs2890 n) (g : Z.M → CoreArithmeticNs1920 n) : Prop :=
  (∀ x, (g x).PosDef) ∧ ∀ x : Z.M, ∃ c θ, IsDiffMemPred c ∧ x ∈ c.source ∧ IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 g c) θ (c x)
abbrev MatrixLinearNs2890.linear_recurrence_eq_of_computable_lem (Z : MatrixLinearNs2890 n) (g : Z.M → CoreArithmeticNs1920 n) (h : IsMatrixLinearExistsPred646 Z g) : MatrixLinearNs2890 n := { Z with g := g, pos := h.1, tensorLiouvilleDef_76 := h.2 }

def IsDerivSumEventuallyPred {Z₀ Z : MatrixLinearNs2890 n} (g₀ : Z₀.M → CoreArithmeticNs1920 n) (g : Z.M → CoreArithmeticNs1920 n) (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ η : Z₀.M → E n →L[ℝ] ℂ,
  ∀ x (c₀ : ComplexAnalyticNs64 n Z₀.M) (c : ComplexAnalyticNs64 n Z.M), IsDiffMemPred c₀ → IsDiffMemPred c → x ∈ c₀.source → Φ x ∈ c.source →
    ∃ (val_fld_6330 θ : E n → Fin n → ℂ) (ψ : E n → ℂ), IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 g₀ c₀) val_fld_6330 (c₀ x) ∧ IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 g c) θ (c (Φ x)) ∧
      ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧ convexMeasureDef_870 η c₀ y =
        ∑ j, θ (c (Φ (c₀.symm y))) j • (mvpoly_poly_tot_deg_le_lem_236 j ∘L mvpoly_poly_eq_lem_4 c₀ (abs_le_of_sum_lem Φ c) y) - ∑ j, val_fld_6330 y j • mvpoly_poly_tot_deg_le_lem_236 j + fderiv ℝ ψ y

def IsMatrixLinearEventuallyPred {Z : MatrixLinearNs2890 n} (e : Z.M → CoreArithmeticNs1920 N) (c : ComplexAnalyticNs64 n Z.M) (q : E n → E N) (x : Z.M) : Prop := IsDiffMemPred c ∧ x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), AnalyticAt ℂ q y ∧ q y ≠ 0 ∧ matrix_linear_iff_of_submodule_lem_24 (q y) = e (c.symm y)
def IsMatrixLinearExistsPred230 {Z : MatrixLinearNs2890 n} (e : Z.M → CoreArithmeticNs1920 N) (γ : Z.M → CoreArithmeticNs1920 n) : Prop := (∀ x, (γ x).PosSemidef ∧
    ∀ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c → x ∈ c.source → ∃ q, IsMatrixLinearEventuallyPred e c q x) ∧
  ∀ c q x, IsMatrixLinearEventuallyPred e c q x → convexMeasureDef_610 γ c =ᶠ[𝓝 (c x)] norm_ne_zero_of_deriv_inj_lem q ∧ IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 γ c) (tensorLiouvilleDef_76 q) (c x)

def ArtinGaloisNs80.IsSubmoduleIffPred {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ConvexMeasureNs1070 n V} {Z : MatrixLinearNs2890 n} (K : ArtinGaloisNs80 G Z)
    (b : Fin r → Completion K.S) (l : List (Z.M → E n →L[ℝ] E n)) (Ω : Z.M → ℂ) : Fin r → ℂ :=
  (l.map fun μ => matrixLinearDef_1188 b (K.sumDef_80 μ)).prod *ᵥ co b (K.top Ω)

def IsMatrixLinearExistsPred58 : Prop := ∀ (n r : ℕ) (X : MatrixLinearNs2890 n), ∃ (Y : MatrixLinearNs2890 (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)), SumStruct10 X Y π
def IsMatrixLinearExistsPred218 : Prop := ∀ (n r : ℕ) (X : MatrixLinearNs2890 n) (Y : MatrixLinearNs2890 (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)), SumStruct10 X Y π →
  (∀ c : Fin r → ComplexAnalyticNs64 n X.M, (∃ c', IsAbsMemPred26 π c c') ∧ ∀ c', IsAbsMemPred26 π c c' → (∀ i, IsDiffMemPred (c i)) → IsDiffMemPred c' ∧
    ∀ y ∈ c'.source, ∀ w, toP c' (c' y) w = core_arithmetic_exists_of_log_surj_lem (fun i => toP (c i) (c i (π y i)) (poly_tot_deg_mem_of_mvpoly_lem w i)) ∧
      convexMeasureDef_260 c' (c' y) w = core_arithmetic_exists_of_log_surj_lem fun i => convexMeasureDef_260 (c i) (c i (π y i)) (poly_tot_deg_mem_of_mvpoly_lem w i)) ∧
  ∀ ν : X.M → E n →L[ℝ] E n, ∃ ν' : Y.M → E (r * n) →L[ℝ] E (r * n),
    (∀ (c : Fin r → ComplexAnalyticNs64 n X.M) c' (W : Fin r → E n → E n) y, IsAbsMemPred26 π c c' → (∀ i, ConvexMeasureNs16 ν (c i) (W i) (π y i)) →
      ConvexMeasureNs16 ν' c' (fun z => core_arithmetic_exists_of_log_surj_lem fun i => W i (poly_tot_deg_mem_of_mvpoly_lem z i)) y) ∧
    ∀ a : ℝ, (∀ x w, convexMeasureDef_628 (X.g x) (norm_sum_le_lem (ν x) w) ≤ a ^ 2 * convexMeasureDef_628 (X.g x) w) →
      ∀ y w, convexMeasureDef_628 (Y.g y) (norm_sum_le_lem (ν' y) w) ≤ a ^ 2 * convexMeasureDef_628 (Y.g y) w

def IsContDetDerivEventuallyPred : Prop := ∀ (n : ℕ) (Z X : MatrixLinearNs2890 n) (ψ : Z.M → X.M) (Ω : Z.M → ℂ), Continuous ψ →
  (∀ z, ∃ c c', ∃ f : E n → ℂ, Pair ψ c c' z ∧ IsMatrixLinearEventuallyPred26 (core_arithmetic_eq_lem_236 ψ c c') (c z) ∧ IsMatrixLinearEventuallyPred26 f (c z) ∧
    ∀ᶠ y in 𝓝 (c z), detDef_4 Ω c y = f y * (matrix_linear_eq_lem_128 (fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') y)).det) →
    ∃ F, IsPolynomialRingsEqPred4 ψ F ∧ Ω = fun z => F z * (matrix_linear_eq_lem_128 (matrix_det_prod_eq_lem ψ z)).det

def IsDerivEqPred14 : Prop := ∀ (n : ℕ) (g : E n → CoreArithmeticNs1920 n) (θ : E n → Fin n → ℂ) (τ : E n → E n) (y₀ : E n), IsMatrixLinearEventuallyPred26 τ y₀ →
  IsConvexMeasureEventuallyPred24 g θ (τ y₀) → IsConvexMeasureEventuallyPred24 (fun y => pull (fderiv ℝ τ y) (g (τ y))) (fun y => θ (τ y) ᵥ* matrix_linear_eq_lem_128 (fderiv ℝ τ y)) y₀
def IsContDetEqPred : Prop := ∀ (n : ℕ) (Z X : MatrixLinearNs2890 n) (ψ : Z.M → X.M) (F : Z.M → ℂ), IsPolynomialRingsEqPred4 ψ F →
  (∀ ε > (0 : ℝ), IsMatrixLinearExistsPred646 Z fun z => pull (matrix_det_prod_eq_lem ψ z) (X.g (ψ z)) + (ε : ℂ) • Z.g z) ∧
  Continuous fun q : ℝ × Z.M => (pull (matrix_det_prod_eq_lem ψ q.2) (X.g (ψ q.2)) + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re

def IsContDetIntegralEqPred : Prop := IsArtinGaloisEqPred414 fun n _ _ _ _ G Z K => ∀ (g : Z.M → CoreArithmeticNs1920 n) (h : IsMatrixLinearExistsPred646 Z g) (K' : ArtinGaloisNs80 G (Z.linear_recurrence_eq_of_computable_lem g h)),
  (∀ F : Z.M → ℝ, Continuous F → ∫ x : (Z.linear_recurrence_eq_of_computable_lem g h).M, F x ∂K'.μ = ∫ x, F x * ((g x).det.re / (Z.g x).det.re) ∂K.μ) ∧
  ∀ (r r' : ℕ) (b : Fin r → Completion K.S) (b' : Fin r' → Completion K'.S) (l : List (Z.M → E n →L[ℝ] E n)) (Ω : Z.M → ℂ),
    K.P.IsFrame b → K'.P.IsFrame b' → CoreArithmeticNs54 (n := n) Ω → (∀ μ ∈ l, IsConvexMeasureExistsPred108 μ ∧ ConvexMeasureNs1494 (matrixLinearDef_1188 b K.P.T) (matrixLinearDef_1188 b (K.sumDef_80 μ)) (-2)) →
      matrixNormSumDef (K.IsSubmoduleIffPred b l Ω) ≤ matrixNormSumDef (K'.IsSubmoduleIffPred b' l Ω)

def IsDetExistsPred24 : Prop := IsConvexMeasurePropPred8 fun n _ _ _ _ G => ∃ C ≥ (1 : ℝ), ∀ (Z X : MatrixLinearNs2890 n) (K : ArtinGaloisNs80 G Z) (ψ : Z.M → X.M)
  (F : Z.M → ℂ) (r : ℕ) (b : Fin r → Completion K.S) (l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n))) (a : ℝ),
    IsPolynomialRingsEqPred4 ψ F → K.P.IsFrame b → (∀ q ∈ l, PolynomialRingsNs958 ψ q.1 q.2 ∧ ConvexMeasureNs1494 (matrixLinearDef_1188 b K.P.T) (matrixLinearDef_1188 b (K.sumDef_80 q.1)) (-2) ∧
      ∀ x w, convexMeasureDef_628 (X.g x) (norm_sum_le_lem (q.2 x) w) ≤ a ^ 2 * convexMeasureDef_628 (X.g x) w) →
      matrixNormSumDef (K.IsSubmoduleIffPred b (l.map Prod.fst) fun z => F z * (matrix_linear_eq_lem_128 (matrix_det_prod_eq_lem ψ z)).det) ≤
        C * ((n * a) ^ 2) ^ l.length * matrixNormSumDef (K.IsSubmoduleIffPred b [] fun z => F z * (matrix_linear_eq_lem_128 (matrix_det_prod_eq_lem ψ z)).det)
def IsMatrixLinearExistsPred322 : Prop := ∀ (n r m : ℕ) (G : ConvexMeasureNs1070 (r * n) (Fin m → ℂ)), ∃ C ≥ (0 : ℝ), ∀ (Z : MatrixLinearNs2890 (r * n)) (X : MatrixLinearNs2890 n)
  (K : ArtinGaloisNs80 G Z) (ψ : Fin r → Z.M → X.M) (Ω : Z.M → ℂ) (k : ℕ) (b : Fin k → Completion K.S) (j : ℕ)
  (μ : Fin j → Z.M → E (r * n) →L[ℝ] E (r * n)) (ν : Fin j → X.M → E n →L[ℝ] E n) (a : ℝ), IsContDetDerivEventuallyPred2 ψ Ω → K.P.IsFrame b →
    (∀ i, IsDerivExistsPred4 ψ (μ i) (ν i) ∧ ConvexMeasureNs1494 (matrixLinearDef_1188 b K.P.T) (matrixLinearDef_1188 b (K.sumDef_80 (μ i))) (-2) ∧
      ∀ x w, convexMeasureDef_628 (X.g x) (norm_sum_le_lem (ν i x) w) ≤ a ^ 2 * convexMeasureDef_628 (X.g x) w) →
      matrixNormSumDef (K.IsSubmoduleIffPred b (List.ofFn μ) Ω) ≤ ((C * a) ^ j) ^ 2 * matrixNormSumDef (K.IsSubmoduleIffPred b [] Ω)

def IsDetSumIntegralEqPred : Prop := IsConvexMeasurePropPred18 fun n _ _ _ _ _ Z₀ Z K₀ K Φ => IsMatrixLinearDvdPred2 Φ →
  ∀ (r : ℕ) (γ₀ : Fin r → Z₀.M → CoreArithmeticNs1920 n) (γ : Fin r → Z.M → CoreArithmeticNs1920 n),
  (∀ i, IsDerivSumEventuallyPred (γ₀ i) (γ i) Φ ∧ (∀ x, (γ₀ i x).PosSemidef) ∧ ∀ x, (γ i x).PosSemidef) →
    ∫ x, (∑ i, γ₀ i x).det.re / (Z₀.g x).det.re ∂K₀.μ = ∫ x, (∑ i, γ i x).det.re / (Z.g x).det.re ∂K.μ

def IsMatrixLinearExistsPred596 : Prop := ∀ (n N : ℕ) (Z : MatrixLinearNs2890 n) (e : Z.M → CoreArithmeticNs1920 N), (∀ x, ∃ c q, IsMatrixLinearEventuallyPred e c q x) → ∃ γ, IsMatrixLinearExistsPred230 e γ
def IsMatrixLinearNeZeroPred42 : Prop := ∀ (n N : ℕ) (Z₀ Z : MatrixLinearNs2890 n) (e₀ : Z₀.M → CoreArithmeticNs1920 N) (e : Z.M → CoreArithmeticNs1920 N) γ₀ γ (Φ : Z₀.M ≃ₜ Z.M),
  IsMatrixLinearExistsPred230 e₀ γ₀ → IsMatrixLinearExistsPred230 e γ → IsConvexMeasureEqPred210 Φ → (∀ x, trace (e₀ x * e (Φ x)) ≠ 0) → IsDerivSumEventuallyPred γ₀ γ Φ

def IsMatrixLinearMemPred52 : Prop := IsConvexMeasurePropPred8 fun n _ _ _ _ G => ∀ Z₀ : MatrixLinearNs2890 n, TensorLiouvilleStruct46 fun B _ _ _ => ∀ (O : Set B) (Z : B → MatrixLinearNs2890 n) Φ μ 𝓢,
  ConvexMeasureStruct24 O Z Z₀ Φ μ 𝓢 → ∀ t ∈ O, ∀ (K : ArtinGaloisNs80 G (Z t)) (r : ℕ) (b : Fin r → Completion K.S), K.P.IsFrame b → ∀ v,
    ConvexMeasureNs1494 (matrixLinearDef_1188 b K.P.T) (matrixLinearDef_1188 b (K.sumDef_80 (μ t v))) (-2)
def IsMatrixLinearNeZeroPred32 : Prop := IsMatrixPropPred46 fun _ _ _ _ _ _ O θ 𝓗 => ∀ s ∈ O, ∀ x ∈ 𝓗 s, x s ≠ 0 → ∀ w,
  IsEuclidExpNormEventuallyPred (fun t => matrixNormSumDef (x (s + t • w))) 0 (-(matrixNormSumDef (θ s w *ᵥ x s) / matrixNormSumDef (x s)))

def IsContDetExistsPred2 : Prop := ∀ (n : ℕ) (Z : MatrixLinearNs2890 n) (γ : Z.M → CoreArithmeticNs1920 n),
  (∀ x, ∃ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c ∧ x ∈ c.source ∧ ContinuousAt (convexMeasureDef_610 γ c) (c x)) →
    Continuous fun q : ℝ × Z.M => (γ q.2 + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re

def IsContDerivEventuallyPred : Prop := ∀ (m n N : ℕ) (p : E n → E N) (τ : E m → E n) (q : E m → E N) (y : E m), IsDerivEqZeroPred8 p (τ y) →
  AnalyticAt ℂ q y → (ContinuousAt τ y → q y ≠ 0 → (∀ᶠ z in 𝓝 y, matrix_linear_iff_of_submodule_lem_24 (q z) = matrix_linear_iff_of_submodule_lem_24 (p (τ z))) → AnalyticAt ℂ τ y ∧
      ∃ s : E m → ℂ, AnalyticAt ℂ s y ∧ ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p (τ z)) ∧
    (AnalyticAt ℂ τ y → (∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), q z = a • p (τ z) + fderiv ℂ p (τ z) u) →
      AnalyticAt ℂ (fun z => tensorLiouvilleDef_46 p (fun _ => q z) (τ z)) y)

def IsContMeasurableDetExistsPred : Prop := IsArtinGaloisEqPred414 fun n _ _ _ _ _ Z K => ∀ Ω : Z.M → ℂ, CoreArithmeticNs54 (n := n) Ω →
  Continuous (fun x => ‖Ω x‖ ^ 2 / (Z.g x).det.re) ∧ ∀ (A : ℕ → Set Z.M) (B : ℕ → Set (E n)) (f : ℕ → E n → ℂ),
    (∀ x, ∃ i, x ∈ A i) → (∀ i, MeasurableSet (B i) ∧ ((A i).Nonempty → ∃ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c ∧
      A i = c.source ∩ c ⁻¹' B i ∧ ∀ x ∈ A i, detDef_4 Ω c (c x) = f i (c x))) →
    ENNReal.ofReal (∫ x, ‖Ω x‖ ^ 2 / (Z.g x).det.re ∂K.μ) ≤ ∑' i, ∫⁻ y in B i, ‖f i y‖ₑ ^ 2

def IsHasDerivIffPred : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → MatrixLinearNs2040 N),
  ProjectiveVarieties.ComplexAnalyticStruct8 n d a b U G → ∀ y ∈ U, ∀ x ∈ cone_2 (G y), ∀ v ν, (∀ j, derivSumDef_2 (G y) x ν j + eval x (derivCoeffSumDef d G y v j) = 0) ↔
    ∃ γ : ℂ → E N, HasDerivAt γ ν 0 ∧ γ 0 = x ∧ ∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ cone_2 (G (y + t • v))

def IsMvpolyPolyCompactIffPred : Prop := ∀ (N : ℕ) (J : Type) (G : J → MatrixLinearNs2040 N) (x : E N), (ArtinGaloisNs2186 (gen G) (RingHom.id ℂ) x ↔ x ∈ cone_2 G) ∧
  (x ∈ cone_2 G → ∀ w, w ∈ ProjectiveVarieties.tangent_2 (gen G) (RingHom.id ℂ) x ↔ derivSumDef_2 G x w = 0) ∧ (∀ a : ℂ, a ≠ 0 → matrix_linear_iff_of_submodule_lem_24 (a • x) = matrix_linear_iff_of_submodule_lem_24 x) ∧
  (x ≠ 0 → ContinuousAt matrix_linear_iff_of_submodule_lem_24 x ∧ tensorLiouvilleDef_126 x x ≠ 0 ∧ ∀ z, z ≠ 0 → (matrix_linear_iff_of_submodule_lem_24 x = matrix_linear_iff_of_submodule_lem_24 z → ∃ a : ℂ, a ≠ 0 ∧ z = a • x) ∧
    (trace (matrix_linear_iff_of_submodule_lem_24 x * matrix_linear_iff_of_submodule_lem_24 z) ≠ 0 ↔ tensorLiouvilleDef_126 x z ≠ 0)) ∧
  ∀ d, (∀ j, (G j).IsHomogeneous d) → x ∈ cone_2 G → derivSumDef_2 G x x = 0 ∧
    ∀ a : ℂ, a ≠ 0 → a • x ∈ cone_2 G ∧ ∀ w, derivSumDef_2 G (a • x) w = 0 ↔ derivSumDef_2 G x w = 0

def IsFinrankSubmoduleMatrixEqZeroPred2 : Prop := ∀ (N n r : ℕ) (x : Fin r → E N) (T : Fin r → Submodule ℂ (E N)) (A : Fin r → Fin (r * n) → E N)
  (l : Fin r → Fin N) (S : Fin r → Fin n → Fin N) (u : ℂ) (s : ℝ),
  (∀ i, Module.finrank ℂ (T i) = n + 1 ∧ x i ∈ T i ∧ x i (l i) = 1 ∧ ∀ a, A i a ∈ T i ∧ A i a (l i) = 0) →
  (∀ w : Fin r → Fin (n + 1) → E N, (∀ i, (∀ a, w i a ∈ T i) ∧
      ∀ S' : Fin (n + 1) → Fin N, ‖(Matrix.of fun a b => w i a (S' b)).det‖ ≤ ‖x i‖ ^ (n + 1)) →
    ‖u * ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (l i) (S i) : Fin (n + 1) → _) b)).det‖ ≤ s) →
  ‖u * (Matrix.of fun a b : Fin r × Fin n => A b.1 (finProdFinEquiv a) (S b.1 b.2)).det‖ ^ 2 ≤
    (N : ℝ) ^ ((n + 1) * r) * s ^ 2 * (∑ i, Matrix.of fun a b => tensorLiouvilleDef_162 (x i) (A i a) (A i b)).det.re

def IsMatrixLinearExistsPred590 : Prop := IsTensorLiouvillePropPred6 fun n _ k d _ _ _ _ U G Z ε => ∀ (s : E k) (O : Set (E k)) Φ, IsOpen O → s ∈ O → O ⊆ U →
  (∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, TensorLiouvilleStruct32 G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D) →
    ∃ μ', (∀ D c₀ c φ P, TensorLiouvilleStruct32 G O Z ε s Φ D c₀ c φ P → MatrixLinearNs82 O Z (Z s) Φ μ' ∅ D c₀ c φ) ∧ (∀ t, IsMatrixLinearDvdPred2 (Φ t)) ∧
      ∀ t ∈ O, ∀ v μ, IsTensorLiouvilleExistsPred34 (n := n) d (G t) (derivCoeffSumDef d G t v) (ε t) μ → IsConvexMeasureExistsPred22 (μ' t v - μ)

structure MatrixLinearStruct34 : Prop extends TensorLiouvilleStruct18 where
  (CoreArithmeticNs2690 : IsMatrixLinearExistsPred322) (MatrixLinearNs1064 : IsDetSumIntegralEqPred) (CoreArithmeticNs2360 : IsMatrixLinearExistsPred596) (CoreArithmeticNs2148 : IsMatrixLinearNeZeroPred42) (val_fld_1124 : IsMatrixLinearMemPred52) (TensorLiouvilleNs174 : IsMatrixLinearNeZeroPred32) (CoreArithmeticNs2634 : IsContDetExistsPred2)
  (CoreArithmeticNs1150 : IsContDerivEventuallyPred) (ConvexMeasureNs2168 : IsContMeasurableDetExistsPred) (PolynomialRingsNs1766 : IsHasDerivIffPred) (MatrixLinearNs1394 : IsMvpolyPolyCompactIffPred) (TensorLiouvilleNs110 : IsFinrankSubmoduleMatrixEqZeroPred2) (val_fld_1760 : IsMatrixLinearExistsPred590) (WittSubspaceNs1126 : IsTensorLiouvilleExistsPred22)

structure MatrixLinearNs2010 : Prop where
  CoreArithmeticNs1878 : PolynomialRingsNs32 → IsMatrixLinearExistsPred58
  IsValProdExistsPred : PolynomialRingsNs32 → IsMatrixLinearExistsPred218
  CoreArithmeticNs3668 : PolynomialRingsNs32 → IsTensorLiouvilleEqPred4 → IsContDetDerivEventuallyPred
  CoreArithmeticNs1234 : PolynomialRingsNs260 → IsDerivEqPred14
  MatrixLinearNs2578 : PolynomialRingsNs32 → IsMatrixLinearEqPred1522 → IsDerivEqPred14 → IsContDetExistsPred2 → IsContDetEqPred
  PolynomialRingsNs220 : CoreArithmeticNs2628 → IsContDetExistsPred2 → IsContDetIntegralEqPred
  ConvexMeasureNs988 : CoreArithmeticNs2628 → IsMatrixLinearEqPred1522 → IsMatrixLinearExistsPred72 → IsContDetEqPred → IsContDetIntegralEqPred → IsDetExistsPred24
  CoreArithmeticNs2690 : PolynomialRingsNs32 → IsMatrixLinearEqPred1522 → IsMatrixLinearExistsPred58 → IsMatrixLinearExistsPred218 → IsContDetDerivEventuallyPred → IsDetExistsPred24 → IsMatrixLinearExistsPred322
  MatrixLinearNs1064 : CoreArithmeticNs2628 → IsMatrixLinearEqPred1008 → IsContDetIntegralEqPred → IsContDetExistsPred2 → IsDetSumIntegralEqPred
  CoreArithmeticNs2360 : TensorLiouvilleStruct18 → IsMvpolyPolyCompactIffPred → IsMatrixLinearExistsPred596
  CoreArithmeticNs2148 : TensorLiouvilleStruct18 → IsMvpolyPolyCompactIffPred → IsMatrixLinearNeZeroPred42
  val_fld_1124 : CoreArithmeticNs2628 → IsContEqPred2 → IsConvexMeasureMemPred6 → IsMatrixAbsExistsPred2 → IsMatrixLinearMemPred52
  TensorLiouvilleNs174 : LinIndepSubmoduleMatrixStruct2 → IsMatrixDetExpEventuallyPred → IsMatrixLinearNeZeroPred32
  CoreArithmeticNs2634 : PolynomialRingsNs32 → IsContDetExistsPred2
  CoreArithmeticNs1150 : IsDerivSumIffPred2 → IsMvpolyPolyCompactIffPred → IsContDerivEventuallyPred
  ConvexMeasureNs2168 : PolynomialRingsNs32 → IsContMeasurableDetExistsPred
  PolynomialRingsNs1766 : IsTensorLiouvilleExistsPred14 → IsMvpolyPolyCompactIffPred → IsHasDerivIffPred
  MatrixLinearNs1394 : IsMvpolyPolyCompactIffPred
  TensorLiouvilleNs110 : LinIndepSubmoduleMatrixStruct2 → IsFinrankSubmoduleMatrixEqZeroPred2
  val_fld_1760 : TensorLiouvilleStruct18 → IsMatrixLinearExistsPred590

theorem MatrixLinearNs2010.core_arithmetic_eq_zero_lem_8 (R : MatrixLinearNs2010) (o : TensorLiouvilleStruct18) (core_arithmetic_eq_lem_3926 : IsMatrixLinearEqPred1522) (ol : IsMatrixLinearExistsPred72) (matrix_linear_eventually_lem_124 : IsMatrixLinearEqPred1008) (polynomial_rings_eq_of_matrix_lem_166 : IsContEqPred2)
    (finrankDef_12 : IsConvexMeasureMemPred6) (core_arithmetic_eq_lem_10620 : IsMatrixDetExpEventuallyPred) (artin_galois_iff_lem_86 : IsTensorLiouvilleExistsPred22) : MatrixLinearStruct34 :=
  have h : CoreArithmeticNs2628 := o.toCoreArithmeticNs96.toCoreArithmeticNs2628
  have c : PolynomialRingsNs32 := h.toPolynomialRingsNs32
  have h_eq_hyp_6822 := R.CoreArithmeticNs2634 c
  have core_arithmetic_eq_lem_8902 := R.PolynomialRingsNs220 h h_eq_hyp_6822
  ⟨o, R.CoreArithmeticNs2690 c core_arithmetic_eq_lem_3926 (R.CoreArithmeticNs1878 c) (R.IsValProdExistsPred c) (R.CoreArithmeticNs3668 c o.CoreArithmeticNs3034) (R.ConvexMeasureNs988 h core_arithmetic_eq_lem_3926 ol (R.MatrixLinearNs2578 c core_arithmetic_eq_lem_3926 (R.CoreArithmeticNs1234 c.toPolynomialRingsNs260) h_eq_hyp_6822) core_arithmetic_eq_lem_8902), R.MatrixLinearNs1064 h matrix_linear_eventually_lem_124 core_arithmetic_eq_lem_8902 h_eq_hyp_6822,
    R.CoreArithmeticNs2360 o R.MatrixLinearNs1394, R.CoreArithmeticNs2148 o R.MatrixLinearNs1394, R.val_fld_1124 h polynomial_rings_eq_of_matrix_lem_166 finrankDef_12 o.CoreArithmeticNs370, R.TensorLiouvilleNs174 o.MatrixLinearNs328 core_arithmetic_eq_lem_10620, h_eq_hyp_6822, R.CoreArithmeticNs1150 o.MatrixLinearNs766 R.MatrixLinearNs1394, R.ConvexMeasureNs2168 c, R.PolynomialRingsNs1766 o.PolynomialRingsNs1210 R.MatrixLinearNs1394,
    R.MatrixLinearNs1394, R.TensorLiouvilleNs110 o.MatrixLinearNs328, R.val_fld_1760 o, artin_galois_iff_lem_86⟩

end ProjectiveVarieties.CoreArithmeticNs3214
