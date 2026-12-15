import Proofs.AbelianHeights.CoreArithmeticNs1418ContainsSpecialLinear

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.P
open MatrixLinearNs2372 Matrix Complex
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 sumDef_598 matrixLinearDef_320)
variable {g : ℕ}

abbrev MatrixLinearNs774 (g : ℕ) := Fin g → ℂ
def ConvexMeasureDynNs (F : MatrixLinearNs774 g → ℂ) : Prop := ∃ C : ℝ, ∀ u : Fin g → ℝ, ‖F fun i => u i‖ ≤ C * Real.exp (C * ‖u‖)
def matrix_linear_le_lem_2338 (Λ : ℕ) (a b : Fin g → ℝ) (F : MatrixLinearNs774 g → ℂ) (v : complexAnalyticDef_90 g) : ℂ :=
  ∑' n : Fin g → ℤ, let u : MatrixLinearNs774 g := fun j => a j + Λ * n j
    F u * ex (u ⬝ᵥ sym v *ᵥ u / 2 + u ⬝ᵥ fun j => (b j : ℂ))
def sumDef_210 (M : ℕ) (c : MatrixLinearNs1568 g M) (F : MatrixLinearNs774 g → ℂ) (v : complexAnalyticDef_90 g) : ℂ :=
  ex ((∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / (2 * M ^ 2)) *
    matrix_linear_le_lem_2338 1 (fun j => -((c (.inr j) : ℕ) : ℝ) / M) (fun j => ((c (.inl j) : ℕ) : ℝ) / M) F v
def CoreArithmeticNs1748 (M : ℕ) (k : Fin g → ℤ) (c : artinGaloisDef_1040 g → ℕ) (F : MatrixLinearNs774 g → ℂ) (v : complexAnalyticDef_90 g) : ℂ :=
  matrix_linear_le_lem_2338 (M / 2) (fun j => k j - (c (.inr j) % 2 : ℕ) / M) (fun j => (c (.inl j) % 2 : ℕ) / M) F v
structure CombinatoricsGraphNs120 (μ : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ) : Prop where
  add : ∀ F F', ConvexMeasureDynNs F → ConvexMeasureDynNs F' → ∀ v ∈ ArtinGaloisNs2080 g, μ (F + F') v = μ F v + μ F' v
  smul : ∀ (z : ℂ) F v, μ (z • F) v = z * μ F v
  matrix_linear_eq_lem_6810 : ∀ F, ConvexMeasureDynNs F → AnalyticOnNhd ℂ (μ F) (ArtinGaloisNs2080 g)
  deriv_mem_fld : ∀ F, ConvexMeasureDynNs F → ∀ v ∈ ArtinGaloisNs2080 g, ∀ Δ, fderiv ℂ (μ F) v Δ = Real.pi * I * μ (fun u => u ⬝ᵥ sym Δ *ᵥ u * F u) v
  gen : ∀ (w : MatrixLinearNs774 g) (k : ℕ), ∀ v ∈ ArtinGaloisNs2080 g, ∀ x : ℂ, HasDerivAt (fun x => μ (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v)
    (μ (fun u => (u ⬝ᵥ w) ^ (k + 1) * exp (u ⬝ᵥ x • w)) v) x
def complexAnalyticDef_42 (i : Option (Fin g)) : Fin g → ℤ := i.elim 0 fun i => Pi.single i 1
variable (M : ℕ)
def MatrixLinearNs2180 (v : complexAnalyticDef_90 g) : ℂ := CoreArithmeticNs1748 M 0 0 1 v
def complexAnalyticDef_78 (v : complexAnalyticDef_90 g) : ArtinGaloisNs1088 g := of fun i j => CoreArithmeticNs1748 M (complexAnalyticDef_42 (some i)) 0 (fun u => u j) v / CoreArithmeticNs1748 M (complexAnalyticDef_42 (some i)) 0 1 v
def complexAnalyticDef_6 (v : complexAnalyticDef_90 g) : ArtinGaloisNs1088 g := of fun i j => CoreArithmeticNs1748 M 0 0 (fun u => u i * u j) v / MatrixLinearNs2180 M v
def complexAnalyticDef_2 (v : complexAnalyticDef_90 g) : ArtinGaloisNs1088 g := (complexAnalyticDef_78 M v)⁻¹ᵀ * complexAnalyticDef_6 M v * (complexAnalyticDef_78 M v)⁻¹
def matrixLinearDef_900 (k : Fin g → ℤ) (v : complexAnalyticDef_90 g) : ℂ :=
  log (CoreArithmeticNs1748 M k 0 1 v / ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2)) / (2 * Real.pi * I)
def IsSuppAbsLePred (v : complexAnalyticDef_90 g) : complexAnalyticDef_90 g := fun p => matrixLinearDef_900 M (complexAnalyticDef_42 (some p.1.1) + complexAnalyticDef_42 (some p.1.2)) v - matrixLinearDef_900 M (complexAnalyticDef_42 (some p.1.1)) v -
  matrixLinearDef_900 M (complexAnalyticDef_42 (some p.1.2)) v + matrixLinearDef_900 M 0 v
def SchemesCurvesNs400 (v : complexAnalyticDef_90 g) : AbelianHeightsNs14 g ℂ := (fromBlocks 1 (sym v) 0 1 : AbelianHeightsNs14 g ℂ) *
  (fromBlocks 1 0 ((2 * Real.pi * I : ℂ) • complexAnalyticDef_6 M v) 1 : AbelianHeightsNs14 g ℂ) *
  fromBlocks (complexAnalyticDef_78 M v)⁻¹ 0 0 (complexAnalyticDef_78 M v)ᵀ
def matrixDef_688 (p : complexAnalyticDef_106 g) (v : complexAnalyticDef_90 g) : complexAnalyticDef_90 g := mvpolyPolySuppDef_10 ((complexAnalyticDef_78 M v)⁻¹ * sym (Pi.single p 1) * (complexAnalyticDef_78 M v)⁻¹ᵀ)
def matrixDerivDef_4 (v : complexAnalyticDef_90 g) : Matrix (complexAnalyticDef_106 g) (complexAnalyticDef_106 g) ℂ := of fun p k => (matrixDef_688 M p v + fderiv ℂ (IsSuppAbsLePred M) v (matrixDef_688 M p v)) k
def complexAnalyticDef_140 (v : complexAnalyticDef_90 g) (i : Fin g) (u : MatrixLinearNs774 g) : ℂ := (u ᵥ* (complexAnalyticDef_78 M v)⁻¹) i
abbrev MatrixLinearNs996 (g M : ℕ) := MatrixLinearNs1568 g M ⊕ MatrixLinearNs1568 g M × Fin g ⊕ (Option (Fin g) × Option (Fin g)) × MatrixLinearNs1568 g M
def absDef_232 : MatrixLinearNs996 g M → complexAnalyticDef_90 g → ℂ
  | .inl c => fun v => sumDef_210 M c 1 v / MatrixLinearNs2180 M v
  | .inr (.inl (c, i)) => fun v => sumDef_210 M c (complexAnalyticDef_140 M v i) v / MatrixLinearNs2180 M v
  | .inr (.inr (k, c)) => fun v => MatrixLinearNs2180 M v / CoreArithmeticNs1748 M (complexAnalyticDef_42 k.1 + complexAnalyticDef_42 k.2) (fun i => c i) 1 v
def complexAnalyticDef_38 (v : complexAnalyticDef_90 g) (i j : Fin g) (u : MatrixLinearNs774 g) : ℂ := complexAnalyticDef_140 M v i u * complexAnalyticDef_140 M v j u - complexAnalyticDef_2 M v i j
def complexAnalyticDef_128 (v : complexAnalyticDef_90 g) (i j k : Fin g) (u : MatrixLinearNs774 g) : ℂ := complexAnalyticDef_140 M v i u * complexAnalyticDef_140 M v j u * complexAnalyticDef_140 M v k u -
  (complexAnalyticDef_2 M v i j * complexAnalyticDef_140 M v k u + complexAnalyticDef_2 M v i k * complexAnalyticDef_140 M v j u + complexAnalyticDef_2 M v j k * complexAnalyticDef_140 M v i u)
def complexAnalyticDef_66 (v : complexAnalyticDef_90 g) (i j k l : Fin g) (u : MatrixLinearNs774 g) : ℂ := complexAnalyticDef_38 M v i j u * complexAnalyticDef_38 M v k l u -
  (complexAnalyticDef_2 M v i k * complexAnalyticDef_38 M v j l u + complexAnalyticDef_2 M v i l * complexAnalyticDef_38 M v j k u + complexAnalyticDef_2 M v j k * complexAnalyticDef_38 M v i l u + complexAnalyticDef_2 M v j l * complexAnalyticDef_38 M v i k u) -
  (complexAnalyticDef_2 M v i k * complexAnalyticDef_2 M v j l + complexAnalyticDef_2 M v i l * complexAnalyticDef_2 M v j k)
def MatrixLinearNs1324 (g M : ℕ) : Prop := absDef_436 3 (g + 8) ≤ M ∧ 4 ∣ M

def IsConvexLtPred : Prop := ∀ g, (∀ z : ℂ, ConvexMeasureDynNs fun _ : MatrixLinearNs774 g => z) ∧ (∀ w : MatrixLinearNs774 g, ConvexMeasureDynNs (fun u => u ⬝ᵥ w) ∧ ConvexMeasureDynNs fun u => exp (u ⬝ᵥ w)) ∧
  (∀ F F' : MatrixLinearNs774 g → ℂ, ConvexMeasureDynNs F → ConvexMeasureDynNs F' → ConvexMeasureDynNs (F + F') ∧ ConvexMeasureDynNs (F * F')) ∧ ConvexMeasureNs1340 g ⊆ ArtinGaloisNs2080 g ∧ IsOpen (ConvexMeasureNs1340 g) ∧ Convex ℝ (ConvexMeasureNs1340 g) ∧
  (∀ Λ (a b : Fin g → ℝ), 0 < Λ → CombinatoricsGraphNs120 (matrix_linear_le_lem_2338 Λ a b)) ∧ ∀ M (c : MatrixLinearNs1568 g M) (v : complexAnalyticDef_90 g), CombinatoricsGraphNs120 (sumDef_210 M c) ∧
    sumDef_210 M c 1 v = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c ∧ ∀ j, sumDef_210 M c (fun u => u j) v = sumDef_598 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) j
def IsSumExistsPred40 : Prop := ∀ g M (k : Fin g → ℤ) (c : artinGaloisDef_1040 g → ℕ), 0 < M → 2 ∣ M → ∃ z : MatrixLinearNs1568 g M → ℂ,
  (∀ d, z d ≠ 0 → ∀ i, (d i : ℕ) % 2 = c i % 2) ∧ ∀ F, ConvexMeasureDynNs F → ∀ v ∈ ArtinGaloisNs2080 g, CoreArithmeticNs1748 M k c F v = ∑ d, z d * sumDef_210 M d F v
def complexAnalyticDef_58 (z u : MatrixLinearNs774 g) : ℂ := exp (u ⬝ᵥ z)
def IsSumExistsPred62 : Prop := ∀ g M (c : Fin 4 → MatrixLinearNs1568 g M), 0 < M → 2 ∣ M → (∀ i, 2 ∣ ∑ r, (c r i : ℕ)) → ∃ z : (Fin 4 → MatrixLinearNs1568 g M) → ℂ,
  ∀ v ∈ ArtinGaloisNs2080 g, ∀ s t : MatrixLinearNs774 g, sumDef_210 M (c 0) (complexAnalyticDef_58 s) v * sumDef_210 M (c 1) (complexAnalyticDef_58 t) v * sumDef_210 M (c 2) 1 v * sumDef_210 M (c 3) 1 v =
    ∑ d, z d * (sumDef_210 M (d 0) (complexAnalyticDef_58 ((1 / 2 : ℂ) • (s + t))) v * sumDef_210 M (d 1) (complexAnalyticDef_58 ((1 / 2 : ℂ) • (s + t))) v *
      (sumDef_210 M (d 2) (complexAnalyticDef_58 ((1 / 2 : ℂ) • (s - t))) v * sumDef_210 M (d 3) (complexAnalyticDef_58 ((1 / 2 : ℂ) • (s - t))) v))
def TM : Prop := ∀ g (w w' : complexAnalyticDef_90 g → ℝ) (f f' : complexAnalyticDef_90 g → ℂ), (∀ z : ℂ, WittSubspaceNs282 (fun _ : complexAnalyticDef_90 g => ‖z‖) fun _ => z) ∧
  (∀ i j, WittSubspaceNs282 (fun v : complexAnalyticDef_90 g => 3 * polynomial_rings_eq_lem_2 g ^ 2 * polynomialRingsDef_766 v j j ^ 2) fun v => sym v i j) ∧ (WittSubspaceNs282 w f → ((∀ v ∈ ConvexMeasureNs1340 g, w v ≤ w' v) → WittSubspaceNs282 w' f) ∧
    (Set.EqOn f f' (ConvexMeasureNs1340 g) → WittSubspaceNs282 w f') ∧ (WittSubspaceNs282 w' f' → WittSubspaceNs282 (w + w') (f + f') ∧ WittSubspaceNs282 (2 * (w * w')) (f * f')) ∧
    ((∀ v ∈ ConvexMeasureNs1340 g, w v ≤ 1 / 2) → WittSubspaceNs282 2 (fun v => (1 + f v)⁻¹) ∧ WittSubspaceNs282 (2 * w) fun v => log (1 + f v))) ∧
  ∀ D : complexAnalyticDef_90 g → ArtinGaloisNs1088 g, (∀ i j, WittSubspaceNs282 (fun _ => 1 / (polynomial_rings_eq_lem_2 g : ℝ)) fun v => D v i j) →
    (∀ v ∈ ConvexMeasureNs1340 g, (1 + D v).det ≠ 0) ∧ ∀ i j, WittSubspaceNs282 2 fun v => (1 + D v)⁻¹ i j
def IsAbsSumLePred38 : Prop := ∀ g Λ (a b : Fin g → ℝ) (l : List (Fin g)), absDef_436 2 (g + 8) ≤ Λ → (∀ j, |a j| ≤ 3) → l.length ≤ 2 →
  WittSubspaceNs282 (fun v => (l.map fun j => (polynomialRingsDef_766 v j j ^ 2)⁻¹).prod / Λ) fun v => matrix_linear_le_lem_2338 Λ a b (fun u => (l.map fun j => u j - a j).prod) v /
    ex ((fun j => (a j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (a j : ℂ)) / 2 + ∑ j, (a j : ℂ) * b j) - if l = [] then 1 else 0
def IsDetNeZeroPred8 : Prop := ∀ g M, MatrixLinearNs1324 g M → (∀ p, WittSubspaceNs282 (fun _ => 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4) fun v : complexAnalyticDef_90 g => IsSuppAbsLePred M v p) ∧
  (∀ i j, WittSubspaceNs282 (fun _ => 4) fun v : complexAnalyticDef_90 g => (SchemesCurvesNs400 M v * (fromBlocks 1 (-sym (v + IsSuppAbsLePred M v)) 0 1 : AbelianHeightsNs14 g ℂ)) i j) ∧ ∀ v ∈ ConvexMeasureNs1340 g,
    (∀ i j c, CoreArithmeticNs1748 M (complexAnalyticDef_42 i + complexAnalyticDef_42 j) c 1 v ≠ 0) ∧ (complexAnalyticDef_78 M v).det ≠ 0 ∧ (matrixDerivDef_4 M v).det ≠ 0 ∧
    (∀ p, ex (v p + IsSuppAbsLePred M v p) = CoreArithmeticNs1748 M (complexAnalyticDef_42 (some p.1.1) + complexAnalyticDef_42 (some p.1.2)) 0 1 v * MatrixLinearNs2180 M v /
      (CoreArithmeticNs1748 M (complexAnalyticDef_42 (some p.1.1)) 0 1 v * CoreArithmeticNs1748 M (complexAnalyticDef_42 (some p.1.2)) 0 1 v))
def IsComplexAnalyticEqPred14 : Prop := IsConvexLtPred → TM → IsAbsSumLePred38 → IsDetNeZeroPred8
def IsComplexAnalyticEqPred252 : Prop := ∀ g M, MatrixLinearNs1324 g M → ∀ (c : MatrixLinearNs1568 g M) i j k l, CoreArithmeticNs226 (absDef_232 M) 90 (fun v => sumDef_210 M c (complexAnalyticDef_38 M v i j) v / MatrixLinearNs2180 M v) ∧
  CoreArithmeticNs226 (absDef_232 M) 90 (fun v => sumDef_210 M c (complexAnalyticDef_128 M v i j k) v / MatrixLinearNs2180 M v) ∧ CoreArithmeticNs226 (absDef_232 M) 90 fun v => sumDef_210 M c (complexAnalyticDef_66 M v i j k l) v / MatrixLinearNs2180 M v
def IsComplexAnalyticEqPred318 : Prop := IsConvexLtPred → IsSumExistsPred40 → IsSumExistsPred62 → IsDetNeZeroPred8 → IsComplexAnalyticEqPred252
def IsAnalyticDerivExistsPred : Prop := ∀ g M, MatrixLinearNs1324 g M → (∀ a, AnalyticOnNhd ℂ (absDef_232 M a) (ConvexMeasureNs1340 g)) ∧ ∀ p : complexAnalyticDef_106 g,
  (∀ a, CoreArithmeticNs226 (absDef_232 M) 200 fun v => fderiv ℂ (absDef_232 M a) v (matrixDef_688 M p v)) ∧ (∀ k, CoreArithmeticNs226 (absDef_232 M) 200 fun v => matrixDerivDef_4 M v p k) ∧
  ∃ Ω : complexAnalyticDef_90 g → AbelianHeightsNs14 g ℂ, (∀ i j, CoreArithmeticNs226 (absDef_232 M) 200 fun v => Ω v i j) ∧
    ∀ v ∈ ConvexMeasureNs1340 g, ∀ i j, fderiv ℂ (fun u => SchemesCurvesNs400 M u i j) v (matrixDef_688 M p v) = (SchemesCurvesNs400 M v * Ω v) i j
def IsComplexAnalyticEqPred234 : Prop := IsConvexLtPred → IsSumExistsPred40 → IsDetNeZeroPred8 → IsComplexAnalyticEqPred252 → IsAnalyticDerivExistsPred
def IsMvpolyPolyTotDegExistsPred40 : Prop := ∀ g M b, CoreArithmeticNs3170 g M b → ∀ f f' : complexAnalyticDef_90 g → ℂ, CoreArithmeticNs226 (absDef_232 M) b f → CoreArithmeticNs226 (absDef_232 M) b f' → (∀ v ∈ ConvexMeasureNs1340 g, f' v ≠ 0) →
  ∃ P : MvPolynomial (Option (complexAnalyticDef_106 g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ E 1 b ∧
    ∀ v ∈ ConvexMeasureNs1340 g, MvPolynomial.eval (fun o => o.elim (f v / f' v) fun p => ex (v p + IsSuppAbsLePred M v p)) P = 0
def IsComplexAnalyticEqPred176 : Prop := IsConvexLtPred → IsSumExistsPred40 → IsDetNeZeroPred8 → IsMvpolyPolyTotDegExistsPred40
def IsComplexAnalyticEqPred70 : Prop := IsConvexLtPred → IsDetNeZeroPred8 → IsAnalyticDerivExistsPred → IsMvpolyPolyTotDegExistsPred40 → IsAbelianHeightsEqPred984

end CoreArithmeticNs1418.P
