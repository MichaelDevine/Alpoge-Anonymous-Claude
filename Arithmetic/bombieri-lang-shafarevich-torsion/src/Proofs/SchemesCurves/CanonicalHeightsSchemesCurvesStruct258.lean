import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.MatrixLinear.PolyCoreArithmeticNs186
import Proofs.SchemesCurves.TorsionPointsMatrixLinearNs1734
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights
open CategoryTheory AlgebraicGeometry ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Module
open Fintype (card)
open Arithmetic2.AbelianHeights (AbelianVariety)
section
variable {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G] (e : Q →+* ℂ) (Λ : AddSubgroup (Fin g → ℂ))
  (u : AddSubgroup ((Fin g → ℂ) × G)) (H : Matrix (Fin g) (Fin g) ℂ)
structure SchemesCurvesStruct258 (ϑ : (Fin g → ℂ) → I → ℂ) (y : G → I → Q) : Prop where
  base : Base Λ u
  matrix_linear_eq_zero_of_norm_lem_2 : MatrixLinearNs948 Λ H ϑ
  ne : ∀ z, ϑ z ≠ 0
  val : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)
  inj : ∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ
  all : ∀ z (c : ℂ) η, ϑ z = c • (e ∘ η) → ∃ a, (z, a) ∈ u
def AbelianHeightsNs16 (Γ : Set G) : Prop := ∀ N : Matrix (Fin g) (Fin g) ℂ, (∀ l ∈ Λ, N *ᵥ l ∈ Λ) → ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → ∃ a' ∈ Γ, (N *ᵥ z, a') ∈ u
structure MatrixLinearNs2108 (W : Matrix (Fin g) (Fin g) ℂ) (ρ : G →+ IsMvpolyPolyComputableExistsPred g) : Prop where
  sg : MatrixLinearNs1282 W
  polynomial_rings_ne_zero_of_matrix_abs_lem : ∀ a, convex_measure_exists_lem_240 W a ∈ Λ ↔ a ∈ CoreArithmeticNs1946 g
  matrixLinearDef_1292 : ∀ a t, (convex_measure_exists_lem_240 W a, t) ∈ u ↔ ρ t = a
  form : ∀ a b, (coreArithmeticDef_20 H (convex_measure_exists_lem_240 W a) (convex_measure_exists_lem_240 W b)).im = 16 * sym a b
def IsDiffMatrixExistsPred6 (ϑ : (Fin g → ℂ) → I → ℂ) : Prop := ∀ f : (Fin g → ℂ) → ℂ, Differentiable ℂ f →
  (∀ l ∈ Λ, ∀ z, f (z + l) = Complex.exp (Real.pi * (coreArithmeticDef_20 H z l + coreArithmeticDef_20 H l l / 2)) * f z) → ∃ c : I → ℂ, ∀ z, f z = c ⬝ᵥ ϑ z
end
def IsMatrixLinearEqPred1128 (P : ∀ {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G], (Q →+* ℂ) → AddSubgroup (Fin g → ℂ) →
    AddSubgroup ((Fin g → ℂ) × G) → Matrix (Fin g) (Fin g) ℂ → ((Fin g → ℂ) → I → ℂ) → (G → I → Q) → Prop) : Prop :=
  ∀ (g : ℕ) (I G : Type) [Fintype I] [AddCommGroup G] e Λ (u : AddSubgroup ((Fin g → ℂ) × G)) H ϑ (y : G → I → Q),
    SchemesCurvesStruct258 e Λ u H ϑ y → P e Λ u H ϑ y

def IsSchemesCurvesExistsPred46 : Prop := IsSubmoduleLtPred2 fun e W _ _ => ∀ (T : Type) [AddCommGroup T] x τ ρ, PolynomialRingsNs1702 (T := T) e W x τ ρ →
  ∃ Λ u H ϑ, SchemesCurvesStruct258 e Λ u H ϑ x ∧ MatrixLinearNs2108 Λ u H W ρ ∧ IsDiffMatrixExistsPred6 Λ H ϑ
def IsMvpolyPolyMatrixEventuallyPred : Prop := IsMatrixLinearEqPred1128 fun {g _ G} _ _ _ _ _ _ _ y => (∀ R, 2 * g ≤ R → IsNcardAbsEqZeroPred y R) ∧ {a : G | 2 • a = 0}.encard = (4 ^ g : ℕ)
def IsMatrixLinearExistsPred482 : Prop := IsMatrixLinearEqPred658 fun x _ _ => ∃ J : Matrix _ _ Q, (∀ a, ConvexMeasureNs1122 (x (-a)) (J *ᵥ x a)) ∧ ∀ a, 2 • a = 0 → J *ᵥ x a = x a
def IsSchemesCurvesExistsPred78 : Prop := ∀ (k : ArtinGaloisNs220) [NumberField k] (ι G : Type) [Fintype ι] [AddCommGroup G] (x : G → ι → Q) L, MatrixLinearStruct4 x L → (∀ i, ArtinGaloisNs846 k (L i)) →
  (∀ a b, ConvexMeasureNs1122 (x a) (x b) → a = b) → (∀ y ≠ 0, (∀ P, PolynomialRingsNs2168 x P → P.eval y = 0) → ∃ a, ConvexMeasureNs1122 y (x a)) →
  (∀ P P', PolynomialRingsNs2168 x (P * P') → PolynomialRingsNs2168 x P ∨ PolynomialRingsNs2168 x P') → (∀ (γ : Q ≃ₐ[k] Q) a, ∃ a', ConvexMeasureNs1122 (x a') (γ ∘ x a)) →
    ∃ (A : AbelianVariety k) (c : AbelianHeightsNs2 A (card ι)) (θ : CoreArithmeticNs1034 A ≃+ G) (σ : Fin (card ι) ≃ ι),
      (∀ y, SchemesCurvesNs954 c y → ∀ P, ConvexMeasureNs1122 (y P) (x (θ P) ∘ σ)) ∧ (∀ a, ArtinGaloisNs2824 k (x a) → ∃ P, θ (up A P) = a) ∧ ∀ S : Set (WittSubspaceNs42 A),
        (∀ b, b ∈ core_arithmetic_eq_lem_154 x (θ '' (up A '' S))) → ∀ O : A.toOver.left.Opens, Nonempty O → ∃ P ∈ S, IsSumExistsPred2 P O
def IsArtinGaloisExistsPred68 : Prop := IsPolynomialRingsPropPred60 fun _ _ _ x _ => ∀ e, ∃ (g : ℕ) (Λ : AddSubgroup (Fin g → ℂ)) (u H ϑ : _), SchemesCurvesStruct258 e Λ u H ϑ x
def IsArtinGaloisExistsPred568 : Prop := IsMatrixLinearEqPred1128 fun {g _ G} _ _ e Λ u _ _ y => IsMatrixLinearEqPred1128 fun {g' _ G'} _ _ e' Λ' u' _ _ y' => e' = e →
  ∃ (Λ₂ : AddSubgroup (Fin (g + g') → ℂ)) (tensorLiouvilleDef_56 : AddSubgroup (_ × (G × G'))) (H₂ : _), Base Λ₂ tensorLiouvilleDef_56 ∧
    (WittSubspaceNs1120 e Λ₂ tensorLiouvilleDef_56 H₂ fun p => sum_iff_lem_44 (y p.1) (y' p.2)) ∧ ∀ z z', (Fin.append z z' ∈ Λ₂ ↔ z ∈ Λ ∧ z' ∈ Λ') ∧
      ∀ p, (Fin.append z z', p) ∈ tensorLiouvilleDef_56 ↔ (z, p.1) ∈ u ∧ (z', p.2) ∈ u'
def IsMatrixExistsPred80 : Prop := (IsMatrixLinearEqPred1128 fun {_ _ G} _ _ e Λ u _ _ _ => IsMatrixLinearEqPred1128 fun {_ _ G'} _ _ e' Λ' u' H' _ y' => e' = e → ∀ N : Matrix _ _ ℂ,
    (∀ l ∈ Λ, N *ᵥ l ∈ Λ') → ∃ f : G →+ G', (∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u') ∧ WittSubspaceNs1120 e Λ u (Nᴴ * H' * N) (y' ∘ f)) ∧
  IsPolynomialRingsEqPred1150 fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' (y : G → I → Q) (y' : G → I' → Q), WittSubspaceNs1120 e Λ u H y →
    WittSubspaceNs1120 e Λ u H' y' → (WittSubspaceNs1120 e Λ u (H + H') fun a => sum_iff_lem_44 (y a) (y' a)) ∧ (H = H' → coeff_sum_mem_lem_80 (ht ∘ y) = coeff_sum_mem_lem_80 (ht ∘ y')) ∧
      ∀ a, coeff_sum_mem_lem_80 (ht ∘ fun a => sum_iff_lem_44 (y a) (y' a)) a = coeff_sum_mem_lem_80 (ht ∘ y) a + coeff_sum_mem_lem_80 (ht ∘ y') a
def IsMatrixExistsPred116 : Prop := IsMatrixLinearEqPred1128 fun {g _ G} _ _ e Λ u _ _ x => ∀ L (s : Q ≃+* Q) g' (Λ' : AddSubgroup (Fin g' → ℂ)) u' H' h_step_hyp_49074 (Γ : AddSubgroup G),
  MatrixLinearStruct4 x L → (SchemesCurvesStruct258 e Λ' u' H' h_step_hyp_49074 fun a => s ∘ x a) → (∀ b, b ∈ core_arithmetic_eq_lem_154 x Γ) → CoreArithmeticNs1236 x s Γ → ∃ N : Matrix (Fin g') (Fin g) ℂ,
    (∀ l ∈ Λ, N *ᵥ l ∈ Λ') ∧ ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → (N *ᵥ z, a) ∈ u'
def IsAbsEqZeroPred20 : Prop := IsMatrixLinearEqPred1128 fun {_ _ G} _ _ e Λ u H _ x => ∀ W ρ (I' : Type) [Fintype I'] H' (z : G → I' → Q) (Γ : AddSubgroup G),
  MatrixLinearNs2108 Λ u H W ρ → WittSubspaceNs1120 e Λ u H' z → (∀ b, b ∈ core_arithmetic_eq_lem_154 x Γ) → AbelianHeightsNs16 Λ u Γ → {a ∈ Γ | coeff_sum_mem_lem_80 (ht ∘ x) a = 0}.Finite →
  (∀ a ∈ Γ, coeff_sum_mem_lem_80 (ht ∘ z) a = coeff_sum_mem_lem_80 (ht ∘ x) a) → H' = H
def IsAbsEqZeroPred12 : Prop := IsPolynomialRingsPropPred60 fun k _ _ x _ => {a | ArtinGaloisNs2824 k (x a) ∧ coeff_sum_mem_lem_80 (ht ∘ x) a = 0}.Finite
def CardStruct2 : Prop := IsPolynomialRingsPropPred60 fun {ι T _} _ _ _ k _ _ x _ => ∀ e g (Λ : AddSubgroup (Fin g → ℂ)) u H ϑ W ρ (J : Matrix ι ι Q) (Γ : AddSubgroup T) s,
  SchemesCurvesStruct258 e Λ u H ϑ x → MatrixLinearNs2108 Λ u H W ρ → IsDiffMatrixExistsPred6 Λ H ϑ → (∀ a, ConvexMeasureNs1122 (x (-a)) (J *ᵥ x a)) → (∀ a, 2 • a = 0 → J *ᵥ x a = x a) →
  (∀ a ∈ Γ, ArtinGaloisNs2824 k (x a)) → (∀ b, b ∈ core_arithmetic_eq_lem_154 x Γ) → AbelianHeightsNs16 Λ u Γ → CoreArithmeticNs1236 x s Γ → IsMatrixExistsPred32 x s Γ
def IsFinrankAbsNeZeroPred : Prop := IsMatrixLinearEqPred320 fun {K _ A _ c} s => A.dim ≠ 0 → ∀ t : ℝ, CoreArithmeticNs18 {P | c.abelianHeightsDef_12 P ≤ t} →
  1 ≤ (2 * finrank ℚ K) ^ ack 11 A.dim * t ∧ ArtinGaloisNs2104 (polynomialRingsDef_1212 4 s.ε s.θ) ((2 * finrank ℚ K) ^ ack 11 A.dim * t)

def IsMatrixLinearEqPred1916 : Prop := IsSubmoduleLtPred2 fun {h} _ W ε θ => ∀ k : ArtinGaloisNs220, FiniteDimensional ℚ k → (ConvexMeasureSitesNs k ε θ fun _ _ _ => True) →
  ∀ U : Submodule ℂ (Fin h → ℂ), (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ convex_measure_exists_lem_240 W '' CoreArithmeticNs1946 h : Set _)) → ∃ (n C : ℕ) (y : MatrixLinearNs2280 h h) (N : Matrix _ _ ℂ),
    0 < n ∧ n ≤ (2 * finrank ℚ k) ^ ack 7 h ∧ CoreArithmeticNs930 W W C y ∧ (∀ l ∈ MatrixLinearNs2444 _, y l ∈ MatrixLinearNs2444 _) ∧ (∀ a, convex_measure_exists_lem_240 W (linear_recurrence_eq_of_computable_lem (y a)) = N *ᵥ convex_measure_exists_lem_240 W (linear_recurrence_eq_of_computable_lem a)) ∧
      (∀ z ∈ U, N *ᵥ z = 0) ∧ ∀ z, N *ᵥ z - n • z ∈ U
def IsFinrankNcardAbsLePred8 : Prop := TorsionPoints.PolynomialRingsNs24 → IsPolynomialRingsPropPred60 fun k R _ x _ => IsNcardAbsEqZeroPred x R →
  {a | ArtinGaloisNs2824 k (x a) ∧ IsOfFinAddOrder a}.encard ≤ ((2 * finrank ℚ k) ^ ack 7 R : ℕ)
def IsFinrankExistsPred6 : Prop := TorsionPoints.PolynomialRingsNs24 → IsArtinGaloisIffPred72 fun {K _ A _ _} s _ _ x _ ρ => A.dim ≠ 0 → ∀ ψ ∈ s.Hom, ∀ f C, CoreArithmeticNs146 s ρ ψ f → CoreArithmeticNs930 s.X.Ω s.W C ψ →
  ∀ P : WittSubspaceNs42 A, ∃ n : ℕ, 0 < n ∧ n ≤ (2 * finrank ℚ K) ^ ack 10 A.dim ∧ ∀ p q, PolynomialRingsNs2168 (fun m : ℤ => x (m • n • f (up A P))) (p * q) →
    PolynomialRingsNs2168 (fun m : ℤ => x (m • n • f (up A P))) p ∨ PolynomialRingsNs2168 (fun m : ℤ => x (m • n • f (up A P))) q
def IsFinrankNcardAbsLePred2 : Prop := TorsionPoints.PolynomialRingsNs24 → ConvexMeasureNs106 fun {K _ A _} c =>
  {P | ((2 * finrank ℚ K) ^ ack 13 A.dim : ℕ) * c.abelianHeightsDef_12 P ≤ 1}.encard ≤ ((2 * finrank ℚ K) ^ ack 13 A.dim : ℕ)
def IsSchemesCurvesLePred18 : Prop := ∀ g, (0 < g → 9 * (1 + absDef_436 1 g) * (ack 8 (ack 5 g) + ack 7 (8 * g)) ≤ ack 10 g ∧
  9 * (1 + absDef_436 1 g) * (ack 11 (8 * g) + ack 10 g) ≤ ack 13 g ∧ 9 * absDef_436 9 g * ack 7 (absDef_436 9 g) ≤ ack 8 g) ∧
    ∀ d, 0 < d → 4 * ((2 * d) ^ ack 13 g) ^ 3 + ack 31 g * (2 * d) ^ ack 13 g ≤ (2 * d) ^ ack 32 g

end CanonicalHeights
