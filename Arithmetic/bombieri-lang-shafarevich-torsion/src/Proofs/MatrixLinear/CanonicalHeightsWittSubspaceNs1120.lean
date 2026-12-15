import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.WittSubspace.TAbsExists308
import Proofs.CoreArithmetic.CoreArithmeticNs2796SchemesCurvesEq
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights
open ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Module
open scoped ComplexOrder
section
variable {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G]
structure WittSubspaceNs1120 (e : Q →+* ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) (H : Matrix (Fin g) (Fin g) ℂ)
    (y : G → I → Q) : Prop where
  ex : ∃ ϑ, MatrixLinearNs948 Λ H ϑ ∧ (∀ z, ϑ z ≠ 0) ∧ ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)
structure Base (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) : Prop where
  polynomial_rings_ne_zero_of_matrix_abs_lem : AbelianHeightsNs22 Λ
  matrix_linear_iff_of_submodule_lem_24 : ∃ (n : ℕ) (Λ' : _) (f : _ → Fin n → ℂ), Λ ≤ Λ' ∧ WittSubspaceNs580 (RingHom.id ℂ) Λ' f
  combinatorics_graph_eq_lem_462 : ∀ a, ∃ z, (z, a) ∈ u
  ker : (∀ z, (z, 0) ∈ u ↔ z ∈ Λ) ∧ ∀ a, (0, a) ∈ u → a = 0
  tor : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, (z, a) ∈ u
def MatrixLinearNs2330 {I' : Type} (y : G → I → Q) (y' : G → I' → Q) : Prop := ∀ η ≠ 0, ∀ η' ≠ 0,
  (∀ P : MvPolynomial (I ⊕ I') Q, (∀ a (n : ℕ) (c c' : Q), n ≠ 0 → n • a = 0 → P.eval (Sum.elim (c • y a) (c' • y' a)) = 0) →
    P.eval (Sum.elim η η') = 0) ↔ ∃ a, ConvexMeasureNs1122 η (y a) ∧ ConvexMeasureNs1122 η' (y' a)
end
def IsPolynomialRingsEqPred1150 (P : ∀ {g : ℕ} {G : Type} [AddCommGroup G], (Q →+* ℂ) → AddSubgroup (Fin g → ℂ) → AddSubgroup ((Fin g → ℂ) × G) → Prop) :
    Prop := ∀ (g : ℕ) (G : Type) [AddCommGroup G] e Λ (u : AddSubgroup ((Fin g → ℂ) × G)), Base Λ u → P e Λ u

def IsMatrixLinearLePred106 : Prop := ∀ g, 0 < g → 9 * (1 + absDef_436 1 g) * (absDef_436 5 (ack 5 g) + ack 7 (8 * g)) ≤ ack 8 g ∧ 9 * ack 6 (g + 9) ^ 2 ≤ ack 7 g ∧
  ∀ d, 17 * ack 8 (ack 5 g + absDef_436 1 g * d) ≤ ack 11 (g + d)
def IsMatrixLinearEqPred1446 : Prop := ∀ (E I I' J : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype I] [Fintype I']
  [Fintype J] (e : Q →+* ℂ) (α : E → I → ℂ) (β : E → I' → ℂ) (f : E → J → ℂ) (C : Set E), Differentiable ℂ α → Differentiable ℂ β →
  (∀ z, α z ≠ 0 ∧ β z ≠ 0) → Cone Set.univ f → IsCompact C →
  (∀ z, ∃ w ∈ C, ∃ c c' : ℂ, α z = c • α w ∧ β z = c • β w ∧ f z = c' • f w) →
    ∃ B : ℝ, ∀ z a b (s t : ℂ), α z = s • (e ∘ a) → β z = t • (e ∘ b) → |ht a - ht b| ≤ B
def IsAbsExistsPred30 : Prop := IsPolynomialRingsEqPred1150 fun {_ G} _ e Λ u => ∀ (I : Type) [Fintype I] H (y : G → I → Q), WittSubspaceNs1120 e Λ u H y →
  CoreArithmeticNs2110 (ht ∘ y) ∧ ∃ C, ∀ a, |ht (y a) + ht (y (-a)) - 2 * coeff_sum_mem_lem_80 (ht ∘ y) a| ≤ C
def IsMatrixLinearLePred78 : Prop := IsPolynomialRingsEqPred1150 fun {_ G} _ e Λ u => ∀ (I₁ I₂ I : Type) [Fintype I₁] [Fintype I₂] [Fintype I] H₁ H₂ H (y₁ : G → I₁ → Q)
  (y₂ : G → I₂ → Q) (y : G → I → Q) (j k : ℕ), WittSubspaceNs1120 e Λ u H₁ y₁ → WittSubspaceNs1120 e Λ u H₂ y₂ → WittSubspaceNs1120 e Λ u H y → j • H₁ + H₂ = k • H →
    ∀ a, j * coeff_sum_mem_lem_80 (ht ∘ y₁) a ≤ k * coeff_sum_mem_lem_80 (ht ∘ y) a
def IsMatrixLinearExistsPred392 : Prop := IsPolynomialRingsEqPred1150 fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' ϑ (y : G → I → Q) (y' : G → I' → Q),
  MatrixLinearNs948 Λ H ϑ → (∀ z, ϑ z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) →
  (∀ z (c : ℂ) η, ϑ z = c • (e ∘ η) → ∃ a, (z, a) ∈ u) → WittSubspaceNs1120 e Λ u H' y' → MatrixLinearNs2330 y y'
def MatrixStruct44 : Prop := ∀ (G I I' : Type) [AddCommGroup G] [Fintype I] [Fintype I'] (y : G → I → Q) (z : G → I' → Q) (s : Q ≃+* Q)
  (ρ : G ≃+ G), (∀ a, y a ≠ 0 ∧ z a ≠ 0) → (∀ a b, ConvexMeasureNs1122 (y a) (y b) → a = b) → MatrixLinearNs2330 y z → (∀ a, ConvexMeasureNs1122 (y (ρ a)) (s ∘ y a)) →
    (∀ S, core_arithmetic_eq_lem_154 y S ⊆ core_arithmetic_eq_lem_154 z S ∧ core_arithmetic_eq_lem_154 y S ⊆ core_arithmetic_eq_lem_154 (fun a => sum_iff_lem_44 (z (ρ a)) (s ∘ z a)) S) ∧
      ((∀ a, IsOfFinAddOrder a → ConvexMeasureNs1122 (z (ρ a)) (s ∘ z a)) → ∀ a, ConvexMeasureNs1122 (z (ρ a)) (s ∘ z a))
structure PolynomialRingsNs1702 {h : ℕ} {T : Type} [AddCommGroup T] (e : Q →+* ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (x : T → MatrixLinearNs1568 (Fin h) 4 → Q)
    (τ : PolynomialRingsStruct384 (Fin h) →+ T) (ρ : T →+ V (Fin h) ⧸ CoreArithmeticNs1946 h) : Prop where
  inj : Function.Injective ρ
  tor : ∀ a, ρ (τ a) = linear_recurrence_eq_of_computable_lem a
  val : ∀ t (v : V (Fin h)), ρ t = v → ∃ c : ℂ, suppCoeffDef 4 W v = c • (e ∘ x t)
  all : ∀ (v : V (Fin h)) (c : ℂ) η, suppCoeffDef 4 W v = c • (e ∘ η) → ∃ t, ρ t = v
def IsSubmoduleLtPred2 (P : ∀ {h : ℕ}, (Q →+* ℂ) → Matrix (Fin h) (Fin h) ℂ → (ℚ → Q) → (PolynomialRingsStruct384 (Fin h) → Q) → Prop) : Prop :=
  ∀ h e (W : Matrix (Fin h) (Fin h) ℂ) c ε θ, MatrixLinearNs1644 e W c ε θ → P e W ε θ
def IsMatrixLinearEqPred658 (P : ∀ {h : ℕ} {T : Type} [AddCommGroup T], (T → MatrixLinearNs1568 (Fin h) 4 → Q) → (PolynomialRingsStruct384 (Fin h) → MatrixLinearNs1568 (Fin h) 4 → Q) →
    (PolynomialRingsStruct384 (Fin h) →+ T) → Prop) : Prop := IsSubmoduleLtPred2 fun e W ε θ => ∀ (T : Type) [AddCommGroup T] x τ ρ, PolynomialRingsNs1702 (T := T) e W x τ ρ → P x (polynomialRingsDef_1212 4 ε θ) τ
def IsPolynomialRingsExistsPred100 : Prop := IsSubmoduleLtPred2 fun e W ε θ => (∃ L, PolynomialRingsNs34 (polynomialRingsDef_1212 4 ε θ) L) ∧ ∃ (T : Type) (_ : AddCommGroup T) (x τ ρ : _), PolynomialRingsNs1702 (T := T) e W x τ ρ
def IsMatrixLinearMemPred22 : Prop := IsMatrixLinearEqPred658 fun x ξ τ => (∀ a b, ConvexMeasureNs1122 (x a) (x b) → a = b) ∧ (∀ a, ConvexMeasureNs1122 (ξ a) (x (τ a))) ∧ (∀ b, b ∈ core_arithmetic_eq_lem_154 x (Set.range τ)) ∧
  ∀ L, PolynomialRingsNs34 ξ L → MatrixLinearStruct4 x L
def IsMatrixLinearEqPred806 : Prop := IsMatrixLinearEqPred658 fun x _ _ => MatrixLinearNs2040 x
def ConvexMeasureSitesNs {h : ℕ} (k : ArtinGaloisNs220) (ε : ℚ → Q) (θ : PolynomialRingsStruct384 (Fin h) → Q) (R : (Q ≃ₐ[k] Q) → ℕ → (PolynomialRingsStruct384 (Fin h) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h)) → Prop) : Prop :=
  ∀ (s : Q ≃ₐ[k] Q) (N : ℕ), N ≠ 0 → ∃ U, SchemesCurvesNs286.IsCoreArithmeticPropPred12 ε θ s (32 * N) U ∧ (∀ a, 32 • a ∈ MatrixLinearNs2444 _ → U a - a ∈ MatrixLinearNs2444 _) ∧ R s N U
def IsMatrixNeZeroPred16 : Prop := IsSubmoduleLtPred2 fun {h} _ _ ε θ => ∀ k, (ConvexMeasureSitesNs k ε θ fun _ _ _ => True) → WittSubspaceNs24 k (16 ^ h) (polynomialRingsDef_1212 4 ε θ) ∧
  ∀ (s : Q ≃ₐ[k] Q) N U a, N ≠ 0 → SchemesCurvesNs286.IsCoreArithmeticPropPred12 ε θ s (32 * N) U → (∀ a, 32 • a ∈ MatrixLinearNs2444 _ → U a - a ∈ MatrixLinearNs2444 _) → N • a ∈ MatrixLinearNs2444 _ →
    s ∘ polynomialRingsDef_1212 4 ε θ a = polynomialRingsDef_1212 4 ε θ (U a)
def CoreArithmeticNs930 {g h : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (C : ℕ) (y : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h)) : Prop :=
  ∃ N : Matrix _ _ ℂ, (∀ a, convex_measure_exists_lem_240 W (linear_recurrence_eq_of_computable_lem (y a)) = N *ᵥ convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a)) ∧ ∀ a a' b b', convex_measure_exists_lem_240 Ω a' = Complex.I • convex_measure_exists_lem_240 Ω a →
    convex_measure_exists_lem_240 W b = N *ᵥ convex_measure_exists_lem_240 Ω a → convex_measure_exists_lem_240 W b' = N *ᵥ convex_measure_exists_lem_240 Ω a' → sym b' b ≤ C * sym a' a
def CoreArithmeticNs1074 : Prop := IsSubmoduleLtPred2 fun {h} _ W ε θ => ∀ k : ArtinGaloisNs220, FiniteDimensional ℚ k → (ConvexMeasureSitesNs k ε θ fun _ _ _ => True) →
  ∀ y : PolynomialRingsStruct384 (Fin h) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h), IsMatrixMatrixExistsPred6 W W y → (∀ l ∈ MatrixLinearNs2444 _, y l ∈ MatrixLinearNs2444 _) →
    y ∈ AddSubgroup.closure {y' | CoreArithmeticNs930 W W ((2 * finrank ℚ k) ^ ack 7 h) y' ∧ ∀ l ∈ MatrixLinearNs2444 _, y' l ∈ MatrixLinearNs2444 _}

def IsMatrixDetExistsPred54 : Prop := ∀ g (Λ : AddSubgroup (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ), AbelianHeightsNs22 Λ → H.PosDef →
  (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (coreArithmeticDef_20 H l l').im = n) → ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (n : ℕ), MatrixLinearNs1282 Ω ∧ N.det ≠ 0 ∧ n ≠ 0 ∧
    (∀ a, N *ᵥ convex_measure_exists_lem_240 Ω a ∈ Λ → a ∈ CoreArithmeticNs1946 g) ∧ (∀ a ∈ CoreArithmeticNs1946 g, N *ᵥ convex_measure_exists_lem_240 Ω (n • a) ∈ Λ) ∧
    ∀ a b, sym a b = (coreArithmeticDef_20 H (N *ᵥ convex_measure_exists_lem_240 Ω a) (N *ᵥ convex_measure_exists_lem_240 Ω b)).im
def IsMatrixLinearExistsPred238 : Prop := ∀ (K : ArtinGaloisNs220) [NumberField K] (A : SchemesCurvesNs602 K) (e : Q →+* ℂ) (ε : ℚ → Q) g Ω (j : V (Fin g) →+ CoreArithmeticNs2664 A e), (∀ t : ℚ, e (ε t) = ex t) → SchemesCurvesNs116 A Ω j →
  ∃ (M : AlgClosureLoc10) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), X.Ω = Ω ∧ CoreArithmeticNs1276 A X π ∧ ∀ a, SchemesCurvesNs36.ArtinGaloisNs1088.map A e rfl (π a) = j (linear_recurrence_eq_of_computable_lem a)
def IsMatrixExistsPred140 : Prop := ∀ g h (Λ : AddSubgroup (Fin g → ℂ)) (W : Matrix (Fin h) (Fin h) ℂ) (N : Matrix (Fin h) (Fin g) ℂ), MatrixLinearNs1282 W →
  (∀ l ∈ Λ, ∃ b ∈ CoreArithmeticNs1946 h, convex_measure_exists_lem_240 W b = N *ᵥ l) → ∃ H ϑ, MatrixLinearNs948 Λ H ϑ ∧ (∀ z w b b', convex_measure_exists_lem_240 W b = N *ᵥ z → convex_measure_exists_lem_240 W b' = N *ᵥ w →
    (coreArithmeticDef_20 H z w).im = 16 * sym b b') ∧ ∀ z b, convex_measure_exists_lem_240 W b = N *ᵥ z → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • suppCoeffDef 4 W b
def ArtinGaloisStruct436 : Prop := IsPolynomialRingsEqPred1150 fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' (ϑ : _ → I → ℂ) (h_step_hyp_49074 : _ → I' → ℂ) (y : G → I → Q),
  MatrixLinearNs948 Λ H ϑ → MatrixLinearNs948 Λ H' h_step_hyp_49074 → (∀ z, ϑ z ≠ 0 ∧ h_step_hyp_49074 z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) →
  (∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ) → (∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (η : _), h_step_hyp_49074 z = c • (e ∘ η)) →
    ∀ z a, (z, a) ∈ u → ∃ (c : ℂ) (η : _), h_step_hyp_49074 z = c • (e ∘ η)
def IsSubmoduleExistsPred72 : Prop := IsPolynomialRingsEqPred1150 fun {g G} _ e Λ u => ∀ (I : Type) [Fintype I] H (y : G → I → Q) (Γ : AddSubgroup G), WittSubspaceNs1120 e Λ u H y →
  ∃ (U : Submodule ℂ (Fin g → ℂ)) (N : ℕ), N ≠ 0 ∧ (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧
    ∀ z a, (z, a) ∈ u → (z ∈ U → a ∈ core_arithmetic_eq_lem_154 y Γ) ∧ (a ∈ Γ → ∃ l ∈ Λ, N • z - l ∈ U)
def IsMatrixLinearEqPred912 : Prop := IsPolynomialRingsEqPred1150 fun {g G} _ e Λ u => ∀ (I : Type) [Fintype I] H ϑ (y : G → I → Q) (U : Submodule ℂ (Fin g → ℂ)) (n : ℕ),
  MatrixLinearNs948 Λ H ϑ → (∀ z, ϑ z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) → (∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ) →
  n ≠ 0 → (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) → (∀ b, b ∈ core_arithmetic_eq_lem_154 y {a | ∃ z, ∃ l ∈ Λ, (z, a) ∈ u ∧ n • z - l ∈ U}) → U = ⊤

end CanonicalHeights
