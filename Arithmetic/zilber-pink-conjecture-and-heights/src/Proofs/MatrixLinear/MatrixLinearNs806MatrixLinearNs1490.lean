import Proofs.MatrixLinear.PureShimuraLinIndepCard
import Proofs.ComplexAnalytic.AbelianHeightsNs16CoreArithmeticNs1810
import Proofs.MatrixLinear.ComplexAnalyticNs6AnalyticMatrixStruct
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart5
import Proofs.ArtinGalois.MatrixLinearNs1854AlgClosureLoc10

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 IsAbsExistsPred156)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)

structure MatrixLinearNs1490 (D : PolynomialRingsNs280) where
  SchemesCurvesNs244 : D.MatrixLinearNs2044
  wf : ∀ σ y y' u, SchemesCurvesNs244 σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ MatrixLinearNs774 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → MatrixLinearNs774 N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      MatrixLinearNs774 N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  one : ∀ y ∈ D.X, ∀ y' u, SchemesCurvesNs244 (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, y' = arithmeticAction γ y ∧ ∀ N, 0 < N → MatrixLinearNs774 N (u N) γ.1
  inv : ∀ σ y y' u, SchemesCurvesNs244 σ y y' u → ∃ u', SchemesCurvesNs244 σ.symm y' y u' ∧ ∀ N, 0 < N → MatrixLinearNs774 N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', SchemesCurvesNs244 σ y y' u → SchemesCurvesNs244 σ' y' y'' u' → SchemesCurvesNs244 (σ.trans σ') y y'' fun N => u' N * u N
  tot : ∀ M σ y y' u, 0 < M → 3 ∣ M → SchemesCurvesNs244 σ y y' u → ∀ x ∈ D.X, ∃ x' v, SchemesCurvesNs244 σ x x' v ∧ MatrixLinearNs774 M (v M) (u M)
section
variable {D D' E : PolynomialRingsNs280} {n n' : ℕ}
def matrixLinearDef_1564 (C : D.LinearRecurrenceNs6) : MatrixLinearNs1490 D := ⟨C.SchemesCurvesNs244, C.wf, C.one, C.inv, C.mul, fun M σ y y' u a b h x hx =>
  ((C.lin M σ y y' u a b h).choose_spec.2 x hx).1⟩
def MatrixLinearNs1490.IsMatrixLinearExistsPred124 (T : MatrixLinearNs1490 D) (σ : ℂ ≃+* ℂ) (u : ℕ → CoreArithmeticNs1920 D.n ℤ) (N : ℕ) (x x' : IsPolynomialRingsEqPred490 D.n ℝ) : Prop :=
  ∃ v, T.SchemesCurvesNs244 σ x x' v ∧ MatrixLinearNs774 N (v N) (u N)
def MatrixLinearNs1490.IsMatrixLinearExistsPred466 (T : MatrixLinearNs1490 D) (σ : ℂ ≃+* ℂ) (u : ℕ → CoreArithmeticNs1920 D.n ℤ) (B S : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, T.IsMatrixLinearExistsPred124 σ u N x x'
def ConvexMeasureGenNs (D : PolynomialRingsNs280) (M : ℕ) (W : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop := MatrixLinearNs2372.F.Closed2 D.X D.IsNormAbsExistsPred8 W ∧ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) W = W
def MatrixLinearNs510 (T : MatrixLinearNs1490 D) : Prop := ∀ M σ y y' u, 0 < M → 3 ∣ M → T.SchemesCurvesNs244 σ y y' u → ∀ W, ConvexMeasureGenNs D M W → ConvexMeasureGenNs D M (IsAbsExistsPred156 (T.IsMatrixLinearExistsPred124 σ u M) W)
structure CoreArithmeticNs2910 (D : PolynomialRingsNs280) (u u' : ℕ → CoreArithmeticNs1920 D.n ℤ) : Prop where
  core_arithmetic_ne_zero_lem_468 : ∀ N N', 0 < N' → N ∣ N' → MatrixLinearNs774 N (u N) (u N') ∧ MatrixLinearNs774 N (u' N) (u' N')
  matrix_linear_le_of_matrix_lem_2 : ∀ N, 0 < N → ∀ a, MatrixLinearNs774 N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
    MatrixLinearNs774 N (u' N * ad D.L ℤ a) (ad D.L ℤ (u' N *ᵥ a) * u' N)
  inv : ∀ N, 0 < N → MatrixLinearNs774 N (u' N * u N) 1 ∧ MatrixLinearNs774 N (u N * u' N) 1
def PolynomialRingsNs1332 (u : ℕ → CoreArithmeticNs1920 n ℤ) (a a' : IsPolynomialRingsEqPred490 n ℚ) : Prop := ∃ (d : ℕ) (A A' : IsPolynomialRingsEqPred490 n ℤ), 0 < d ∧ submoduleDef_248 A = (d : ℚ) • a ∧
  submoduleDef_248 A' = (d : ℚ) • a' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i
def IsMatrixMatrixExistsPred14 (u : ℕ → CoreArithmeticNs1920 n ℤ) (u₁ : ℕ → CoreArithmeticNs1920 n' ℤ) (U : MatrixLinearNs1520 n) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N : ℕ, 0 < N → ∀ a, submoduleDef_248 a ∈ U → ∀ i, (N : ℤ) ∣ ((u₁ N * A - B * u N) *ᵥ a) i
def matrixLinearDef_2 (D : PolynomialRingsNs280) {R : Type} [CommRing R] (a b : IsPolynomialRingsEqPred490 D.n R) : R := a ⬝ᵥ matrix_linear_mem_lem_2370 D.L R *ᵥ b
def CoreArithmeticNs3214 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (a : IsPolynomialRingsEqPred490 D.n ℚ) : Prop := ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 a = 0
def MatrixLinearNs2806 (D D' : PolynomialRingsNs280) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
def PolynomialRingsNs756 (D D' : PolynomialRingsNs280) (U : MatrixLinearNs1520 D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (y₁ : IsPolynomialRingsEqPred490 D'.n ℝ) : Prop :=
  D.CoreArithmeticNs236 U y ∧ y₁ ∈ D'.X ∧ ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
    ad D'.L ℝ y₁ *ᵥ matrix_linear_prop_of_prime_lem_26 (α *ᵥ x) = submoduleMatrixMatrixDef_2 α *ᵥ (ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x)
variable (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
def card_abs_prod_le_lem {R : Type} (x : IsPolynomialRingsEqPred490 D.n R) (x' : IsPolynomialRingsEqPred490 D'.n R) : IsPolynomialRingsEqPred490 E.n R := Sum.elim x x' ∘ e.symm
def matrixLinearDef_486 {R : Type} [Zero R] (A : CoreArithmeticNs1920 D.n R) (B : CoreArithmeticNs1920 D'.n R) : CoreArithmeticNs1920 E.n R := reindex e e (fromBlocks A 0 0 B)
def MatrixLinearStruct24 : Prop := (∀ (R : Type) [CommRing R] x x', ad E.L R (card_abs_prod_le_lem e x x') = matrixLinearDef_486 e (ad D.L R x) (ad D'.L R x')) ∧
  (∀ x x', card_abs_prod_le_lem e x x' ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ E.y₀ = card_abs_prod_le_lem e D.y₀ D'.y₀
def ConvexMeasureNs2172 (T : MatrixLinearNs1490 D) (T' : MatrixLinearNs1490 D') (P : MatrixLinearNs1490 E) : Prop := ∀ σ z z' w, P.SchemesCurvesNs244 σ z z' w ↔ ∃ x y u x' y' u',
  T.SchemesCurvesNs244 σ x y u ∧ T'.SchemesCurvesNs244 σ x' y' u' ∧ z = card_abs_prod_le_lem e x x' ∧ z' = card_abs_prod_le_lem e y y' ∧ ∀ N, 0 < N → MatrixLinearNs774 N (w N) (matrixLinearDef_486 e (u N) (u' N))
def artin_galois_exists_lem_240 {κ κ' : Type} (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (θ' : IsPolynomialRingsEqPred490 D'.n ℝ → κ' → ℂ) (z : IsPolynomialRingsEqPred490 E.n ℝ) (p : κ × κ') : ℂ :=
  θ (fun i => z (e (.inl i))) p.1 * θ' (fun i => z (e (.inr i))) p.2
def PolynomialRingsNs712 (U : MatrixLinearNs1520 D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (G : MatrixLinearNs1520 E.n) : Prop := ∀ z, z ∈ G ↔ ∃ x ∈ U, z = card_abs_prod_le_lem e x (α *ᵥ x)
def Pair (T : MatrixLinearNs1490 D) (T' : MatrixLinearNs1490 D') : Prop :=
  ∃ (E : PolynomialRingsNs280) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) (P : MatrixLinearNs1490 E), MatrixLinearStruct24 e ∧ ConvexMeasureNs2172 e T T' P ∧ MatrixLinearNs510 P
end

def PolynomialRingsNs2176 : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 3 • y) → ∀ x, ρ x = x
def K : Prop := ∀ (D : PolynomialRingsNs280) u u', CoreArithmeticNs2910 D u u' → ∀ U U', CombinatoricsGraphNs26 u U U' → Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
  (∀ V V', CombinatoricsGraphNs26 u V V' → CombinatoricsGraphNs26 u (U ⊓ V) (U' ⊓ V') ∧ CombinatoricsGraphNs26 u (U ⊔ V) (U' ⊔ V')) ∧ CombinatoricsGraphNs26 u (D.deriv_sum_eq_of_coeff_lem U) (D.deriv_sum_eq_of_coeff_lem U') ∧
  CombinatoricsGraphNs26 u' (D.cen U') (D.cen U) ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → CombinatoricsGraphNs26 u' U' U ∧
    ∀ N v N', D.MatrixLinearNs80 U N v → D.SchemesCurvesNs30 U' N' → ∃ v', D.MatrixLinearNs80 U' N v' ∧ ∀ M, 0 < M → MatrixLinearNs774 M (u M * v) (v' * u M))
def PolynomialRingsNs1684 : Prop := ∀ (D : PolynomialRingsNs280) u u', CoreArithmeticNs2910 D u u' → (∀ a a', PolynomialRingsNs1332 u a a' → PolynomialRingsNs1332 u' a' a ∧ (∀ c : ℚ, PolynomialRingsNs1332 u (c • a) (c • a')) ∧
    (∀ b b', PolynomialRingsNs1332 u b b' → PolynomialRingsNs1332 u (a + b) (a' + b') ∧ PolynomialRingsNs1332 u (ad D.L ℚ a *ᵥ b) (ad D.L ℚ a' *ᵥ b') ∧ matrixLinearDef_2 D a b = matrixLinearDef_2 D a' b' ∧
      (a = b → a' = b')) ∧ (∀ U U', CombinatoricsGraphNs26 u U U' → a ∈ U → a' ∈ U') ∧ CoreArithmeticNs2200 u u (ad D.L ℚ a) (ad D.L ℚ a') ∧
    ∀ A, a = submoduleDef_248 A → ∃ A', a' = submoduleDef_248 A' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i) ∧
  (∀ U U' : MatrixLinearNs1520 D.n, (∀ a ∈ U, ∃ a' ∈ U', PolynomialRingsNs1332 u a a') → CombinatoricsGraphNs26 u U U') ∧
  (∀ a B, CoreArithmeticNs2200 u u (ad D.L ℚ a) B → ∃ a', PolynomialRingsNs1332 u a a' ∧ B = ad D.L ℚ a') ∧
  ∀ α β (Q : Polynomial ℚ), CoreArithmeticNs2200 u u α β → CoreArithmeticNs2200 u u (Polynomial.aeval α Q) (Polynomial.aeval β Q)
def IsMatrixLinearExistsPred630 : Prop := ∀ (D D' : PolynomialRingsNs280) u u' v v' α, CoreArithmeticNs2910 D u u' → CoreArithmeticNs2910 D' v v' →
  (∀ β, CoreArithmeticNs2200 u v α β → β.rank = α.rank ∧ (MatrixLinearNs2806 D D' α → MatrixLinearNs2806 D D' β)) ∧ ∀ U U' β, IsMatrixMatrixExistsPred14 u v U α β → CombinatoricsGraphNs26 u U U' →
    (CombinatoricsGraphNs26 u' U' U → CombinatoricsGraphNs26 v (U.map α.mulVecLin) (U'.map β.mulVecLin) ∧ CombinatoricsGraphNs26 v' (U'.map β.mulVecLin) (U.map α.mulVecLin)) ∧
    ∀ V, IsCompl U V → IsCompl U' V → (∀ a ∈ V, PolynomialRingsNs1332 u a a ∧ ∃ b, PolynomialRingsNs1332 v (α *ᵥ a) b) →
      ∃ β₁, CoreArithmeticNs2200 u v α β₁ ∧ ∀ a ∈ U', β₁ *ᵥ a = β *ᵥ a
def MatrixLinearNs14 : Prop := ∀ (D : PolynomialRingsNs280) (T : MatrixLinearNs1490 D) σ y y' u, T.SchemesCurvesNs244 σ y y' u → (∃ u', CoreArithmeticNs2910 D u u' ∧ T.SchemesCurvesNs244 σ.symm y' y u' ∧
    ∀ N, 0 < N → ∀ x x', T.IsMatrixLinearExistsPred124 σ u N x x' ↔ T.IsMatrixLinearExistsPred124 σ.symm u' N x' x) ∧
  (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ y'' u'', T.SchemesCurvesNs244 σ (arithmeticAction γ y) y'' u'' → ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, y'' = arithmeticAction β y' ∧
    ∀ N, 0 < N → MatrixLinearNs774 N (u'' N * γ.1) (β.1 * u N)) ∧
  (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, T.SchemesCurvesNs244 σ y (arithmeticAction γ y') (fun N => γ.1 * u N) ∧ T.SchemesCurvesNs244 σ (arithmeticAction γ y) y' fun N => u N * γ⁻¹.1) ∧
  ∀ M x x', 0 < M → 3 ∣ M → T.IsMatrixLinearExistsPred124 σ u M x x' → (∀ N, N ∣ M → T.IsMatrixLinearExistsPred124 σ u N x x') ∧
    ∀ z z', T.IsMatrixLinearExistsPred124 σ u M z z' → (z ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {x} ↔ z' ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {x'})

def IsMatrixLinearIffPred92 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => ∀ (T : MatrixLinearNs1490 D) σ y y' u, MatrixLinearNs510 T → T.SchemesCurvesNs244 σ y y' u → ∀ W, MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) W →
  MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) (IsAbsExistsPred156 (T.IsMatrixLinearExistsPred124 σ u M) W) ∧ (∀ x x', T.IsMatrixLinearExistsPred124 σ u M x x' → (x ∈ W ↔ x' ∈ IsAbsExistsPred156 (T.IsMatrixLinearExistsPred124 σ u M) W)) ∧
    (MatrixLinearNs2372.F.Subvariety D.X (polynomial_rings_iff_lem_218 θ) W → MatrixLinearNs2372.F.Subvariety D.X (polynomial_rings_iff_lem_218 θ) (IsAbsExistsPred156 (T.IsMatrixLinearExistsPred124 σ u M) W)) ∧
    MatrixLinearNs2372.F.chains_2 D.X (polynomial_rings_iff_lem_218 θ) (IsAbsExistsPred156 (T.IsMatrixLinearExistsPred124 σ u M) W) = MatrixLinearNs2372.F.chains_2 D.X (polynomial_rings_iff_lem_218 θ) W
def SchemesCurvesNs34 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6), MatrixLinearNs510 (matrixLinearDef_1564 C)
def PolynomialRingsNs1868 : Prop := ∀ (D : PolynomialRingsNs280) (T : MatrixLinearNs1490 D) σ x' x u U y B, MatrixLinearNs510 T → T.SchemesCurvesNs244 σ x' x u → D.ArtinGaloisNs1668 U y → x' ∈ B → B ⊆ D.X → D.IsMvpolyPolyEqZeroPred22 B →
  (∀ b ∈ B, ∃ z ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y), T.IsMatrixLinearExistsPred124 σ u 3 b z) →
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, x ∈ arithmeticAction γ '' D.submoduleAbsDef U y ∧ T.IsMatrixLinearExistsPred466 σ u B (arithmeticAction γ '' D.submoduleAbsDef U y)
def PolynomialRingsNs2338 : Prop := ∀ (D : PolynomialRingsNs280) (T : MatrixLinearNs1490 D) σ x' x u U U' B, T.SchemesCurvesNs244 σ x' x u → D.CoreArithmeticNs236 U x → D.GeneralPosition (D.submoduleAbsDef U x) x →
  x' ∈ B → T.IsMatrixLinearExistsPred466 σ u B (D.submoduleAbsDef U x) → D.CoreArithmeticNs236 U' x' → D.CoreArithmeticNs206 B U' → CombinatoricsGraphNs26 u U' U
def PolynomialRingsNs2174 : Prop := ∀ (D : PolynomialRingsNs280) (T : MatrixLinearNs1490 D) σ y' y u₀ U y₀, MatrixLinearNs510 T → T.SchemesCurvesNs244 σ y' y u₀ → D.CoreArithmeticNs236 U y₀ → ∃ U' x' x u,
  D.CoreArithmeticNs236 U' x' ∧ D.GeneralPosition (D.submoduleAbsDef U y₀) x ∧ T.SchemesCurvesNs244 σ x' x u ∧ CombinatoricsGraphNs26 u U' U ∧
    IsAbsExistsPred156 (flip (T.IsMatrixLinearExistsPred124 σ u₀ 3)) (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y₀)) ⊆ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U' x')
def IsMatrixLinearEqPred1664 : Prop := ∀ (D : PolynomialRingsNs280) (T : MatrixLinearNs1490 D) σ y y' u U, MatrixLinearNs510 T → T.SchemesCurvesNs244 σ y y' u → D.CoreArithmeticNs236 U y → ∃ U', D.CoreArithmeticNs236 U' y' ∧
  CombinatoricsGraphNs26 u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.finrankDef_12 U' y' = D.finrankDef_12 U y ∧
    ∀ x ∈ D.submoduleAbsDef U y, ∃ x' ∈ D.submoduleAbsDef U' y', ∃ v, T.SchemesCurvesNs244 σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
      arithmeticAction γ '' D.submoduleAbsDef U' y' = D.submoduleAbsDef U' y' ∧ MatrixLinearNs774 N (v N) (γ.1 * u N)

def ArtinGaloisNs40 : Prop := ∀ D D' : PolynomialRingsNs280, ∃ (E : PolynomialRingsNs280) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n), MatrixLinearStruct24 e
def IsMatrixLinearEqPred658 (P : ∀ D D' E : PolynomialRingsNs280, (Fin D.n ⊕ Fin D'.n ≃ Fin E.n) → Prop) : Prop := ∀ D D' E e, MatrixLinearStruct24 e → P D D' E e
def IsMatrixLinearIffPred88 : Prop := IsMatrixLinearEqPred658 fun D D' E e => (∀ M γ, 3 ∣ M → (γ ∈ E.core_arithmetic_eq_of_matrix_lem_476 M ↔ ∃ a ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ b ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M, γ.1 = matrixLinearDef_486 e a.1 b.1)) ∧
  (∀ (a : matrixLinearDef_768 D.n) (b : matrixLinearDef_768 D'.n), ∃ γ : matrixLinearDef_768 E.n, γ.1 = matrixLinearDef_486 e a.1 b.1) ∧ ∀ x ∈ D.X, ∀ x' ∈ D'.X,
    E.co E.y₀ (card_abs_prod_le_lem e x x') = card_abs_prod_le_lem e (D.co D.y₀ x) (D'.co D'.y₀ x') ∧ ∀ g g', E.detDef_26 (matrixLinearDef_486 e g g') (card_abs_prod_le_lem e x x') = D.detDef_26 g x * D'.detDef_26 g' x'
def PolynomialRingsRingNs : Prop := IsMatrixLinearEqPred658 fun D D' E e => ∀ (T : MatrixLinearNs1490 D) (T' : MatrixLinearNs1490 D'), ∃ P : MatrixLinearNs1490 E, ConvexMeasureNs2172 e T T' P
def IsMatrixLinearIffPred40 : Prop := IsMatrixLinearEqPred658 fun D D' E e => ∀ (M : ℕ) (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) 𝒯
  (θ' : IsPolynomialRingsEqPred490 D'.n ℝ → κ' → ℂ) h_step_hyp_59978, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → D'.Base M θ' h_step_hyp_59978 → ∀ W, ConvexMeasureGenNs E M W ↔ MatrixLinearNs2372.F.Closed2 E.X (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 e θ θ')) W
def TensorLiouvilleNs122 : Prop := ∀ (D D' : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (C' : D'.LinearRecurrenceNs6), Pair (matrixLinearDef_1564 C) (matrixLinearDef_1564 C')
def IsMatrixLinearIffPred136 : Prop := ∀ (D : PolynomialRingsNs280) U y, D.ArtinGaloisNs1668 U y → ∀ x, x ∈ D.submoduleAbsDef U y ↔ ∃ Y ∈ matrixLinearDef_666 U, x = NormedSpace.exp (ad D.L ℝ Y) *ᵥ y
def IsMatrixLinearMemPred18 : Prop := ∀ (D D' : PolynomialRingsNs280) U α y y₁, PolynomialRingsNs756 D D' U α y y₁ → ∀ x ∈ D.submoduleAbsDef U y, y₁ + submoduleMatrixMatrixDef_2 α *ᵥ (x - y) ∈ D'.X
def IsMatrixLinearExistsPred392 : Prop := IsMatrixLinearEqPred658 fun D D' E e => (∀ U α, ∃ G, PolynomialRingsNs712 e U α G) ∧
  (∀ G : MatrixLinearNs1520 E.n, (∀ x', card_abs_prod_le_lem e 0 x' ∈ G → x' = 0) → ∃ U α, PolynomialRingsNs712 e U α G) ∧ ∀ U α G, PolynomialRingsNs712 e U α G →
    Module.finrank ℚ G = Module.finrank ℚ U ∧ (∀ x x', card_abs_prod_le_lem e x x' ∈ matrixLinearDef_666 G ↔ x ∈ matrixLinearDef_666 U ∧ x' = submoduleMatrixMatrixDef_2 α *ᵥ x) ∧
    ∀ y y₁, E.CoreArithmeticNs236 G (card_abs_prod_le_lem e y y₁) ↔ PolynomialRingsNs756 D D' U α y y₁
def IsFinrankExistsPred54 : Prop := ∀ (D D' : PolynomialRingsNs280) (T : MatrixLinearNs1490 D) (T' : MatrixLinearNs1490 D') σ U α y y' u y₁ h_step_hyp_13088 v, Pair T T' → PolynomialRingsNs756 D D' U α y y₁ →
  T.SchemesCurvesNs244 σ y y' u → T'.SchemesCurvesNs244 σ y₁ h_step_hyp_13088 v → ∃ U' β, PolynomialRingsNs756 D D' U' β y' h_step_hyp_13088 ∧ CombinatoricsGraphNs26 u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ IsMatrixMatrixExistsPred14 u v U α β ∧ ∀ N, 0 < N → ∀ x ∈ D.submoduleAbsDef U y, ∃ x' ∈ D.submoduleAbsDef U' y',
      T.IsMatrixLinearExistsPred124 σ u N x x' ∧ T'.IsMatrixLinearExistsPred124 σ v N (y₁ + submoduleMatrixMatrixDef_2 α *ᵥ (x - y)) (h_step_hyp_13088 + submoduleMatrixMatrixDef_2 β *ᵥ (x' - y'))
def IsMvpolyPolyExistsPred266 : Prop := ∀ D : PolynomialRingsNs280, (∃ U, IsCompl U (D.cen U) ∧ (∀ a, a ∈ D.cen U ↔ ∀ x ∈ D.X, CoreArithmeticNs3214 D x a) ∧
    ∀ y ∈ D.X, D.CoreArithmeticNs236 U y ∧ y ∈ matrixLinearDef_666 U ∧ ∀ V, D.CoreArithmeticNs236 V y → V ≤ U) ∧ ∀ y ∈ D.X, (∀ a, a ∈ D.cen (D.submoduleDef_14 y) ↔ CoreArithmeticNs3214 D y a) ∧
  (∀ z, ad D.L ℝ y *ᵥ z = 0 → 0 ≤ matrixLinearDef_2 D z z → z = 0) ∧ ∀ U, D.deriv_sum_eq_of_coeff_lem U = U → ∀ a ∈ matrixLinearDef_666 U, ∀ z ∈ matrixLinearDef_666 (D.cen U), matrixLinearDef_2 D a z = 0
def IsMatrixExistsPred68 : Prop := ∀ (D D' : PolynomialRingsNs280) β, D.MatrixLinearNs62 D' β → (submoduleMatrixMatrixDef_2 β).mulVec '' D.X = D'.X ∧ ∀ M, 0 < M → ∃ M', 0 < M' ∧ M ∣ M' ∧
  ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M', ∃ γ' ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M, submoduleDef_162 γ' * β = β * submoduleDef_162 γ
def MatrixLinearNs1134 {D D' : PolynomialRingsNs280} (T : MatrixLinearNs1490 D) (T' : MatrixLinearNs1490 D') (σ : ℂ ≃+* ℂ) (u : ℕ → CoreArithmeticNs1920 D.n ℤ) (v : ℕ → CoreArithmeticNs1920 D'.n ℤ)
    (α β : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  ∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ x x', T.IsMatrixLinearExistsPred124 σ u M' x x' → T'.IsMatrixLinearExistsPred124 σ v M (submoduleMatrixMatrixDef_2 α *ᵥ x) (submoduleMatrixMatrixDef_2 β *ᵥ x')
def IsMatrixLinearExistsPred430 : Prop := ∀ (D D' : PolynomialRingsNs280) (T : MatrixLinearNs1490 D) (T' : MatrixLinearNs1490 D') σ α y y' y'' u v, Pair T T' → D.MatrixLinearNs62 D' α → T.SchemesCurvesNs244 σ y y' u →
  T'.SchemesCurvesNs244 σ (submoduleMatrixMatrixDef_2 α *ᵥ y) y'' v → ∃ β, D.MatrixLinearNs62 D' β ∧ CoreArithmeticNs2200 u v α β ∧ y'' = submoduleMatrixMatrixDef_2 β *ᵥ y' ∧ MatrixLinearNs1134 T T' σ u v α β

def IsPolyExistsPred18 : Prop := ∀ f : Polynomial ℚ, f ≠ 0 → ∃ P : Polynomial ℚ, Set.InjOn (Polynomial.aeval · P) (f.rootSet ℂ) ∧
  ∀ a ∈ f.rootSet ℂ, Polynomial.aeval a P ≠ 0 ∧ ∀ b ∈ f.rootSet ℂ, a + b ∈ f.rootSet ℂ →
    Polynomial.aeval (a + b) P = Polynomial.aeval a P * Polynomial.aeval b P
def IsFinrankExistsPred98 : Prop := ∀ (D : PolynomialRingsNs280), ∀ y ∈ D.X, ∀ a, CoreArithmeticNs3214 D y a → ∃ (α : CoreArithmeticNs1920 D.n ℚ) (Q : Polynomial ℚ), D.MatrixLinearNs62 D α ∧ submoduleMatrixMatrixDef_2 α *ᵥ y = y ∧
  Q.eval 1 = 0 ∧ ad D.L ℚ a = Polynomial.aeval α Q
def IsMatrixLinearExistsPred256 : Prop := ∀ (D : PolynomialRingsNs280) (T : MatrixLinearNs1490 D) σ y y' u a, Pair T T → T.SchemesCurvesNs244 σ y y' u → CoreArithmeticNs3214 D y a → ∃ a', CoreArithmeticNs3214 D y' a' ∧ PolynomialRingsNs1332 u a a'
def deriv_dvd_lem {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) (f : Fin (c.N + 1) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := (Matrix.of fun i => Fin.cons (f i y)
  fun p => fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def IsMatrixLinearExistsPred20 : Prop := IsZetaLseriesLtPred2 fun D _ κ _ θ => ∀ c : ComplexAnalyticNs30 D, ∀ y ∈ D.X, c.N = D.finrankDef_12 ⊤ y ∧
  ∃ I : Fin (c.N + 1) → κ, deriv_dvd_lem c (fun i x => θ x (I i)) y ≠ 0
def IsMatrixLinearLtPred46 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (c : ComplexAnalyticNs30 D) σ y y' u (M w : ℕ) (ι : Type) (F F' : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), 0 < M →
  3 ∣ M → C.SchemesCurvesNs244 σ y y' u → (∀ i, D.ArtinGaloisNs1316 M w (F i) ∧ D.ArtinGaloisNs1316 M w (F' i)) →
  (∀ x x', C.IsMatrixLinearExistsPred124 σ u M x x' → ConvexMeasureNs1122 (fun i => σ (F i x)) fun i => F' i x') → ∀ I J : Fin (c.N + 1) → ι,
    σ (deriv_dvd_lem c (F ∘ I) y) * deriv_dvd_lem c (F' ∘ J) y' = σ (deriv_dvd_lem c (F ∘ J) y) * deriv_dvd_lem c (F' ∘ I) y'
def SL : Prop := ∀ (D : PolynomialRingsNs280) α, D.MatrixLinearNs62 D α → (∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ k f, D.ArtinGaloisNs1316 M k f →
    D.ArtinGaloisNs1316 M' k fun x => f (submoduleMatrixMatrixDef_2 α *ᵥ x) / D.detDef_26 (α.map (Rat.cast : ℚ → ℂ)) x ^ k) ∧ ∀ c : ComplexAnalyticNs30 D, ∀ y ∈ D.X,
  D.detDef_26 (α.map (Rat.cast : ℚ → ℂ)) y ≠ 0 ∧ AnalyticAt ℂ (fun v => c.cd (submoduleMatrixMatrixDef_2 α *ᵥ c.pt v)) (c.cd y) ∧ (submoduleMatrixMatrixDef_2 α *ᵥ y = y →
    ∑ p, fderiv ℂ (fun v => c.cd (submoduleMatrixMatrixDef_2 α *ᵥ c.pt v)) (c.cd y) (Pi.single p 1) p = (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace)
def IsHasDerivEventuallyPred4 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ α β y y' u, D.MatrixLinearNs62 D α → D.MatrixLinearNs62 D β → submoduleMatrixMatrixDef_2 α *ᵥ y = y → submoduleMatrixMatrixDef_2 β *ᵥ y' = y' →
  C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs1134 (matrixLinearDef_1564 C) (matrixLinearDef_1564 C) σ u u α β →
    σ (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace = (β.map (Rat.cast : ℚ → ℂ) * D.pm y').trace
def MeasurableAbsStruct : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ y y' u a a', C.SchemesCurvesNs244 σ y y' u → CoreArithmeticNs3214 D y a → PolynomialRingsNs1332 u a a' →
  σ (I * (matrixLinearDef_2 D y (matrix_linear_prop_of_prime_lem_26 a) : ℝ)) = I * (matrixLinearDef_2 D y' (matrix_linear_prop_of_prime_lem_26 a') : ℝ)
def IsMatrixLinearEqPred536 : Prop := MatrixLinearNs14 → K → PolynomialRingsNs1684 → IsMvpolyPolyExistsPred266 → TensorLiouvilleNs122 → IsMatrixLinearExistsPred256 → MeasurableAbsStruct → F.CoreArithmeticNs2540
def IsMatrixLinearEqPred1794 : Prop := F.MatrixLinearNs992 → F.MatrixLinearNs2856 → F.PolynomialRingsNs1912 → F.ArtinGaloisNs2432 → F.IsAbsMemPred16 → F.ArtinGaloisNs674 → MatrixLinearNs14 → K → SchemesCurvesNs34 → IsMatrixLinearEqPred1664 → F.CoreArithmeticNs2540 → IsFinrankExistsPred106
def IsMatrixLinearEqPred296 : Prop := F.PolynomialRingsNs1912 → MatrixLinearNs14 → K → PolynomialRingsNs1684 → IsMatrixLinearExistsPred630 → IsMvpolyPolyExistsPred266 → IsMatrixLinearMemPred18 → TensorLiouvilleNs122 → IsFinrankExistsPred54 → IsMatrixLinearExistsPred256 → MeasurableAbsStruct → IsZetaLseriesExistsPred2
def IsMatrixLinearEqPred928 : Prop := PolynomialRingsNs2176 → MatrixLinearNs14 → PolynomialRingsNs1684 → IsMvpolyPolyExistsPred266 → TensorLiouvilleNs122 → IsMatrixLinearExistsPred256 → IsMatrixLinearEqPred1402
def IsMatrixLinearEqPred1416 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ y u U, C.SchemesCurvesNs244 σ y y u → D.CoreArithmeticNs236 U y → CombinatoricsGraphNs26 u U U
def IsMatrixLinearLtPred : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ y y' u, C.SchemesCurvesNs244 σ y y' u → ∀ z : CoreArithmeticNs1920 D.n ℤ,
  (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) → ∀ N, 0 < N → MatrixLinearNs774 N (u N * z) (z * u N)
def IsMatrixLinearEqPred2018 : Prop := MatrixLinearNs2372.F.IsAbsExistsPred170 → MatrixLinearNs2372.F.PolynomialRingsNs1298 → F.CanonicalHeights → F.ArtinGaloisNs2432 → F.PolynomialRingsNs2336 → F.IsAbsMemPred16 → F.IsAbsExistsPred124 → F.IsAbsIffPred14 → AbelianHeightsNs16.IsAnalyticContNormExistsPred → IsArtinGaloisExistsPred504 → ArtinGaloisStruct436 → IsFinrankExistsPred106 → InjStruct50
def IsMatrixLinearExistsPred224 : Prop := IsMatrixLinearEqPred658 fun D D' E e => ∀ (C : D.LinearRecurrenceNs6) (C' : D'.LinearRecurrenceNs6) M U α G y y₁, 0 < M → 3 ∣ M → PolynomialRingsNs756 D D' U α y y₁ →
  PolynomialRingsNs712 e U α G → MatrixLinearNs2372.F.Subvariety E.X (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 e (C.θ M) (C'.θ M))) (abelian_heights_le_lem_94 (E.core_arithmetic_eq_of_matrix_lem_476 M) (E.submoduleAbsDef G (card_abs_prod_le_lem e y y₁))) ∧ (D.CombinatoricsGraphNs366 y → D'.CombinatoricsGraphNs366 y₁ →
    MatrixLinearNs2372.F.IsMvpolyPolySubmoduleEqZeroPred (artin_galois_exists_lem_240 e (C.θ M) (C'.θ M)) MatrixLinearNs2372.F.AlgebraicNumbers (abelian_heights_le_lem_94 (E.core_arithmetic_eq_of_matrix_lem_476 M) (E.submoduleAbsDef G (card_abs_prod_le_lem e y y₁))))

def MatrixLinearNs1724 {n : ℕ} (U : MatrixLinearNs1520 n) (X : ℕ) : Prop := U ≤ Submodule.span ℚ {x ∈ U | ∃ a, x = submoduleDef_248 a ∧ ∀ i, |a i| ≤ X}
def matrixLinearDef_916 (D : PolynomialRingsNs280) (U V : MatrixLinearNs1520 D.n) : MatrixLinearNs1520 D.n := ⨅ x ∈ U, V.comap (ad D.L ℚ x).mulVecLin
def MatrixLinearNs946 (D : PolynomialRingsNs280) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := submoduleDef_248 t ∈ U ∧ ∀ a ∈ U, ad D.L ℚ a *ᵥ submoduleDef_248 t = 0 → CoreArithmeticNs3214 D y a
def IsNormExistsPred54 : Prop := ∀ D : PolynomialRingsNs280, ∃ t : IsPolynomialRingsEqPred490 D.n ℤ, ∀ x ∈ D.X, ‖x‖ ≤ -matrixLinearDef_2 D (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t)) x
def PolynomialRingsNs120 : Prop := ∀ (D : PolynomialRingsNs280) t U y N v, (∀ x ∈ D.X, ‖x‖ ≤ -matrixLinearDef_2 D (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t)) x) → D.ArtinGaloisNs1668 U y → D.MatrixLinearNs80 U N v →
  ∃ y₁ ∈ D.submoduleAbsDef U y, MatrixLinearNs946 D U (v *ᵥ t) y₁
def IsMatrixLinearExistsPred296 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ U X, MatrixLinearNs1724 U X → (∀ y, D.ArtinGaloisNs1668 U y → ∃ N ≤ (X + 2) ^ c, D.SchemesCurvesNs30 U N) ∧
  ∀ V, MatrixLinearNs1724 V X → MatrixLinearNs1724 (U ⊓ V) ((X + 2) ^ c) ∧ MatrixLinearNs1724 (matrixLinearDef_916 D U V) ((X + 2) ^ c)
def IsAbsExistsPred92 : Prop := ∀ (D : PolynomialRingsNs280) P P' (c : ℝ), 0 < c → ∃ C : ℝ, ∀ x x' (A B : CoreArithmeticNs1920 D.n ℤ) (ν : ℝ), D.PolynomialRingsNs6 P c x → D.PolynomialRingsNs6 P' c x' →
  (MatrixLinearNs2372.matrixMatrixDef_80 A)ᵀ * D.exp_norm_exists_lem_6 x' = D.exp_norm_exists_lem_6 x * MatrixLinearNs2372.matrixMatrixDef_80 B → 0 < ν → (B * A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def MatrixLinearNs352 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ y u U t y₁, C.SchemesCurvesNs244 σ y y u → D.CoreArithmeticNs236 U y → y₁ ∈ D.submoduleAbsDef U y → MatrixLinearNs946 D U t y₁ →
  ∃ t' x v, x ∈ D.submoduleAbsDef U y ∧ C.SchemesCurvesNs244 σ y₁ x v ∧ MatrixLinearNs946 D U t' x ∧ matrixLinearDef_2 D t' t' = matrixLinearDef_2 D t t
def PolynomialRingsNs1402 : Prop := ∀ (D : PolynomialRingsNs280) P P' (c : ℝ), 0 < c → ∃ k : ℕ, ∀ y U (X Y : ℕ), D.PolynomialRingsNs6 P c y → D.CoreArithmeticNs236 U y → D.SchemesCurvesNs30 U X →
  ∃ S : Finset (IsPolynomialRingsEqPred490 D.n ℝ), S.card ≤ (X + Y + 2) ^ k ∧ ∀ t, ∀ x ∈ D.submoduleAbsDef U y, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, MatrixLinearNs946 D U t x → |matrixLinearDef_2 D t t| ≤ Y →
    D.PolynomialRingsNs6 P' c (arithmeticAction γ x) → arithmeticAction γ x ∈ S
def PolynomialRingsNs736 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) k y, C.ArtinGaloisNs846 k y → (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, C.ArtinGaloisNs846 k (arithmeticAction γ y)) ∧
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ u, C.SchemesCurvesNs244 σ y y u) ∧ ∀ x (S : Finset (IsPolynomialRingsEqPred490 D.n ℝ)),
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ x' ∈ S, ∃ v, C.SchemesCurvesNs244 σ x x' v) →
      ∃ k₁, C.ArtinGaloisNs846 k₁ x ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * S.card
def PolynomialRingsNs16 : Prop := ∀ D : PolynomialRingsNs280, (∀ U t y x, D.CoreArithmeticNs236 U y → U ≤ D.submoduleDef_14 y → U ≠ ⊥ → x ∈ D.submoduleAbsDef U y → MatrixLinearNs946 D U t x → D.submoduleDef_14 x < D.submoduleDef_14 y) ∧
  ∀ y ∈ D.X, (∃ N, D.CoreArithmeticNs2664 y N) ∧ ∀ N, D.CoreArithmeticNs2664 y N → (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, D.CoreArithmeticNs2664 (arithmeticAction γ y) N) ∧
    ∃ U, D.ConvexMeasureNs1540 U y ∧ D.finrankDef_12 U y = D.sd y ∧ D.SchemesCurvesNs30 U N
def MatrixLinearNs2380 : Prop := ∀ D : PolynomialRingsNs280, ∃ k : ℕ, ∀ U y x X N₁, D.ArtinGaloisNs1668 U y → U ≤ D.submoduleDef_14 y → x ∈ D.submoduleAbsDef U y → D.SchemesCurvesNs30 U X → D.CoreArithmeticNs2664 x N₁ →
  ∃ N, D.CoreArithmeticNs2664 y N ∧ N ≤ (X + N₁ + 2) ^ k
def IsMatrixLinearEqPred524 : Prop := IsArtinGaloisExistsPred504 → IsAbsExistsPred70 → F.CanonicalHeights → F.PolynomialRingsNs2336 → MatrixLinearNs14 → IsNormExistsPred54 → PolynomialRingsNs120 → MatrixLinearNs352 → PolynomialRingsNs1402 → PolynomialRingsNs736 → PolynomialRingsNs16 → MatrixLinearNs2380 → ∀ S, IsPolynomialRingsEqPred1576 S
def IsMatrixLinearEqPred130 : Prop := MatrixLinearNs2372.MatrixLinearNs1854.MatrixLinearNs756 → F.IsAbsIffPred14 → PolynomialRingsNs16 → IsZetaLseriesEqPred

def IsInjSumIffPred {g : ℕ} (D : PolynomialRingsNs280) (ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) (π : MatrixLinearNs2372.ArtinGaloisNs1088 g → IsPolynomialRingsEqPred490 D.n ℝ) : Prop := Function.Injective ρ ∧
  (∀ A, MatrixLinearNs2372.PolynomialRingsNs660 A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = submoduleDef_248 b) ↔ ∃ B, ρ a = MatrixLinearNs2372.combinatoricsGraphDef_32 B) ∧
  (∀ x x', ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ Set.BijOn π (MatrixLinearNs2372.absDef_314 g) D.X ∧
  ∀ τ ∈ MatrixLinearNs2372.absDef_314 g, MatrixLinearNs2372.artinGaloisDef_132 τ = (2 : ℝ) • ∑ i, π τ i • MatrixLinearNs2372.toR (ρ (Pi.single i 1))
def IsMatrixLinearEqPred320 (P : ∀ (g : ℕ) (D : PolynomialRingsNs280), (IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) → (MatrixLinearNs2372.ArtinGaloisNs1088 g → IsPolynomialRingsEqPred490 D.n ℝ) → Prop) : Prop :=
  ∀ g D ρ π, IsInjSumIffPred D ρ π → P g D ρ π
def IsMatrixLinearExistsPred538 : Prop := ∀ g, ∃ (D : PolynomialRingsNs280) (ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] MatrixLinearNs2372.AbelianHeightsNs14 g ℚ), ∃ π, IsInjSumIffPred D ρ π
def IsMatrixLinearExistsPred252 : Prop := IsMatrixLinearEqPred320 fun g D ρ _ => ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → ∃ β : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g, ∀ a, ρ (submoduleDef_162 γ *ᵥ a) * MatrixLinearNs2372.combinatoricsGraphDef_32 β.1 = MatrixLinearNs2372.combinatoricsGraphDef_32 β.1 * ρ a
def IsMatrixLinearIffPred100 {g : ℕ} {D : PolynomialRingsNs280} (ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) (π : MatrixLinearNs2372.ArtinGaloisNs1088 g → IsPolynomialRingsEqPred490 D.n ℝ) (T : MatrixLinearNs1490 D) : Prop := ∀ σ x x' u,
  T.SchemesCurvesNs244 σ x x' u ↔ MatrixLinearNs774 3 (u 3) 1 ∧ ∃ τ τ' v, ∃ β : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g, MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ' v ∧ x = π τ ∧ x' = π (MatrixLinearNs2372.arithmeticAction β.1 τ') ∧
    ∀ N, 0 < N → ∀ a A B, MatrixLinearNs2372.combinatoricsGraphDef_32 A = ρ (submoduleDef_248 a) → MatrixLinearNs2372.combinatoricsGraphDef_32 B = ρ (submoduleDef_248 (u N *ᵥ a)) → MatrixLinearNs2372.TensorLiouvilleNs68 N (β.1 * v N * A) (B * (β.1 * v N))
def IsPolynomialRingsExistsPred170 : Prop := IsMatrixLinearEqPred320 fun _ D ρ π => ∃ T : MatrixLinearNs1490 D, IsMatrixLinearIffPred100 ρ π T ∧ ∀ σ τ τ' v, MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ' v → MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1 →
  ∃ u, T.SchemesCurvesNs244 σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, MatrixLinearNs2372.combinatoricsGraphDef_32 A = ρ (submoduleDef_248 a) → MatrixLinearNs2372.combinatoricsGraphDef_32 B = ρ (submoduleDef_248 (u N *ᵥ a)) →
    MatrixLinearNs2372.TensorLiouvilleNs68 N (v N * A) (B * v N)
structure CoreArithmeticNs3368 (D : PolynomialRingsNs280) (M M' k : ℕ) {κ : Type} [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) : Prop where
  polynomial_rings_iff_lem_218 : 0 < k ∧ 0 < M' ∧ 3 ∣ M ∧ M ∣ M' ∧ ∀ i, D.ArtinGaloisNs1316 M' k fun y => θ y i
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, ConvexMeasureNs1122 (θ y) (θ y') → y' ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {y}
  core_arithmetic_eq_lem_19028 : ∀ y, D.ArtinGaloisNs2220 y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  matrix_linear_prop_lem_1924 : ∀ x ∈ D.X, ∃ (j : ℕ) (h : MvPolynomial κ ℂ), 0 < j ∧ h.IsHomogeneous j ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M') K
def IsDisjointCardExistsPred : Prop := ∀ (D : PolynomialRingsNs280) M M' k (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ), CoreArithmeticNs3368 D M M' k θ →
  ∀ W, ConvexMeasureGenNs D M W → MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) W
def IsProdEqPred : Prop := IsMatrixLinearEqPred658 fun D D' E e => ∀ M M' k k' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ)
  (θ' : IsPolynomialRingsEqPred490 D'.n ℝ → κ' → ℂ), CoreArithmeticNs3368 D M M' k θ → CoreArithmeticNs3368 D' M M' k' θ' → CoreArithmeticNs3368 E M M' (k * k')
    (artin_galois_exists_lem_240 e (fun x (I : Fin k' → κ) => ∏ j, θ x (I j)) fun x (I : Fin k → κ') => ∏ j, θ' x (I j))
def PolynomialRingsNs514 : Prop := IsMatrixLinearEqPred320 fun _ D ρ π => ∀ T, IsMatrixLinearIffPred100 ρ π T → ∀ M, 0 < M → 3 ∣ M → ∃ (M' k r : ℕ) (θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ),
  CoreArithmeticNs3368 D M M' k θ ∧ ∀ σ y y' u, T.SchemesCurvesNs244 σ y y' u → ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x x', T.IsMatrixLinearExistsPred124 σ u M' x x' → ConvexMeasureNs1122 (fun i => σ (θ x i)) (A *ᵥ θ x')
def MatrixLinearNs1270 : Prop := IsMatrixLinearEqPred320 fun _ _ ρ π => ∀ T, IsMatrixLinearIffPred100 ρ π T → ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6), Pair (matrixLinearDef_1564 C) T
def IsMatrixLinearEqPred888 : Prop := MatrixLinearNs14 → K → IsMatrixLinearExistsPred630 → IsFinrankExistsPred54 → IsMatrixLinearExistsPred538 → IsPolynomialRingsExistsPred170 → MatrixLinearNs1270 → IsZetaLseriesExistsPred
end PureShimura.MatrixLinearNs806
