import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2324
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2020
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs Eqv matrixMatrixDef_106)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p}
def IsPrimeExistsPred202 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 D)) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (g : CoreArithmeticNs3436 D (S.C D)) => PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 D)) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 D)) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (ζ : ℂ) => IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime] (v : ArtinGaloisNs2550 p),
  c < p → ArtinGaloisNs1064.LinearRecurrenceNatNs8 v → v.σ ζ = ζ → ∃ e : ConvexMeasureNs1330 D (S.C D) p, e.v = v ∧ e.toCoreArithmeticNs3436 = g
def IsCoreArithmeticExistsPred110 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 4)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e _ => ∀ M, ∀ a ∈ e.𝒜 M, (∃ φ, CoreArithmeticNs3762.Lift a φ) ∧ ∀ φ, CoreArithmeticNs3762.Lift a φ →
  (e.complex_analytic_eq_lem_4 a φ).ConvexMeasureSitesNs2 p e.H e.μ ⊤ ∧ ∀ φ', CoreArithmeticNs3762.Lift a φ' → ∀ (A : Type) [CommRing A] (ψ : A →+* A) x G, MatrixLinearNs1720 p A → Lift p ψ →
    CoreArithmeticNs2796 p e.H (e.complex_analytic_eq_lem_4 a φ) ψ x G → CoreArithmeticNs2796 p e.H (e.complex_analytic_eq_lem_4 a φ') ψ x G
def IsPrimeCoprimeAbsExistsPred2 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 10)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D C p _} e c => (∀ S ∈ ({MatrixLinearNs806 D p, e.IsAbsExistsPred234} ∪ {S | ∃ M, S = matrix_linear_exists_lem_1216 D p M} : Set (Set _)), 1 ∈ S ∧
    ∀ a ∈ S, IsUnit a ∧ a⁻¹ ∈ S ∧ ∀ b ∈ S, a * b ∈ S) ∧ e.IsAbsExistsPred234 ⊆ MatrixLinearNs806 D p ∧
  (∀ a ∈ MatrixLinearNs806 D p, (∃ N, CoreArithmeticNs2324 N a) ∧ ∃ d α, Nat.Coprime d p ∧ CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α ∧ (matrix_linear_prop_lem_860 p α)⁻¹ * a ∈ matrix_linear_exists_lem_1216 D p 3) ∧
  (∀ y y' u, C.SchemesCurvesNs244 e.v.σ y y' u → ∃ u' ∈ matrix_linear_exists_lem_1216 D p 3, MatrixLinearNs2860 u u') ∧
  ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (h : IsPolynomialRingsEqPred490 D.n ℚ_[q.1.1]), CoreArithmeticNs1450.MatrixLinearNs2588 D q.1.1 h → ∃ τ ∈ e.IsAbsExistsPred234,
    (∀ q', q' ≠ q → τ.map (· q') = 1) ∧ ∀ (x : IsPolynomialRingsEqPred490 D.n ℚ_[q.1.1]) (i : ℤ), ad D.L _ h *ᵥ x = (i : ℚ_[q.1.1]) • x →
      τ.map (· q) *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c * i) • x
def IsCoreArithmeticExistsPred260 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 11)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => (∀ P : ArtinGaloisNs1088 e, P.ConvexMeasureSitesNs2 → PolynomialRingsNs6 P P ∧ (∃ E c x, ArtinGaloisNs1958 (⟨P.y, P.a, E⟩ : ArtinGaloisNs1088 e) c x 1) ∧
    (∃ Q b, PolynomialRingsNs6 P Q ∧ MatrixLinearNs2044 Q 1 b) ∧ ∀ k ∈ matrix_linear_exists_lem_1216 D p 3, PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 k) → k = 1) ∧
  (∀ P Q : ArtinGaloisNs1088 e, (Eq P Q → Eq Q P) ∧ (PolynomialRingsNs6 P Q → PolynomialRingsNs6 Q P ∧ (∀ T, PolynomialRingsNs6 Q T ∨ Eq Q T → PolynomialRingsNs6 P T) ∧
    ∀ η ∈ MatrixLinearNs806 D p, PolynomialRingsNs6 (P.core_arithmetic_eq_lem_134 η) (Q.core_arithmetic_eq_lem_134 η))) ∧
  ∀ (P : ArtinGaloisNs1088 e) c x h, ArtinGaloisNs1958 P c x h → (∀ η ∈ e.IsAbsExistsPred234, ∃ c' x' h', ArtinGaloisNs1958 (P.core_arithmetic_eq_lem_134 η) c' x' h') ∧ (∀ Q c' x' h', PolynomialRingsNs6 P Q → ArtinGaloisNs1958 Q c' x' h' →
      ∃ x'' h'', ArtinGaloisNs1958 Q c x'' h'' ∧ ∀ f, e.v.ν (x'' f - x f).1 < 1) ∧ (∀ x', (∀ f, e.v.ν (x' f - x f).1 < 1) → ∀ h',
      ∃ Q, PolynomialRingsNs6 P Q ∧ ArtinGaloisNs1958 Q c x' h') ∧ (∀ Q, PolynomialRingsNs6 P Q → ArtinGaloisNs1958 Q c x h → Eq P Q) ∧
    ∀ η ∈ e.IsAbsExistsPred234, ∀ c' x' h', ArtinGaloisNs1958 (P.core_arithmetic_eq_lem_134 η) c' x' h' → ∃ k ∈ MatrixLinearNs1452.G e.H ⊤ e.w.V.toSubring, CoreArithmeticNs3732 e.H e.μ k ∧ h = h' * k
def IsCoreArithmeticExistsPred36 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 13)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e _ => (∀ P Q : ArtinGaloisNs1088 e, ArtinGaloisNs2082 P Q → ArtinGaloisNs2082 Q P ∧ (∀ T, ArtinGaloisNs2082 Q T ∨ Eq Q T → ArtinGaloisNs2082 P T) ∧
    (∀ η ∈ e.IsAbsExistsPred234, ArtinGaloisNs2082 (P.core_arithmetic_eq_lem_134 η) (Q.core_arithmetic_eq_lem_134 η)) ∧ (∀ g, ArtinGaloisNs2082 (P.matrix_linear_exists_lem g) (Q.matrix_linear_exists_lem g)) ∧
    ∀ c x h c' x' h', ArtinGaloisNs1958 P c x h → ArtinGaloisNs1958 Q c' x' h' → IsUnit h → CoreArithmeticNs3732 e.H e.μ (h⁻¹ * h') → Eq P Q) ∧
  ∀ (P : ArtinGaloisNs1088 e) h b, MatrixLinearNs2044 P h b → ArtinGaloisNs2082 P P ∧ (∃ k ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.tensorPower e.μ e.ϖ) ∧
    (∀ η ∈ e.IsAbsExistsPred234, ∃ h', MatrixLinearNs2044 (P.core_arithmetic_eq_lem_134 η) h' b ∧ e.CoreArithmeticNs2776 h h') ∧
    (∀ g ∈ MatrixLinearNs1452.G e.H ⊤ ⊤, MatrixLinearNs2044 (P.matrix_linear_exists_lem g) (g * h) (g * b * (g.map e.σ)⁻¹)) ∧
    (∀ Q h' b', MatrixLinearNs2044 Q h' b' → (ArtinGaloisNs2082 P Q → b = b' ∧ e.CoreArithmeticNs2776 h h') ∧ (PolynomialRingsNs6 P Q → ∃! g, g ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ ∧ ArtinGaloisNs2082 P (Q.matrix_linear_exists_lem g))) ∧
    ∀ Z, AbelianHeightsNs112 e.H e.μ ⊤ Z → (∀ i, e.v.ν (Z i) ^ (p - 1) < (p : ℝ)⁻¹) →
      ∃ Q c x h', ArtinGaloisNs2082 P Q ∧ ArtinGaloisNs1958 Q c x h' ∧ CoreArithmeticNs3732 e.H e.μ (h'⁻¹ * (e.C h * ex e.H Z))
def IsCoreArithmeticExistsPred286 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 11)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e _ => ∀ (f : ℕ) (P : ArtinGaloisNs1088 e), (∀ c x h, ArtinGaloisNs1958 P c x h → ∃ P', CoreArithmeticNs3204 (e.v.σ ^ f) P P') ∧
  ∀ P', CoreArithmeticNs3204 (e.v.σ ^ f) P P' → (∀ Q Q', CoreArithmeticNs3204 (e.v.σ ^ f) Q Q' → (Eq P Q → Eq P' Q') ∧ (PolynomialRingsNs6 P Q → PolynomialRingsNs6 P' Q') ∧ (ArtinGaloisNs2082 P Q → ArtinGaloisNs2082 P' Q')) ∧
    (∀ η ∈ e.IsAbsExistsPred234, CoreArithmeticNs3204 (e.v.σ ^ f) (P.core_arithmetic_eq_lem_134 η) (P'.core_arithmetic_eq_lem_134 η)) ∧
    (∀ g, CoreArithmeticNs3204 (e.v.σ ^ f) (P.matrix_linear_exists_lem g) (P'.matrix_linear_exists_lem (g.map (e.σ ^ f : e.K ≃+* e.K)))) ∧
    (∀ P'', CoreArithmeticNs3204 e.v.σ P' P'' → CoreArithmeticNs3204 (e.v.σ ^ (f + 1)) P P'') ∧
    ∀ h b, MatrixLinearNs2044 P h b → MatrixLinearNs2044 P' (h.map (e.σ ^ f : e.K ≃+* e.K)) (b.map (e.σ ^ f : e.K ≃+* e.K))
def IsCardExistsPred70 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 14)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e c => ∀ (M N : ℕ) γ θ (ι : Type) (s : Finset ι) (P : ι → ArtinGaloisNs1088 e) (a : ι → CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)),
  ConvexMeasureSitesNs p M → (M * N * p) ^ c < s.card → θ ∈ MatrixLinearNs806 D p → (∀ i ∈ s, IsCoreArithmeticExistsPred90 (P i) γ ∧ PolynomialRingsNs6 (P i) ((P i).core_arithmetic_eq_lem_134 θ) ∧
    a i ∈ MatrixLinearNs806 D p ∧ CoreArithmeticNs2324 1 ((a i)⁻¹ * γ * a i) ∧ CoreArithmeticNs2324 N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ matrix_linear_exists_lem_1216 D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.IsAbsExistsPred234 ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ PolynomialRingsNs6 ((P i).core_arithmetic_eq_lem_134 η) (P j)
def IsCoreArithmeticExistsPred352 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 13)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e _ => ∀ Λ (P : ArtinGaloisNs1088 e) h b h', MatrixLinearNs2044 P h b → e.CoreArithmeticNs2776 h h' → h' ∈ MatrixLinearNs1452.G e.H Λ ⊤ →
  (∃ k ∈ MatrixLinearNs1452.G e.H Λ e.W.toSubring, h'⁻¹ * b * h'.map e.σ = k * e.H.tensorPower e.μ e.ϖ) → ∃ Δ : ArtinGaloisNs88 Λ P, Δ.h = h'
def IsCoreArithmeticExistsPred528 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 D)) (PureShimuraBounds.Y.convex_measure_le_lem_54 3) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 D)) (PureShimuraBounds.Y.convex_measure_le_lem_54 3) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (ζ : ℂ) => 0 < c ∧ IsAlgebraic ℚ ζ ∧ ∀ p (v : ArtinGaloisNs2550 p) x 𝔱 (f : ℕ) u,
  c < p → v.σ ζ = ζ → c ∣ f → LinearRecurrenceNs158 D 𝔱 x →
  (S.C D).SchemesCurvesNs244 (v.σ ^ f) x x u → ∃ δ, LinearRecurrenceNs20 D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ f • δ) ∧ ∀ M, ConvexMeasureSitesNs p M → Eqv p M δ (matrixMatrixDef_106 (u M))
def IsPrimeExistsPred80 : Prop := ∀ (D : PolynomialRingsNs280) (r₀ : ℕ), 0 < r₀ → PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 r₀)) (PureShimuraBounds.Y.convex_measure_le_lem_54 4) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] x 𝔱 δ' (g : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (f : ℕ),
  0 < f → LinearRecurrenceNs158 D 𝔱 x → LinearRecurrenceNs20 D 𝔱 δ' → Lie.MatrixLinearNs34 D.L g → (∀ a ∈ 𝔱, (g *ᵥ fun i _ => (a i : ℚ_[_])) = fun i _ => (a i : ℚ_[_])) →
  g ^ f = matrix_linear_prop_lem_860 p δ' → ∃ δ, LinearRecurrenceNs20 D 𝔱 δ ∧ δ ^ f = δ' ^ c ∧ ∀ q, q.1.1 ∣ r₀ → (matrix_linear_prop_lem_860 p δ).map (· q) = (g ^ c).map (· q)
end PureShimura.CoreArithmeticNs1734
