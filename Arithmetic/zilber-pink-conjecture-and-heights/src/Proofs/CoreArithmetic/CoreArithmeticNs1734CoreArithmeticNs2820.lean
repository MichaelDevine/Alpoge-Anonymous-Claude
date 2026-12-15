import Proofs.CoreArithmetic.CoreArithmeticNs1734IdealExistsPred74
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2020
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix MvPowerSeries
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p}
section
variable {L : ℕ} (a a' : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w 𝒞 e.s L) {A : Type} [CommRing A]
variable (r : PolynomialRingsNs1660 e.toLoc)
end
variable {r : PolynomialRingsNs1660 e.toLoc} {N : ℕ} (𝔞 : MatrixLinearNs2008 r N)
def CoreArithmeticNs2820 (h_step_hyp_11836 : ℕ) (Sₜ : PureShimuraBounds.Y.CoreArithmeticNs2664) (Q : ∀ {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] (e : ConvexMeasureNs1330 D 𝒞 p), PolynomialRingsNs1660 e.toLoc → ℕ → Prop) : Prop :=
  CoreArithmeticNs3250 (h_step_hyp_11836 := h_step_hyp_11836) (Sₜ := Sₜ) fun e c => ∀ r, Q e r c
theorem CoreArithmeticNs2820.up {h_step_hyp_25842 h_step_hyp_11836 h_step_hyp_20562 : ℕ} {Sₜ h_step_hyp_39674 : PureShimuraBounds.Y.CoreArithmeticNs2664} {Q} (h_step_hyp_44006 : CoreArithmeticNs2820 (h_step_hyp_11836 := h_step_hyp_25842) (Sₜ := h_step_hyp_39674) Q) [h_eq_hyp_5898 : PureShimuraBounds.Y.AbelianHeightsNs314 Sₜ h_step_hyp_39674 h_step_hyp_20562]
    [PureShimuraBounds.Y.Le (Nat.add h_step_hyp_25842 h_step_hyp_20562) h_step_hyp_11836] : CoreArithmeticNs2820 (h_step_hyp_11836 := h_step_hyp_11836) (Sₜ := Sₜ) Q := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up h_step_hyp_44006
def IsCoreArithmeticMemPred52 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 9)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e _ => IsWittSubspacePropPred38 e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ c ∈ e.𝒜 M, ∀ η g κ x G (x' : c.R →+* O) Γ,
  CoreArithmeticNs3762.Over c a' η g 1 → MatrixLinearNs1196 e a φ x G → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) → CoreArithmeticInjNs2 e c j x' →
  ArtinGaloisNs2456 e N a a' κ j x (x'.comp η) (g.1.map x' * Γ) → ArtinGaloisNs2456 e N a c κ j x x' Γ
def IsInjMemPred : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => ∀ L N, ∀ a ∈ e.𝒜 L, ∀ a' ∈ e.𝒜 L, ∀ κ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ,
  (∀ (B : Type) [CommRing B] (β : A →+* B), (MatrixLinearNs4 e N a a' κ j x x' Γ → MatrixLinearNs4 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (Function.Injective β → MatrixLinearNs4 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → MatrixLinearNs4 e N a a' κ j x x' Γ) ∧
    (IsSaturated p β → IsRegular (p : B) → ArtinGaloisNs2456 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → ArtinGaloisNs2456 e N a a' κ j x x' Γ)) ∧
  (ArtinGaloisNs2456 e N a a' κ j x x' Γ → (∀ (B : Type) [CommRing B] (β : A →+* B), ArtinGaloisNs2456 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (MatrixLinearNs1720 p A → MatrixLinearNs4 e N a a' κ j x x' Γ ∧ CoreArithmeticNs3732 e.H e.μ Γ) ∧ (∀ κ', IsNormLePred52 L κ κ' → ArtinGaloisNs2456 e N a a' κ' j x x' Γ) ∧
    ∀ L' d, ∀ b ∈ e.𝒜 L', ∀ b' ∈ e.𝒜 L', ∀ η g α η' g' α', ∀ κ' ∈ matrix_linear_exists_lem_1216 D p 3, Nat.Coprime d p → L' * d ^ 2 ∣ L → 3 ∣ L' → κ ∈ matrix_linear_exists_lem_1216 D p 3 →
      CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α → CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α' → CoreArithmeticNs3762.Over a b η g α → CoreArithmeticNs3762.Over a' b' η' g' α' → κ' * matrix_linear_prop_lem_860 p α = matrix_linear_prop_lem_860 p α' * κ →
      ArtinGaloisNs2456 e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x))
def IsIdealCoprimeIffPred : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 5)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => ∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α d, Nat.Coprime d p → CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α →
  CoreArithmeticNs3762.Over a b η g α → ∀ (A : Type) [CommRing A] (x : a.R →+* A), (∀ φ G k, MatrixLinearNs1720 p A → Lift p φ →
    (IsIdealExistsPred74 a φ G x (k * g.1.map x) ↔ IsIdealExistsPred74 b φ G (x.comp η) k)) ∧ ∀ I (π : A) x' Y, MatrixLinearNs1610 p I π → TensorLiouvilleNs16 (Ideal.span {π}) x x' →
    IsIdealEqPred28 a I x x' Y → IsIdealEqPred28 b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x)
def IsIdealCoprimeExistsPred6 : Prop := CoreArithmeticNs2820 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 5)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e r _ => IsInjAbsLePred4 e → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M),
  ∀ N κ f f' Γ k k' j d, IsCoreArithmeticEqPred2976 a a' r N κ f f' (k'⁻¹ * Γ * k) → CoreArithmeticNs3786 p e.H ⊤ (2 * N) Γ → (∀ l ∈ ({k, k'} : Set _), IsArtinGaloisNeZeroPred6 e.H ⊤ l ∧ CoreArithmeticNs3732 e.H e.μ l) →
  r.ArtinGaloisNs2818 ⊤ j Γ → 2 * j ≤ d → ∀ (i : MatrixLinearNs1250 1 e.W →+* r.A d) (u π : r.A d), (r.A d).subtype.comp i = r.ι → u.1 = p * r.τ⁻¹.1 ^ d →
  π.1 = p * r.τ⁻¹.1 ^ j → ∃ x' Y, TensorLiouvilleNs16 (Ideal.span {π}) (i.comp f') x' ∧ IsIdealEqPred28 a' (Ideal.span {u}) (i.comp f') x' Y ∧
    ArtinGaloisNs2456 e N a a' κ (r.ι.comp C) (r.ι.comp f) ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) ∧
    ∀ t ev, r.PolynomialRingsNs1928 d t ev → ∃ α y, CoreArithmeticNs1322 e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map ev)
def IsCoprimeExistsPred : Prop := CoreArithmeticNs2820 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 15)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e r _ => IsInjAbsLePred4 e → ∀ N (𝔞 : MatrixLinearNs2008 r N) (P : ArtinGaloisNs1088 e), MatrixLinearNs718 P 𝔞.h 𝔞.b → P.a ∈ matrix_linear_exists_lem_1216 D p 3 →
  ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E, a.ArtinGaloisNs2186 (e.ι.comp x) P.y E → ∃ a' x' Q, 𝔞.CoreArithmeticNs24 a a' x x' P Q
def IsCoprimeExistsPred18 : Prop := CoreArithmeticNs2820 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 17)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e r _ => IsInjAbsLePred4 e → ∀ N (𝔞 : MatrixLinearNs2008 r N) (M : ℕ) (P Q : ArtinGaloisNs1088 e), M.Coprime p → MatrixLinearNs718 P 𝔞.h 𝔞.b → 𝔞.ArtinGaloisNs1958 M P Q →
  P.a ∈ matrix_linear_exists_lem_1216 D p 3 → Q.a ∈ matrix_linear_exists_lem_1216 D p 3 → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ a' ∈ e.𝒜 (3 * M ^ 2), ∀ x E x' E', a.ArtinGaloisNs2186 x P.y E → a'.ArtinGaloisNs2186 x' Q.y E' →
    ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.CoreArithmeticNs24 a a' x₀ x₀' P Q
def IsCoreArithmeticExistsPred240 : Prop := CoreArithmeticNs2820 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 21)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e r _ => IsInjAbsLePred4 e → ∀ N (𝔞 : MatrixLinearNs2008 r N) (P : ArtinGaloisNs1088 e), MatrixLinearNs718 P 𝔞.h 𝔞.b → (∃ Q, 𝔞.AbelianHeightsNs16 P Q) ∧
  ∀ Q Q', 𝔞.AbelianHeightsNs16 P Q → 𝔞.AbelianHeightsNs16 P Q' → Eq Q Q'
def IsCoreArithmeticMemPred24 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 5)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => IsInjAbsLePred4 e → IsWittSubspacePropPred38 e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ matrix_linear_exists_lem_1216 D p 3, ∀ (B : Type) [CommRing B]
  (i : e.W →+* B) (ψ : B →+* B) (β : B →+* PowerSeries O) (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ Z, MatrixLinearNs1720 p B → Lift p ψ →
  IsSaturated p β → β.comp i = PowerSeries.C.comp j → φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → φ'.comp β = β.comp ψ →
  MatrixLinearNs1196 e a ψ x G → MatrixLinearNs1196 e a' ψ x' G' → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) → Pair p e.H e.μ ⊤ ψ (2 * N) G G' Γ → AbelianHeightsNs112 e.H e.μ ⊤ Z →
  CoreArithmeticNs3732 e.H e.μ (ex e.H ((p : B) • Z) * Γ) → let β₀ := PowerSeries.constantCoeff.comp β
  IsMatrixLinearExistsPred478 a a' N κ j (β₀.comp x) (β₀.comp x') (Γ.map β₀) → IsMatrixLinearExistsPred478 a a' N κ i x x' Γ
def IsCoreArithmeticEqPred1492 : Prop := CoreArithmeticNs2820 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 12)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e r _ => IsInjAbsLePred4 e → ∀ N (𝔞 𝔟 : MatrixLinearNs2008 r N) P Q, 𝔞.b = 𝔟.b → 𝔞.h = 𝔟.h → 𝔞.h' = 𝔟.h' → 𝔞.AbelianHeightsNs16 P Q → 𝔟.AbelianHeightsNs16 P Q
def IsCoreArithmeticExistsPred334 : Prop := CoreArithmeticNs2820 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 15)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e r _ => IsInjAbsLePred4 e → ∀ N (𝔞 : MatrixLinearNs2008 r N) P Q P' Q' h h' G₀', 𝔞.AbelianHeightsNs16 P Q → ArtinGaloisNs2082 P P' → ArtinGaloisNs2082 Q Q' → MatrixLinearNs718 P' h 𝔞.b →
  e.CoreArithmeticNs2910 ⊤ 𝔞.b h' G₀' → e.CoreArithmeticNs2776 𝔞.h' h' → MatrixLinearNs718 Q' (e.mvpolyPolyMvpolyDef_246 𝔞.b N h') 𝔞.b → ∃ 𝔟 : MatrixLinearNs2008 r N, 𝔟.b = 𝔞.b ∧ 𝔟.h = h ∧ 𝔟.h' = h' ∧ 𝔟.AbelianHeightsNs16 P' Q'
def IsCoreArithmeticExistsPred192 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 15)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e _ => ∀ (P : ArtinGaloisNs1088 e) h b, (MatrixLinearNs718 P h b → (∃ G, e.CoreArithmeticNs2910 ⊤ b h G) ∧ (∀ Q, Eq P Q → MatrixLinearNs718 Q h b) ∧
    (∀ η ∈ e.IsAbsExistsPred234, MatrixLinearNs718 (P.core_arithmetic_eq_lem_134 η) h b) ∧ ∀ N h' G, e.CoreArithmeticNs2910 ⊤ b h' G → e.CoreArithmeticNs2910 ⊤ b (e.mvpolyPolyMvpolyDef_246 b N h') (G.map (e.artinGaloisDef_1360 ^ N : _ →+* _))) ∧
  ∀ h' G, MatrixLinearNs2044 P h b → e.CoreArithmeticNs2776 h h' → e.CoreArithmeticNs2910 ⊤ b h' G → ∃ Q, ArtinGaloisNs2082 P Q ∧ MatrixLinearNs718 Q h' b
def IsCoreArithmeticExistsPred246 : Prop := CoreArithmeticNs2820 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 19)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e r _ => IsInjAbsLePred4 e → ∀ N (𝔞 : MatrixLinearNs2008 r N) P Q, 𝔞.AbelianHeightsNs16 P Q → (∀ η ∈ e.IsAbsExistsPred234, 𝔞.AbelianHeightsNs16 (P.core_arithmetic_eq_lem_134 η) (Q.core_arithmetic_eq_lem_134 η)) ∧
  ∀ g ∈ MatrixLinearNs1452.G e.H ⊤ ⊤, ∃ 𝔟 : MatrixLinearNs2008 r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.AbelianHeightsNs16 (P.matrix_linear_exists_lem g) (Q.matrix_linear_exists_lem g)
def IsCoreArithmeticExistsPred414 : Prop := CoreArithmeticNs2820 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 12)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e r _ => ∀ N (𝔞 : MatrixLinearNs2008 r N) P Q P' Q', 𝔞.AbelianHeightsNs16 P Q → CoreArithmeticNs3204 e.v.σ P P' → CoreArithmeticNs3204 e.v.σ Q Q' →
  ∃ 𝔟 : MatrixLinearNs2008 r N, 𝔟.b = 𝔞.b.map e.σ ∧ 𝔟.h' = 𝔞.h'.map e.σ ∧ 𝔟.AbelianHeightsNs16 P' Q'
def IsCoreArithmeticExistsPred520 : Prop := CoreArithmeticNs2820 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 20)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e r c => IsInjAbsLePred4 e → ∀ N P h b h' Q Λ (Δ : ArtinGaloisNs88 Λ P) (Δ' : ArtinGaloisNs88 Λ Q), MatrixLinearNs2044 P h b → convexMeasureDef_670 r N P h' Q →
  e.artinGaloisDef_1172 Λ e.μ b Δ.h → e.artinGaloisDef_1172 Λ e.μ b h' → ∃ U U' ev matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g, Δ.ArtinGaloisNs2186 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧
    Δ'.ArtinGaloisNs2186 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g ∧ CombinatoricsGraphNs820 (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
end PureShimura.CoreArithmeticNs1734
