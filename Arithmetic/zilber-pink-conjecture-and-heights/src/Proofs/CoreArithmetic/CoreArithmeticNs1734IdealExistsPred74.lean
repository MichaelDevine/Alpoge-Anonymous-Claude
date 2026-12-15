import Proofs.CoreArithmetic.CoreArithmeticNs1734MatrixLinearNs1250
import Proofs.SchemesCurves.CoreArithmeticNs1734CoprimeEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix MvPowerSeries

variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p}
section
variable {L : ℕ} (a a' : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w 𝒞 e.s L) {A : Type} [CommRing A]
def IsIdealExistsPred74 (φ : A →+* A) (G : CoreArithmeticNs1920 e.s.N A) (x : a.R →+* A) (k : CoreArithmeticNs1920 e.s.N A) : Prop :=
  ∃ φ₀, CoreArithmeticNs3762.Lift a φ₀ ∧ ConvexMeasureNs1988 p e.H e.μ ⊤ (e.complex_analytic_eq_lem_4 a φ₀) φ G x k
def IsIdealEqPred28 (I : Ideal A) (x x' : a.R →+* A) (Y : CoreArithmeticNs1920 e.s.N A) : Prop := ∀ φ₀, SchemesCurvesNs588 e.H (e.complex_analytic_eq_lem_4 a φ₀) I x x' Y
def IsSubmoduleLtPred2 (P : ArtinGaloisNs1088 e) (x : a.R →+* e.W) (h : CoreArithmeticNs1920 e.s.N e.K) (k : CoreArithmeticNs1920 e.s.N e.W) : Prop :=
  ∃ E₀, a.ArtinGaloisNs2186 (e.ι.comp x) P.y E₀ ∧ P.E = e.C (h * k.map e.W.subtype) * E₀
def IsMatrixLinearExistsPred478 (N : ℕ) (κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (j : e.W →+* A) (x : a.R →+* A) (x'' : a'.R →+* A) (Γ : CoreArithmeticNs1920 e.s.N A) : Prop :=
  ∃ x' Y, IsIdealEqPred28 a' (Ideal.span {(p : A)}) x'' x' Y ∧ ArtinGaloisNs2456 e N a a' κ j x x' (Y * Γ)
variable (r : PolynomialRingsNs1660 e.toLoc)
def IsIdealPrimeValExistsPred2 (P : ArtinGaloisNs1088 e) (h : CoreArithmeticNs1920 e.s.N e.K) (G : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)) (f : a.R →+* MatrixLinearNs1250 1 e.W) (k : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)) : Prop :=
  IsIdealExistsPred74 a r.φ₁ G f k ∧ IsSubmoduleLtPred2 a P (constantCoeff.comp f) h (k.map constantCoeff)
def IsCoreArithmeticEqPred2976 (N : ℕ) (κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (f : a.R →+* MatrixLinearNs1250 1 e.W) (f' : a'.R →+* MatrixLinearNs1250 1 e.W) (Γ : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)) : Prop :=
  IsMatrixLinearExistsPred478 a a' N κ (r.ι.comp C) (r.ι.comp f) (r.ι.comp f') (Γ.map r.ι)
end
structure MatrixLinearNs2008 (r : PolynomialRingsNs1660 e.toLoc) (N : ℕ) where
  b : CoreArithmeticNs1920 e.s.N e.K
  h : CoreArithmeticNs1920 e.s.N e.K
  h' : CoreArithmeticNs1920 e.s.N e.K
  G : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)
  G' : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)
  Γ : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)
  ok : IsCoreArithmeticExistsPred56 e.toLoc r ⊤ N b h h' G G' Γ
def MatrixLinearNs718 (P : ArtinGaloisNs1088 e) (h b : CoreArithmeticNs1920 e.s.N e.K) : Prop := ∃ k ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring, CoreArithmeticNs3732 e.H e.μ k ∧ MatrixLinearNs2044 P (h * k) b
variable {r : PolynomialRingsNs1660 e.toLoc} {N : ℕ} (𝔞 : MatrixLinearNs2008 r N)
def MatrixLinearNs2008.CoreArithmeticNs24 {L : ℕ} (a a' : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w 𝒞 e.s L) (x : a.R →+* e.W) (x' : a'.R →+* e.W) (P Q : ArtinGaloisNs1088 e) : Prop :=
  a ∈ e.𝒜 L ∧ a' ∈ e.𝒜 L ∧ P.a ∈ matrix_linear_exists_lem_1216 D p 3 ∧ Q.a ∈ matrix_linear_exists_lem_1216 D p 3 ∧ ∃ f k f' k', constantCoeff.comp f = x ∧ constantCoeff.comp f' = x' ∧
    IsIdealPrimeValExistsPred2 a r P 𝔞.h 𝔞.G f k ∧ IsIdealPrimeValExistsPred2 a' r Q (e.mvpolyPolyMvpolyDef_246 𝔞.b N 𝔞.h') (𝔞.G'.map (r.φ₁ ^ N : _ →+* _)) f' k' ∧
    IsCoreArithmeticEqPred2976 a a' r N (Q.a * P.a⁻¹) f f' (k'⁻¹ * abelianHeightsDef_598 r.φ₁ 𝔞.G 𝔞.Γ N * k)
def MatrixLinearNs2008.ArtinGaloisNs1958 (M : ℕ) (P Q : ArtinGaloisNs1088 e) : Prop := ∃ P' Q' a a' x x', Eq P P' ∧ Eq Q Q' ∧ 𝔞.CoreArithmeticNs24 (L := 3 * M ^ 2) a a' x x' P' Q'
def MatrixLinearNs2008.AbelianHeightsNs16 (P Q : ArtinGaloisNs1088 e) : Prop := MatrixLinearNs718 P 𝔞.h 𝔞.b ∧ MatrixLinearNs718 Q (e.mvpolyPolyMvpolyDef_246 𝔞.b N 𝔞.h') 𝔞.b ∧ ∀ M : ℕ, M.Coprime p → 𝔞.ArtinGaloisNs1958 M P Q
variable (r) in
def convexMeasureDef_670 (N : ℕ) (P : ArtinGaloisNs1088 e) (h' : CoreArithmeticNs1920 e.s.N e.K) (Q : ArtinGaloisNs1088 e) : Prop := ∃ (𝔞 : MatrixLinearNs2008 r N) (P₁ Q₁ : ArtinGaloisNs1088 e), ArtinGaloisNs2082 P P₁ ∧ ArtinGaloisNs2082 Q₁ Q ∧
  (∃ h, MatrixLinearNs2044 Q h 𝔞.b) ∧ e.CoreArithmeticNs2776 h' 𝔞.h' ∧ 𝔞.AbelianHeightsNs16 P₁ Q₁
def IsPrimeEqPred122 (Q : ∀ {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] (e : ConvexMeasureNs1330 D 𝒞 p), PolynomialRingsNs1660 e.toLoc → ℕ → Prop) : Prop :=
  IsPrimePrimeExistsPred fun e c => ∀ r, Q e r c

def IsCoreArithmeticMemPred56 : Prop := IsPrimePrimeExistsPred fun e _ => IsWittSubspacePropPred38 e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ c ∈ e.𝒜 M, ∀ η g κ x G (x' : c.R →+* O) Γ,
  CoreArithmeticNs3762.Over c a' η g 1 → MatrixLinearNs1196 e a φ x G → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) → CoreArithmeticInjNs2 e c j x' →
  ArtinGaloisNs2456 e N a a' κ j x (x'.comp η) (g.1.map x' * Γ) → ArtinGaloisNs2456 e N a c κ j x x' Γ
def IsInjMemPred2 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ L N, ∀ a ∈ e.𝒜 L, ∀ a' ∈ e.𝒜 L, ∀ κ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ,
  (∀ (B : Type) [CommRing B] (β : A →+* B), (MatrixLinearNs4 e N a a' κ j x x' Γ → MatrixLinearNs4 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (Function.Injective β → MatrixLinearNs4 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → MatrixLinearNs4 e N a a' κ j x x' Γ) ∧
    (IsSaturated p β → IsRegular (p : B) → ArtinGaloisNs2456 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → ArtinGaloisNs2456 e N a a' κ j x x' Γ)) ∧
  (ArtinGaloisNs2456 e N a a' κ j x x' Γ → (∀ (B : Type) [CommRing B] (β : A →+* B), ArtinGaloisNs2456 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (MatrixLinearNs1720 p A → MatrixLinearNs4 e N a a' κ j x x' Γ ∧ CoreArithmeticNs3732 e.H e.μ Γ) ∧ (∀ κ', IsNormLePred52 L κ κ' → ArtinGaloisNs2456 e N a a' κ' j x x' Γ) ∧
    ∀ L' d, ∀ b ∈ e.𝒜 L', ∀ b' ∈ e.𝒜 L', ∀ η g α η' g' α', ∀ κ' ∈ matrix_linear_exists_lem_1216 D p 3, Nat.Coprime d p → L' * d ^ 2 ∣ L → 3 ∣ L' → κ ∈ matrix_linear_exists_lem_1216 D p 3 →
      CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α → CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α' → CoreArithmeticNs3762.Over a b η g α → CoreArithmeticNs3762.Over a' b' η' g' α' → κ' * matrix_linear_prop_lem_860 p α = matrix_linear_prop_lem_860 p α' * κ →
      ArtinGaloisNs2456 e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x))
def IsIdealCoprimeIffPred2 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α d, Nat.Coprime d p → CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α →
  CoreArithmeticNs3762.Over a b η g α → ∀ (A : Type) [CommRing A] (x : a.R →+* A), (∀ φ G k, MatrixLinearNs1720 p A → Lift p φ →
    (IsIdealExistsPred74 a φ G x (k * g.1.map x) ↔ IsIdealExistsPred74 b φ G (x.comp η) k)) ∧ ∀ I (π : A) x' Y, MatrixLinearNs1610 p I π → TensorLiouvilleNs16 (Ideal.span {π}) x x' →
    IsIdealEqPred28 a I x x' Y → IsIdealEqPred28 b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x)
def IsMvpolyPolySumExistsPred10 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => (∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α x x₀, CoreArithmeticNs3762.Over a b η g α →
    RingHom.comp x η = e.ι.comp x₀ → ∃ x₁, x = e.ι.comp x₁) ∧
  ∀ (P : ArtinGaloisNs1088 e) h b G₀, MatrixLinearNs718 P h b → e.CoreArithmeticNs2910 ⊤ b h G₀ → P.a ∈ matrix_linear_exists_lem_1216 D p 3 → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E,
    a.ArtinGaloisNs2186 x P.y E → ∃ x₀ k, x = e.ι.comp x₀ ∧ IsSubmoduleLtPred2 a P x₀ h k ∧ IsIdealExistsPred74 a e.artinGaloisDef_1360 G₀ x₀ k
def IsIdealCoprimeExistsPred2 : Prop := IsPrimeEqPred122 fun {_ _ p _} e r _ => IsInjAbsLePred4 e → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M),
  ∀ N κ f f' Γ k k' j d, IsCoreArithmeticEqPred2976 a a' r N κ f f' (k'⁻¹ * Γ * k) → CoreArithmeticNs3786 p e.H ⊤ (2 * N) Γ → (∀ l ∈ ({k, k'} : Set _), IsArtinGaloisNeZeroPred6 e.H ⊤ l ∧ CoreArithmeticNs3732 e.H e.μ l) →
  r.ArtinGaloisNs2818 ⊤ j Γ → 2 * j ≤ d → ∀ (i : MatrixLinearNs1250 1 e.W →+* r.A d) (u π : r.A d), (r.A d).subtype.comp i = r.ι → u.1 = p * r.τ⁻¹.1 ^ d →
  π.1 = p * r.τ⁻¹.1 ^ j → ∃ x' Y, TensorLiouvilleNs16 (Ideal.span {π}) (i.comp f') x' ∧ IsIdealEqPred28 a' (Ideal.span {u}) (i.comp f') x' Y ∧
    ArtinGaloisNs2456 e N a a' κ (r.ι.comp C) (r.ι.comp f) ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) ∧
    ∀ t ev, r.PolynomialRingsNs1928 d t ev → ∃ α y, CoreArithmeticNs1322 e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map ev)
def IsPolynomialRingsExistsPred184 : Prop := IsPrimeEqPred122 fun {D _ p _} e r _ => IsInjAbsLePred4 e → ∀ N (𝔞 : MatrixLinearNs2008 r N) (P : ArtinGaloisNs1088 e), MatrixLinearNs718 P 𝔞.h 𝔞.b → P.a ∈ matrix_linear_exists_lem_1216 D p 3 →
  ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E, a.ArtinGaloisNs2186 (e.ι.comp x) P.y E → ∃ a' x' Q, 𝔞.CoreArithmeticNs24 a a' x x' P Q
def IsCoprimeMemPred : Prop := IsPrimeEqPred122 fun {D _ p _} e r _ => ∀ N (𝔞 : MatrixLinearNs2008 r N) L, ∀ a a' x x' P Q, 𝔞.CoreArithmeticNs24 (L := 3 * L) a a' x x' P Q → L.Coprime p →
  (∀ L' d, ∀ b ∈ e.𝒜 (3 * L'), ∀ b' ∈ e.𝒜 (3 * L'), ∀ η g α η' g' α' θ (P' Q' : ArtinGaloisNs1088 e), Nat.Coprime d p → L' * d ^ 2 ∣ L →
    CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α → CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α' → CoreArithmeticNs3762.Over a b η g α → CoreArithmeticNs3762.Over a' b' η' g' α' → P'.a ∈ matrix_linear_exists_lem_1216 D p 3 → Q'.a ∈ matrix_linear_exists_lem_1216 D p 3 →
    P'.y = CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α P.y ∧ P'.a = matrix_linear_prop_lem_860 p α * P.a * θ ∧ P'.E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α = P.E → Q'.y = CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α' Q.y ∧ Q'.a = matrix_linear_prop_lem_860 p α' * Q.a * θ ∧
    Q'.E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α' = Q.E → 𝔞.CoreArithmeticNs24 b b' (x.comp η) (x'.comp η') P' Q') ∧
  (∀ c ∈ e.𝒜 (3 * L), ∀ η g x'' E, CoreArithmeticNs3762.Over c a' η g 1 → RingHom.comp x'' η = x' → c.ArtinGaloisNs2186 (e.ι.comp x'') Q.y E → 𝔞.CoreArithmeticNs24 a c x x'' P Q) ∧
  ∀ k ∈ matrix_linear_exists_lem_1216 D p (3 * L), 𝔞.CoreArithmeticNs24 a a' x x' P (Q.core_arithmetic_eq_lem_134 k)
def IsCoprimeEqPred2 : Prop := IsPrimeEqPred122 fun {D _ p _} e r _ => IsInjAbsLePred4 e → ∀ N (𝔞 : MatrixLinearNs2008 r N) L a a₁ a₂ x x₁ x₂ P Q₁ Q₂, L.Coprime p →
  𝔞.CoreArithmeticNs24 (L := 3 * L) a a₁ x x₁ P Q₁ → 𝔞.CoreArithmeticNs24 a a₂ x x₂ P Q₂ → ∃ k ∈ matrix_linear_exists_lem_1216 D p (3 * L), Eq Q₁ (Q₂.core_arithmetic_eq_lem_134 k)
def IsCoprimeExistsPred12 : Prop := IsPrimeEqPred122 fun {D _ p _} e r _ => IsInjAbsLePred4 e → ∀ N (𝔞 : MatrixLinearNs2008 r N) (M : ℕ) (P Q : ArtinGaloisNs1088 e), M.Coprime p → MatrixLinearNs718 P 𝔞.h 𝔞.b → 𝔞.ArtinGaloisNs1958 M P Q →
  P.a ∈ matrix_linear_exists_lem_1216 D p 3 → Q.a ∈ matrix_linear_exists_lem_1216 D p 3 → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ a' ∈ e.𝒜 (3 * M ^ 2), ∀ x E x' E', a.ArtinGaloisNs2186 x P.y E → a'.ArtinGaloisNs2186 x' Q.y E' →
    ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.CoreArithmeticNs24 a a' x₀ x₀' P Q
def IsSurjExistsPred2 : Prop := IsPrimeEqPred122 fun e r _ => IsInjAbsLePred4 e → ∀ N (𝔞 : MatrixLinearNs2008 r N) (P : ArtinGaloisNs1088 e), MatrixLinearNs718 P 𝔞.h 𝔞.b → (∃ Q, 𝔞.AbelianHeightsNs16 P Q) ∧
  ∀ Q Q', 𝔞.AbelianHeightsNs16 P Q → 𝔞.AbelianHeightsNs16 P Q' → Eq Q Q'
def AbsStruct106 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => IsInjAbsLePred4 e → IsWittSubspacePropPred38 e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ matrix_linear_exists_lem_1216 D p 3, ∀ (B : Type) [CommRing B]
  (i : e.W →+* B) (ψ : B →+* B) (β : B →+* PowerSeries O) (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ Z, MatrixLinearNs1720 p B → Lift p ψ →
  IsSaturated p β → β.comp i = PowerSeries.C.comp j → φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → φ'.comp β = β.comp ψ →
  MatrixLinearNs1196 e a ψ x G → MatrixLinearNs1196 e a' ψ x' G' → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) → Pair p e.H e.μ ⊤ ψ (2 * N) G G' Γ → AbelianHeightsNs112 e.H e.μ ⊤ Z →
  CoreArithmeticNs3732 e.H e.μ (ex e.H ((p : B) • Z) * Γ) → let β₀ := PowerSeries.constantCoeff.comp β
  IsMatrixLinearExistsPred478 a a' N κ j (β₀.comp x) (β₀.comp x') (Γ.map β₀) → IsMatrixLinearExistsPred478 a a' N κ i x x' Γ
def IsCoreArithmeticEqPred754 : Prop := IsPrimeEqPred122 fun e r _ => IsInjAbsLePred4 e → ∀ N (𝔞 𝔟 : MatrixLinearNs2008 r N) P Q, 𝔞.b = 𝔟.b → 𝔞.h = 𝔟.h → 𝔞.h' = 𝔟.h' → 𝔞.AbelianHeightsNs16 P Q → 𝔟.AbelianHeightsNs16 P Q
def IsArtinGaloisExistsPred218 : Prop := IsPrimeEqPred122 fun e r _ => IsInjAbsLePred4 e → ∀ N (𝔞 : MatrixLinearNs2008 r N) P Q P' Q' h h' G₀', 𝔞.AbelianHeightsNs16 P Q → ArtinGaloisNs2082 P P' → ArtinGaloisNs2082 Q Q' → MatrixLinearNs718 P' h 𝔞.b →
  e.CoreArithmeticNs2910 ⊤ 𝔞.b h' G₀' → e.CoreArithmeticNs2776 𝔞.h' h' → MatrixLinearNs718 Q' (e.mvpolyPolyMvpolyDef_246 𝔞.b N h') 𝔞.b → ∃ 𝔟 : MatrixLinearNs2008 r N, 𝔟.b = 𝔞.b ∧ 𝔟.h = h ∧ 𝔟.h' = h' ∧ 𝔟.AbelianHeightsNs16 P' Q'
def IsMatrixLinearEqPred1208 : Prop := IsPrimePrimeExistsPred fun e _ => ∀ (P : ArtinGaloisNs1088 e) h b, (MatrixLinearNs718 P h b → (∃ G, e.CoreArithmeticNs2910 ⊤ b h G) ∧ (∀ Q, Eq P Q → MatrixLinearNs718 Q h b) ∧
    (∀ η ∈ e.IsAbsExistsPred234, MatrixLinearNs718 (P.core_arithmetic_eq_lem_134 η) h b) ∧ ∀ N h' G, e.CoreArithmeticNs2910 ⊤ b h' G → e.CoreArithmeticNs2910 ⊤ b (e.mvpolyPolyMvpolyDef_246 b N h') (G.map (e.artinGaloisDef_1360 ^ N : _ →+* _))) ∧
  ∀ h' G, MatrixLinearNs2044 P h b → e.CoreArithmeticNs2776 h h' → e.CoreArithmeticNs2910 ⊤ b h' G → ∃ Q, ArtinGaloisNs2082 P Q ∧ MatrixLinearNs718 Q h' b
def IsCoreArithmeticExistsPred446 : Prop := IsPrimeEqPred122 fun e r _ => IsInjAbsLePred4 e → ∀ N (𝔞 : MatrixLinearNs2008 r N) P Q, 𝔞.AbelianHeightsNs16 P Q → (∀ η ∈ e.IsAbsExistsPred234, 𝔞.AbelianHeightsNs16 (P.core_arithmetic_eq_lem_134 η) (Q.core_arithmetic_eq_lem_134 η)) ∧
  ∀ g ∈ MatrixLinearNs1452.G e.H ⊤ ⊤, ∃ 𝔟 : MatrixLinearNs2008 r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.AbelianHeightsNs16 (P.matrix_linear_exists_lem g) (Q.matrix_linear_exists_lem g)
def IsCoreArithmeticExistsPred508 : Prop := IsPrimeEqPred122 fun e r _ => ∀ N (𝔞 : MatrixLinearNs2008 r N) P Q P' Q', 𝔞.AbelianHeightsNs16 P Q → CoreArithmeticNs3204 e.v.σ P P' → CoreArithmeticNs3204 e.v.σ Q Q' →
  ∃ 𝔟 : MatrixLinearNs2008 r N, 𝔟.b = 𝔞.b.map e.σ ∧ 𝔟.h' = 𝔞.h'.map e.σ ∧ 𝔟.AbelianHeightsNs16 P' Q'
def IsCoreArithmeticExistsPred290 : Prop := IsPrimeEqPred122 fun {_ _ p _} e r c => IsInjAbsLePred4 e → ∀ N P h b h' Q Λ (Δ : ArtinGaloisNs88 Λ P) (Δ' : ArtinGaloisNs88 Λ Q), MatrixLinearNs2044 P h b → convexMeasureDef_670 r N P h' Q →
  e.artinGaloisDef_1172 Λ e.μ b Δ.h → e.artinGaloisDef_1172 Λ e.μ b h' → ∃ U U' ev matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g, Δ.ArtinGaloisNs2186 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧
    Δ'.ArtinGaloisNs2186 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g ∧ CombinatoricsGraphNs820 (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
def IsCoreArithmeticEqPred1164 : Prop := MatrixLinearNs1452.MvpolyPolyStruct108 → IsNcardAbsExistsPred22 → IsSubmoduleAbsExistsPred60 → IsCoreArithmeticEqPred118 → IsMvpolyPolyHasDerivEventuallyPred2 → IsCoreArithmeticExistsPred52 → IsCoreArithmeticExistsPred470 → IsMatrixLinearEqPred1208 → IsSurjExistsPred2 → IsCoreArithmeticEqPred754 → IsArtinGaloisExistsPred218 → IsCoreArithmeticExistsPred446 → IsCoreArithmeticExistsPred508 → IsCoreArithmeticExistsPred290 → IsArtinGaloisExistsPred140

end PureShimura.CoreArithmeticNs1734
